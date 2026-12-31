//! The receive step in Rust, for Miri, which cannot run the native one.
//!
//! It uses the same raw pointers and layout, and is as unhelpful as the contract allows:
//! it scribbles over the output between the verified bytes and the declared length.
use super::receive::Step;

const DONE: u64 = 0;
const NEED_INPUT: u64 = 1;
const NEED_OUTPUT: u64 = 2;
const REJECTED: u64 = 3;

fn masked_crc(data: &[u8]) -> u32 {
    let crc = !data.iter().fold(u32::MAX, |state, byte| {
        (0..8).fold(state ^ u32::from(*byte), |s, _| (s >> 1) ^ if s & 1 == 1 { 0x82f6_3b78 } else { 0 })
    });
    crc.rotate_right(15).wrapping_add(0xa282_ead8)
}

fn want(s: &mut Step, phase: u64, need: u64) -> u64 {
    (s.phase, s.need) = (phase, need);
    NEED_INPUT
}

fn next(s: &mut Step) -> u64 {
    if s.produced == s.declared { DONE } else { want(s, 1, 4) }
}

fn length(s: &mut Step, byte: u8) -> u64 {
    if s.index == 9 && byte > 1 { return REJECTED; }
    s.declared |= u64::from(byte & 127) << (7 * s.index);
    if byte >= 128 {
        s.index += 1;
        return want(s, 0, 1);
    }
    if s.declared > s.cap { return REJECTED; }
    want(s, 1, 4)
}

fn header(s: &mut Step, input: &[u8]) -> u64 {
    let kind = u64::from(input[0]);
    let size = u64::from(input[1]) | u64::from(input[2]) << 8 | u64::from(input[3]) << 16;
    if s.total == 0 && kind != 255 { return REJECTED; }
    if size > 76_490 || s.total + 4 + size > s.declared + s.declared / 6 + 1024 { return REJECTED; }
    if if kind <= 1 { size < 4 } else { kind < 128 || (kind == 255 && size != 6) } { return REJECTED; }
    s.total += 4 + size;
    s.kind = kind;
    if size == 0 { next(s) } else { want(s, 2, size) }
}

unsafe fn body(s: &mut Step, input: &[u8]) -> u64 {
    if s.kind == 255 && input != b"sNaPpY" { return REJECTED; }
    if s.kind > 1 { return next(s); }
    let (expected, data) = input.split_first_chunk::<4>().unwrap();
    let decoded;
    let data = if s.kind == 1 { data } else {
        match snap::raw::decompress_len(data) {
            Ok(count) if count <= 65_536 && count as u64 <= s.declared - s.produced => {}
            _ => return REJECTED,
        }
        match snap::raw::Decoder::new().decompress_vec(data) {
            Ok(bytes) => { decoded = bytes; &decoded[..] }
            Err(_) => return REJECTED,
        }
    };
    let count = data.len() as u64;
    if count > 65_536 || count > s.declared - s.produced { return REJECTED; }
    if count > s.capacity - s.produced {
        s.need = s.produced + count;
        return NEED_OUTPUT;
    }
    if cfg!(broken_step) {
        // The control: claims bytes it has not written. Miri has to object.
        s.produced += count;
        return next(s);
    }
    let scribble = (count + 32).min(s.capacity - s.produced) as usize;
    unsafe {
        let target = s.output.add(s.produced as usize);
        for at in 0..scribble { target.add(at).write(0xa5); }
        if masked_crc(data) != u32::from_le_bytes(*expected) { return REJECTED; }
        for (at, byte) in data.iter().enumerate() { target.add(at).write(*byte); }
    }
    s.produced += count;
    next(s)
}

pub unsafe extern "C" fn step(state: *mut Step) -> u64 {
    let s = unsafe { &mut *state };
    let input = unsafe { std::slice::from_raw_parts(s.input, s.input_size as usize) };
    match s.phase {
        0 => length(s, input[0]),
        1 => header(s, input),
        _ => unsafe { body(s, input) },
    }
}
