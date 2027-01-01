//! The receive step in Rust, for Miri, which cannot run the native one.
//!
//! It uses the same raw pointers and layout, and is as unhelpful as the contract allows:
//! it scribbles over the output between the verified bytes and the declared length.
use crate::ffi::ReceiveContext as Step;

/// The words of the state.
const PHASE: usize = 0;
const CAP: usize = 1;
const DECLARED: usize = 2;
const INDEX: usize = 3;
const PRODUCED: usize = 4;
const TOTAL: usize = 5;
const KIND: usize = 6;
const NEED: usize = 7;

const DONE: u64 = 0;
const NEED_INPUT: u64 = 1;
const NEED_OUTPUT: u64 = 2;
const REJECTED: u64 = 3;

fn masked_crc(data: &[u8]) -> u32 {
    let crc = !data.iter().fold(u32::MAX, |state, byte| {
        (0..8).fold(state ^ u32::from(*byte), |s, _| {
            (s >> 1) ^ if s & 1 == 1 { 0x82f6_3b78 } else { 0 }
        })
    });
    crc.rotate_right(15).wrapping_add(0xa282_ead8)
}

fn want(s: &mut Step, phase: u64, need: u64) -> u64 {
    (s.state[PHASE], s.state[NEED]) = (phase, need);
    NEED_INPUT
}

fn next(s: &mut Step) -> u64 {
    if s.state[PRODUCED] == s.state[DECLARED] {
        DONE
    } else {
        want(s, 1, 4)
    }
}

fn length(s: &mut Step, byte: u8) -> u64 {
    if s.state[INDEX] == 9 && byte > 1 {
        return REJECTED;
    }
    s.state[DECLARED] |= u64::from(byte & 127) << (7 * s.state[INDEX]);
    if byte >= 128 {
        s.state[INDEX] += 1;
        return want(s, 0, 1);
    }
    if s.state[DECLARED] > s.state[CAP] {
        return REJECTED;
    }
    want(s, 1, 4)
}

fn header(s: &mut Step, input: &[u8]) -> u64 {
    let kind = u64::from(input[0]);
    let size = u64::from(input[1]) | u64::from(input[2]) << 8 | u64::from(input[3]) << 16;
    if s.state[TOTAL] == 0 && kind != 255 {
        return REJECTED;
    }
    if size > 76_490 || s.state[TOTAL] + 4 + size > s.state[DECLARED] + s.state[DECLARED] / 6 + 1024
    {
        return REJECTED;
    }
    let wrong = if kind <= 1 {
        size < 4
    } else {
        kind < 128 || (kind == 255 && size != 6)
    };
    if wrong {
        return REJECTED;
    }
    s.state[TOTAL] += 4 + size;
    s.state[KIND] = kind;
    if size == 0 { next(s) } else { want(s, 2, size) }
}

unsafe fn body(s: &mut Step, input: &[u8]) -> u64 {
    if s.state[KIND] == 255 && input != b"sNaPpY" {
        return REJECTED;
    }
    if s.state[KIND] > 1 {
        return next(s);
    }
    let (expected, data) = input.split_first_chunk::<4>().unwrap();
    let decoded;
    let data = if s.state[KIND] == 1 {
        data
    } else {
        match snap::raw::decompress_len(data) {
            Ok(count)
                if count <= 65_536 && count as u64 <= s.state[DECLARED] - s.state[PRODUCED] => {}
            _ => return REJECTED,
        }
        match snap::raw::Decoder::new().decompress_vec(data) {
            Ok(bytes) => {
                decoded = bytes;
                &decoded[..]
            }
            Err(_) => return REJECTED,
        }
    };
    let count = data.len() as u64;
    if count > 65_536 || count > s.state[DECLARED] - s.state[PRODUCED] {
        return REJECTED;
    }
    if count > s.capacity - s.state[PRODUCED] {
        s.state[NEED] = s.state[PRODUCED] + count;
        return NEED_OUTPUT;
    }
    if cfg!(snappy_broken_step) {
        // The control: claims bytes it has not written. Miri has to object.
        s.state[PRODUCED] += count;
        return next(s);
    }
    let scribble = (count + 32).min(s.capacity - s.state[PRODUCED]) as usize;
    unsafe {
        let target = s.output.add(s.state[PRODUCED] as usize);
        for at in 0..scribble {
            target.add(at).write(0xa5);
        }
        if masked_crc(data) != u32::from_le_bytes(*expected) {
            return REJECTED;
        }
        for (at, byte) in data.iter().enumerate() {
            target.add(at).write(*byte);
        }
    }
    s.state[PRODUCED] += count;
    next(s)
}

pub(crate) unsafe fn step(state: *mut Step) -> u64 {
    let s = unsafe { &mut *state };
    let input = unsafe { std::slice::from_raw_parts(s.input, s.input_length as usize) };
    match s.state[PHASE] {
        0 => length(s, input[0]),
        1 => header(s, input),
        _ => unsafe { body(s, input) },
    }
}
