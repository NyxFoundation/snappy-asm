//! Measurement only: existing decoder, full initialized ABI context, no new backend.
#![allow(unsafe_code)]
use std::{hint::black_box, time::Instant};

unsafe extern "C" {
    fn nyx_snappy_v1_decompress_block(context: *mut u64) -> u64;
}

fn raw_native(wire: &[u8], output: &mut [u8]) {
    let mut context = [0u64; 32];
    context[10] = wire.as_ptr() as u64;
    context[11] = wire.len() as u64;
    context[12] = output.as_mut_ptr() as u64;
    context[13] = output.len() as u64;
    // SAFETY: Fully initialized aligned 256-byte context, immutable input and
    // exclusive initialized output are disjoint live allocations. No pointer escapes.
    assert_eq!(
        unsafe { nyx_snappy_v1_decompress_block(context.as_mut_ptr()) },
        0
    );
    assert_eq!(context[11] as usize, output.len());
}

fn operation(name: &str, data: &[u8], wire: &[u8], output: &mut [u8]) {
    match name {
        "native-preallocated" => raw_native(wire, output),
        "snap-preallocated" => {
            black_box(snap::raw::Decoder::new().decompress(wire, output).unwrap());
        }
        "native-allocating" => {
            black_box(snappy_asm::decompress_block(wire, data.len()).unwrap());
        }
        "snap-allocating" => {
            black_box(snap::raw::Decoder::new().decompress_vec(wire).unwrap());
        }
        "native-crc" => {
            black_box(snappy_asm::masked_crc32c(data).unwrap());
        }
        "native-length" => {
            black_box(snappy_asm::block_length(wire).unwrap());
        }
        "snap-length" => {
            black_box(snap::raw::decompress_len(wire).unwrap());
        }
        "allocate-zero" => {
            let mut buffer = Vec::<u8>::new();
            buffer.try_reserve_exact(data.len()).unwrap();
            buffer.resize(data.len(), 0);
            black_box(buffer);
        }
        "memcpy" => {
            output.copy_from_slice(data);
            black_box(output);
        }
        _ => panic!("unknown operation"),
    }
}

fn inputs(size: usize, repeat: bool) -> Vec<Vec<u8>> {
    let mut state = 0x123456789abcdef0u64;
    (0..64)
        .map(|block| {
            (0..size)
                .map(|i| {
                    state ^= state << 13;
                    state ^= state >> 7;
                    state ^= state << 17;
                    if repeat {
                        (i % 7 + block) as u8
                    } else {
                        state as u8
                    }
                })
                .collect()
        })
        .collect()
}

const NAMES: [&str; 9] = [
    "native-preallocated",
    "snap-preallocated",
    "native-allocating",
    "snap-allocating",
    "native-crc",
    "native-length",
    "snap-length",
    "allocate-zero",
    "memcpy",
];

fn samples(data: &[Vec<u8>], wires: &[Vec<u8>], output: &mut [u8]) -> Vec<Vec<f64>> {
    let size = output.len();
    let calls = (262144 / size.max(1)).clamp(2, 8192);
    let mut times = vec![Vec::new(); NAMES.len()];
    for trial in 0..208 {
        for slot in 0..NAMES.len() {
            let index = if trial % 2 == 0 {
                (slot + trial) % NAMES.len()
            } else {
                (NAMES.len() - 1 - slot + trial) % NAMES.len()
            };
            let start = Instant::now();
            for call in 0..calls {
                let n = (trial * calls + call) % 64;
                operation(
                    NAMES[index],
                    black_box(&data[n]),
                    black_box(&wires[n]),
                    black_box(&mut *output),
                );
            }
            if trial >= 8 {
                times[index].push(start.elapsed().as_nanos() as f64 / calls as f64);
            }
        }
    }
    times
}

fn measure(size: usize, repeat: bool) {
    let data = inputs(size, repeat);
    let wires: Vec<_> = data
        .iter()
        .map(|d| snap::raw::Encoder::new().compress_vec(d).unwrap())
        .collect();
    let mut output = vec![0; size];
    for (wire, expected) in wires.iter().zip(&data) {
        raw_native(wire, &mut output);
        assert_eq!(&output, expected);
    }
    for (name, mut samples) in NAMES.into_iter().zip(samples(&data, &wires, &mut output)) {
        let raw = samples.clone();
        samples.sort_by(f64::total_cmp);
        println!(
            "{{\"operation\":\"{name}\",\"size\":{size},\"repeat\":{repeat},\"min_ns\":{},\"median_ns\":{},\"samples_ns\":{raw:?}}}",
            samples[0], samples[100]
        );
    }
}

fn main() {
    for size in [0, 16, 80, 4096, 65536, 2 * 1024 * 1024] {
        for repeat in [false, true] {
            measure(size, repeat);
        }
    }
}
