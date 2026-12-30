mod block_benchmark_corpus;
use block_benchmark_corpus::corpus;
use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    fn nyx_snappy_v1_decompress_block(context: *mut u64) -> u64;
}

fn native(input: &[u8], output: &mut [u8]) {
    let mut context = [0u64; 32];
    context[10] = input.as_ptr() as u64;
    context[11] = input.len() as u64;
    context[12] = output.as_mut_ptr() as u64;
    context[13] = output.len() as u64;
    assert_eq!(
        unsafe { nyx_snappy_v1_decompress_block(context.as_mut_ptr()) },
        0
    );
    black_box(context);
}

fn reference(input: &[u8], output: &mut [u8]) {
    black_box(snap::raw::Decoder::new().decompress(input, output).unwrap());
}

fn sample(call: fn(&[u8], &mut [u8]), inputs: &[Vec<u8>], output: &mut [u8]) -> f64 {
    let call = black_box(call);
    let start = Instant::now();
    for _ in 0..4 {
        for input in inputs {
            call(black_box(input), black_box(output));
        }
    }
    start.elapsed().as_secs_f64()
}

fn measure(inputs: &[Vec<u8>], output: &mut [u8], round: usize) -> (Vec<f64>, Vec<f64>) {
    let mut ours = Vec::with_capacity(400);
    let mut theirs = Vec::with_capacity(400);
    for trial in 0..408 {
        let (a, b) = if (trial + round) % 2 == 0 {
            (
                sample(native, inputs, output),
                sample(reference, inputs, output),
            )
        } else {
            let b = sample(reference, inputs, output);
            (sample(native, inputs, output), b)
        };
        if trial >= 8 {
            ours.push(a);
            theirs.push(b);
        }
    }
    (ours, theirs)
}

fn benchmark(name: &str, data: &[Vec<u8>], round: usize, attempt: usize) -> bool {
    assert!(data.len() >= 32);
    assert_eq!(
        data.iter().collect::<std::collections::HashSet<_>>().len(),
        data.len()
    );
    let inputs: Vec<_> = data
        .iter()
        .map(|block| snap::raw::Encoder::new().compress_vec(block).unwrap())
        .collect();
    let mut output = vec![0; data.iter().map(Vec::len).max().unwrap()];
    for (input, expected) in inputs.iter().zip(data) {
        native(input, &mut output);
        assert_eq!(&output[..expected.len()], expected);
        reference(input, &mut output);
        assert_eq!(&output[..expected.len()], expected);
    }
    let (ours, theirs) = measure(&inputs, &mut output, round);
    let a = ours.iter().copied().fold(f64::INFINITY, f64::min);
    let b = theirs.iter().copied().fold(f64::INFINITY, f64::min);
    let ratio = b / a;
    let size = data[0].len();
    assert!(data.iter().all(|block| block.len() == size));
    let calls = data.len() as f64 * 4.0;
    let native_ns = a * 1e9 / calls;
    let snap_ns = b * 1e9 / calls;
    let added_ns = native_ns - snap_ns;
    let accepted = if size >= 4096 {
        ratio >= 0.4
    } else {
        added_ns <= 50.0
    };
    let bytes: usize = data.iter().map(Vec::len).sum();
    let compressed: usize = inputs.iter().map(Vec::len).sum();
    let native_mbps = bytes as f64 * 4.0 / a / 1e6;
    let snap_mbps = bytes as f64 * 4.0 / b / 1e6;
    println!("{{\"class\":\"{name}\",\"size\":{size},\"blocks\":{},\"bytes\":{bytes},\"compressed\":{compressed},\"round\":{round},\"attempt\":{attempt},\"native_mbps\":{native_mbps},\"snap_mbps\":{snap_mbps},\"ratio\":{ratio},\"native_ns\":{native_ns},\"snap_ns\":{snap_ns},\"added_ns\":{added_ns},\"accepted\":{accepted},\"native_seconds\":{ours:?},\"snap_seconds\":{theirs:?}}}", data.len());
    accepted
}

fn main() {
    let directory = std::env::args()
        .nth(1)
        .expect("pinned Google testdata directory");
    let filter = std::env::args().nth(2);
    for (name, data) in corpus(std::path::Path::new(&directory)) {
        if filter.as_ref().is_some_and(|filter| !name.contains(filter)) {
            continue;
        }
        for round in 0..2 {
            if !benchmark(&name, &data, round, 0) {
                benchmark(&name, &data, round, 1);
            }
        }
    }
}
