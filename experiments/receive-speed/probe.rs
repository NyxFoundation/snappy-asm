#[path = "../../tests/x86-64/block_benchmark_corpus.rs"]
mod block_benchmark_corpus;
mod validation;
use std::hint::black_box;
use std::time::Instant;

type Decoder = unsafe extern "C" fn(*mut u64) -> u64;
unsafe extern "C" {
    fn nyx_snappy_v1_decompress_block(context: *mut u64) -> u64;
    fn prototype_strict(context: *mut u64) -> u64;
    fn prototype_wild(context: *mut u64) -> u64;
    fn prototype_table(context: *mut u64) -> u64;
    fn prototype_fast(context: *mut u64) -> u64;
    fn prototype_fast_table(context: *mut u64) -> u64;
    fn prototype_rep(context: *mut u64) -> u64;
    fn prototype_period(context: *mut u64) -> u64;
    fn prototype_vector(context: *mut u64) -> u64;
}

const CANDIDATES: [(&str, Decoder); 9] = [
    ("proved", nyx_snappy_v1_decompress_block),
    ("strict", prototype_strict),
    ("wild", prototype_wild),
    ("table", prototype_table),
    ("fast", prototype_fast),
    ("fast_table", prototype_fast_table),
    ("rep", prototype_rep),
    ("period", prototype_period),
    ("vector", prototype_vector),
];

fn call(decoder: Decoder, input: &[u8], output: &mut [u8]) -> [u64; 3] {
    let mut ctx = [0u64; 32];
    ctx[10] = input.as_ptr() as u64;
    ctx[11] = input.len() as u64;
    ctx[12] = output.as_mut_ptr() as u64;
    ctx[13] = output.len() as u64;
    let status = unsafe { decoder(ctx.as_mut_ptr()) };
    assert_eq!(ctx[10], status);
    black_box(ctx);
    [ctx[10], ctx[11], ctx[12]]
}

fn sample(decoder: Option<Decoder>, inputs: &[Vec<u8>], output: &mut [u8]) -> f64 {
    let start = Instant::now();
    for input in inputs {
        if let Some(decoder) = decoder {
            assert_eq!(call(decoder, black_box(input), black_box(output))[0], 0);
        } else {
            black_box(
                snap::raw::Decoder::new()
                    .decompress(black_box(input), black_box(output))
                    .unwrap(),
            );
        }
    }
    start.elapsed().as_secs_f64() * 1e9 / inputs.len() as f64
}

fn measure(
    decoder: Decoder,
    inputs: &[Vec<u8>],
    output: &mut [u8],
    trials: usize,
) -> (Vec<f64>, Vec<f64>) {
    let mut ours = Vec::new();
    let mut snap = Vec::new();
    for trial in 0..trials + 12 {
        let (a, b) = if trial % 2 == 0 {
            (
                sample(Some(decoder), inputs, output),
                sample(None, inputs, output),
            )
        } else {
            let b = sample(None, inputs, output);
            (sample(Some(decoder), inputs, output), b)
        };
        if trial >= 12 {
            ours.push(a);
            snap.push(b);
        }
    }
    (ours, snap)
}

fn benchmark(name: &str, data: &[Vec<u8>], trials: usize) {
    let inputs: Vec<_> = data
        .iter()
        .map(|block| snap::raw::Encoder::new().compress_vec(block).unwrap())
        .collect();
    let mut output = vec![0u8; data[0].len()];
    for (candidate, decoder) in CANDIDATES {
        if std::env::var("CANDIDATES")
            .is_ok_and(|names| !names.split(',').any(|name| name == candidate))
        {
            continue;
        }
        for (input, expected) in inputs.iter().zip(data) {
            assert_eq!(
                call(decoder, input, &mut output),
                [0, expected.len() as u64, input.len() as u64]
            );
            assert_eq!(&output, expected);
        }
        let (ours, snap) = measure(decoder, &inputs, &mut output, trials);
        println!(
            "{{\"class\":\"{name}\",\"candidate\":\"{candidate}\",\"size\":{},\"blocks\":{},\"native_ns\":{ours:?},\"snap_ns\":{snap:?}}}",
            output.len(),
            inputs.len()
        );
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    validation::run();
    if args.len() == 1 {
        return;
    }
    let trials = std::env::var("TRIALS").map_or(160, |value| value.parse().unwrap());
    for (name, data) in block_benchmark_corpus::corpus(std::path::Path::new(&args[1])) {
        if args.get(2).is_none_or(|filter| name.contains(filter)) {
            benchmark(&name, &data, trials);
        }
    }
}
