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

fn sample(call: fn(&[u8], &mut [u8]), input: &[u8], output: &mut [u8]) -> f64 {
    let call = black_box(call);
    let start = Instant::now();
    for _ in 0..160 {
        call(black_box(input), black_box(output));
    }
    start.elapsed().as_secs_f64()
}

fn measure(input: &[u8], output: &mut [u8], round: usize, trials: usize) -> (Vec<f64>, Vec<f64>) {
    let mut ours = Vec::with_capacity(trials);
    let mut theirs = Vec::with_capacity(trials);
    for trial in 0..trials + 8 {
        let (a, b) = if (trial + round) % 2 == 0 {
            (
                sample(native, input, output),
                sample(reference, input, output),
            )
        } else {
            let b = sample(reference, input, output);
            (sample(native, input, output), b)
        };
        if trial >= 8 {
            ours.push(a);
            theirs.push(b);
        }
    }
    (ours, theirs)
}

fn corpus() -> Vec<(&'static str, Vec<u8>)> {
    let mut seed = 0x534e_4150_5059u64;
    let random: Vec<_> = (0..65536)
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    let text = b"Snappy blocks carry bounded literals and overlapping backreferences. Each verified byte belongs to an exact output prefix. ";
    vec![
        ("random", random),
        ("text", (0..65536).map(|i| text[i % text.len()]).collect()),
        ("repeat1", vec![65; 65536]),
        ("repeat3", (0..65536).map(|i| b"abc"[i % 3]).collect()),
        ("repeat7", (0..65536).map(|i| b"abcdefg"[i % 7]).collect()),
    ]
}

fn benchmark(name: &str, data: &[u8], trials: usize, gated: bool) {
    let input = snap::raw::Encoder::new().compress_vec(data).unwrap();
    let mut output = vec![0; data.len()];
    native(&input, &mut output);
    assert_eq!(output, data);
    reference(&input, &mut output);
    assert_eq!(output, data);
    for round in 0..2 {
        let (ours, theirs) = measure(&input, &mut output, round, trials);
        let a = ours.iter().copied().fold(f64::INFINITY, f64::min);
        let b = theirs.iter().copied().fold(f64::INFINITY, f64::min);
        let ratio = b / a;
        let native_mbps = data.len() as f64 * 160.0 / a / 1e6;
        let snap_mbps = data.len() as f64 * 160.0 / b / 1e6;
        let native_ns = a / 160.0 * 1e9;
        let snap_ns = b / 160.0 * 1e9;
        println!("{{\"class\":\"{name}\",\"bytes\":{},\"compressed\":{},\"round\":{round},\"gated\":{gated},\"native_mbps\":{native_mbps},\"snap_mbps\":{snap_mbps},\"ratio\":{ratio},\"native_ns\":{native_ns},\"snap_ns\":{snap_ns},\"native_seconds\":{ours:?},\"snap_seconds\":{theirs:?}}}", data.len(), input.len());
    }
}

fn main() {
    for (name, data) in corpus() {
        benchmark(name, &data, 400, true);
    }
    for length in [0, 1, 7, 31, 255, 1024] {
        let data: Vec<_> = (0..length).map(|i| (i % 251) as u8).collect();
        benchmark("small", &data, 40, false);
    }
}
