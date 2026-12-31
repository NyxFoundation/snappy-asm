use std::hint::black_box;
use std::time::Instant;

unsafe extern "C" {
    fn nyx_snappy_v1_masked_crc32c(context: *mut u64) -> u64;
    fn nyx_snappy_v1_masked_crc32c_clmul(context: *mut u64) -> u64;
    fn nyx_snappy_v1_copy_crc32c_clmul(context: *mut u64) -> u64;
}

const LENGTHS: [usize; 18] = [
    8, 64, 127, 128, 255, 256, 383, 384, 512, 1024, 1151, 2047, 2048, 4096, 4223, 16384, 65536,
    2097152,
];

fn context(input: &[u8], output: &mut [u8]) -> [u64; 32] {
    let mut words = [0; 32];
    words[10] = input.as_ptr() as u64;
    words[11] = input.len() as u64;
    words[12] = output.as_mut_ptr() as u64;
    words
}

fn table(input: &[u8], output: &mut [u8]) -> u32 {
    let mut words = context(input, output);
    assert_eq!(
        unsafe { nyx_snappy_v1_masked_crc32c(words.as_mut_ptr()) },
        0
    );
    words[11] as u32
}

fn fold(input: &[u8], output: &mut [u8]) -> u32 {
    let mut words = context(input, output);
    assert_eq!(
        unsafe { nyx_snappy_v1_masked_crc32c_clmul(words.as_mut_ptr()) },
        0
    );
    words[11] as u32
}

fn fold_copy(input: &[u8], output: &mut [u8]) -> u32 {
    let mut words = context(input, output);
    assert_eq!(
        unsafe { nyx_snappy_v1_copy_crc32c_clmul(words.as_mut_ptr()) },
        0
    );
    words[11] as u32
}

fn snap(input: &[u8], _: &mut [u8]) -> u32 {
    reference::automatic(input)
}

fn snap_copy(input: &[u8], output: &mut [u8]) -> u32 {
    output.copy_from_slice(input);
    reference::automatic(input)
}

type Call = fn(&[u8], &mut [u8]) -> u32;

fn sample(call: Call, input: &[u8], output: &mut [u8], calls: usize) -> f64 {
    let call = black_box(call);
    let start = Instant::now();
    for _ in 0..calls {
        black_box(call(black_box(input), black_box(&mut *output)));
    }
    start.elapsed().as_secs_f64() * 1e9 / calls as f64
}

fn best(times: Vec<f64>) -> f64 {
    times.into_iter().fold(f64::INFINITY, f64::min)
}

fn main() {
    assert!(std::is_x86_feature_detected!("pclmulqdq") && std::is_x86_feature_detected!("sse4.2"));
    let mut seed = 0x534e_4150_5059_4352u64;
    let input: Vec<u8> = (0..LENGTHS[LENGTHS.len() - 1])
        .map(|_| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed as u8
        })
        .collect();
    let mut output = vec![0; input.len()];
    let calls: [Call; 5] = [snap, fold, table, snap_copy, fold_copy];
    for length in LENGTHS {
        let (input, output) = (&input[..length], &mut output[..length]);
        for call in calls {
            assert_eq!(call(input, output), snap(input, output));
        }
        let repeat = (65_536 / length).clamp(1, 512);
        let mut times = [const { Vec::new() }; 5];
        // Every round starts with another candidate, so none always runs first.
        for round in 0..205 {
            for step in 0..calls.len() {
                let index = (round + step) % calls.len();
                let time = sample(calls[index], input, output, repeat);
                if round >= 5 {
                    times[index].push(time);
                }
            }
        }
        let [snap, fold, table, snap_copy, fold_copy] = times.map(best);
        println!(
            "| {length} | {snap:.1} | {:.2} | {:.2} | {snap_copy:.1} | {:.2} |",
            snap / fold,
            snap / table,
            snap_copy / fold_copy
        );
    }
}
