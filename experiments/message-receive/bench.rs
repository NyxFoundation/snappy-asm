#![allow(unsafe_code)]
//! Measures the unchanged Verity public response codec against an unproved entry.
mod adapter;
mod validation;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicU64, Ordering};
use std::{collections::BTreeMap, hint::black_box, path::Path, time::Instant};
use futures::executor::block_on;
use libp2p::request_response::Codec as _;
use libssz::SszEncode;
use serde::{Deserialize, Serialize};
use verity_p2p::beacon::{codec::Codec, Protocol, Response};

/// The system allocator, counting the growths of large blocks that had to move.
struct Counting;
static MOVED: AtomicU64 = AtomicU64::new(0);
// SAFETY: every call is passed on unchanged to the system allocator.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 { unsafe { System.alloc(layout) } }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 { unsafe { System.alloc_zeroed(layout) } }
    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) { unsafe { System.dealloc(block, layout) } }
    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        let next = unsafe { System.realloc(block, layout, size) };
        if layout.size() >= 4096 && next != block { MOVED.fetch_add(1, Ordering::Relaxed); }
        next
    }
}
#[global_allocator]
static ALLOCATOR: Counting = Counting;

unsafe extern "C" { fn getrusage(who: i32, usage: *mut [i64; 18]) -> i32; }

/// Moved large blocks, page faults and the traced cycles of this process so far.
fn counters() -> [u64; 5] {
    let mut usage = [0; 18];
    // SAFETY: `struct rusage` is 144 bytes on x86-64 Linux; the ninth word counts minor faults.
    assert_eq!(unsafe { getrusage(0, &mut usage) }, 0);
    let cell = |i: usize| adapter::receive::trace::CELLS[i].load(Ordering::Relaxed);
    [MOVED.load(Ordering::Relaxed), usage[8] as u64, cell(0), cell(1), cell(2)]
}

#[derive(Deserialize)]
struct Case { name: String, kind: String, wire: String, source: String }

fn protocol(kind: &str) -> Protocol {
    match kind {
        "status" => Protocol::Status,
        "ping" => Protocol::Ping,
        "metadata" => Protocol::MetaDataV4,
        "block" => Protocol::BlocksByRange,
        "envelope" => Protocol::EnvelopesByRange,
        "column" => Protocol::ColumnsByRange,
        _ => panic!("invalid experiment kind"),
    }
}

fn reference(bytes: &[u8], kind: Protocol, fragment: usize) -> std::io::Result<Response> {
    let mut reader = adapter::Reader { cursor: futures::io::Cursor::new(bytes), fragment, waits: waits(), waited: false, arrived: 0 };
    block_on(Codec.read_response(&kind, &mut reader))
}

/// `WAITS` in the environment makes the stream wait before every fragment.
fn waits() -> bool {
    static WAITS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *WAITS.get_or_init(|| std::env::var("WAITS").is_ok_and(|x| !x.is_empty()))
}

fn payload_size(value: &Response) -> usize {
    match value {
        Response::Status(status) => status.to_ssz().len(),
        Response::Pong(_) => 8,
        Response::MetaData(_) => 24,
        Response::Chunks(chunks) if chunks.len() == 1 => chunks[0].payload.len(),
        _ => panic!("one successful message required"),
    }
}

use adapter::{Crc, Decode, Native};

#[derive(Clone, Copy)]
struct Candidate { name: &'static str, kind: Kind }

#[derive(Clone, Copy)]
enum Kind { Callback(Native), OnePass, Resumable(adapter::Step, usize) }

const fn native(name: &'static str, crc: Crc, decode: Decode, lean: bool) -> Candidate {
    Candidate { name, kind: Kind::Callback(Native { crc, decode, lean }) }
}

const CANDIDATES: [Candidate; 27] = [
    native("vector-slice32", Crc::Table, Decode::Vector, false),
    native("vector-crc32x3", Crc::Parallel, Decode::Vector, false),
    Candidate { name: "rust-one-pass", kind: Kind::OnePass },
    Candidate { name: "resumable", kind: Kind::Resumable(adapter::prototype_receive_step, 0) },
    Candidate { name: "resumable-fast-decode", kind: Kind::Resumable(adapter::fast_decode_receive_step, 0) },
    Candidate { name: "scratch", kind: Kind::Resumable(adapter::fast_decode_receive_step, usize::MAX) },
    Candidate { name: "scratch-fold-only", kind: Kind::Resumable(adapter::fold_only_receive_step, usize::MAX) },
    Candidate { name: "sliced", kind: Kind::Resumable(adapter::fold_only_receive_step, adapter::receive::SLICE) },
    Candidate { name: "sliced-tail-crc", kind: Kind::Resumable(adapter::tail_crc_receive_step, adapter::receive::SLICE) },
    Candidate { name: "step", kind: Kind::Resumable(adapter::bench_receive_step, adapter::receive::SLICE) },
    Candidate { name: "crate", kind: Kind::Resumable(adapter::bench_receive_step, adapter::CRATE) },
    Candidate { name: "pieces-2048", kind: Kind::Resumable(adapter::pieces_2048_receive_step, usize::MAX) },
    Candidate { name: "pieces-4096", kind: Kind::Resumable(adapter::pieces_4096_receive_step, usize::MAX) },
    Candidate { name: "pieces-8192", kind: Kind::Resumable(adapter::pieces_8192_receive_step, usize::MAX) },
    Candidate { name: "fold-only", kind: Kind::Resumable(adapter::fold_only_receive_step, 0) },
    Candidate { name: "scratch-short-tail", kind: Kind::Resumable(adapter::short_tail_receive_step, usize::MAX) },
    Candidate { name: "short-tail", kind: Kind::Resumable(adapter::short_tail_receive_step, 0) },
    Candidate { name: "resumable-proved-crc", kind: Kind::Resumable(adapter::proved_crc_receive_step, 0) },
    native("vector-fold8", Crc::Fold8, Decode::Vector, false),
    native("merged-fold8", Crc::Fold8, Decode::Merged, true),
    native("merged-foldcopy", Crc::FoldCopy, Decode::Merged, true),
    native("merged-slice32", Crc::Table, Decode::Merged, true),
    native("shuffled-crc32x3", Crc::Parallel, Decode::Shuffled, true),
    native("shuffled-fold4", Crc::Fold4, Decode::Shuffled, true),
    native("shuffled-fold8", Crc::Fold8, Decode::Shuffled, true),
    native("shuffled-foldcopy", Crc::FoldCopy, Decode::Shuffled, true),
    native("reference-vpclmul256", Crc::FoldWide, Decode::Shuffled, true),
];

/// `CANDIDATES` in the environment, a comma-separated list of names, selects some.
fn candidates() -> Vec<Candidate> {
    let wide = std::is_x86_feature_detected!("vpclmulqdq") && std::is_x86_feature_detected!("avx2");
    let selected = std::env::var("CANDIDATES").ok();
    CANDIDATES.into_iter()
        .filter(|c| wide || !c.name.starts_with("reference"))
        .filter(|c| selected.as_ref().is_none_or(|names| names.split(',').any(|name| name == c.name)))
        .collect()
}

impl Candidate {
    fn receive(self, bytes: &[u8], kind: Protocol, fragment: usize) -> std::io::Result<(Response, usize)> {
        match self.kind {
            Kind::Callback(native) => adapter::receive(bytes, kind, fragment, native),
            Kind::OnePass => adapter::one_pass(bytes, kind, fragment),
            Kind::Resumable(step, scratch) => {
                let mut reader = adapter::Reader { cursor: futures::io::Cursor::new(bytes), fragment, waits: waits(), waited: false, arrived: 0 };
                let response = block_on(adapter::resumable(&mut reader, kind, step, scratch))?;
                Ok((response, reader.cursor.position() as usize))
            }
        }
    }
}

struct Loaded { bytes: Vec<u8>, size: usize }

fn sample(inputs: &[Loaded], kind: Protocol, fragment: usize, native: Option<Candidate>, calls: usize, offset: usize) -> f64 {
    let start = Instant::now();
    for call in 0..calls {
        let bytes = &inputs[(call + offset) % inputs.len()].bytes;
        if let Some(candidate) = native {
            let result = black_box(candidate.receive(black_box(bytes), kind, fragment).unwrap());
            if !matches!(candidate.kind, Kind::Resumable(..)) { adapter::end_probe(bytes, result.1, kind); }
        } else { black_box(reference(black_box(bytes), kind, fragment).unwrap()); }
    }
    start.elapsed().as_secs_f64() * 1e9 / calls as f64
}

#[derive(Serialize)]
struct Row<'a> {
    name: &'a str, kind: &'a str, source: &'a str, candidate: &'a str,
    sizes: Vec<usize>, wire_sizes: Vec<usize>, messages: usize, fragment: usize, calls: usize,
    native_ns: Vec<f64>, rust_ns: Vec<f64>,
    /// `counters`, a call, over all trials.
    native_events: [f64; 5], rust_events: [f64; 5],
    /// The last wire, input and output addresses.
    places: [u64; 3],
}

fn measure(name: &str, case: &Case, inputs: &[Loaded], fragment: usize, candidate: Candidate, trials: usize) {
    let kind = protocol(&case.kind);
    let mean_size = inputs.iter().map(|x| x.size).sum::<usize>() / inputs.len();
    let calls = inputs.len().max((512 * 1024 / mean_size.max(1)).clamp(4, 128));
    let mut row = Row { name, kind: &case.kind, source: &case.source,
        candidate: candidate.name,
        sizes: inputs.iter().map(|x| x.size).collect(), wire_sizes: inputs.iter().map(|x| x.bytes.len()).collect(),
        messages: inputs.len(), fragment, calls, native_ns: Vec::new(), rust_ns: Vec::new(), native_events: [0.0; 5], rust_events: [0.0; 5], places: [0; 3] };
    for trial in 0..trials + 12 {
        let (ours, rust) = if trial % 2 == 0 {
            (sample(inputs, kind, fragment, Some(candidate), calls, trial), sample(inputs, kind, fragment, None, calls, trial))
        } else {
            let rust = sample(inputs, kind, fragment, None, calls, trial);
            (sample(inputs, kind, fragment, Some(candidate), calls, trial), rust)
        };
        if trial >= 12 { row.native_ns.push(ours); row.rust_ns.push(rust); }
    }
    println!("{}", serde_json::to_string(&row).unwrap());
}

fn validate(bytes: &[u8], kind: Protocol, fragment: usize, candidate: Candidate) -> usize {
    let expected = reference(bytes, kind, fragment).unwrap();
    let (actual, consumed) = candidate.receive(bytes, kind, fragment).unwrap();
    assert_eq!(expected, actual);
    assert_eq!(consumed, bytes.len());
    // This one reads whole responses, like the codec; resume-tests checks where it stops.
    if matches!(candidate.kind, Kind::Resumable(..)) { return payload_size(&expected); }
    let mut following = bytes.to_vec();
    following.extend_from_slice(b"NEXT");
    assert_eq!(candidate.receive(&following, kind, fragment).unwrap(), (actual, consumed));
    payload_size(&expected)
}

/// One row per message. Every trial visits all messages in turn and times one of the two
/// receivers, the other one on the next visit. So both meet a message after a different one and
/// with the same caches: timing both in one visit lets the first pay for bringing the input
/// into the cache. `INPUT=warm` reads the input before the clock starts, as if it had just been
/// decrypted.
fn measure_each(cases: &[Case], inputs: &[Loaded], fragment: usize, candidate: Candidate, trials: usize) {
    let warm = std::env::var("INPUT").is_ok_and(|x| x == "warm");
    let mut rows: Vec<Row> = cases.iter().zip(inputs).map(|(case, input)| Row {
        name: &case.name, kind: &case.kind, source: &case.source,
        candidate: candidate.name,
        sizes: vec![input.size], wire_sizes: vec![input.bytes.len()], messages: 1, fragment,
        calls: (32 * 1024 / input.size.max(1)).clamp(1, 16), native_ns: Vec::new(), rust_ns: Vec::new(), native_events: [0.0; 5], rust_events: [0.0; 5], places: [0; 3] }).collect();
    for trial in 0..2 * (trials + 12) {
        for step in 0..cases.len() {
            let index = (step + trial) % cases.len();
            let native = (trial + index) % 2 == 0;
            let (row, input) = (&mut rows[index], std::slice::from_ref(&inputs[index]));
            if warm { black_box(input[0].bytes.iter().fold(0u8, |sum, byte| sum.wrapping_add(*byte))); }
            let before = counters();
            let time = sample(input, protocol(&cases[index].kind), fragment, native.then_some(candidate), row.calls, 0);
            let after = counters();
            if trial < 24 { continue; }
            let (times, events) = if native { (&mut row.native_ns, &mut row.native_events) } else { (&mut row.rust_ns, &mut row.rust_events) };
            times.push(time);
            for i in 0..5 { events[i] += (after[i] - before[i]) as f64 / (row.calls * trials) as f64; }
            let cell = |i: usize| adapter::receive::trace::CELLS[i].load(Ordering::Relaxed);
            row.places = [inputs[index].bytes.as_ptr() as u64, cell(3), cell(4)];
        }
    }
    for row in rows { println!("{}", serde_json::to_string(&row).unwrap()); }
}

fn prepare(manifest: &Path, target: &Path) {
    let rows: Vec<serde_json::Value> = serde_json::from_slice(&std::fs::read(manifest).unwrap()).unwrap();
    std::fs::create_dir_all(target).unwrap();
    let mut cases = Vec::new();
    for (index, row) in rows.iter().enumerate() {
        let input = std::fs::read(manifest.parent().unwrap().join(row["file"].as_str().unwrap())).unwrap();
        let data = snap::raw::Decoder::new().decompress_vec(&input).unwrap();
        if data.len() > 10 * 1024 * 1024 { continue; }
        let kind = match row["kind"].as_str().unwrap() {
            "SignedBeaconBlock" => "block", "SignedExecutionPayloadEnvelope" => "envelope",
            "DataColumnSidecar" => "column", _ => unreachable!(),
        };
        let mut wire = vec![0, 0, 0, 0, 0];
        verity_p2p::wire::varint::write_varint(&mut wire, data.len() as u64);
        wire.extend(verity_p2p::wire::snappy::compress_framed(&data).unwrap());
        let name = format!("spec-{kind}-{index}");
        std::fs::write(target.join(format!("{name}.wire")), &wire).unwrap();
        cases.push(serde_json::json!({"name":name,"kind":kind,"wire":format!("{name}.wire"),
            "source":"consensus-specs-v1.7.3-reencoded", "original":row["source"]}));
    }
    std::fs::write(target.join("manifest.json"), serde_json::to_vec_pretty(&cases).unwrap()).unwrap();
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    if args[1] == "validate" { return validation::run(); }
    if args[1] == "prepare-spec" { return prepare(Path::new(&args[2]), Path::new(&args[3])); }
    assert!(args[1] == "measure" || args[1] == "measure-each");
    adapter::receive::trace::ON.store(std::env::var_os("TRACE").is_some(), Ordering::Relaxed);
    let path = Path::new(&args[2]);
    let cases: Vec<Case> = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let trials = std::env::var("TRIALS").map_or(160, |x| x.parse().unwrap());
    assert!(std::is_x86_feature_detected!("sse4.2") && std::is_x86_feature_detected!("ssse3")
        && std::is_x86_feature_detected!("pclmulqdq"), "the candidates need SSE4.2, SSSE3 and PCLMULQDQ");
    if args[1] == "measure-each" {
        let inputs: Vec<_> = cases.iter().map(|case| {
            let bytes = std::fs::read(path.parent().unwrap().join(&case.wire)).unwrap();
            let size = validate(&bytes, protocol(&case.kind), usize::MAX, CANDIDATES[0]);
            Loaded { bytes, size }
        }).collect();
        for fragment in [usize::MAX, 4096] {
            for candidate in candidates() { measure_each(&cases, &inputs, fragment, candidate, trials); }
        }
        return;
    }
    let mut groups: BTreeMap<String, (usize, Vec<Loaded>)> = BTreeMap::new();
    for (index, case) in cases.iter().enumerate() {
        let bytes = std::fs::read(path.parent().unwrap().join(&case.wire)).unwrap();
        let size = validate(&bytes, protocol(&case.kind), usize::MAX, CANDIDATES[0]);
        let bucket = size.max(1).next_power_of_two();
        let group = format!("{}-{}-{}", case.source, case.kind, bucket);
        groups.entry(group).or_insert_with(|| (index, Vec::new())).1.push(Loaded { bytes, size });
    }
    for (name, (index, inputs)) in groups {
        let case = &cases[index];
        for fragment in [usize::MAX, 4096] {
            for candidate in candidates() {
                for input in &inputs { validate(&input.bytes, protocol(&case.kind), fragment, candidate); }
                measure(&name, case, &inputs, fragment, candidate, trials);
            }
        }
    }
}
