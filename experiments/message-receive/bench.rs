#![allow(unsafe_code)]
//! Measures the unchanged Verity public response codec against an unproved entry.
mod adapter;
mod validation;
use std::{collections::BTreeMap, hint::black_box, path::Path, time::Instant};
use futures::executor::block_on;
use libp2p::request_response::Codec as _;
use libssz::SszEncode;
use serde::{Deserialize, Serialize};
use verity_p2p::beacon::{codec::Codec, Protocol, Response};

#[derive(Deserialize)]
struct Case { kind: String, wire: String, source: String }

fn protocol(kind: &str) -> Protocol {
    match kind {
        "status" => Protocol::Status,
        "block" => Protocol::BlocksByRange,
        "envelope" => Protocol::EnvelopesByRange,
        "column" => Protocol::ColumnsByRange,
        _ => panic!("invalid experiment kind"),
    }
}

fn reference(bytes: &[u8], kind: Protocol, fragment: usize) -> std::io::Result<Response> {
    let mut reader = adapter::Reader { cursor: futures::io::Cursor::new(bytes), fragment };
    block_on(Codec.read_response(&kind, &mut reader))
}

fn payload(value: &Response) -> Vec<u8> {
    match value {
        Response::Status(status) => status.to_ssz(),
        Response::Chunks(chunks) if chunks.len() == 1 => chunks[0].payload.clone(),
        _ => panic!("one successful message required"),
    }
}

struct Loaded { bytes: Vec<u8>, size: usize }

fn sample(inputs: &[Loaded], kind: Protocol, fragment: usize, native: Option<bool>, calls: usize, offset: usize) -> f64 {
    let start = Instant::now();
    for call in 0..calls {
        let bytes = &inputs[(call + offset) % inputs.len()].bytes;
        if let Some(hardware) = native {
            black_box(adapter::receive(black_box(bytes), kind, fragment, hardware).unwrap());
        } else { black_box(reference(black_box(bytes), kind, fragment).unwrap()); }
    }
    start.elapsed().as_secs_f64() * 1e9 / calls as f64
}

#[derive(Serialize)]
struct Row<'a> {
    name: &'a str, kind: &'a str, source: &'a str, candidate: &'a str,
    sizes: Vec<usize>, wire_sizes: Vec<usize>, messages: usize, fragment: usize, calls: usize,
    native_ns: Vec<f64>, rust_ns: Vec<f64>,
}

fn measure(name: &str, case: &Case, inputs: &[Loaded], fragment: usize, hardware: bool, trials: usize) {
    let kind = protocol(&case.kind);
    let mean_size = inputs.iter().map(|x| x.size).sum::<usize>() / inputs.len();
    let calls = inputs.len().max((512 * 1024 / mean_size.max(1)).clamp(4, 128));
    let mut row = Row { name, kind: &case.kind, source: &case.source,
        candidate: if hardware { "vector-crc32x3" } else { "vector-slice32" },
        sizes: inputs.iter().map(|x| x.size).collect(), wire_sizes: inputs.iter().map(|x| x.bytes.len()).collect(),
        messages: inputs.len(), fragment, calls, native_ns: Vec::new(), rust_ns: Vec::new() };
    for trial in 0..trials + 12 {
        let (ours, rust) = if trial % 2 == 0 {
            (sample(inputs, kind, fragment, Some(hardware), calls, trial), sample(inputs, kind, fragment, None, calls, trial))
        } else {
            let rust = sample(inputs, kind, fragment, None, calls, trial);
            (sample(inputs, kind, fragment, Some(hardware), calls, trial), rust)
        };
        if trial >= 12 { row.native_ns.push(ours); row.rust_ns.push(rust); }
    }
    println!("{}", serde_json::to_string(&row).unwrap());
}

fn validate(bytes: &[u8], kind: Protocol, fragment: usize, hardware: bool) -> usize {
    let expected = reference(bytes, kind, fragment).unwrap();
    let (actual, consumed) = adapter::receive(bytes, kind, fragment, hardware).unwrap();
    assert_eq!(expected, actual);
    assert_eq!(consumed, bytes.len());
    let mut following = bytes.to_vec();
    following.extend_from_slice(b"NEXT");
    assert_eq!(adapter::receive(&following, kind, fragment, hardware).unwrap(), (actual, consumed));
    payload(&expected).len()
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
    assert_eq!(args[1], "measure");
    let path = Path::new(&args[2]);
    let cases: Vec<Case> = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let trials = std::env::var("TRIALS").map_or(160, |x| x.parse().unwrap());
    assert!(std::is_x86_feature_detected!("sse4.2"), "hardware probe requires SSE4.2");
    let mut groups: BTreeMap<String, (usize, Vec<Loaded>)> = BTreeMap::new();
    for (index, case) in cases.iter().enumerate() {
        let bytes = std::fs::read(path.parent().unwrap().join(&case.wire)).unwrap();
        let size = validate(&bytes, protocol(&case.kind), usize::MAX, true);
        let bucket = size.max(1).next_power_of_two();
        let group = format!("{}-{}-{}", case.source, case.kind, bucket);
        groups.entry(group).or_insert_with(|| (index, Vec::new())).1.push(Loaded { bytes, size });
    }
    for (name, (index, inputs)) in groups {
        let case = &cases[index];
        for fragment in [usize::MAX, 4096] {
            for hardware in [false, true] {
                for input in &inputs { validate(&input.bytes, protocol(&case.kind), fragment, hardware); }
                measure(&name, case, &inputs, fragment, hardware, trials);
            }
        }
    }
}
