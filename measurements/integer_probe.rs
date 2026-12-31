//! One unchanged probe compiled against each pinned Verity revision.
use futures::{executor::block_on, io::Cursor};
use libp2p::request_response::Codec as _;
use std::{
    hint::black_box,
    io::{self, BufRead, Write},
    time::Instant,
};
use verity_p2p::{Protocol, Request, Response, reqresp::codec::Codec, wire::varint};

struct Case {
    name: String,
    values: Vec<u64>,
    wires: Vec<Vec<u8>>,
    payloads: Vec<Vec<u8>>,
    request: bool,
}

fn integer_cases() -> Vec<Case> {
    (1..=10)
        .map(|length| {
            let min = if length == 1 {
                0
            } else {
                1u64 << (7 * (length - 1))
            };
            let values: Vec<_> = (0..64).map(|i| min | (i * 97 % 128)).collect();
            let wires = values
                .iter()
                .map(|&value| {
                    let mut wire = Vec::new();
                    let _ = varint::write_varint(&mut wire, value);
                    assert_eq!(wire.len(), length);
                    assert_eq!(varint::decode_varint(&wire).unwrap(), (value, length));
                    wire
                })
                .collect();
            Case {
                name: format!("u64-{length}"),
                values,
                wires,
                payloads: vec![],
                request: false,
            }
        })
        .collect()
}

fn payloads(size: usize, repeat: bool) -> Vec<Vec<u8>> {
    let mut state = 0x1234567812345678u64;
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

fn encode_path(data: &[u8], request: bool) -> Vec<u8> {
    let mut io = Cursor::new(Vec::new());
    if request {
        block_on(Codec.write_request(
            &Protocol::Status,
            &mut io,
            Request::Status(Default::default()),
        ))
        .unwrap();
    } else {
        block_on(Codec.write_response(
            &Protocol::BlocksByRange,
            &mut io,
            Response::Blocks(vec![data.to_vec()]),
        ))
        .unwrap();
    }
    io.into_inner()
}

fn path_case(size: usize, repeat: bool, request: bool) -> Case {
    let payloads = payloads(size, repeat);
    let wires = payloads
        .iter()
        .map(|data| encode_path(data, request))
        .collect();
    Case {
        name: format!(
            "{}-{size}-{}",
            if request { "request" } else { "response" },
            if request {
                "status"
            } else if repeat {
                "repeat"
            } else {
                "random"
            }
        ),
        values: vec![],
        wires,
        payloads,
        request,
    }
}

fn operation(case: &Case, op: &str, index: usize, buffer: &mut Vec<u8>) {
    let wire = black_box(&case.wires[index % 64]);
    match op {
        "decode" => {
            black_box(varint::decode_varint(wire).unwrap());
        }
        "stream" => {
            black_box(block_on(varint::read_varint(&mut Cursor::new(wire))).unwrap());
        }
        "encode" => {
            buffer.clear();
            let _ =
                varint::write_varint(black_box(&mut *buffer), black_box(case.values[index % 64]));
            black_box(&buffer);
        }
        "receive" if case.request => {
            black_box(
                block_on(Codec.read_request(&Protocol::Status, &mut Cursor::new(wire))).unwrap(),
            );
        }
        "receive" => {
            black_box(
                block_on(Codec.read_response(&Protocol::BlocksByRange, &mut Cursor::new(wire)))
                    .unwrap(),
            );
        }
        "send" => {
            black_box(encode_path(
                black_box(&case.payloads[index % 64]),
                case.request,
            ));
        }
        _ => panic!("unknown operation"),
    }
}

fn main() {
    let mut cases = integer_cases();
    cases.push(path_case(80, false, true));
    for size in [16, 127, 128, 4096, 16383, 16384, 65536, 2 * 1024 * 1024] {
        for repeat in [false, true] {
            cases.push(path_case(size, repeat, false));
        }
    }
    for case in cases.iter().skip(10) {
        for index in 0..64 {
            let wire = &case.wires[index];
            if case.request {
                assert_eq!(
                    block_on(Codec.read_request(&Protocol::Status, &mut Cursor::new(wire)))
                        .unwrap(),
                    Request::Status(Default::default())
                );
            } else {
                assert_eq!(
                    block_on(Codec.read_response(&Protocol::BlocksByRange, &mut Cursor::new(wire)))
                        .unwrap(),
                    Response::Blocks(vec![case.payloads[index].clone()])
                );
            }
        }
    }
    println!("ready");
    io::stdout().flush().unwrap();
    for command in io::stdin().lock().lines() {
        let command = command.unwrap();
        let fields: Vec<_> = command.split_whitespace().collect();
        let case = &cases[fields[0].parse::<usize>().unwrap()];
        let calls = fields[2].parse::<usize>().unwrap();
        let offset = fields[3].parse::<usize>().unwrap();
        let mut buffer = Vec::with_capacity(10);
        let start = Instant::now();
        for index in 0..calls {
            operation(case, fields[1], offset + index, &mut buffer);
        }
        let nanos = start.elapsed().as_nanos() as f64 / calls as f64;
        println!("{} {nanos}", case.name);
        io::stdout().flush().unwrap();
    }
}
