// Made tests/x86-64/receive_vectors.json. Not built here: it is an example of the crate
// verity-p2p at f8838987e5d830e900ca1aad1551361f4d1ac002 of NyxFoundation/verity.
//! Messages made by snap's frame writer, and what Verity's own reader says about them.
use std::io::Write;

use futures::{AsyncReadExt, executor::block_on, io::Cursor};
use verity_p2p::wire::{
    snappy::read_framed,
    varint::{read_varint, write_varint},
};

fn framed(data: &[u8]) -> Vec<u8> {
    let mut wire = Vec::new();
    write_varint(&mut wire, data.len() as u64);
    let mut encoder = snap::write::FrameEncoder::new(wire);
    encoder.write_all(data).unwrap();
    encoder.into_inner().unwrap()
}

/// The data and the bytes left, or the kind of the error.
fn verity(cap: usize, stream: &[u8]) -> Result<(Vec<u8>, usize), std::io::ErrorKind> {
    let mut io = Cursor::new(stream);
    block_on(async {
        let declared = read_varint(&mut io).await?;
        if declared > cap as u64 {
            return Err(std::io::ErrorKind::InvalidData.into());
        }
        let data = read_framed(&mut io, declared as usize).await?;
        let mut rest = Vec::new();
        io.read_to_end(&mut rest).await?;
        Ok((data, rest.len()))
    })
    .map_err(|error: std::io::Error| error.kind())
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn periodic(size: usize) -> Vec<u8> {
    (0..size).map(|i| (i % 48) as u8).collect()
}

fn main() {
    let mut seed = 0x5345_4544_u64;
    let mut random = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed as u8
    };
    let mut messages: Vec<(String, Vec<u8>)> = Vec::new();
    for size in [0, 1, 8, 24, 80, 92, 127, 128, 300, 1000] {
        messages.push((
            format!("random {size}"),
            (0..size).map(|_| random()).collect(),
        ));
    }
    for size in [1, 64, 500, 3000] {
        messages.push((format!("repeated {size}"), periodic(size)));
    }
    messages.push(("text".into(), b"lean consensus ".repeat(40)));
    // Two and three frames.
    for size in [65_537, 131_073] {
        messages.push((format!("frames {size}"), periodic(size)));
    }
    let mut cases: Vec<(String, usize, Vec<u8>)> = Vec::new();
    for (name, data) in &messages {
        let wire = framed(data);
        cases.push((format!("{name}"), data.len(), wire.clone()));
        cases.push((
            format!("{name}, then another message"),
            1 << 20,
            [&wire[..], &framed(b"next")].concat(),
        ));
        if !data.is_empty() {
            cases.push((
                format!("{name}, over the cap"),
                data.len() - 1,
                wire.clone(),
            ));
            cases.push((
                format!("{name}, one byte short"),
                data.len(),
                wire[..wire.len() - 1].to_vec(),
            ));
            let mut bad = wire.clone();
            let at = bad.len() - 1;
            bad[at] ^= 1;
            cases.push((format!("{name}, last byte changed"), data.len(), bad));
        }
    }
    let identifier = b"\xff\x06\0\0sNaPpY";
    cases.push((
        "an identifier alone is the empty message".into(),
        0,
        [&b"\0"[..], identifier].concat(),
    ));
    cases.push((
        "leading zeros in the length".into(),
        0,
        [&b"\x80\x80\0"[..], identifier].concat(),
    ));
    println!("[");
    for (at, (name, cap, stream)) in cases.iter().enumerate() {
        let answer = match verity(*cap, stream) {
            // Long data is given by its size: it is periodic.
            Ok((data, left)) if data.len() > 4096 => {
                assert!(data == periodic(data.len()));
                format!("\"size\": {}, \"period\": 48, \"left\": {left}", data.len())
            }
            Ok((data, left)) => format!("\"data\": \"{}\", \"left\": {left}", hex(&data)),
            Err(std::io::ErrorKind::UnexpectedEof) => "\"error\": \"more\"".into(),
            Err(_) => "\"error\": \"refused\"".into(),
        };
        println!(
            "  {{\"name\": \"{name}\", \"cap\": {cap}, \"stream\": \"{}\", {answer}}}{}",
            hex(stream),
            if at + 1 == cases.len() { "" } else { "," }
        );
    }
    println!("]");
}
