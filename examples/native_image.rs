//! Forces every Rust FFI entry into the actual Cargo-linked ELF image.
fn main() {
    let input = std::hint::black_box(b"123456789");
    assert_eq!(snappy_asm::masked_crc32c(input).unwrap(), 0xc78ab0e5);
    if let Some(cpu) = snappy_asm::Clmul::detect() {
        assert_eq!(cpu.masked_crc32c(input).unwrap(), 0xc78ab0e5);
        let mut output = [std::mem::MaybeUninit::uninit(); 9];
        let (crc, written) = cpu.copy_crc32c(input, &mut output).unwrap();
        assert_eq!((crc, &*written), (0xc78ab0e5, &input[..]));
        let mut wire = b"\x09\xff\x06\0\0sNaPpY\x01\x0d\0\0".to_vec();
        wire.extend(crc.to_le_bytes());
        wire.extend(&*written);
        let mut stream = std::hint::black_box(&wire[..]);
        let message = cpu.receive_message(&mut stream, 9);
        assert_eq!(futures::executor::block_on(message).unwrap(), input);
    }
    assert_eq!(
        snappy_asm::read_u24_le(std::hint::black_box(&[1, 2, 3])).unwrap(),
        0x030201
    );
    let raw = std::hint::black_box(&[3, 8, 97, 98, 99]);
    assert_eq!(snappy_asm::block_length(raw).unwrap(), 3);
    assert_eq!(snappy_asm::decompress_block(raw, 3).unwrap(), b"abc");
}
