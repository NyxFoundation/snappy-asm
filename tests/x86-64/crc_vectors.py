"""Known CRC-32C answers, before the Snappy mask is applied."""

# RFC 3720, Appendix B.4: https://www.rfc-editor.org/rfc/rfc3720#appendix-B.4
# Its four checksum octets are interpreted little endian as a CRC-32C value.
RFC3720 = (
    (bytes(32), 0x8a9136aa),
    (bytes([0xff]) * 32, 0x62a8ab43),
    (bytes(range(32)), 0x46dd794e),
    (bytes(reversed(range(32))), 0x113fdb5c),
    (bytes.fromhex("01c00000 00000000 00000000 00000000 14000000 00000400 "
                   "00000014 00000018 28000000 00000000 02000000 00000000"), 0xd9963a56),
)
KNOWN = ((b"", 0), (b"123456789", 0xe3069283), *RFC3720)


def masked(raw):
    return (((raw >> 15) | (raw << 17)) + 0xa282ead8) & 0xffffffff
