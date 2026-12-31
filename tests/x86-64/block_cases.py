"""Directed raw-block contracts, including format boundaries and deliberate errors."""

cases = []

def add(name, data, cap=80):
    cases.append((name, cap, data))

add("empty-input", b"")
add("empty-block", b"\x00")
add("nonminimal-empty", b"\x80\x00")
add("five-byte-empty", bytes.fromhex("8080808000"))
add("six-byte-empty", bytes.fromhex("808080808000"))
add("fifth-overflow", bytes.fromhex("8080808010"))
add("u32-max-header", bytes.fromhex("ffffffff0f"))
add("truncated-header", b"\x80")
add("missing-body", b"\x01")
add("literal-one", b"\x01\x00A")
for width in range(1, 5):
    add(f"nonminimal-literal-{width}", bytes([1, (59+width)<<2])+bytes(width)+b"A")
    add(f"truncated-literal-length-{width}", bytes([1, (59+width)<<2])+bytes(width-1))
add("literal-overflow-u32", b"\x01\xfc"+b"\xff"*4)
add("literal-truncated", b"\x02\x04A")
add("declared-too-long", b"\x02\x00A")
add("declared-too-short", b"\x01\x04AB")
add("capacity-too-small", b"\x02\x04AB", 1)
add("trailing-tag", b"\x01\x00A\x00")
add("trailing-empty-block", b"\x01\x00A\x00")
add("empty-with-trailing", b"\x00\x00")
add("copy1-overlap", b"\x05\x00A\x01\x01")
add("copy2-overlap", b"\x05\x00A\x0e\x01\x00")
add("copy4-overlap", b"\x05\x00A\x0f\x01\x00\x00\x00")
add("offset-zero", b"\x05\x00A\x01\x00")
add("offset-too-large", b"\x05\x00A\x01\x02")
add("copy-first", b"\x04\x01\x01")
add("truncated-copy1", b"\x05\x00A\x01")
add("truncated-copy2", b"\x05\x00A\x0e\x01")
add("truncated-copy4", b"\x05\x00A\x0f\x01\x00\x00")
add("complete-output-then-invalid", b"\x01\x00A\x01\x00")
add("error-writeahead", b"\x40\x00A\x01\x00"+bytes(range(16)))
add("period-three-overlap", b"\x0a\x08abc\x1a\x03\x00")
prefix = bytes(range(256))*128+b"Z"
length = len(prefix)+1
def varint(n):
    out = bytearray()
    while n >= 128:
        out.append((n & 127) | 128)
        n >>= 7
    out.append(n)
    return bytes(out)
add("copy4-offset-over-32768", varint(length)+b"\xf4"+(len(prefix)-1).to_bytes(2,"little")+prefix+b"\x03"+len(prefix).to_bytes(4,"little"), length+4)
