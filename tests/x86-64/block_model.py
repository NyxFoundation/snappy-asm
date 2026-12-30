"""Independent byte-oriented raw Snappy reference used only by native tests."""

def reference(data, cap):
    pos = 0
    length = 0
    for index in range(5):
        if pos == len(data):
            return 1, b"", 0
        byte = data[pos]
        pos += 1
        if index == 4 and byte > 15:
            return 1, b"", 0
        length |= (byte & 127) << (index * 7)
        if byte < 128:
            break
    if length > cap:
        return 2, b"", 0
    output = bytearray()
    while pos < len(data):
        tag = data[pos]
        pos += 1
        kind, upper = tag & 3, tag >> 2
        if kind == 0:
            count = upper + 1
            if upper >= 60:
                width = upper - 59
                if pos + width > len(data):
                    return 1, bytes(output), 0
                count = 1 + int.from_bytes(data[pos:pos+width], "little")
                pos += width
            if pos + count > len(data) or len(output) + count > length:
                return 1, bytes(output), 0
            output.extend(data[pos:pos+count])
            pos += count
            continue
        width = (1, 2, 4)[kind-1]
        if pos + width > len(data):
            return 1, bytes(output), 0
        offset = int.from_bytes(data[pos:pos+width], "little")
        pos += width
        count = upper + 1
        if kind == 1:
            offset += (tag >> 5) << 8
            count = (upper & 7) + 4
        if offset == 0 or offset > len(output) or len(output)+count > length:
            return 1, bytes(output), 0
        for _ in range(count):
            output.append(output[-offset])
    return (0, bytes(output), len(data)) if len(output) == length else (1, bytes(output), 0)


def header(data):
    value = 0
    for index, byte in enumerate(data[:5]):
        if index == 4 and byte > 15:
            return 1, 0, 0
        value |= (byte & 127) << (7 * index)
        if byte < 128:
            return 0, value, index + 1
    return 1, 0, 0
