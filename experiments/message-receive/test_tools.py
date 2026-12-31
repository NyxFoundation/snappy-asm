#!/usr/bin/env python3
"""Check profile privacy, generated wire validity, bounds and failed subprocesses."""
import json
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile
import unittest
import generate
import profile
import run
import wire


class Tools(unittest.TestCase):
    def test_should_export_identical_statistics_when_only_literal_content_changes(self):
        outputs = []
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for data in (b'A' * 92, b'Z' * 92):
                body = struct.pack('<I', wire.masked_crc(data)) + data
                message = b'\0' + wire.encode_varint(92) + b'\xff\6\0\0sNaPpY'
                message += b'\1' + len(body).to_bytes(3, 'little') + body
                (root / 'input.wire').write_bytes(message)
                (root / 'manifest.json').write_text(json.dumps([{
                    'kind': 'status', 'wire': 'input.wire', 'source': 'test'}]))
                outputs.append(profile.serialize(profile.inspect(root / 'manifest.json')))
        self.assertEqual(outputs[0], outputs[1])
        self.assertNotIn('sha256', json.dumps(outputs))

    def test_should_generate_valid_frames_when_copy_periods_and_lengths_vary(self):
        group = {'kind': 'block', 'sizes': [[65537, 1]],
                 'frames': [[0, 65536, 1]],
                 'tags': [[0, 8, 0, 10], [1, 8, 1, 10], [2, 64, 3, 10], [3, 63, 16, 10]]}
        for seed in range(8):
            data = generate.message(random.Random(seed), group)
            end, size, _, output = wire.message(data, 'block', materialize=True)
            self.assertEqual((end, size, len(output)), (len(data), 65537, 65537))

    def test_should_reject_incomplete_or_overflowing_length(self):
        for data in (b'', b'\x80', b'\xff' * 10, b'\xff' * 9 + b'\x02'):
            with self.assertRaises((AssertionError, ValueError)):
                wire.varint(data)

    def test_should_propagate_measurement_script_failure(self):
        with tempfile.TemporaryDirectory() as temporary:
            with self.assertRaises(subprocess.CalledProcessError):
                run.command([sys.executable, '-c', 'raise SystemExit(7)'], Path(temporary) / 'failure.log')

    def test_should_match_the_crc32c_known_value(self):
        self.assertEqual(wire.masked_crc(b'123456789'), 0xc78ab0e5)


if __name__ == '__main__':
    unittest.main()
