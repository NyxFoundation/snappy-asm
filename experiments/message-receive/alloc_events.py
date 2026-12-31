#!/usr/bin/env python3
"""For the named messages: where the time of a receive goes, beside what the heap did."""
import json, statistics, sys
for line in sys.stdin:
    row = json.loads(line)
    if row['name'] not in sys.argv[1:]:
        continue
    moved, faults, fill, grow, step = row['native_events']
    wire, source, target = row['places']
    print(row['name'], row['candidate'], 'whole' if row['fragment'] > 5000 else row['fragment'],
          f"native {statistics.median(row['native_ns']):.0f} rust {statistics.median(row['rust_ns']):.0f} ns;",
          f"cycles fill {fill:.0f} grow {grow:.0f} step {step:.0f}; moved {moved:.2f} faults {faults:.2f} rust-faults {row['rust_events'][1]:.2f};",
          f"wire&4095 {wire % 4096} input {source % 4096} output {target % 4096}; input-wire {(source - wire) % 4096} output-input {(target - source - 4) % 4096}")
