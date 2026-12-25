#!/usr/bin/env python3
"""Compare the literal 18 × 4 × 4 × 4 displacement table to Appendix A."""
from hashlib import sha256
from itertools import product
from pathlib import Path
import re


def expected():
    for r, i, j, k in product(range(18), range(4), range(4), range(4)):
        for d in range(3):
            msg = f"{r},{i},{j},{k},{d}".encode("ascii")
            yield int.from_bytes(sha256(msg).digest(), "big") % 2_000_001 - 1_000_000


def main():
    source = (Path(__file__).resolve().parents[1] / "Fedorov/Noise.lean").read_text(encoding="utf-8")
    rows = re.findall(r"def row(\d+) : List V := \[([^\]]*)\]", source)
    if [int(r) for r, _ in rows] != list(range(18)):
        raise SystemExit("Unexpected row indices")
    body = source.split("def noiseTable : List (List V) :=", 1)[1]
    if re.findall(r"row(\d+)", body) != [str(i) for i in range(18)]:
        raise SystemExit("Unexpected row order")
    data = []
    for r, row in rows:
        vecs = re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)", row)
        if len(vecs) != 64:
            raise SystemExit(f"Unexpected vector count in row {r}")
        data.extend(int(x) for v in vecs for x in v)
    if data != list(expected()):
        raise SystemExit("Mismatch with the Appendix A formula")
    print(f"PASS  All {len(data)} integer components of the 1,152 displacement vectors agree.")


if __name__ == "__main__":
    main()
