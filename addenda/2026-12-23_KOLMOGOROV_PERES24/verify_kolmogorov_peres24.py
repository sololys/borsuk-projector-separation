#!/usr/bin/env python3
"""Exact integer check of the Peres-24 Kolmogorov wall (addendum 2026-12-23).

Zero floats. Uses the ray list and projector table of borsuk_projector_verify.py
in the repository root. Run from anywhere:  python3 -B verify_kolmogorov_peres24.py
"""
import random
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

import borsuk_projector_verify as B  # noqa: E402

Z = [B.projector_z9(v) for (_, v, _) in B.RAY_LIST]
G = B.G9
MSTAR = (2, 0, 0, 0, 1, 1, 1, -1, 0)


def main() -> int:
    assert len(Z) == 24
    assert all(B.g9_inner(z, z) == 12 for z in Z)

    frame = [[sum(z[a] * z[b] * G[b] for z in Z) for b in range(9)] for a in range(9)]
    assert all(frame[a][b] == (32 if a == b else 0) for a in range(9) for b in range(9))

    assert all(sum(z[a] for z in Z) == 0 for a in range(9))

    rng = random.Random(4)
    for _ in range(2000):
        m = tuple(rng.randint(-9, 9) for _ in range(9))
        assert sum(B.g9_inner(z, m) ** 2 for z in Z) == 32 * B.g9_inner(m, m)

    assert B.g9_inner(MSTAR, MSTAR) == 12
    levels = sorted(B.g9_inner(z, MSTAR) for z in Z)
    assert levels == [-4] * 12 + [4] * 12
    assert all(3 * B.g9_inner(z, MSTAR) ** 2 == 4 * B.g9_inner(MSTAR, MSTAR) for z in Z)

    width_sq = Fraction(max(B.g9_inner(z, MSTAR) ** 2 for z in Z), B.g9_inner(MSTAR, MSTAR))
    assert width_sq == Fraction(4, 3)
    assert width_sq / 16 == Fraction(1, 12)
    print("KOLMOGOROV_PERES24=PASS  d_8^2(Z24)=4/3  d_8^2(Q24)=1/12  (0 float)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
