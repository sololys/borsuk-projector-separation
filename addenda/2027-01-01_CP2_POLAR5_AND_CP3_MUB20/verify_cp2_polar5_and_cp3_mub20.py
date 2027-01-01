#!/usr/bin/env python3
"""
Zero-float, zero-division parity verifier for v4.2 addendum:
  - 5 canonical MUB bases in C^4 (20 rays over {0, +-1, +-i}^4)
  - 16-MUB exact 1/4 failure against all 4 rays of B_4
  - 20-MUB boundary witness (0, 0, 1, 1) (6 ties at 1/2, 0 strict hits)
  - 20-MUB dead-zone witness u_* = (2, -1, 2, 2) (norm2 = 13, 7 hits at 25/52, 0 >= 1/2)
  - Fubini-Study ball-volume wall 2^(m - 1) + 1 > m^2 for m = 7..24
Emits deterministic 64-bit FNV-1a PARITY_HASH for XOR == 0x0 check against ISO C11.
"""
from __future__ import annotations

import ast
import pathlib
import sys

FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF


def fnv_mix(h: int, val: int) -> int:
    x = val & MASK64
    for shift in (0, 8, 16, 24, 32, 40, 48, 56):
        h ^= (x >> shift) & 0xFF
        h = (h * FNV_PRIME) & MASK64
    return h


def assert_zero_fp_and_div(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden FP literal in {path}")
        if isinstance(node, (ast.Div, ast.FloorDiv, ast.Mod)):
            raise AssertionError(f"Forbidden div/mod operator in {path}")


def overlap_num4(
    u: tuple[tuple[int, int], ...], v: tuple[tuple[int, int], ...]
) -> int:
    re = 0
    im = 0
    for (ur, ui), (vr, vi) in zip(u, v):
        re += ur * vr + ui * vi
        im += ur * vi - ui * vr
    return re * re + im * im


def norm4(u: tuple[tuple[int, int], ...]) -> int:
    return sum(r * r + i * i for r, i in u)


def main() -> int:
    assert_zero_fp_and_div(pathlib.Path(__file__).resolve())

    Z, P, M, I, J = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
    bases = [
        [(P, Z, Z, Z), (Z, P, Z, Z), (Z, Z, P, Z), (Z, Z, Z, P)],
        [(P, P, P, P), (P, P, M, M), (P, M, P, M), (P, M, M, P)],
        [(P, I, I, M), (P, I, J, P), (P, J, I, P), (P, J, J, M)],
        [(P, P, I, J), (P, P, J, I), (P, M, I, I), (P, M, J, J)],
        [(P, I, P, J), (P, I, M, I), (P, J, P, I), (P, J, M, J)],
    ]
    mub16 = [u for b in bases[:4] for u in b]
    mub20 = [u for b in bases for u in b]

    h = FNV_OFFSET

    # 1. Verify all 20 x 20 MUB inner products (exact ortho=0 & cross=1/4)
    for bi in range(5):
        for bj in range(5):
            for ai in range(4):
                for aj in range(4):
                    u = bases[bi][ai]
                    v = bases[bj][aj]
                    num = overlap_num4(u, v)
                    nu = norm4(u)
                    nv = norm4(v)
                    if bi == bj:
                        if ai == aj:
                            assert num == nu * nv and nu > 0
                        else:
                            assert num == 0
                    else:
                        assert 4 * num == nu * nv
                    h = fnv_mix(h, num)
                    h = fnv_mix(h, nu * nv)

    # 2. Verify 16 MUB rays fail at exact 1/4 against all 4 rays of B_4
    for w in bases[4]:
        nw = norm4(w)
        for u in mub16:
            num = overlap_num4(w, u)
            nu = norm4(u)
            assert 4 * num == nw * nu
            assert 2 * num < nw * nu
            h = fnv_mix(h, num)

    # 3. Verify boundary witness (0, 0, 1, 1): 6 ties at 1/2, 0 strict hits > 1/2
    v_bnd = (Z, Z, P, P)
    nb = norm4(v_bnd)
    assert nb == 2
    eq_half_cnt = 0
    for u in mub20:
        num = overlap_num4(v_bnd, u)
        nu = norm4(u)
        assert 2 * num <= nb * nu
        if 2 * num == nb * nu:
            eq_half_cnt += 1
        h = fnv_mix(h, num)
    assert eq_half_cnt == 6

    # 4. Verify dead-zone witness u_* = (2, -1, 2, 2): norm2 = 13, 7 hits at 25/52, 0 >= 1/2
    u_star = ((2, 0), (-1, 0), (2, 0), (2, 0))
    ns = norm4(u_star)
    assert ns == 13
    hit_25_52 = 0
    for u in mub20:
        num = overlap_num4(u_star, u)
        nu = norm4(u)
        assert 52 * num <= 25 * ns * nu
        assert 2 * num < ns * nu
        if 52 * num == 25 * ns * nu:
            hit_25_52 += 1
        h = fnv_mix(h, num)
    assert hit_25_52 == 7

    # 5. Verify Fubini-Study volume wall 2^(m-1) + 1 vs m^2 for m = 2..24
    for m in range(2, 25):
        vol_lb = (1 << (m - 1)) + 1
        borsuk_ub = m * m
        if m <= 6:
            assert vol_lb <= borsuk_ub
        else:
            assert vol_lb > borsuk_ub
        h = fnv_mix(h, vol_lb)
        h = fnv_mix(h, borsuk_ub)

    print(
        f"[PASS_V4_2_PY] 20_MUB=OK 16_MUB_B4=1/4 BND_0011_TIES={eq_half_cnt} "
        f"DEADZONE_25_52_HITS={hit_25_52} FS_WALL_GE7=OK PARITY_HASH=0x{h:016x}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
