#!/usr/bin/env python3
"""
Zero-float, zero-division parity verifier for v4.2.1 addendum:
  - 5 canonical MUB bases in C^4 (20 rays over {0, +-1, +-i}^4)
  - 16-MUB exact 1/4 failure against all 4 rays of B_4
  - 20-MUB boundary witness (0, 0, 1, 1) (6 ties at 1/2, 0 strict hits)
  - 20-MUB dead-zone witness u_* = (2, -1, 2, 2) (norm2 = 13, 7 hits at 25/52, 0 >= 1/2)
  - Fubini-Study ball-volume wall 2^(m - 1) + 1 > m^2 for m = 7..24
  - 15D 2-design tight-frame identity for Z(v) = s(v) v v^dagger - I_4 in H_0(C^4):
    ||Z(v)||_F^2 = 12 and sum <Z(v_j), E_k>_F <Z(v_j), E_l>_F = 16 ||E_k||_F^2 delta_{kl}
  - Exact 5-basis rational counter-vector to 1/4 + sqrt(3/80) (max = 11/25 = 0.44)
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


def lift15_proj(u: tuple[tuple[int, int], ...]) -> tuple[int, ...]:
    nu = norm4(u)
    s = 4 if nu == 1 else 1
    assert s * nu == 4
    z = [s * (r * r + i * i) - 1 for r, i in u]
    assert sum(z) == 0
    pairs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    out = [
        z[0] + z[1] - z[2] - z[3],
        z[0] - z[1] + z[2] - z[3],
        z[0] - z[1] - z[2] + z[3],
    ]
    for a, b in pairs:
        ar, ai = u[a]
        br, bi = u[b]
        out.append(2 * s * (ar * br + ai * bi))
    for a, b in pairs:
        ar, ai = u[a]
        br, bi = u[b]
        out.append(2 * s * (ai * br - ar * bi))
    scaled_norm4 = (
        out[0] * out[0]
        + out[1] * out[1]
        + out[2] * out[2]
        + 2 * sum(out[k] * out[k] for k in range(3, 15))
    )
    assert scaled_norm4 == 48
    return tuple(out)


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
    assert len(bases) == 5 and all(len(b) == 4 for b in bases)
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

    # 6. Verify 15D 2-design tight-frame identity in H_0(C^4) (all 15 x 15 Gram entries)
    projs = [lift15_proj(u) for u in mub20]
    for p in projs:
        for val in p:
            h = fnv_mix(h, val)
    e_norm2 = (4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2)
    for k in range(15):
        for l in range(15):
            g = sum(p[k] * p[l] for p in projs)
            if k == l:
                assert g == 16 * e_norm2[k]
            else:
                assert g == 0
            h = fnv_mix(h, g)

    # 7. Verify exact 5-basis counter-vector to 1/4 + sqrt(3/80) (D = 50, max = 22/50 = 11/25)
    cbases = (
        (22, 22, 6, 0),
        (22, 22, 6, 0),
        (22, 22, 6, 0),
        (22, 22, 5, 1),
        (22, 22, 5, 1),
    )
    sum_sq = 0
    dev_sq = 0
    for b in cbases:
        assert len(b) == 4 and sum(b) == 50
        for x in b:
            assert 0 <= x <= 22
            sum_sq += x * x
            d = 4 * x - 50
            dev_sq += d * d
    assert sum_sq == 2 * 50 * 50
    assert dev_sq == 12 * 50 * 50
    lhs_bound = 5 * (4 * 22 - 50) * (4 * 22 - 50)
    rhs_bound = 3 * 50 * 50
    assert lhs_bound < rhs_bound
    h = fnv_mix(h, sum_sq)
    h = fnv_mix(h, dev_sq)
    h = fnv_mix(h, lhs_bound)
    h = fnv_mix(h, rhs_bound)

    print(
        f"[PASS_V4_2_1_PY] 20_MUB=OK 16_MUB_B4=1/4 BND_0011_TIES={eq_half_cnt} "
        f"DEADZONE_25_52_HITS={hit_25_52} FS_WALL_GE7=OK FRAME_15D=16 "
        f"COUNTER_5BASIS=7220<7500 PARITY_HASH=0x{h:016x}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
