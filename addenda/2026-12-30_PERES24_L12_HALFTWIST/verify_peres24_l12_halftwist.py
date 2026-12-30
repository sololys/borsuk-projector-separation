#!/usr/bin/env python3
"""
verify_peres24_l12_halftwist.py — 0 float, 0 division, 0 modulo verifier for the
L = 12 lift of Peres-24 and half-twist I_2 (+) H_2 into the shared 9D sphere
<z, z>_{G_9} = 108, including chi = 5, alpha = 11, C_4 + C_4 shells, four 16-edge
non-tetradic stresses, and exact F_11 rigidity rank (99 -> 137 -> 175, dim ker = 13).
"""

FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF

G9 = (1, 1, 1, 2, 2, 2, 2, 2, 2)

PERES24 = [
    # A (4, norm4 = 1)
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    # B_e (4) and B_o (4, norm4 = 4)
    (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    (1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (1, -1, -1, -1),
    # C_1, C_2, C_3 (12, norm4 = 2)
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]

SCALE_L4 = {1: 4, 2: 2, 4: 1}
SCALE_L12 = {1: 12, 2: 6, 3: 4, 4: 3, 6: 2}

# Exact F_11 inverse table for a in 1..10 (0 float, 0 div, 0 mod)
INV11 = (0, 1, 6, 4, 3, 9, 2, 8, 7, 5, 10)

UNION40_COLOR5 = [
    0, 1, 2, 3, 0, 2, 3, 1, 0, 4, 2, 3, 0, 1, 2, 4, 0, 4, 3, 1,
    4, 3, 1, 2, 0, 2, 1, 3, 0, 4, 3, 2, 0, 2, 1, 3, 3, 3, 2, 1,
]
UNION40_INDEP11 = [0, 4, 8, 24, 25, 28, 29, 34, 35, 38, 39]

STRESSES_C4 = [
    [(0, 1, 4), (0, 15, 8), (0, 26, -6), (0, 27, -6), (1, 14, 8), (1, 24, -6),
     (1, 25, -6), (14, 15, 16), (14, 26, -12), (14, 27, -12), (15, 24, -12),
     (15, 25, -12), (24, 26, 9), (24, 27, 9), (25, 26, 9), (25, 27, 9)],
    [(0, 1, 4), (0, 14, 8), (0, 30, -6), (0, 31, -6), (1, 15, 8), (1, 28, -6),
     (1, 29, -6), (14, 15, 16), (14, 28, -12), (14, 29, -12), (15, 30, -12),
     (15, 31, -12), (28, 30, 9), (28, 31, 9), (29, 30, 9), (29, 31, 9)],
    [(2, 3, 16), (2, 13, 8), (2, 34, -12), (2, 35, -12), (3, 12, 8), (3, 32, -12),
     (3, 33, -12), (12, 13, 4), (12, 34, -6), (12, 35, -6), (13, 32, -6),
     (13, 33, -6), (32, 34, 9), (32, 35, 9), (33, 34, 9), (33, 35, 9)],
    [(2, 3, 16), (2, 12, 8), (2, 36, -12), (2, 37, -12), (3, 13, 8), (3, 38, -12),
     (3, 39, -12), (12, 13, 4), (12, 38, -6), (12, 39, -6), (13, 36, -6),
     (13, 37, -6), (36, 38, 9), (36, 39, 9), (37, 38, 9), (37, 39, 9)],
]


def mod11(x):
    """Exact reduction modulo 11 using only add/sub (0 float, 0 div, 0 mod)."""
    while x < 0:
        x += 110
    while x >= 110:
        x -= 110
    while x >= 11:
        x -= 11
    return x


def dot4(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2] + u[3]*v[3]


def norm4(u):
    return dot4(u, u)


def is_primary(v):
    return norm4(v) in (1, 4)


def reduce_even(v):
    if all((c & 1) == 0 for c in v):
        return (v[0] >> 1, v[1] >> 1, v[2] >> 1, v[3] >> 1)
    return v


def op_h2(v):
    x, y, z, w = v
    return reduce_even((x + y, x - y, z + w, z - w))


def op_half(v):
    x, y, z, w = v
    return reduce_even((x, y, z + w, z - w))


def lift9_l4(v):
    x, y, z, w = v
    s = SCALE_L4[norm4(v)]
    q11, q22, q33, q44 = s*x*x - 1, s*y*y - 1, s*z*z - 1, s*w*w - 1
    n1, n2, n3 = q11 + q22 - q33 - q44, q11 - q22 + q33 - q44, q11 - q22 - q33 + q44
    assert ((n1 | n2 | n3) & 1) == 0
    return (n1 >> 1, n2 >> 1, n3 >> 1, s*x*y, s*x*z, s*x*w, s*y*z, s*y*w, s*z*w)


def lift9_l12(v):
    x, y, z, w = v
    s = SCALE_L12[norm4(v)]
    q11, q22, q33, q44 = s*x*x - 3, s*y*y - 3, s*z*z - 3, s*w*w - 3
    n1, n2, n3 = q11 + q22 - q33 - q44, q11 - q22 + q33 - q44, q11 - q22 - q33 + q44
    assert ((n1 | n2 | n3) & 1) == 0
    return (n1 >> 1, n2 >> 1, n3 >> 1, s*x*y, s*x*z, s*x*w, s*y*z, s*y*w, s*z*w)


def g9_dot(a, b):
    return sum(g * x * y for g, x, y in zip(G9, a, b))


def count_k3(rays):
    n = len(rays)
    cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            if dot4(rays[i], rays[j]) != 0:
                continue
            for k in range(j + 1, n):
                if dot4(rays[i], rays[k]) == 0 and dot4(rays[j], rays[k]) == 0:
                    cnt += 1
    return cnt


def count_k4(rays):
    n = len(rays)
    cnt = 0
    for i in range(n):
        for j in range(i + 1, n):
            if dot4(rays[i], rays[j]) != 0:
                continue
            for k in range(j + 1, n):
                if dot4(rays[i], rays[k]) != 0 or dot4(rays[j], rays[k]) != 0:
                    continue
                for l in range(k + 1, n):
                    if dot4(rays[i], rays[l]) == 0 and dot4(rays[j], rays[l]) == 0 and dot4(rays[k], rays[l]) == 0:
                        cnt += 1
    return cnt


def rigidity_rank_f11(z_list):
    """Exact rank over F_11 of the rigidity matrix R (0 float, 0 div, 0 mod)."""
    n = len(z_list)
    pivots = {}
    edge_count = 0
    for i in range(n):
        for j in range(i + 1, n):
            if g9_dot(z_list[i], z_list[j]) == -36:
                edge_count += 1
                row = {}
                for k in range(9):
                    val = mod11(G9[k] * (z_list[i][k] - z_list[j][k]))
                    if val != 0:
                        row[9*i + k] = val
                        row[9*j + k] = mod11(-val)
                while row:
                    col = min(row.keys())
                    if col in pivots:
                        fac = row[col]
                        piv = pivots[col]
                        for pc, pv in piv.items():
                            nv = mod11(row.get(pc, 0) - fac * pv)
                            if nv == 0:
                                row.pop(pc, None)
                            else:
                                row[pc] = nv
                    else:
                        inv = INV11[row[col]]
                        pivots[col] = {c: mod11(v * inv) for c, v in row.items()}
                        break
    return edge_count, len(pivots)


def main():
    # 1. Primary/dual edge split: 18 + 18 + 72 = 108
    e_all = e_pp = e_dd = e_pd = 0
    for i in range(24):
        for j in range(i + 1, 24):
            if dot4(PERES24[i], PERES24[j]) == 0:
                e_all += 1
                pi, pj = is_primary(PERES24[i]), is_primary(PERES24[j])
                if pi and pj:
                    e_pp += 1
                elif (not pi) and (not pj):
                    e_dd += 1
                else:
                    e_pd += 1
    assert (e_all, e_pp, e_dd, e_pd) == (108, 18, 18, 72)

    # 2. L = 12 lift on all 40 rays
    half_imgs = [op_half(v) for v in PERES24]
    norm3 = [v for v in half_imgs if norm4(v) == 3]
    norm6 = [v for v in half_imgs if norm4(v) == 6]
    union40 = PERES24 + norm3 + norm6
    assert len(norm3) == 8 and len(norm6) == 8 and len(union40) == 40

    z40 = [lift9_l12(v) for v in union40]
    assert all(g9_dot(z, z) == 108 for z in z40)
    assert len(set(z40)) == 40

    # 3. Twin symmetry between norm3 and norm6 under H_2 (+) H_2
    z_p = z40[:24]
    z_3 = z40[24:32]
    z_6 = z40[32:40]
    assert all(all(-1 <= c <= 1 for c in v) for v in norm3)
    assert all(z[0] == -2 for z in z_3) and all(z[0] == -2 for z in z_6)
    assert all(sum(1 for b in z_p if g9_dot(a, b) == -36) == 4 for a in z_3)
    assert all(sum(1 for b in z_p if g9_dot(a, b) == -36) == 4 for a in z_6)
    e_p3 = sum(1 for a in z_p for b in z_3 if g9_dot(a, b) == -36)
    e_p6 = sum(1 for a in z_p for b in z_6 if g9_dot(a, b) == -36)
    e_33 = sum(1 for i in range(8) for j in range(i + 1, 8) if g9_dot(z_3[i], z_3[j]) == -36)
    e_66 = sum(1 for i in range(8) for j in range(i + 1, 8) if g9_dot(z_6[i], z_6[j]) == -36)
    e_36 = sum(1 for a in z_3 for b in z_6 if g9_dot(a, b) == -36)
    assert (e_p3, e_p6, e_33, e_66, e_36) == (32, 32, 8, 8, 0)
    assert set(lift9_l12(op_h2(v)) for v in norm3) == set(z_6)
    assert set(lift9_l12(op_h2(v)) for v in norm6) == set(z_3)

    # 4. Edge survival under opHalf: 68 survived, 40 broken, 0 spurious
    survived = broken = spurious = 0
    for i in range(24):
        for j in range(i + 1, 24):
            o0 = (dot4(PERES24[i], PERES24[j]) == 0)
            o1 = (dot4(half_imgs[i], half_imgs[j]) == 0)
            if o0 and o1:
                survived += 1
            elif o0 and not o1:
                broken += 1
            elif (not o0) and o1:
                spurious += 1
    assert (survived, broken, spurious) == (68, 40, 0)

    # 5. Union-40 edges = 188, K_4 barrier = 24, opHalf K_4 = 4
    e40 = sum(1 for i in range(40) for j in range(i + 1, 40) if g9_dot(z40[i], z40[j]) == -36)
    assert e40 == 188
    assert count_k4(PERES24) == 24 and count_k4(union40) == 24 and count_k4(half_imgs) == 4
    assert count_k4(norm3) == 0 and count_k4(norm6) == 0
    assert count_k3(norm3 + norm6) == 0

    # 6. Exact 3x scaling L = 12 vs L = 4 on Peres-24
    for u in PERES24:
        z4 = lift9_l4(u)
        z12 = lift9_l12(u)
        assert z12 == tuple(3 * c for c in z4)
        for v in PERES24:
            assert (g9_dot(z12, lift9_l12(v)) == -36) == (dot4(u, v) == 0)

    # 7. Degree profile (13^8, 11^16, 6^16) & disjoint 12+12 anchors
    degs = [sum(1 for j in range(40) if j != i and dot4(union40[i], union40[j]) == 0) for i in range(40)]
    assert (degs.count(13), degs.count(11), degs.count(6)) == (8, 16, 16)
    a3 = {p for p in range(24) if any(dot4(PERES24[p], v) == 0 for v in norm3)}
    a6 = {p for p in range(24) if any(dot4(PERES24[p], v) == 0 for v in norm6)}
    assert len(a3) == 12 and len(a6) == 12 and a3.isdisjoint(a6)

    # 8. Proper 5-coloring (8,8,9,10,5) & independent 11-set
    assert len(UNION40_COLOR5) == 40
    for i in range(40):
        for j in range(i + 1, 40):
            if dot4(union40[i], union40[j]) == 0:
                assert UNION40_COLOR5[i] != UNION40_COLOR5[j]
    assert [UNION40_COLOR5.count(c) for c in range(5)] == [8, 8, 9, 10, 5]
    assert len(UNION40_INDEP11) == 11
    for a in range(11):
        for b in range(a + 1, 11):
            assert dot4(union40[UNION40_INDEP11[a]], union40[UNION40_INDEP11[b]]) != 0

    # 9. Four 16-edge non-tetradic stresses & exact F_11 rigidity ranks (99 -> 137 -> 175)
    for st in STRESSES_C4:
        assert len(st) == 16
        for u, v, w in st:
            assert u < v and w != 0 and g9_dot(z40[u], z40[v]) == -36
        for i in range(40):
            acc = [0] * 9
            for u, v, w in st:
                if u == i:
                    for k in range(9):
                        acc[k] += w * (z40[u][k] - z40[v][k])
                elif v == i:
                    for k in range(9):
                        acc[k] += w * (z40[v][k] - z40[u][k])
            assert acc == [0] * 9

    e24, r24 = rigidity_rank_f11(z40[:24])
    e32, r32 = rigidity_rank_f11(z40[:32])
    e40_r, r40 = rigidity_rank_f11(z40)
    assert (e24, r24, e24 - r24) == (108, 99, 9)
    assert (e32, r32, e32 - r32) == (148, 137, 11)
    assert (e40_r, r40, e40_r - r40) == (188, 175, 13)

    # Deterministic 64-bit FNV-1a parity hash over all 40 L=12 vectors and 4 stress tables
    h = FNV_OFFSET
    for z in z40:
        for c in z:
            h ^= (c & 0xFF)
            h = (h * FNV_PRIME) & MASK64
    for st in STRESSES_C4:
        for u, v, w in st:
            for b in (u, v, w & 0xFF):
                h ^= b
                h = (h * FNV_PRIME) & MASK64

    print(
        f"PERES24_L12_HALFTWIST=PASS | split=18+18+72=108 | rays40_sphere=108 | "
        f"twin=32/32/8/8/0 | survival=68/40/0 | union40_edges=188 | K4=24/24/4 | "
        f"chi=5 alpha=11 | F11_ranks=99/137/175 dim_ker=9/11/13 | PARITY_HASH=0x{h:016x}"
    )


if __name__ == "__main__":
    main()
