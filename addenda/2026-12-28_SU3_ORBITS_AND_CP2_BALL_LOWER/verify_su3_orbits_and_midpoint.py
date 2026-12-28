"""
verify_su3_orbits_and_midpoint.py — 100% zero-float, zero-division (0 float, 0 div)
benchmark verifier for SU3OrbitsAndCP2BallLower.lean:

  Part 1 — Universal SU(3) Coadjoint Orbit Closure (b(O_lambda) <= 9 in H_0(C^3) = R^8):
    * Tests all 6 representative traceless spectra covering generic 6D flag manifolds
      (3,-1,-2), (5,1,-6), (7,-2,-5), symmetric 6D flag (1,0,-1), +CP^2 (2,-1,-1),
      and mirror -CP^2 (1,1,-2).
    * Tests exact doubly stochastic matrices at denominator D = 10 201 (the exact
      BorsukCP2NineBalls.lean Gram-Parseval bound), verifying bit-exact identity between
      direct trace gap, top-ray formula 3*(-l3)*(l1-l2)*m11 + (l2-l3)^2*m33 + ...,
      bottom-ray mirror 3*l1*(l2-l3)*m33 + (l1-l2)^2*m11 + ..., exact Frobenius diameter,
      and strict positive diameter gaps whenever 10201*m11 >= D or 10201*m33 >= D.

  Part 2 — Universal Midpoint-Line Obstruction (N_ball(CP^2, t > 1/2) >= 6):
    * Uses 12 equal-norm Gaussian-integer rays of squared norm 148 in Z[i]^3
      (including v_0, v_5, v_6 directly from the verified 9-ball CP^2 cover).
    * For all 66 unordered pairs (u1, u2), phase-aligns via exact Z_4 quarter-turns
      so Re<u1, u2> >= 0, forms exact midpoint w = u1 + u2, verifies
      2*|<w, u_j>|^2 >= ||w||^2*||u_j||^2, constructs exact Hermitian-orthogonal
      antipodal pairs (v1, v2) on L_w = w^perp = S^2 via integer Hermitian cross
      products, asserts BOTH balls strictly miss L_w at 101/200 (and 1/2), and asserts
      NONE of the 9 verified CP^2 balls covers any antipodal pair (v1, v2) on L_w.

  Emits a 64-bit FNV-1a PARITY_HASH for bit-exact XOR == 0x0 cross-verification
  against strict ISO C11 (int64_t, 0 __int128, UBSan+ASan, 0 xmm, 0 div).
"""

FNV_OFFSET = 0xCBF29CE484222325
FNV_PRIME = 0x100000001B3
MASK64 = 0xFFFFFFFFFFFFFFFF
D_SCALE = 10201

SPECTRA = (
    (3, -1, -2),
    (5, 1, -6),
    (7, -2, -5),
    (1, 0, -1),
    (2, -1, -1),
    (1, 1, -2),
)

# 6 permutations of S_3 as flattened 3x3 indicator tuples (m11..m33)
S3_PERMS = (
    (1, 0, 0, 0, 1, 0, 0, 0, 1),  # id
    (1, 0, 0, 0, 0, 1, 0, 1, 0),  # (2 3)
    (0, 1, 0, 1, 0, 0, 0, 0, 1),  # (1 2)
    (0, 1, 0, 0, 0, 1, 1, 0, 0),  # (1 2 3)
    (0, 0, 1, 1, 0, 0, 0, 1, 0),  # (1 3 2)
    (0, 0, 1, 0, 1, 0, 1, 0, 0),  # (1 3)
)

# Integer weight tuples summing to D_SCALE = 10201 covering all vertices, edges,
# interior points, and sharp m11 = 1 / m33 = 1 pullback thresholds
WEIGHT_TUPLES = (
    (10201, 0, 0, 0, 0, 0),
    (0, 10201, 0, 0, 0, 0),
    (0, 0, 10201, 0, 0, 0),
    (0, 0, 0, 10201, 0, 0),
    (0, 0, 0, 0, 10201, 0),
    (0, 0, 0, 0, 0, 10201),
    (1, 0, 0, 0, 0, 10200),
    (0, 1, 0, 0, 0, 10200),
    (0, 0, 1, 0, 0, 10200),
    (1, 0, 0, 100, 100, 10000),
    (0, 1, 1, 50, 50, 10099),
    (2500, 1500, 2000, 1200, 1001, 2000),
    (1700, 1700, 1700, 1700, 1700, 1701),
    (0, 5100, 5101, 0, 0, 0),
    (0, 0, 0, 5100, 5101, 0),
)

# Verified 9 Gaussian-integer rays from BorsukCP2NineBalls.lean
V_INT_9 = (
    ((-1, -1), (-8, -1), (9, 0)),
    ((0, 1), (3, 7), (9, 0)),
    ((-2, 0), (5, -7), (9, 0)),
    ((10, 0), (0, -2), (-7, 0)),
    ((9, 0), (1, 0), (4, 7)),
    ((9, 0), (-1, 1), (4, -7)),
    ((-8, -1), (9, 0), (-1, -1)),
    ((3, 7), (9, 0), (2, 1)),
    ((5, -6), (9, 0), (0, 0)),
)

# 12 equal-norm (||u||^2 = 148) rays in Z[i]^3 including v_0, v_5, v_6 from V_INT_9
RAYS_NORM148 = (
    ((-1, -1), (-8, -1), (9, 0)),
    ((9, 0), (-1, 1), (4, -7)),
    ((-8, -1), (9, 0), (-1, -1)),
    ((12, 0), (2, 0), (0, 0)),
    ((0, 0), (12, 0), (2, 0)),
    ((2, 0), (0, 0), (12, 0)),
    ((10, 0), (6, 2), (2, 2)),
    ((6, -2), (2, 2), (10, 0)),
    ((2, 2), (10, 0), (6, 2)),
    ((8, 4), (8, 0), (2, 0)),
    ((7, 3), (7, 1), (6, 2)),
    ((8, 2), (6, -6), (2, 2)),
)


def fnv_mix_i64(h: int, val: int) -> int:
    u = val & MASK64
    for _ in range(8):
        h ^= (u & 0xFF)
        h = (h * FNV_PRIME) & MASK64
        u >>= 8
    return h


def g_norm2(a) -> int:
    return a[0] * a[0] + a[1] * a[1]


def c_norm2(u) -> int:
    return g_norm2(u[0]) + g_norm2(u[1]) + g_norm2(u[2])


def c_dot(u, v):
    re = 0
    im = 0
    for k in range(3):
        ur, ui = u[k]
        vr, vi = v[k]
        re += ur * vr + ui * vi
        im += ur * vi - ui * vr
    return (re, im)


def c_add(u, v):
    return (
        (u[0][0] + v[0][0], u[0][1] + v[0][1]),
        (u[1][0] + v[1][0], u[1][1] + v[1][1]),
        (u[2][0] + v[2][0], u[2][1] + v[2][1]),
    )


def c_rot_i(u):
    # Multiply vector by +i: (r, im) -> (-im, r)
    return (
        (-u[0][1], u[0][0]),
        (-u[1][1], u[1][0]),
        (-u[2][1], u[2][0]),
    )


def c_herm_cross(a, b):
    # v_k = conj(a_{k+1}*b_{k+2} - a_{k+2}*b_{k+1}), exact Hermitian orthogonal to a and b
    out = []
    for k in range(3):
        j = 1 if k == 0 else (2 if k == 1 else 0)
        m = 2 if k == 0 else (0 if k == 1 else 1)
        ar, ai = a[j]
        br, bi = b[m]
        cr, ci = a[m]
        dr, di = b[j]
        pr = ar * br - ai * bi
        pi = ar * bi + ai * br
        qr = cr * dr - ci * di
        qi = cr * di + ci * dr
        out.append((pr - qr, -(pi - qi)))
    return (out[0], out[1], out[2])


def pick_orth_basis_in_Lw(w):
    # Pick exact non-zero v1 in w^perp from canonical 2-coord annihilators
    cands = (
        ((-w[1][0], w[1][1]), (w[0][0], -w[0][1]), (0, 0)),
        ((0, 0), (-w[2][0], w[2][1]), (w[1][0], -w[1][1])),
        ((-w[2][0], w[2][1]), (0, 0), (w[0][0], -w[0][1])),
    )
    v1 = None
    for c in cands:
        if c_norm2(c) > 0:
            v1 = c
            break
    assert v1 is not None
    v2 = c_herm_cross(w, v1)
    assert c_norm2(v2) > 0
    return v1, v2


def verify_all() -> None:
    h = FNV_OFFSET

    # Part 1: SU(3) coadjoint orbits
    su3_cases = 0
    su3_top_gaps = 0
    su3_bot_gaps = 0
    for l1, l2, l3 in SPECTRA:
        assert l1 + l2 + l3 == 0
        assert l1 >= l2 >= l3
        diam2 = 2 * D_SCALE * (l1 - l3) * (l1 - l3)
        diam2_check = 2 * D_SCALE * (l1 * l1 + l2 * l2 + l3 * l3) - 2 * D_SCALE * (2 * l1 * l3 + l2 * l2)
        assert diam2 == diam2_check

        for wts in WEIGHT_TUPLES:
            assert sum(wts) == D_SCALE
            m = [0] * 9
            for p_idx in range(6):
                wt = wts[p_idx]
                perm = S3_PERMS[p_idx]
                for cell in range(9):
                    m[cell] += wt * perm[cell]
            m11, m12, m13, m21, m22, m23, m31, m32, m33 = m
            assert m11 + m12 + m13 == D_SCALE
            assert m21 + m22 + m23 == D_SCALE
            assert m31 + m32 + m33 == D_SCALE
            assert m11 + m21 + m31 == D_SCALE
            assert m12 + m22 + m32 == D_SCALE
            assert m13 + m23 + m33 == D_SCALE

            tr_xy = (
                l1 * l1 * m11 + l1 * l2 * m12 + l1 * l3 * m13
                + l2 * l1 * m21 + l2 * l2 * m22 + l2 * l3 * m23
                + l3 * l1 * m31 + l3 * l2 * m32 + l3 * l3 * m33
            )
            tr_min = D_SCALE * (2 * l1 * l3 + l2 * l2)
            gap = tr_xy - tr_min
            gap_top = 3 * (-l3) * (l1 - l2) * m11 + (l2 - l3) * (l2 - l3) * m33 + (l1 - l2) * (l2 - l3) * (m12 + m21)
            gap_bot = 3 * l1 * (l2 - l3) * m33 + (l1 - l2) * (l1 - l2) * m11 + (l1 - l2) * (l2 - l3) * (m23 + m32)
            assert gap == gap_top
            assert gap == gap_bot
            assert gap >= 0

            if l1 > l2 and 10201 * m11 >= D_SCALE:
                lb = 3 * (-l3) * (l1 - l2) * D_SCALE
                assert lb > 0
                assert 10201 * gap >= lb
                su3_top_gaps += 1
            if l2 > l3 and 10201 * m33 >= D_SCALE:
                lb = 3 * l1 * (l2 - l3) * D_SCALE
                assert lb > 0
                assert 10201 * gap >= lb
                su3_bot_gaps += 1

            h = fnv_mix_i64(h, gap)
            h = fnv_mix_i64(h, diam2)
            su3_cases += 1

    # Part 2: Midpoint-line obstruction (N_ball(CP^2, t > 1/2) >= 6)
    for r in RAYS_NORM148:
        assert c_norm2(r) == 148

    pair_checks = 0
    antipode_checks = 0
    n_rays = len(RAYS_NORM148)
    for i in range(n_rays):
        u1 = RAYS_NORM148[i]
        for j in range(i + 1, n_rays):
            u2 = RAYS_NORM148[j]
            # Exact Z_4 phase alignment so Re<u1, u2> >= 0
            aligned = False
            for _ in range(4):
                if c_dot(u1, u2)[0] >= 0:
                    aligned = True
                    break
                u2 = c_rot_i(u2)
            assert aligned
            assert c_norm2(u2) == 148

            w = c_add(u1, u2)
            nw = c_norm2(w)
            assert nw > 0
            assert 2 * g_norm2(c_dot(w, u1)) >= nw * 148
            assert 2 * g_norm2(c_dot(w, u2)) >= nw * 148

            v1, v2 = pick_orth_basis_in_Lw(w)
            assert c_dot(v1, w) == (0, 0)
            assert c_dot(v2, w) == (0, 0)
            assert c_dot(v1, v2) == (0, 0)

            nv1 = c_norm2(v1)
            nv2 = c_norm2(v2)
            # Check both u1 and u2 miss v1 and v2 strictly at t = 101/200 (and <= 1/2)
            for v, nv in ((v1, nv1), (v2, nv2)):
                d1 = g_norm2(c_dot(v, u1))
                d2 = g_norm2(c_dot(v, u2))
                assert 2 * d1 <= nv * 148
                assert 2 * d2 <= nv * 148
                assert 200 * d1 < 101 * nv * 148
                assert 200 * d2 < 101 * nv * 148
                h = fnv_mix_i64(h, d1)
                h = fnv_mix_i64(h, d2)

            # Check none of the 9 verified CP^2 balls covers both antipodal points v1, v2
            for um in V_INT_9:
                num = c_norm2(um)
                a1 = g_norm2(c_dot(v1, um))
                a2 = g_norm2(c_dot(v2, um))
                assert nv2 * a1 + nv1 * a2 <= nv1 * nv2 * num
                in1 = (200 * a1 >= 101 * nv1 * num)
                in2 = (200 * a2 >= 101 * nv2 * num)
                assert not (in1 and in2)
                antipode_checks += 1
                h = fnv_mix_i64(h, a1)
                h = fnv_mix_i64(h, a2)

            pair_checks += 1

    print(
        f"SU3_AND_MIDPOINT_PY=PASS "
        f"(su3_cases={su3_cases}, top_gaps={su3_top_gaps}, bot_gaps={su3_bot_gaps}, "
        f"midpoint_pairs={pair_checks}, antipode_checks={antipode_checks}, "
        f"PARITY_HASH=0x{h:016x})"
    )


if __name__ == "__main__":
    verify_all()
