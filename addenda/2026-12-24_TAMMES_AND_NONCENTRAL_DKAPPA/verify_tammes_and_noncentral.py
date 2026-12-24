#!/usr/bin/env python3
"""Exact 0-float, 0-div companion check for addendum 2026-12-24_TAMMES_AND_NONCENTRAL_DKAPPA.

Verifies:
  1. D_6 projective Tammes in Z[phi] (5*(n_i . n_j)^2 == ||n_i||^2 ||n_j||^2) and 12-vertex icosahedron.
  2. Peres-24 R^4 projective packing (<= 1/2) and (Z^9, G_9) packing (<= 4 / norm 12 -> 1/9).
  3. Non-central Y_{D_kappa, c} orthogonal K_2 witness family and exact counterexample
     refuting 4 tetrahedral Voronoi cones above (kappa + 3)/4:
       kappa = 325/19, c = 100/19 > 191/38 = (kappa+3)/4, u = (5,-3,3,3), v = (3,5,0,0), u.v = 0.
  4. Rational 6-part cube face-cone gap (4c - kappa - 3) / (3(kappa - 1)) and
     4-part tetrahedral Voronoi cone uniform gap 1/72 (5184 * (u.v)^2 >= ||u||^2 ||v||^2)
     above |c| >= (3*kappa + 5)/8.
"""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

import borsuk_projector_verify as B  # noqa: E402


# --- Z[phi] arithmetic (a + b*phi, phi^2 = phi + 1) ---
def zphi_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zphi_neg(x):
    return (-x[0], -x[1])


def zphi_mul(x, y):
    return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])


def zphi_scale(k, x):
    return (k * x[0], k * x[1])


def zphi_nonpos(x):
    a, b = x
    s = 2 * a + b
    if b == 0:
        return a <= 0
    if b > 0:
        return s <= 0 and 5 * b * b <= s * s
    return s <= 0 or s * s <= 5 * b * b


def v3phi_dot(u, v):
    acc = (0, 0)
    for ui, vi in zip(u, v):
        acc = zphi_add(acc, zphi_mul(ui, vi))
    return acc


def dot4(u, v):
    return sum(a * b for a, b in zip(u, v))


def on_slice(p, q, a, b, u):
    lhs = b * (p * u[0] * u[0] + q * u[1] * u[1] - q * u[2] * u[2] - p * u[3] * u[3])
    rhs = a * q * dot4(u, u)
    return lhs == rhs


def in_tetra0(x, y, z):
    return (y + z >= 0) and (x + z >= 0) and (x + y >= 0)


def cube_cone_id(x, y, z):
    ax, ay, az = abs(x), abs(y), abs(z)
    if ax >= ay and ax >= az:
        return 0 if x >= 0 else 1
    if ay >= ax and ay >= az:
        return 2 if y >= 0 else 3
    return 4 if z >= 0 else 5


def tetra_cone_id(x, y, z):
    if y + z >= 0 and x + z >= 0 and x + y >= 0:
        return 0
    if -y - z >= 0 and x - z >= 0 and x - y >= 0:
        return 1
    if y - z >= 0 and -x - z >= 0 and -x + y >= 0:
        return 2
    assert -y + z >= 0 and -x + z >= 0 and -x - y >= 0
    return 3


def main() -> int:
    z0, z1, zm1, zp = (0, 0), (1, 0), (-1, 0), (0, 1)
    d6 = [
        (z0, zp, z1),
        (z0, zp, zm1),
        (z1, z0, zp),
        (zm1, z0, zp),
        (zp, z1, z0),
        (zp, zm1, z0),
    ]
    for i in range(6):
        nu = v3phi_dot(d6[i], d6[i])
        assert nu == (2, 1)
        for j in range(6):
            if i != j:
                nv = v3phi_dot(d6[j], d6[j])
                d = v3phi_dot(d6[i], d6[j])
                assert zphi_scale(5, zphi_mul(d, d)) == zphi_mul(nu, nv)

    ico12 = d6 + [tuple(zphi_neg(c) for c in v) for v in d6]
    for i in range(12):
        nu = v3phi_dot(ico12[i], ico12[i])
        for j in range(12):
            if i != j:
                nv = v3phi_dot(ico12[j], ico12[j])
                d = v3phi_dot(ico12[i], ico12[j])
                assert zphi_nonpos(d) or zphi_scale(5, zphi_mul(d, d)) == zphi_mul(nu, nv)

    # Peres-24 R^4 projective 1/2 and (Z^9, G_9) 1/9
    rays = [v for (_, v, _) in B.RAY_LIST]
    zs = [B.projector_z9(v) for v in rays]
    assert len(rays) == 24
    r4_tight = False
    g9_pos4 = False
    g9_neg4 = False
    for i in range(24):
        assert B.g9_inner(zs[i], zs[i]) == 12
        for j in range(24):
            if i != j:
                d = dot4(rays[i], rays[j])
                nu = dot4(rays[i], rays[i])
                nv = dot4(rays[j], rays[j])
                assert 2 * d * d <= nu * nv
                if 2 * d * d == nu * nv:
                    r4_tight = True
                g = B.g9_inner(zs[i], zs[j])
                assert g in (-4, 0, 4)
                assert g <= 4 and 9 * g * g <= 144
                if g == 4:
                    g9_pos4 = True
                if g == -4:
                    g9_neg4 = True
    assert r4_tight and g9_pos4 and g9_neg4

    # Exact refutation of 4 tetrahedral cones above (kappa + 3)/4
    p, q, a, b = 325, 19, 100, 19
    u_ce = (5, -3, 3, 3)
    v_ce = (3, 5, 0, 0)
    assert b * (p + 3 * q) < 4 * a * q
    assert on_slice(p, q, a, b, u_ce)
    assert on_slice(p, q, a, b, v_ce)
    assert in_tetra0(u_ce[1], u_ce[2], u_ce[3])
    assert in_tetra0(v_ce[1], v_ce[2], v_ce[3])
    assert dot4(u_ce, v_ce) == 0

    # Verify integer K_2 witness family for kappa=3 (p=3,q=1)
    for x, y in ((1, 0), (2, 1), (3, 1), (3, 2)):
        u = (x, x, y, y)
        v = (x, -x, -y, y)
        assert dot4(u, v) == 0
        a_w = (3 + 1) * (x * x - y * y)
        b_w = 2 * 1 * (x * x + y * y)
        assert on_slice(3, 1, a_w, b_w, u) and on_slice(3, 1, a_w, b_w, v)

    # Check 6-cube-cone gap and 4-tetra-cone 1/72 gap on exact integer slice samples
    cube_pairs = 0
    tetra_pairs = 0
    for kp, kq in ((2, 1), (3, 1), (5, 1)):
        # Gather integer points with x0 >= 0 in [-4..4]^4
        by_ratio = {}
        for x0 in range(1, 7):
            for x1 in range(-4, 5):
                for x2 in range(-4, 5):
                    for x3 in range(-4, 5):
                        u = (x0, x1, x2, x3)
                        nu = dot4(u, u)
                        num = kp * x0 * x0 + kq * x1 * x1 - kq * x2 * x2 - kp * x3 * x3
                        # Check c = num / (kq * nu) > (kp + 3*kq) / (4*kq)  <=>  4*num > (kp + 3*kq)*nu
                        if 4 * num > (kp + 3 * kq) * nu:
                            g_ab = (num, kq * nu)
                            # Reduce only for grouping using math.gcd
                            from math import gcd
                            gg = gcd(abs(g_ab[0]), g_ab[1])
                            key = (g_ab[0] // gg, g_ab[1] // gg)
                            by_ratio.setdefault(key, []).append(u)
        for (ca, cb), vecs in by_ratio.items():
            if len(vecs) < 2:
                continue
            gap_num = 4 * ca * kq - cb * (kp + 3 * kq)
            gap_den = 3 * cb * (kp - kq)
            is_tetra_zone = (8 * ca * kq >= cb * (3 * kp + 5 * kq))
            for i in range(len(vecs)):
                for j in range(i + 1, len(vecs)):
                    u, v = vecs[i], vecs[j]
                    d = dot4(u, v)
                    nu, nv = dot4(u, u), dot4(v, v)
                    if cube_cone_id(u[1], u[2], u[3]) == cube_cone_id(v[1], v[2], v[3]):
                        assert d > 0
                        assert gap_num * gap_num * nu * nv <= gap_den * gap_den * d * d
                        cube_pairs += 1
                    if is_tetra_zone and tetra_cone_id(u[1], u[2], u[3]) == tetra_cone_id(v[1], v[2], v[3]):
                        assert d > 0
                        assert nu * nv <= 5184 * d * d
                        tetra_pairs += 1

    assert cube_pairs > 0 and tetra_pairs > 0
    print(
        f"TAMMES_NONCENTRAL_DKAPPA=PASS  D6=1/5  PeresR4=1/2  PeresG9=1/9  "
        f"counterexample_C0=ORTHOGONAL  cube6_pairs={cube_pairs}  tetra4_pairs={tetra_pairs}  (0 float)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
