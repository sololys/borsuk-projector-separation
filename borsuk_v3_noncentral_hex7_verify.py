#!/usr/bin/env python3
"""Bit-exact zero-float Python parity verifier for BorsukV3NoncentralAndHex7.lean."""

import sys

MAX_VECS = 4096


def fnv1a_step(h: int, v: int) -> int:
    h ^= (v & 0xFFFFFFFFFFFFFFFF)
    h = (h * 1099511628211) & 0xFFFFFFFFFFFFFFFF
    return h


def dot4(u, v) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def neg4(u):
    return (-u[0], -u[1], -u[2], -u[3])


def zeta_plus(u):
    return (u[0] * u[2] - u[1] * u[3], u[0] * u[3] + u[1] * u[2])


def zeta_minus(u):
    return (u[0] * u[2] + u[1] * u[3], u[0] * u[3] - u[1] * u[2])


def octant8(p) -> int:
    px, py = p
    if px > 0 and py >= 0:
        return 0 if py < px else 1
    if px <= 0 and py > 0:
        return 2 if -px < py else 3
    if px < 0 and py <= 0:
        return 4 if px < py else 5
    return 6 if px < -py else 7


def in_brick8(j: int, op: int, om: int) -> int:
    pok = op in (j & 7, (j + 1) & 7, (j + 2) & 7)
    mok = om in ((3 * j) & 7, (3 * j + 1) & 7, (3 * j + 2) & 7)
    return 1 if (pok and mok) else 0


def brick8_id(op: int, om: int) -> int:
    for j in range(8):
        if in_brick8(j, op, om):
            return j
    return 0


def brick8_color(u) -> int:
    return brick8_id(octant8(zeta_plus(u)), octant8(zeta_minus(u)))


def upper_half2(a: int, b: int) -> bool:
    return (b > 0) or (b == 0 and a > 0)


def first_pos1423(u) -> bool:
    if u[0] != 0:
        return u[0] > 0
    if u[3] != 0:
        return u[3] > 0
    if u[1] != 0:
        return u[1] > 0
    if u[2] != 0:
        return u[2] > 0
    return False


def tilde1423(u):
    return u if first_pos1423(u) else neg4(u)


def pyth_sector_20_21(x1: int, x2: int) -> int:
    if x2 >= 0 and 20 * x2 <= 21 * x1:
        return 0
    if x2 >= 0 and 20 * x2 <= -(21 * x1):
        return 2
    return 1


def z3_gen8_color(u) -> int:
    tu = tilde1423(u)
    nu = dot4(u, u)
    su = u[0] * u[0] + u[3] * u[3]
    if 14 * nu < 25 * su:
        return 6 if tu[3] >= 0 else 7
    if upper_half2(tu[1], tu[2]):
        return pyth_sector_20_21(tu[1], tu[2])
    return 3 + pyth_sector_20_21(-tu[1], -tu[2])


def asym_subcase3_color(u) -> int:
    tu = tilde1423(u)
    nu = dot4(u, u)
    su = u[0] * u[0] + u[3] * u[3]
    if 3 * nu < 5 * su:
        return 6 if tu[3] >= 0 else 7
    if upper_half2(tu[1], tu[2]):
        return pyth_sector_20_21(tu[1], tu[2])
    return 3 + pyth_sector_20_21(-tu[1], -tu[2])


def orient01(x: int, y: int):
    return (x, y) if upper_half2(x, y) else (-x, -y)


def yd1_proj3_color(u) -> int:
    ox, oy = orient01(u[0], u[1])
    if ox > 0 and oy * oy < 3 * ox * ox:
        return 0
    if ox < 0 and oy * oy < 3 * ox * ox:
        return 2
    return 1


def yd1_proj4_color(u) -> int:
    return octant8(orient01(u[0], u[1])) & 3


def sector30_1(a: int, b: int) -> int:
    if 3 * b * b <= a * a:
        return 0
    if 3 * a * a <= b * b:
        return 2
    return 1


def yd1_proj6_color(u) -> int:
    ox, oy = orient01(u[0], u[1])
    if ox > 0:
        return sector30_1(ox, oy)
    return 3 + sector30_1(oy, -ox)


def add23(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def mul23(x, y):
    return (
        x[0] * y[0] + 2 * x[1] * y[1] + 3 * x[2] * y[2] + 6 * x[3] * y[3],
        x[0] * y[1] + x[1] * y[0] + 3 * (x[2] * y[3] + x[3] * y[2]),
        x[0] * y[2] + x[2] * y[0] + 2 * (x[1] * y[3] + x[3] * y[1]),
        x[0] * y[3] + x[3] * y[0] + x[1] * y[2] + x[2] * y[1],
    )


def dot4_23(u, v):
    return add23(
        add23(mul23(u[0], v[0]), mul23(u[1], v[1])),
        add23(mul23(u[2], v[2]), mul23(u[3], v[3])),
    )


def main() -> int:
    h = 14695981039346656037
    errs = 0
    a2_grid_hits = 0
    brick8_pairs = 0
    z3_gen8_pairs = 0
    asym_pairs = 0
    yd1_pairs = 0

    def chk(cond: bool):
        nonlocal errs
        if not cond:
            errs += 1

    # 1. Eisenstein A_2
    for vx, vy in ((1, 2), (2, -3), (3, -1)):
        n = vx * vx + vx * vy + vy * vy
        chk(n == 7)
        h = fnv1a_step(h, n)
    for x, y in ((-4, -1), (1, -5), (5, -4), (4, 1), (-1, 5), (-5, 4)):
        a = abs(4 * x + 5 * y)
        b = abs(x - 4 * y)
        c = abs(5 * x + y)
        chk(a <= 21 and b <= 21 and c <= 21)
        chk(abs(2 * x) <= 10 and abs(2 * y) <= 10 and abs(2 * (x + y)) <= 10)
        h = fnv1a_step(h, a * 100 + b * 10 + c)
    for ix in range(42):
        for iy in range(42):
            found = -1
            for j in range(7):
                cy = 2 * j
                if cy >= 7:
                    cy -= 7
                for ox in (-1, 0, 1):
                    for oy in (-1, 0, 1):
                        dx = ix - 6 * (j + 7 * ox)
                        dy = iy - 6 * (cy + 7 * oy)
                        if (
                            abs(4 * dx + 5 * dy) <= 42
                            and abs(dx - 4 * dy) <= 42
                            and abs(5 * dx + dy) <= 42
                        ):
                            if found < 0:
                                found = j
            chk(found >= 0)
            a2_grid_hits += 1
            h = fnv1a_step(h, found)

    # 2. All 64 (op, om) & 8-brick
    for op in range(8):
        for om in range(8):
            bid = brick8_id(op, om)
            chk(bid < 8 and in_brick8(bid, op, om) == 1)
            h = fnv1a_step(h, bid)

    for p, q in ((1, 1), (5, 4), (13, 10), (41, 29)):
        chk(99 * p < 140 * q)
        vecs = []
        cols = []
        for x0 in range(-5, 6):
            for x1 in range(-5, 6):
                for x2 in range(-5, 6):
                    for x3 in range(-5, 6):
                        ua = x0 * x0 + x1 * x1
                        ub = x2 * x2 + x3 * x3
                        if ua + ub > 0 and q * ua == p * ub and len(vecs) < MAX_VECS:
                            u = (x0, x1, x2, x3)
                            cu = brick8_color(u)
                            chk(cu < 8 and brick8_color(neg4(u)) == cu)
                            vecs.append(u)
                            cols.append(cu)
        for i in range(len(vecs)):
            for j in range(i, len(vecs)):
                if cols[i] == cols[j]:
                    d = dot4(vecs[i], vecs[j])
                    chk(d != 0)
                    lhs = (140 * q - 99 * p) ** 2 * dot4(vecs[i], vecs[i]) * dot4(vecs[j], vecs[j])
                    rhs = 140 * 140 * (p + q) ** 2 * (d * d)
                    chk(lhs <= rhs)
                    brick8_pairs += 1
                    h = fnv1a_step(h, cols[i])
                    h = fnv1a_step(h, d * d)

    # 3. z3_gen8_color
    for p, q in ((7, 5), (3, 2), (2, 1), (3, 1)):
        chk(7 * q <= 5 * p and 400 * 11 * p > 841 * 7 * q)
        vecs = []
        cols = []
        for x0 in range(-5, 6):
            for x1 in range(-5, 6):
                for x2 in range(-5, 6):
                    for x3 in range(-5, 6):
                        n2 = x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3
                        if n2 > 0 and p * (x3 * x3 - x0 * x0) == q * (x1 * x1 - x2 * x2) and len(vecs) < MAX_VECS:
                            u = (x0, x1, x2, x3)
                            cu = z3_gen8_color(u)
                            chk(cu < 8 and z3_gen8_color(neg4(u)) == cu)
                            vecs.append(u)
                            cols.append(cu)
        for i in range(len(vecs)):
            for j in range(i, len(vecs)):
                if cols[i] == cols[j]:
                    d = dot4(vecs[i], vecs[j])
                    chk(d != 0)
                    z3_gen8_pairs += 1
                    h = fnv1a_step(h, cols[i])
                    h = fnv1a_step(h, d * d)

    # 4. Asymmetric (2,2,0) Subcase 3
    for a, d_coeff, q in ((3, 4, 2), (4, 5, 2), (7, 9, 3)):
        chk(q > 0 and q <= a <= d_coeff and 2 * q <= d_coeff and d_coeff * d_coeff <= 2 * a * a)
        vecs = []
        cols = []
        for x0 in range(-5, 6):
            for x1 in range(-5, 6):
                for x2 in range(-5, 6):
                    for x3 in range(-5, 6):
                        n2 = x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3
                        if n2 > 0 and a * x0 * x0 - d_coeff * x3 * x3 == q * (x2 * x2 - x1 * x1) and len(vecs) < MAX_VECS:
                            u = (x0, x1, x2, x3)
                            cu = asym_subcase3_color(u)
                            chk(cu < 8 and asym_subcase3_color(neg4(u)) == cu)
                            vecs.append(u)
                            cols.append(cu)
        for i in range(len(vecs)):
            for j in range(i, len(vecs)):
                if cols[i] == cols[j]:
                    d = dot4(vecs[i], vecs[j])
                    chk(d != 0)
                    asym_pairs += 1
                    h = fnv1a_step(h, cols[i])
                    h = fnv1a_step(h, d * d)

    # 5 & 6. K_3 QuadExt23 & Y_{D1, c}
    z0 = (0, 0, 0, 0)
    s2 = (0, 1, 0, 0)
    s3 = (0, 0, 1, 0)
    c2 = (2, 0, 0, 0)
    cm1 = (-1, 0, 0, 0)
    ms3 = (0, 0, -1, 0)
    q6 = (6, 0, 0, 0)
    kw = ((z0, c2, s2, z0), (s3, cm1, s2, z0), (ms3, cm1, s2, z0))
    for i in range(3):
        chk(dot4_23(kw[i], kw[i]) == q6)
        for j in range(i + 1, 3):
            chk(dot4_23(kw[i], kw[j]) == z0)
    h = fnv1a_step(h, 3060606)

    for p, q, parts in (
        (1, 9, 6), (3, 23, 6),
        (2, 11, 4), (3, 13, 4),
        (3, 7, 3), (5, 13, 3),
    ):
        vecs = []
        cols = []
        for x0 in range(-5, 6):
            for x1 in range(-5, 6):
                for x2 in range(-5, 6):
                    for x3 in range(-5, 6):
                        ua = x0 * x0 + x1 * x1
                        ub = x2 * x2 + x3 * x3
                        if ua + ub > 0 and (q - p) * ua == (q + p) * ub and len(vecs) < MAX_VECS:
                            u = (x0, x1, x2, x3)
                            fn = yd1_proj6_color if parts == 6 else (yd1_proj4_color if parts == 4 else yd1_proj3_color)
                            cu = fn(u)
                            chk(cu < parts and fn(neg4(u)) == cu)
                            vecs.append(u)
                            cols.append(cu)
        for i in range(len(vecs)):
            for j in range(i, len(vecs)):
                if cols[i] == cols[j]:
                    d = dot4(vecs[i], vecs[j])
                    chk(d != 0)
                    yd1_pairs += 1
                    h = fnv1a_step(h, cols[i])
                    h = fnv1a_step(h, d * d)

    dkappa_pairs = 0
    for p, q in ((1, 1), (6, 5), (4, 3), (7, 5)):
        vecs = []
        cols = []
        for x0 in range(-5, 6):
            for x1 in range(-5, 6):
                for x2 in range(-5, 6):
                    for x3 in range(-5, 6):
                        ua = x0 * x0 + x1 * x1
                        ub = x2 * x2 + x3 * x3
                        if (
                            ua + ub > 0
                            and p * (x0 * x0) + q * (x1 * x1) == q * (x2 * x2) + p * (x3 * x3)
                            and len(vecs) < MAX_VECS
                        ):
                            u = (x0, x1, x2, x3)
                            cu = brick8_color(u)
                            chk(cu < 8 and brick8_color(neg4(u)) == cu)
                            vecs.append(u)
                            cols.append(cu)
        lhs_mul = 140 * 140 * (p + q) * (p + q)
        rhs_mul = (140 * q - 99 * p) * (140 * q - 99 * p)
        for i in range(len(vecs)):
            nu = dot4(vecs[i], vecs[i])
            for j in range(i, len(vecs)):
                if cols[i] == cols[j]:
                    nv = dot4(vecs[j], vecs[j])
                    d = dot4(vecs[i], vecs[j])
                    chk(d != 0 and lhs_mul * (d * d) >= rhs_mul * nu * nv)
                    dkappa_pairs += 1
                    h = fnv1a_step(h, cols[i])
                    h = fnv1a_step(h, d * d)

    print(
        f"V3_VERIFY a2_grid={a2_grid_hits} brick8_pairs={brick8_pairs} "
        f"dkappa_pairs={dkappa_pairs} z3_gen8_pairs={z3_gen8_pairs} "
        f"asym_pairs={asym_pairs} yd1_pairs={yd1_pairs} "
        f"errors={errs} PARITY_XOR={h:016x}"
    )
    return 0 if errs == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
