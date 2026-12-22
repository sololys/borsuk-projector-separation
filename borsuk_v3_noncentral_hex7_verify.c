/* borsuk_v3_noncentral_hex7_verify.c
 * Zero-float, division-free ISO C11 parity verifier for BorsukV3NoncentralAndHex7.lean.
 * Compile with: gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int64_t x0, x1, x2, x3;
} Vec4;

typedef struct {
    int64_t x, y;
} Vec2;

typedef struct {
    int64_t a, b, c, d;
} QuadExt23;

typedef struct {
    QuadExt23 x0, x1, x2, x3;
} Vec4_23;

static uint64_t fnv1a_step(uint64_t h, uint64_t v) {
    h ^= v;
    h *= 1099511628211ULL;
    return h;
}

static int64_t iabs64(int64_t x) {
    return (x < 0) ? -x : x;
}

static int64_t dot4(Vec4 u, Vec4 v) {
    return u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3;
}

static Vec4 neg4(Vec4 u) {
    Vec4 r = { -u.x0, -u.x1, -u.x2, -u.x3 };
    return r;
}

static Vec2 zeta_plus(Vec4 u) {
    Vec2 r = { u.x0 * u.x2 - u.x1 * u.x3, u.x0 * u.x3 + u.x1 * u.x2 };
    return r;
}

static Vec2 zeta_minus(Vec4 u) {
    Vec2 r = { u.x0 * u.x2 + u.x1 * u.x3, u.x0 * u.x3 - u.x1 * u.x2 };
    return r;
}

static uint32_t octant8(Vec2 p) {
    if (p.x > 0 && p.y >= 0) return (p.y < p.x) ? 0u : 1u;
    if (p.x <= 0 && p.y > 0) return (-p.x < p.y) ? 2u : 3u;
    if (p.x < 0 && p.y <= 0) return (p.x < p.y) ? 4u : 5u;
    return (p.x < -p.y) ? 6u : 7u;
}

static uint32_t in_brick8(uint32_t j, uint32_t op, uint32_t om) {
    uint32_t p0 = j & 7u;
    uint32_t p1 = (j + 1u) & 7u;
    uint32_t p2 = (j + 2u) & 7u;
    uint32_t m0 = (3u * j) & 7u;
    uint32_t m1 = (3u * j + 1u) & 7u;
    uint32_t m2 = (3u * j + 2u) & 7u;
    int pok = (op == p0 || op == p1 || op == p2);
    int mok = (om == m0 || om == m1 || om == m2);
    return (pok && mok) ? 1u : 0u;
}

static uint32_t brick8_id(uint32_t op, uint32_t om) {
    for (uint32_t j = 0u; j < 8u; ++j) {
        if (in_brick8(j, op, om)) return j;
    }
    return 0u;
}

static uint32_t brick8_color(Vec4 u) {
    return brick8_id(octant8(zeta_plus(u)), octant8(zeta_minus(u)));
}

static int upper_half2(int64_t a, int64_t b) {
    return (b > 0) || (b == 0 && a > 0);
}

static int first_pos1423(Vec4 u) {
    if (u.x0 != 0) return u.x0 > 0;
    if (u.x3 != 0) return u.x3 > 0;
    if (u.x1 != 0) return u.x1 > 0;
    if (u.x2 != 0) return u.x2 > 0;
    return 0;
}

static Vec4 tilde1423(Vec4 u) {
    return first_pos1423(u) ? u : neg4(u);
}

static uint32_t pyth_sector_20_21(int64_t x1, int64_t x2) {
    if (x2 >= 0 && 20 * x2 <= 21 * x1) return 0u;
    if (x2 >= 0 && 20 * x2 <= -(21 * x1)) return 2u;
    return 1u;
}

static uint32_t z3_gen8_color(Vec4 u) {
    Vec4 tu = tilde1423(u);
    int64_t nu = dot4(u, u);
    int64_t su = u.x0 * u.x0 + u.x3 * u.x3;
    if (14 * nu < 25 * su) return (tu.x3 >= 0) ? 6u : 7u;
    if (upper_half2(tu.x1, tu.x2)) return pyth_sector_20_21(tu.x1, tu.x2);
    return 3u + pyth_sector_20_21(-tu.x1, -tu.x2);
}

static uint32_t asym_subcase3_color(Vec4 u) {
    Vec4 tu = tilde1423(u);
    int64_t nu = dot4(u, u);
    int64_t su = u.x0 * u.x0 + u.x3 * u.x3;
    if (3 * nu < 5 * su) return (tu.x3 >= 0) ? 6u : 7u;
    if (upper_half2(tu.x1, tu.x2)) return pyth_sector_20_21(tu.x1, tu.x2);
    return 3u + pyth_sector_20_21(-tu.x1, -tu.x2);
}

static Vec2 orient01(int64_t x, int64_t y) {
    if (upper_half2(x, y)) {
        Vec2 r = { x, y };
        return r;
    }
    Vec2 r = { -x, -y };
    return r;
}

static uint32_t yd1_proj3_color(Vec4 u) {
    Vec2 o = orient01(u.x0, u.x1);
    if (o.x > 0 && o.y * o.y < 3 * o.x * o.x) return 0u;
    if (o.x < 0 && o.y * o.y < 3 * o.x * o.x) return 2u;
    return 1u;
}

static uint32_t yd1_proj4_color(Vec4 u) {
    return octant8(orient01(u.x0, u.x1)) & 3u;
}

static uint32_t sector30_1(int64_t a, int64_t b) {
    if (3 * b * b <= a * a) return 0u;
    if (3 * a * a <= b * b) return 2u;
    return 1u;
}

static uint32_t yd1_proj6_color(Vec4 u) {
    Vec2 o = orient01(u.x0, u.x1);
    if (o.x > 0) return sector30_1(o.x, o.y);
    return 3u + sector30_1(o.y, -o.x);
}

static QuadExt23 add23(QuadExt23 x, QuadExt23 y) {
    QuadExt23 r = { x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d };
    return r;
}

static QuadExt23 mul23(QuadExt23 x, QuadExt23 y) {
    QuadExt23 r = {
        x.a * y.a + 2 * x.b * y.b + 3 * x.c * y.c + 6 * x.d * y.d,
        x.a * y.b + x.b * y.a + 3 * (x.c * y.d + x.d * y.c),
        x.a * y.c + x.c * y.a + 2 * (x.b * y.d + x.d * y.b),
        x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b
    };
    return r;
}

static QuadExt23 dot4_23(Vec4_23 u, Vec4_23 v) {
    return add23(add23(mul23(u.x0, v.x0), mul23(u.x1, v.x1)),
                 add23(mul23(u.x2, v.x2), mul23(u.x3, v.x3)));
}

static int qe23_eq(QuadExt23 x, QuadExt23 y) {
    return x.a == y.a && x.b == y.b && x.c == y.c && x.d == y.d;
}

static int check_fail(int cond, uint64_t *errs) {
    if (!cond) {
        *errs += 1u;
        return 1;
    }
    return 0;
}

#define MAX_VECS 4096

int main(void) {
    uint64_t hash = 14695981039346656037ULL;
    uint64_t errs = 0u;
    uint64_t a2_grid_hits = 0u;
    uint64_t brick8_pairs = 0u;
    uint64_t z3_gen8_pairs = 0u;
    uint64_t asym_pairs = 0u;
    uint64_t yd1_pairs = 0u;

    /* 1. Eisenstein A_2 7-hexagon verification */
    static const int64_t dirs[3][2] = { {1, 2}, {2, -3}, {3, -1} };
    for (int i = 0; i < 3; ++i) {
        int64_t n = dirs[i][0] * dirs[i][0] + dirs[i][0] * dirs[i][1] + dirs[i][1] * dirs[i][1];
        check_fail(n == 7, &errs);
        hash = fnv1a_step(hash, (uint64_t)n);
    }
    static const int64_t verts[6][2] = {
        {-4, -1}, {1, -5}, {5, -4}, {4, 1}, {-1, 5}, {-5, 4}
    };
    for (int i = 0; i < 6; ++i) {
        int64_t x = verts[i][0], y = verts[i][1];
        int64_t a = iabs64(4 * x + 5 * y);
        int64_t b = iabs64(x - 4 * y);
        int64_t c = iabs64(5 * x + y);
        check_fail(a <= 21 && b <= 21 && c <= 21, &errs);
        check_fail(iabs64(2 * x) <= 10 && iabs64(2 * y) <= 10 && iabs64(2 * (x + y)) <= 10, &errs);
        hash = fnv1a_step(hash, (uint64_t)(a * 100 + b * 10 + c));
    }
    for (int64_t ix = 0; ix < 42; ++ix) {
        for (int64_t iy = 0; iy < 42; ++iy) {
            int found = -1;
            for (int64_t j = 0; j < 7; ++j) {
                int64_t cy = 2 * j;
                if (cy >= 7) cy -= 7;
                for (int64_t ox = -1; ox <= 1; ++ox) {
                    for (int64_t oy = -1; oy <= 1; ++oy) {
                        int64_t dx = ix - 6 * (j + 7 * ox);
                        int64_t dy = iy - 6 * (cy + 7 * oy);
                        if (iabs64(4 * dx + 5 * dy) <= 42 &&
                            iabs64(dx - 4 * dy) <= 42 &&
                            iabs64(5 * dx + dy) <= 42) {
                            if (found < 0) found = (int)j;
                        }
                    }
                }
            }
            check_fail(found >= 0, &errs);
            a2_grid_hits += 1u;
            hash = fnv1a_step(hash, (uint64_t)found);
        }
    }

    /* 2. All 64 (op, om) bricks & 8-brick kappa < sqrt(2) rational family */
    for (uint32_t op = 0u; op < 8u; ++op) {
        for (uint32_t om = 0u; om < 8u; ++om) {
            uint32_t bid = brick8_id(op, om);
            check_fail(bid < 8u && in_brick8(bid, op, om) == 1u, &errs);
            hash = fnv1a_step(hash, (uint64_t)bid);
        }
    }

    Vec4 *vecs = (Vec4 *)malloc(sizeof(Vec4) * MAX_VECS);
    uint32_t *cols = (uint32_t *)malloc(sizeof(uint32_t) * MAX_VECS);
    if (!vecs || !cols) return 1;

    static const int64_t b8_pq[4][2] = { {1, 1}, {5, 4}, {13, 10}, {41, 29} };
    for (int k = 0; k < 4; ++k) {
        int64_t p = b8_pq[k][0], q = b8_pq[k][1];
        check_fail(99 * p < 140 * q, &errs);
        int cnt = 0;
        for (int64_t x0 = -5; x0 <= 5; ++x0)
            for (int64_t x1 = -5; x1 <= 5; ++x1)
                for (int64_t x2 = -5; x2 <= 5; ++x2)
                    for (int64_t x3 = -5; x3 <= 5; ++x3) {
                        int64_t ua = x0 * x0 + x1 * x1;
                        int64_t ub = x2 * x2 + x3 * x3;
                        if (ua + ub > 0 && q * ua == p * ub && cnt < MAX_VECS) {
                            Vec4 u = {x0, x1, x2, x3};
                            uint32_t cu = brick8_color(u);
                            check_fail(cu < 8u && brick8_color(neg4(u)) == cu, &errs);
                            vecs[cnt] = u;
                            cols[cnt] = cu;
                            cnt++;
                        }
                    }
        for (int i = 0; i < cnt; ++i) {
            for (int j = i; j < cnt; ++j) {
                if (cols[i] == cols[j]) {
                    int64_t d = dot4(vecs[i], vecs[j]);
                    check_fail(d != 0, &errs);
                    int64_t lhs = (140 * q - 99 * p) * (140 * q - 99 * p) * dot4(vecs[i], vecs[i]) * dot4(vecs[j], vecs[j]);
                    int64_t rhs = 140 * 140 * (p + q) * (p + q) * (d * d);
                    check_fail(lhs <= rhs, &errs);
                    brick8_pairs += 1u;
                    hash = fnv1a_step(hash, (uint64_t)cols[i]);
                    hash = fnv1a_step(hash, (uint64_t)(d * d));
                }
            }
        }
    }

    /* 3. Pythagorean (20, 21, 29) z3Gen8Color for kappa in {7/5, 3/2, 2/1, 3/1} */
    static const int64_t z3_pq[4][2] = { {7, 5}, {3, 2}, {2, 1}, {3, 1} };
    for (int k = 0; k < 4; ++k) {
        int64_t p = z3_pq[k][0], q = z3_pq[k][1];
        check_fail(7 * q <= 5 * p && 400 * 11 * p > 841 * 7 * q, &errs);
        int cnt = 0;
        for (int64_t x0 = -5; x0 <= 5; ++x0)
            for (int64_t x1 = -5; x1 <= 5; ++x1)
                for (int64_t x2 = -5; x2 <= 5; ++x2)
                    for (int64_t x3 = -5; x3 <= 5; ++x3) {
                        int64_t n2 = x0*x0 + x1*x1 + x2*x2 + x3*x3;
                        if (n2 > 0 && p * (x3*x3 - x0*x0) == q * (x1*x1 - x2*x2) && cnt < MAX_VECS) {
                            Vec4 u = {x0, x1, x2, x3};
                            uint32_t cu = z3_gen8_color(u);
                            check_fail(cu < 8u && z3_gen8_color(neg4(u)) == cu, &errs);
                            vecs[cnt] = u;
                            cols[cnt] = cu;
                            cnt++;
                        }
                    }
        for (int i = 0; i < cnt; ++i) {
            for (int j = i; j < cnt; ++j) {
                if (cols[i] == cols[j]) {
                    int64_t d = dot4(vecs[i], vecs[j]);
                    check_fail(d != 0, &errs);
                    z3_gen8_pairs += 1u;
                    hash = fnv1a_step(hash, (uint64_t)cols[i]);
                    hash = fnv1a_step(hash, (uint64_t)(d * d));
                }
            }
        }
    }

    /* 4. Asymmetric (2,2,0) Subcase 3 (8 parts) */
    static const int64_t asym_adq[3][3] = { {3, 4, 2}, {4, 5, 2}, {7, 9, 3} };
    for (int k = 0; k < 3; ++k) {
        int64_t a = asym_adq[k][0], d_coeff = asym_adq[k][1], q = asym_adq[k][2];
        check_fail(q > 0 && q <= a && a <= d_coeff && 2 * q <= d_coeff && d_coeff * d_coeff <= 2 * a * a, &errs);
        int cnt = 0;
        for (int64_t x0 = -5; x0 <= 5; ++x0)
            for (int64_t x1 = -5; x1 <= 5; ++x1)
                for (int64_t x2 = -5; x2 <= 5; ++x2)
                    for (int64_t x3 = -5; x3 <= 5; ++x3) {
                        int64_t n2 = x0*x0 + x1*x1 + x2*x2 + x3*x3;
                        if (n2 > 0 && a * x0 * x0 - d_coeff * x3 * x3 == q * (x2 * x2 - x1 * x1) && cnt < MAX_VECS) {
                            Vec4 u = {x0, x1, x2, x3};
                            uint32_t cu = asym_subcase3_color(u);
                            check_fail(cu < 8u && asym_subcase3_color(neg4(u)) == cu, &errs);
                            vecs[cnt] = u;
                            cols[cnt] = cu;
                            cnt++;
                        }
                    }
        for (int i = 0; i < cnt; ++i) {
            for (int j = i; j < cnt; ++j) {
                if (cols[i] == cols[j]) {
                    int64_t d = dot4(vecs[i], vecs[j]);
                    check_fail(d != 0, &errs);
                    asym_pairs += 1u;
                    hash = fnv1a_step(hash, (uint64_t)cols[i]);
                    hash = fnv1a_step(hash, (uint64_t)(d * d));
                }
            }
        }
    }

    /* 5 & 6. K_3 c=1/3 QuadExt23 witness + Y_{D1, c} 6-, 4-, 3-part projective covers */
    QuadExt23 z0 = {0, 0, 0, 0}, s2 = {0, 1, 0, 0}, s3 = {0, 0, 1, 0};
    QuadExt23 c2 = {2, 0, 0, 0}, cm1 = {-1, 0, 0, 0}, ms3 = {0, 0, -1, 0};
    QuadExt23 q6 = {6, 0, 0, 0};
    Vec4_23 kw[3] = {
        {z0, c2, s2, z0},
        {s3, cm1, s2, z0},
        {ms3, cm1, s2, z0}
    };
    for (int i = 0; i < 3; ++i) {
        check_fail(qe23_eq(dot4_23(kw[i], kw[i]), q6), &errs);
        for (int j = i + 1; j < 3; ++j) {
            check_fail(qe23_eq(dot4_23(kw[i], kw[j]), z0), &errs);
        }
    }
    hash = fnv1a_step(hash, 3060606ULL);

    static const int64_t yd1_tests[6][3] = {
        {1, 9, 6}, {3, 23, 6},
        {2, 11, 4}, {3, 13, 4},
        {3, 7, 3}, {5, 13, 3}
    };
    for (int k = 0; k < 6; ++k) {
        int64_t p = yd1_tests[k][0], q = yd1_tests[k][1], parts = yd1_tests[k][2];
        int cnt = 0;
        for (int64_t x0 = -5; x0 <= 5; ++x0)
            for (int64_t x1 = -5; x1 <= 5; ++x1)
                for (int64_t x2 = -5; x2 <= 5; ++x2)
                    for (int64_t x3 = -5; x3 <= 5; ++x3) {
                        int64_t ua = x0 * x0 + x1 * x1;
                        int64_t ub = x2 * x2 + x3 * x3;
                        if (ua + ub > 0 && (q - p) * ua == (q + p) * ub && cnt < MAX_VECS) {
                            Vec4 u = {x0, x1, x2, x3};
                            uint32_t cu = (parts == 6) ? yd1_proj6_color(u)
                                        : (parts == 4) ? yd1_proj4_color(u)
                                                       : yd1_proj3_color(u);
                            uint32_t cneg = (parts == 6) ? yd1_proj6_color(neg4(u))
                                          : (parts == 4) ? yd1_proj4_color(neg4(u))
                                                         : yd1_proj3_color(neg4(u));
                            check_fail(cu < (uint32_t)parts && cneg == cu, &errs);
                            vecs[cnt] = u;
                            cols[cnt] = cu;
                            cnt++;
                        }
                    }
        for (int i = 0; i < cnt; ++i) {
            for (int j = i; j < cnt; ++j) {
                if (cols[i] == cols[j]) {
                    int64_t d = dot4(vecs[i], vecs[j]);
                    check_fail(d != 0, &errs);
                    yd1_pairs += 1u;
                    hash = fnv1a_step(hash, (uint64_t)cols[i]);
                    hash = fnv1a_step(hash, (uint64_t)(d * d));
                }
            }
        }
    }

    uint64_t dkappa_pairs = 0u;
    {
        static const int64_t dk_pq[4][2] = {{1, 1}, {6, 5}, {4, 3}, {7, 5}};
        for (int k = 0; k < 4; ++k) {
            int64_t p = dk_pq[k][0], q = dk_pq[k][1];
            int cnt = 0;
            for (int64_t x0 = -5; x0 <= 5; ++x0)
                for (int64_t x1 = -5; x1 <= 5; ++x1)
                    for (int64_t x2 = -5; x2 <= 5; ++x2)
                        for (int64_t x3 = -5; x3 <= 5; ++x3) {
                            int64_t ua = x0 * x0 + x1 * x1;
                            int64_t ub = x2 * x2 + x3 * x3;
                            if (ua + ub > 0 &&
                                p * (x0 * x0) + q * (x1 * x1) == q * (x2 * x2) + p * (x3 * x3) &&
                                cnt < MAX_VECS) {
                                Vec4 u = {x0, x1, x2, x3};
                                uint32_t cu = brick8_color(u);
                                check_fail(cu < 8u && brick8_color(neg4(u)) == cu, &errs);
                                vecs[cnt] = u;
                                cols[cnt] = cu;
                                cnt++;
                            }
                        }
            int64_t lhs_mul = 140 * 140 * (p + q) * (p + q);
            int64_t rhs_mul = (140 * q - 99 * p) * (140 * q - 99 * p);
            for (int i = 0; i < cnt; ++i) {
                int64_t nu = dot4(vecs[i], vecs[i]);
                for (int j = i; j < cnt; ++j) {
                    if (cols[i] == cols[j]) {
                        int64_t nv = dot4(vecs[j], vecs[j]);
                        int64_t d = dot4(vecs[i], vecs[j]);
                        check_fail(d != 0 && lhs_mul * (d * d) >= rhs_mul * nu * nv, &errs);
                        dkappa_pairs += 1u;
                        hash = fnv1a_step(hash, (uint64_t)cols[i]);
                        hash = fnv1a_step(hash, (uint64_t)(d * d));
                    }
                }
            }
        }
    }

    free(vecs);
    free(cols);

    printf("V3_VERIFY a2_grid=%llu brick8_pairs=%llu dkappa_pairs=%llu z3_gen8_pairs=%llu asym_pairs=%llu yd1_pairs=%llu errors=%llu PARITY_XOR=%016llx\n",
           (unsigned long long)a2_grid_hits,
           (unsigned long long)brick8_pairs,
           (unsigned long long)dkappa_pairs,
           (unsigned long long)z3_gen8_pairs,
           (unsigned long long)asym_pairs,
           (unsigned long long)yd1_pairs,
           (unsigned long long)errs,
           (unsigned long long)hash);
    return (errs == 0u) ? 0 : 1;
}
