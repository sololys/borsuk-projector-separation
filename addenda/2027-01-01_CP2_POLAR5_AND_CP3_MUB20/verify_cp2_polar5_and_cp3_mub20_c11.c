/*
 * verify_cp2_polar5_and_cp3_mub20_c11.c (v4.2.1)
 * Strict ISO C11 (0-FP, 0-div, -mgeneral-regs-only, UBSan + ASan).
 * Reproduces the exact 64-bit FNV-1a PARITY_HASH of verify_cp2_polar5_and_cp3_mub20.py
 * across all 20 C^4 MUB rays, the 16-MUB B_4 failure, (0, 0, 1, 1) boundary ties (6),
 * the norm-13 dead-zone witness u_* = (2, -1, 2, 2) (7 hits at 25/52 < 1/2),
 * the Fubini-Study volume wall 2^(m - 1) + 1 > m^2 for m = 7..24,
 * the 15D 2-design tight-frame identity in H_0(C^4) (sum <Z, E_k><Z, E_l> = 16 ||E_k||^2 delta),
 * and the exact 5-basis rational counter-vector to 1/4 + sqrt(3/80) (7220 < 7500).
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int64_t re;
    int64_t im;
} GInt;

typedef struct {
    GInt c[4];
} CVec4;

static uint64_t fnv_mix(uint64_t h, int64_t val) {
    const uint64_t FNV_PRIME = UINT64_C(0x100000001B3);
    uint64_t x = (uint64_t)val;
    for (unsigned s = 0u; s < 64u; s += 8u) {
        h ^= (x >> s) & UINT64_C(0xFF);
        h *= FNV_PRIME;
    }
    return h;
}

static int64_t overlap_num4(CVec4 u, CVec4 v) {
    int64_t re = 0;
    int64_t im = 0;
    for (int k = 0; k < 4; ++k) {
        re += u.c[k].re * v.c[k].re + u.c[k].im * v.c[k].im;
        im += u.c[k].re * v.c[k].im - u.c[k].im * v.c[k].re;
    }
    return re * re + im * im;
}

static int64_t norm4(CVec4 u) {
    int64_t n = 0;
    for (int k = 0; k < 4; ++k) {
        n += u.c[k].re * u.c[k].re + u.c[k].im * u.c[k].im;
    }
    return n;
}

static void check(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        exit(1);
    }
}

static void lift15_proj(CVec4 u, int64_t out[15]) {
    static const int pair_a[6] = { 0, 0, 0, 1, 1, 2 };
    static const int pair_b[6] = { 1, 2, 3, 2, 3, 3 };
    int64_t nu = norm4(u);
    int64_t s = (nu == 1) ? 4 : 1;
    check(s * nu == 4, "division-free scale4");
    int64_t z[4];
    int64_t tr = 0;
    for (int k = 0; k < 4; ++k) {
        z[k] = s * (u.c[k].re * u.c[k].re + u.c[k].im * u.c[k].im) - 1;
        tr += z[k];
    }
    check(tr == 0, "Z(u) traceless");
    out[0] = z[0] + z[1] - z[2] - z[3];
    out[1] = z[0] - z[1] + z[2] - z[3];
    out[2] = z[0] - z[1] - z[2] + z[3];
    for (int p = 0; p < 6; ++p) {
        int a = pair_a[p];
        int b = pair_b[p];
        int64_t ar = u.c[a].re, ai = u.c[a].im;
        int64_t br = u.c[b].re, bi = u.c[b].im;
        out[3 + p] = 2 * s * (ar * br + ai * bi);
        out[9 + p] = 2 * s * (ai * br - ar * bi);
    }
    int64_t off_sq = 0;
    for (int k = 3; k < 15; ++k) {
        off_sq += out[k] * out[k];
    }
    int64_t scaled_norm4 = out[0] * out[0] + out[1] * out[1] + out[2] * out[2] + 2 * off_sq;
    check(scaled_norm4 == 48, "4 * ||Z(u)||_F^2 == 48");
}

int main(void) {
    const GInt Z = { 0,  0 };
    const GInt P = { 1,  0 };
    const GInt M = {-1,  0 };
    const GInt I = { 0,  1 };
    const GInt J = { 0, -1 };

    const CVec4 bases[5][4] = {
        { {{P, Z, Z, Z}}, {{Z, P, Z, Z}}, {{Z, Z, P, Z}}, {{Z, Z, Z, P}} },
        { {{P, P, P, P}}, {{P, P, M, M}}, {{P, M, P, M}}, {{P, M, M, P}} },
        { {{P, I, I, M}}, {{P, I, J, P}}, {{P, J, I, P}}, {{P, J, J, M}} },
        { {{P, P, I, J}}, {{P, P, J, I}}, {{P, M, I, I}}, {{P, M, J, J}} },
        { {{P, I, P, J}}, {{P, I, M, I}}, {{P, J, P, I}}, {{P, J, M, J}} }
    };

    uint64_t h = UINT64_C(0xCBF29CE484222325);

    /* 1. All 20 x 20 MUB Gram entries */
    for (int bi = 0; bi < 5; ++bi) {
        for (int bj = 0; bj < 5; ++bj) {
            for (int ai = 0; ai < 4; ++ai) {
                for (int aj = 0; aj < 4; ++aj) {
                    CVec4 u = bases[bi][ai];
                    CVec4 v = bases[bj][aj];
                    int64_t num = overlap_num4(u, v);
                    int64_t nu = norm4(u);
                    int64_t nv = norm4(v);
                    if (bi == bj) {
                        if (ai == aj) {
                            check((num == nu * nv) && (nu > 0), "self norm");
                        } else {
                            check(num == 0, "intra-basis orthogonality");
                        }
                    } else {
                        check(4 * num == nu * nv, "cross-basis 1/4");
                    }
                    h = fnv_mix(h, num);
                    h = fnv_mix(h, nu * nv);
                }
            }
        }
    }

    /* 2. 16 MUB rays (B0..B3) fail at exact 1/4 on all 4 rays of B4 */
    for (int wi = 0; wi < 4; ++wi) {
        CVec4 w = bases[4][wi];
        int64_t nw = norm4(w);
        for (int bi = 0; bi < 4; ++bi) {
            for (int ai = 0; ai < 4; ++ai) {
                CVec4 u = bases[bi][ai];
                int64_t num = overlap_num4(w, u);
                int64_t nu = norm4(u);
                check((4 * num == nw * nu) && (2 * num < nw * nu), "16-MUB B4 1/4");
                h = fnv_mix(h, num);
            }
        }
    }

    /* 3. Boundary witness (0, 0, 1, 1): 6 ties at 1/2, 0 strict hits */
    const CVec4 v_bnd = {{ Z, Z, P, P }};
    int64_t nb = norm4(v_bnd);
    check(nb == 2, "boundary norm2 == 2");
    int eq_half_cnt = 0;
    for (int bi = 0; bi < 5; ++bi) {
        for (int ai = 0; ai < 4; ++ai) {
            CVec4 u = bases[bi][ai];
            int64_t num = overlap_num4(v_bnd, u);
            int64_t nu = norm4(u);
            check(2 * num <= nb * nu, "boundary <= 1/2");
            if (2 * num == nb * nu) {
                eq_half_cnt += 1;
            }
            h = fnv_mix(h, num);
        }
    }
    check(eq_half_cnt == 6, "boundary exact 6 ties");

    /* 4. Dead-zone witness u_* = (2, -1, 2, 2): norm2 = 13, 7 hits at 25/52 < 1/2 */
    const CVec4 u_star = {{ {2, 0}, {-1, 0}, {2, 0}, {2, 0} }};
    int64_t ns = norm4(u_star);
    check(ns == 13, "dead-zone norm2 == 13");
    int hit_25_52 = 0;
    for (int bi = 0; bi < 5; ++bi) {
        for (int ai = 0; ai < 4; ++ai) {
            CVec4 u = bases[bi][ai];
            int64_t num = overlap_num4(u_star, u);
            int64_t nu = norm4(u);
            check((52 * num <= 25 * ns * nu) && (2 * num < ns * nu), "dead-zone <= 25/52 < 1/2");
            if (52 * num == 25 * ns * nu) {
                hit_25_52 += 1;
            }
            h = fnv_mix(h, num);
        }
    }
    check(hit_25_52 == 7, "dead-zone exact 7 hits at 25/52");

    /* 5. Fubini-Study volume wall 2^(m-1) + 1 > m^2 for m = 7..24 */
    for (int m = 2; m <= 24; ++m) {
        int64_t vol_lb = (INT64_C(1) << (m - 1)) + 1;
        int64_t borsuk_ub = (int64_t)m * (int64_t)m;
        if (m <= 6) {
            check(vol_lb <= borsuk_ub, "m<=6 vol <= borsuk");
        } else {
            check(vol_lb > borsuk_ub, "m>=7 vol > borsuk");
        }
        h = fnv_mix(h, vol_lb);
        h = fnv_mix(h, borsuk_ub);
    }

    /* 6. 15D 2-design tight-frame identity in H_0(C^4) */
    int64_t projs[20][15];
    int idx = 0;
    for (int bi = 0; bi < 5; ++bi) {
        for (int ai = 0; ai < 4; ++ai) {
            lift15_proj(bases[bi][ai], projs[idx]);
            for (int k = 0; k < 15; ++k) {
                h = fnv_mix(h, projs[idx][k]);
            }
            idx += 1;
        }
    }
    static const int64_t e_norm2[15] = { 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2 };
    for (int k = 0; k < 15; ++k) {
        for (int l = 0; l < 15; ++l) {
            int64_t g = 0;
            for (int j = 0; j < 20; ++j) {
                g += projs[j][k] * projs[j][l];
            }
            if (k == l) {
                check(g == 16 * e_norm2[k], "15D tight-frame diagonal == 16 * ||E_k||^2");
            } else {
                check(g == 0, "15D tight-frame off-diagonal == 0");
            }
            h = fnv_mix(h, g);
        }
    }

    /* 7. Exact 5-basis counter-vector to 1/4 + sqrt(3/80) (D = 50, max = 22/50 = 11/25) */
    static const int64_t cbases[5][4] = {
        { 22, 22, 6, 0 },
        { 22, 22, 6, 0 },
        { 22, 22, 6, 0 },
        { 22, 22, 5, 1 },
        { 22, 22, 5, 1 }
    };
    int64_t sum_sq = 0;
    int64_t dev_sq = 0;
    for (int bi = 0; bi < 5; ++bi) {
        int64_t bsum = 0;
        for (int ai = 0; ai < 4; ++ai) {
            int64_t x = cbases[bi][ai];
            check(x >= 0 && x <= 22, "counter-vector entry bounds");
            bsum += x;
            sum_sq += x * x;
            int64_t d = 4 * x - 50;
            dev_sq += d * d;
        }
        check(bsum == 50, "counter-vector basis sum == 50");
    }
    check(sum_sq == 2 * 50 * 50, "counter-vector sum x^2 == 2");
    check(dev_sq == 12 * 50 * 50, "counter-vector sum (x-1/4)^2 == 3/4");
    int64_t lhs_bound = 5 * (4 * 22 - 50) * (4 * 22 - 50);
    int64_t rhs_bound = 3 * 50 * 50;
    check(lhs_bound < rhs_bound, "counter-vector max < 1/4 + sqrt(3/80)");
    h = fnv_mix(h, sum_sq);
    h = fnv_mix(h, dev_sq);
    h = fnv_mix(h, lhs_bound);
    h = fnv_mix(h, rhs_bound);

    printf(
        "[PASS_V4_2_1_C11] 20_MUB=OK 16_MUB_B4=1/4 BND_0011_TIES=%d "
        "DEADZONE_25_52_HITS=%d FS_WALL_GE7=OK FRAME_15D=16 "
        "COUNTER_5BASIS=%" PRId64 "<%" PRId64 " PARITY_HASH=0x%016" PRIx64 "\n",
        eq_half_cnt, hit_25_52, lhs_bound, rhs_bound, h
    );
    return 0;
}
