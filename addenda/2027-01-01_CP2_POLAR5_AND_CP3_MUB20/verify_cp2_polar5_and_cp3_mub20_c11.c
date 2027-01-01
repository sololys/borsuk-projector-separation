/*
 * verify_cp2_polar5_and_cp3_mub20_c11.c
 * Strict ISO C11 (0-FP, 0-div, -mgeneral-regs-only, UBSan + ASan).
 * Reproduces the exact 64-bit FNV-1a PARITY_HASH of verify_cp2_polar5_and_cp3_mub20.py
 * across all 20 C^4 MUB rays, the 16-MUB B_4 failure, (0, 0, 1, 1) boundary ties (6),
 * the norm-13 dead-zone witness u_* = (2, -1, 2, 2) (7 hits at 25/52 < 1/2),
 * and the Fubini-Study volume wall 2^(m - 1) + 1 > m^2 for m = 7..24.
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

    printf(
        "[PASS_V4_2_C11] 20_MUB=OK 16_MUB_B4=1/4 BND_0011_TIES=%d "
        "DEADZONE_25_52_HITS=%d FS_WALL_GE7=OK PARITY_HASH=0x%016" PRIx64 "\n",
        eq_half_cnt, hit_25_52, h
    );
    return 0;
}
