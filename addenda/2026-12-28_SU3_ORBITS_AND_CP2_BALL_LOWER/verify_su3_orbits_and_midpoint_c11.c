/*
 * verify_su3_orbits_and_midpoint_c11.c
 * Strict portable ISO C11 (int64_t, 0 __int128, 0 float, 0 div) cross-verifier
 * for SU3OrbitsAndCP2BallLower.lean, matching verify_su3_orbits_and_midpoint.py
 * bit-for-bit (XOR == 0x0 on 64-bit FNV-1a PARITY_HASH).
 *
 * Build & check:
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
 *       -fsanitize=undefined,address verify_su3_orbits_and_midpoint_c11.c -o /tmp/su3_mid_c11
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define FNV_OFFSET UINT64_C(0xCBF29CE484222325)
#define FNV_PRIME  UINT64_C(0x100000001B3)
#define D_SCALE    INT64_C(10201)

typedef struct {
    int64_t re;
    int64_t im;
} gint_t;

typedef struct {
    gint_t c[3];
} cvec3_t;

static void die_if_false(int cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "FAIL: %s\n", msg);
        exit(1);
    }
}

static uint64_t fnv_mix_i64(uint64_t h, int64_t val) {
    uint64_t u = (uint64_t)val;
    int k;
    for (k = 0; k < 8; k++) {
        h ^= (u & UINT64_C(0xFF));
        h *= FNV_PRIME;
        u >>= 8u;
    }
    return h;
}

static int64_t g_norm2(gint_t a) {
    return a.re * a.re + a.im * a.im;
}

static int64_t c_norm2(cvec3_t u) {
    return g_norm2(u.c[0]) + g_norm2(u.c[1]) + g_norm2(u.c[2]);
}

static gint_t c_dot(cvec3_t u, cvec3_t v) {
    gint_t out = {0, 0};
    int k;
    for (k = 0; k < 3; k++) {
        int64_t ur = u.c[k].re;
        int64_t ui = u.c[k].im;
        int64_t vr = v.c[k].re;
        int64_t vi = v.c[k].im;
        out.re += ur * vr + ui * vi;
        out.im += ur * vi - ui * vr;
    }
    return out;
}

static cvec3_t c_add(cvec3_t u, cvec3_t v) {
    cvec3_t out;
    int k;
    for (k = 0; k < 3; k++) {
        out.c[k].re = u.c[k].re + v.c[k].re;
        out.c[k].im = u.c[k].im + v.c[k].im;
    }
    return out;
}

static cvec3_t c_rot_i(cvec3_t u) {
    cvec3_t out;
    int k;
    for (k = 0; k < 3; k++) {
        out.c[k].re = -u.c[k].im;
        out.c[k].im = u.c[k].re;
    }
    return out;
}

static cvec3_t c_herm_cross(cvec3_t a, cvec3_t b) {
    cvec3_t out;
    static const int j_idx[3] = {1, 2, 0};
    static const int m_idx[3] = {2, 0, 1};
    int k;
    for (k = 0; k < 3; k++) {
        int j = j_idx[k];
        int m = m_idx[k];
        int64_t ar = a.c[j].re, ai = a.c[j].im;
        int64_t br = b.c[m].re, bi = b.c[m].im;
        int64_t cr = a.c[m].re, ci = a.c[m].im;
        int64_t dr = b.c[j].re, di = b.c[j].im;
        int64_t pr = ar * br - ai * bi;
        int64_t pi = ar * bi + ai * br;
        int64_t qr = cr * dr - ci * di;
        int64_t qi = cr * di + ci * dr;
        out.c[k].re = pr - qr;
        out.c[k].im = -(pi - qi);
    }
    return out;
}

static void pick_orth_basis_in_Lw(cvec3_t w, cvec3_t *v1_out, cvec3_t *v2_out) {
    cvec3_t cands[3] = {
        { { { -w.c[1].re, w.c[1].im }, { w.c[0].re, -w.c[0].im }, { 0, 0 } } },
        { { { 0, 0 }, { -w.c[2].re, w.c[2].im }, { w.c[1].re, -w.c[1].im } } },
        { { { -w.c[2].re, w.c[2].im }, { 0, 0 }, { w.c[0].re, -w.c[0].im } } }
    };
    int found = 0;
    int k;
    for (k = 0; k < 3; k++) {
        if (c_norm2(cands[k]) > 0) {
            *v1_out = cands[k];
            found = 1;
            break;
        }
    }
    die_if_false(found, "v1 not found");
    *v2_out = c_herm_cross(w, *v1_out);
    die_if_false(c_norm2(*v2_out) > 0, "v2 zero");
}

int main(void) {
    static const int64_t SPECTRA[6][3] = {
        { 3, -1, -2 },
        { 5,  1, -6 },
        { 7, -2, -5 },
        { 1,  0, -1 },
        { 2, -1, -1 },
        { 1,  1, -2 }
    };

    static const int64_t S3_PERMS[6][9] = {
        { 1, 0, 0,  0, 1, 0,  0, 0, 1 },
        { 1, 0, 0,  0, 0, 1,  0, 1, 0 },
        { 0, 1, 0,  1, 0, 0,  0, 0, 1 },
        { 0, 1, 0,  0, 0, 1,  1, 0, 0 },
        { 0, 0, 1,  1, 0, 0,  0, 1, 0 },
        { 0, 0, 1,  0, 1, 0,  1, 0, 0 }
    };

    static const int64_t WEIGHT_TUPLES[15][6] = {
        { 10201, 0, 0, 0, 0, 0 },
        { 0, 10201, 0, 0, 0, 0 },
        { 0, 0, 10201, 0, 0, 0 },
        { 0, 0, 0, 10201, 0, 0 },
        { 0, 0, 0, 0, 10201, 0 },
        { 0, 0, 0, 0, 0, 10201 },
        { 1, 0, 0, 0, 0, 10200 },
        { 0, 1, 0, 0, 0, 10200 },
        { 0, 0, 1, 0, 0, 10200 },
        { 1, 0, 0, 100, 100, 10000 },
        { 0, 1, 1, 50, 50, 10099 },
        { 2500, 1500, 2000, 1200, 1001, 2000 },
        { 1700, 1700, 1700, 1700, 1700, 1701 },
        { 0, 5100, 5101, 0, 0, 0 },
        { 0, 0, 0, 5100, 5101, 0 }
    };

    static const cvec3_t V_INT_9[9] = {
        { { { -1, -1 }, { -8, -1 }, {  9,  0 } } },
        { { {  0,  1 }, {  3,  7 }, {  9,  0 } } },
        { { { -2,  0 }, {  5, -7 }, {  9,  0 } } },
        { { { 10,  0 }, {  0, -2 }, { -7,  0 } } },
        { { {  9,  0 }, {  1,  0 }, {  4,  7 } } },
        { { {  9,  0 }, { -1,  1 }, {  4, -7 } } },
        { { { -8, -1 }, {  9,  0 }, { -1, -1 } } },
        { { {  3,  7 }, {  9,  0 }, {  2,  1 } } },
        { { {  5, -6 }, {  9,  0 }, {  0,  0 } } }
    };

    static const cvec3_t RAYS_NORM148[12] = {
        { { { -1, -1 }, { -8, -1 }, {  9,  0 } } },
        { { {  9,  0 }, { -1,  1 }, {  4, -7 } } },
        { { { -8, -1 }, {  9,  0 }, { -1, -1 } } },
        { { { 12,  0 }, {  2,  0 }, {  0,  0 } } },
        { { {  0,  0 }, { 12,  0 }, {  2,  0 } } },
        { { {  2,  0 }, {  0,  0 }, { 12,  0 } } },
        { { { 10,  0 }, {  6,  2 }, {  2,  2 } } },
        { { {  6, -2 }, {  2,  2 }, { 10,  0 } } },
        { { {  2,  2 }, { 10,  0 }, {  6,  2 } } },
        { { {  8,  4 }, {  8,  0 }, {  2,  0 } } },
        { { {  7,  3 }, {  7,  1 }, {  6,  2 } } },
        { { {  8,  2 }, {  6, -6 }, {  2,  2 } } }
    };

    uint64_t h = FNV_OFFSET;
    int su3_cases = 0, su3_top_gaps = 0, su3_bot_gaps = 0;
    int s, w_idx, p_idx, cell, i, j, rot, m_idx;

    for (s = 0; s < 6; s++) {
        int64_t l1 = SPECTRA[s][0];
        int64_t l2 = SPECTRA[s][1];
        int64_t l3 = SPECTRA[s][2];
        int64_t diam2 = 2 * D_SCALE * (l1 - l3) * (l1 - l3);
        int64_t diam2_check = 2 * D_SCALE * (l1 * l1 + l2 * l2 + l3 * l3)
                            - 2 * D_SCALE * (2 * l1 * l3 + l2 * l2);
        die_if_false(l1 + l2 + l3 == 0 && l1 >= l2 && l2 >= l3, "bad spectrum");
        die_if_false(diam2 == diam2_check, "diam2 mismatch");

        for (w_idx = 0; w_idx < 15; w_idx++) {
            int64_t m[9] = {0, 0, 0, 0, 0, 0, 0, 0, 0};
            int64_t wsum = 0;
            int64_t m11, m12, m13, m21, m22, m23, m31, m32, m33;
            int64_t tr_xy, tr_min, gap, gap_top, gap_bot;

            for (p_idx = 0; p_idx < 6; p_idx++) {
                int64_t wt = WEIGHT_TUPLES[w_idx][p_idx];
                wsum += wt;
                for (cell = 0; cell < 9; cell++) {
                    m[cell] += wt * S3_PERMS[p_idx][cell];
                }
            }
            die_if_false(wsum == D_SCALE, "weight sum != D");
            m11 = m[0]; m12 = m[1]; m13 = m[2];
            m21 = m[3]; m22 = m[4]; m23 = m[5];
            m31 = m[6]; m32 = m[7]; m33 = m[8];

            die_if_false(m11 + m12 + m13 == D_SCALE, "row 1");
            die_if_false(m21 + m22 + m23 == D_SCALE, "row 2");
            die_if_false(m31 + m32 + m33 == D_SCALE, "row 3");
            die_if_false(m11 + m21 + m31 == D_SCALE, "col 1");
            die_if_false(m12 + m22 + m32 == D_SCALE, "col 2");
            die_if_false(m13 + m23 + m33 == D_SCALE, "col 3");

            tr_xy = l1 * l1 * m11 + l1 * l2 * m12 + l1 * l3 * m13
                  + l2 * l1 * m21 + l2 * l2 * m22 + l2 * l3 * m23
                  + l3 * l1 * m31 + l3 * l2 * m32 + l3 * l3 * m33;
            tr_min = D_SCALE * (2 * l1 * l3 + l2 * l2);
            gap = tr_xy - tr_min;
            gap_top = 3 * (-l3) * (l1 - l2) * m11
                    + (l2 - l3) * (l2 - l3) * m33
                    + (l1 - l2) * (l2 - l3) * (m12 + m21);
            gap_bot = 3 * l1 * (l2 - l3) * m33
                    + (l1 - l2) * (l1 - l2) * m11
                    + (l1 - l2) * (l2 - l3) * (m23 + m32);
            die_if_false(gap == gap_top && gap == gap_bot && gap >= 0, "gap identity");

            if (l1 > l2 && INT64_C(10201) * m11 >= D_SCALE) {
                int64_t lb = 3 * (-l3) * (l1 - l2) * D_SCALE;
                die_if_false(lb > 0 && INT64_C(10201) * gap >= lb, "top strict gap");
                su3_top_gaps++;
            }
            if (l2 > l3 && INT64_C(10201) * m33 >= D_SCALE) {
                int64_t lb = 3 * l1 * (l2 - l3) * D_SCALE;
                die_if_false(lb > 0 && INT64_C(10201) * gap >= lb, "bot strict gap");
                su3_bot_gaps++;
            }

            h = fnv_mix_i64(h, gap);
            h = fnv_mix_i64(h, diam2);
            su3_cases++;
        }
    }

    for (i = 0; i < 12; i++) {
        die_if_false(c_norm2(RAYS_NORM148[i]) == 148, "ray norm != 148");
    }

    int pair_checks = 0, antipode_checks = 0;
    for (i = 0; i < 12; i++) {
        cvec3_t u1 = RAYS_NORM148[i];
        for (j = i + 1; j < 12; j++) {
            cvec3_t u2 = RAYS_NORM148[j];
            cvec3_t w, v1, v2;
            int aligned = 0;
            int64_t nw, nv1, nv2;

            for (rot = 0; rot < 4; rot++) {
                if (c_dot(u1, u2).re >= 0) {
                    aligned = 1;
                    break;
                }
                u2 = c_rot_i(u2);
            }
            die_if_false(aligned && c_norm2(u2) == 148, "align fail");

            w = c_add(u1, u2);
            nw = c_norm2(w);
            die_if_false(nw > 0, "w zero");
            die_if_false(2 * g_norm2(c_dot(w, u1)) >= nw * 148, "mid u1");
            die_if_false(2 * g_norm2(c_dot(w, u2)) >= nw * 148, "mid u2");

            pick_orth_basis_in_Lw(w, &v1, &v2);
            {
                gint_t z1 = c_dot(v1, w);
                gint_t z2 = c_dot(v2, w);
                gint_t z3 = c_dot(v1, v2);
                die_if_false(z1.re == 0 && z1.im == 0, "v1 orth w");
                die_if_false(z2.re == 0 && z2.im == 0, "v2 orth w");
                die_if_false(z3.re == 0 && z3.im == 0, "v1 orth v2");
            }
            nv1 = c_norm2(v1);
            nv2 = c_norm2(v2);

            {
                cvec3_t vs[2] = { v1, v2 };
                int64_t nvs[2] = { nv1, nv2 };
                int vi;
                for (vi = 0; vi < 2; vi++) {
                    int64_t d1 = g_norm2(c_dot(vs[vi], u1));
                    int64_t d2 = g_norm2(c_dot(vs[vi], u2));
                    die_if_false(2 * d1 <= nvs[vi] * 148, "miss u1 half");
                    die_if_false(2 * d2 <= nvs[vi] * 148, "miss u2 half");
                    die_if_false(200 * d1 < 101 * nvs[vi] * 148, "miss u1 101/200");
                    die_if_false(200 * d2 < 101 * nvs[vi] * 148, "miss u2 101/200");
                    h = fnv_mix_i64(h, d1);
                    h = fnv_mix_i64(h, d2);
                }
            }

            for (m_idx = 0; m_idx < 9; m_idx++) {
                cvec3_t um = V_INT_9[m_idx];
                int64_t num = c_norm2(um);
                int64_t a1 = g_norm2(c_dot(v1, um));
                int64_t a2 = g_norm2(c_dot(v2, um));
                int in1 = (200 * a1 >= 101 * nv1 * num);
                int in2 = (200 * a2 >= 101 * nv2 * num);
                die_if_false(nv2 * a1 + nv1 * a2 <= nv1 * nv2 * num, "bessel2");
                die_if_false(!(in1 && in2), "antipode free");
                antipode_checks++;
                h = fnv_mix_i64(h, a1);
                h = fnv_mix_i64(h, a2);
            }
            pair_checks++;
        }
    }

    printf(
        "SU3_AND_MIDPOINT_C11=PASS "
        "(su3_cases=%d, top_gaps=%d, bot_gaps=%d, "
        "midpoint_pairs=%d, antipode_checks=%d, "
        "PARITY_HASH=0x%016llx)\n",
        su3_cases, su3_top_gaps, su3_bot_gaps,
        pair_checks, antipode_checks,
        (unsigned long long)h
    );
    return 0;
}
