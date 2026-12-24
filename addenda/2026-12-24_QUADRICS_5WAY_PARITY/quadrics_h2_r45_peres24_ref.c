/*
 * quadrics_h2_r45_peres24_ref.c
 * Strict ISO C11 reference (0 float, 0 div, 0 %, UBSan+ASan clean, 0 %xmm).
 * Mirrors ../2026-12-24_QUADRICS_H2_R45_PERES24/QuadricsH2R45Peres24.lean
 * bit-for-bit across all 6 theorems and emits a cross-substrate 64-bit digest.
 */

#include <limits.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

typedef struct {
    int64_t x, y, z, w;
} V4;

typedef struct {
    int64_t c[9]; /* (h1, h2, h3, Q12, Q13, Q14, Q23, Q24, Q34) */
} V9;

static const V4 PERES24[24] = {
    /* A (4) */
    { 1,  0,  0,  0}, { 0,  1,  0,  0}, { 0,  0,  1,  0}, { 0,  0,  0,  1},
    /* B_e (4) and B_o (4) */
    { 1,  1,  1,  1}, { 1,  1, -1, -1}, { 1, -1,  1, -1}, { 1, -1, -1,  1},
    { 1,  1,  1, -1}, { 1,  1, -1,  1}, { 1, -1,  1,  1}, { 1, -1, -1, -1},
    /* C_1, C_2, C_3 (12) */
    { 1,  1,  0,  0}, { 1, -1,  0,  0}, { 0,  0,  1,  1}, { 0,  0,  1, -1},
    { 1,  0,  1,  0}, { 1,  0, -1,  0}, { 0,  1,  0,  1}, { 0,  1,  0, -1},
    { 1,  0,  0,  1}, { 1,  0,  0, -1}, { 0,  1,  1,  0}, { 0,  1, -1,  0}
};

static uint64_t mix64(uint64_t h, uint64_t x) {
    uint64_t rot = (h << 7u) | (h >> 57u);
    return rot ^ (x + UINT64_C(0x9e3779b97f4a7c15));
}

/* Exact halving of even int64 without '/' and without UB (safe at INT64_MIN). */
static int64_t div2_exact_even(int64_t v) {
    if (v < 0) {
        uint64_t mag = (uint64_t)(-(v + 1)) + 1u;
        return -(int64_t)(mag >> 1u);
    }
    return (int64_t)((uint64_t)v >> 1u);
}

static int64_t dot4(V4 u, V4 v) {
    return u.x * v.x + u.y * v.y + u.z * v.z + u.w * v.w;
}

static int64_t norm4(V4 u) {
    return dot4(u, u);
}

/* Division-free s = 4 / norm4 for norm4 in {1, 2, 4}. */
static int64_t scale_from_norm4(int64_t n) {
    if (n == 1) return 4;
    if (n == 2) return 2;
    if (n == 4) return 1;
    return 0;
}

static V9 lift9(V4 v) {
    int64_t s = scale_from_norm4(norm4(v));
    int64_t q11 = s * v.x * v.x - 1;
    int64_t q22 = s * v.y * v.y - 1;
    int64_t q33 = s * v.z * v.z - 1;
    int64_t q44 = s * v.w * v.w - 1;

    V9 out;
    out.c[0] = div2_exact_even(q11 + q22 - q33 - q44); /* h1 */
    out.c[1] = div2_exact_even(q11 - q22 + q33 - q44); /* h2 */
    out.c[2] = div2_exact_even(q11 - q22 - q33 + q44); /* h3 */
    out.c[3] = s * v.x * v.y;                          /* Q12 */
    out.c[4] = s * v.x * v.z;                          /* Q13 */
    out.c[5] = s * v.x * v.w;                          /* Q14 */
    out.c[6] = s * v.y * v.z;                          /* Q23 */
    out.c[7] = s * v.y * v.w;                          /* Q24 */
    out.c[8] = s * v.z * v.w;                          /* Q34 */
    return out;
}

static bool v9_eq(V9 a, V9 b) {
    for (int i = 0; i < 9; ++i) {
        if (a.c[i] != b.c[i]) return false;
    }
    return true;
}

static int64_t g9_dot(V9 a, V9 b) {
    int64_t diag = a.c[0] * b.c[0] + a.c[1] * b.c[1] + a.c[2] * b.c[2];
    int64_t cross = a.c[3] * b.c[3] + a.c[4] * b.c[4] + a.c[5] * b.c[5]
                  + a.c[6] * b.c[6] + a.c[7] * b.c[7] + a.c[8] * b.c[8];
    return diag + cross + cross;
}

static V4 reduce_even(V4 v) {
    uint64_t odd_mask = ((uint64_t)v.x | (uint64_t)v.y
                       | (uint64_t)v.z | (uint64_t)v.w) & 1u;
    if (odd_mask == 0u) {
        V4 r = {
            div2_exact_even(v.x), div2_exact_even(v.y),
            div2_exact_even(v.z), div2_exact_even(v.w)
        };
        return r;
    }
    return v;
}

static V4 op_h2(V4 v) {
    V4 raw = { v.x + v.y, v.x - v.y, v.z + v.w, v.z - v.w };
    return reduce_even(raw);
}

static V4 op_r45(V4 v) {
    V4 raw = { v.x - v.y, v.x + v.y, v.z - v.w, v.z + v.w };
    return reduce_even(raw);
}

static V4 op_half(V4 v) {
    V4 raw = { v.x, v.y, v.z + v.w, v.z - v.w };
    return raw;
}

static bool is_primary(V4 v) {
    int64_t n = norm4(v);
    return (n == 1) || (n == 4);
}

static bool is_dual(V4 v) {
    return norm4(v) == 2;
}

/* Six classical quadrics (a = b = c = r = p = 1) */
static int64_t q_d1(V4 v) {
    return v.x * v.x + v.y * v.y - v.z * v.z - v.w * v.w;
}

static int64_t q_hyp_parab(V4 v) {
    return -2 * v.x * v.x + 2 * v.y * v.y - 2 * v.z * v.w;
}

static int64_t q_sphere(V4 v) {
    return v.x * v.x + v.y * v.y + v.z * v.z - v.w * v.w;
}

static int64_t q_ell_parab(V4 v) {
    return 2 * v.x * v.x + 2 * v.y * v.y - 2 * v.z * v.w;
}

static int64_t q_cone(V4 v) {
    return v.x * v.x + v.y * v.y - v.z * v.z;
}

static int64_t q_parab_cyl(V4 v) {
    return v.x * v.x - 2 * v.z * v.w;
}

static uint32_t slice_mask_for_ray(V4 v) {
    int64_t n = norm4(v);
    uint32_t m = 0u;
    if (q_d1(v) == 0)            m |= (1u << 0u);
    if (q_hyp_parab(v) == 0)     m |= (1u << 1u);
    if (q_sphere(v) == 0)        m |= (1u << 2u);
    if (2 * q_sphere(v) == n)    m |= (1u << 3u);
    if (q_ell_parab(v) == 0)     m |= (1u << 4u);
    if (q_ell_parab(v) == n)     m |= (1u << 5u);
    if (q_cone(v) == 0)          m |= (1u << 6u);
    if (4 * q_cone(v) == n)      m |= (1u << 7u);
    if (q_parab_cyl(v) == 0)     m |= (1u << 8u);
    if (4 * q_parab_cyl(v) == n) m |= (1u << 9u);
    return m;
}

static uint32_t count_k4(const V4 *rays, size_t n) {
    uint32_t acc = 0u;
    for (size_t i = 0; i < n; ++i) {
        for (size_t j = i + 1; j < n; ++j) {
            if (dot4(rays[i], rays[j]) != 0) continue;
            for (size_t k = j + 1; k < n; ++k) {
                if (dot4(rays[i], rays[k]) != 0 || dot4(rays[j], rays[k]) != 0) {
                    continue;
                }
                for (size_t l = k + 1; l < n; ++l) {
                    if (dot4(rays[i], rays[l]) == 0 &&
                        dot4(rays[j], rays[l]) == 0 &&
                        dot4(rays[k], rays[l]) == 0) {
                        acc += 1u;
                    }
                }
            }
        }
    }
    return acc;
}

static uint64_t pack_slice(size_t len, uint32_t k4) {
    return (((uint64_t)len) << 32u) | (uint64_t)k4;
}

static int64_t det3(int64_t m11, int64_t m12, int64_t m13,
                    int64_t m21, int64_t m22, int64_t m23,
                    int64_t m31, int64_t m32, int64_t m33) {
    return m11 * (m22 * m33 - m23 * m32)
         - m12 * (m21 * m33 - m23 * m31)
         + m13 * (m21 * m32 - m22 * m31);
}

int main(void) {
    uint64_t xor_diff_total = 0u;
    uint64_t parity_digest = UINT64_C(0x517cc1b727220a95);

    /* 0. Boundary check for div2_exact_even at INT64_MIN */
    xor_diff_total ^= (uint64_t)div2_exact_even(INT64_MIN)
                    ^ (uint64_t)(-(INT64_C(1) << 62));

    V9 zu_arr[24];
    uint32_t smask_arr[24];

    /* 1..3. Per-ray lift9, opH2, opR45, opHalf, and slice masks */
    uint64_t h2_ok = 1u;
    uint64_t r45_ok = 1u;
    uint32_t n_keep = 0u, n_3 = 0u, n_6 = 0u;

    for (size_t i = 0; i < 24; ++i) {
        V4 u = PERES24[i];
        V9 zu = lift9(u);
        V4 h2_1 = op_h2(u);
        V4 r45_1 = op_r45(u);
        V4 hf = op_half(u);
        int64_t hf_n = norm4(hf);
        int64_t hfr_n = norm4(reduce_even(hf));
        uint32_t sm = slice_mask_for_ray(u);

        zu_arr[i] = zu;
        smask_arr[i] = sm;

        for (int c = 0; c < 9; ++c) {
            parity_digest = mix64(parity_digest, (uint64_t)zu.c[c]);
        }
        parity_digest = mix64(parity_digest, (uint64_t)h2_1.x);
        parity_digest = mix64(parity_digest, (uint64_t)h2_1.y);
        parity_digest = mix64(parity_digest, (uint64_t)h2_1.z);
        parity_digest = mix64(parity_digest, (uint64_t)h2_1.w);
        parity_digest = mix64(parity_digest, (uint64_t)r45_1.x);
        parity_digest = mix64(parity_digest, (uint64_t)r45_1.y);
        parity_digest = mix64(parity_digest, (uint64_t)r45_1.z);
        parity_digest = mix64(parity_digest, (uint64_t)r45_1.w);
        parity_digest = mix64(parity_digest, (uint64_t)hf_n);
        parity_digest = mix64(parity_digest, (uint64_t)hfr_n);
        parity_digest = mix64(parity_digest, (uint64_t)sm);

        /* H2 checks: primary <-> dual, h1 fixed, h2'=q12+q34, h3'=q12-q34, order 2 */
        V9 zh1 = lift9(h2_1);
        V9 zh2 = lift9(op_h2(h2_1));
        bool h2_swap = is_primary(u) ? is_dual(h2_1) : is_primary(h2_1);
        if (!h2_swap || zh1.c[0] != zu.c[0] ||
            zh1.c[1] != (zu.c[3] + zu.c[8]) ||
            zh1.c[2] != (zu.c[3] - zu.c[8]) ||
            !v9_eq(zh2, zu)) {
            h2_ok = 0u;
        }

        /* R45 checks: primary <-> dual, h1 fixed, step-1/step-2 flips, order 4 */
        V4 r45_2 = op_r45(r45_1);
        V4 r45_3 = op_r45(r45_2);
        V4 r45_4 = op_r45(r45_3);
        V9 zr1 = lift9(r45_1);
        V9 zr2 = lift9(r45_2);
        V9 zr4 = lift9(r45_4);
        bool r45_swap = is_primary(u) ? is_dual(r45_1) : is_primary(r45_1);
        if (!r45_swap || zr1.c[0] != zu.c[0] ||
            zr1.c[1] != -(zu.c[3] + zu.c[8]) ||
            zr1.c[2] != -(zu.c[3] - zu.c[8]) ||
            zr2.c[0] != zu.c[0] || zr2.c[1] != -zu.c[1] ||
            zr2.c[2] != -zu.c[2] || zr2.c[3] != -zu.c[3] ||
            zr2.c[8] != -zu.c[8] || !v9_eq(zr4, zu)) {
            r45_ok = 0u;
        }

        /* Half-twist 8 + 8 + 8 split */
        if (hfr_n == 1 || hfr_n == 2) n_keep += 1u;
        if (hf_n == 3) n_3 += 1u;
        if (hf_n == 6) n_6 += 1u;
    }

    /* G_9 preservation over all 24 x 24 pairs */
    for (size_t i = 0; i < 24; ++i) {
        V9 zh_i = lift9(op_h2(PERES24[i]));
        V9 zr_i = lift9(op_r45(PERES24[i]));
        for (size_t j = 0; j < 24; ++j) {
            int64_t d0 = g9_dot(zu_arr[i], zu_arr[j]);
            parity_digest = mix64(parity_digest, (uint64_t)d0);
            if (g9_dot(zh_i, lift9(op_h2(PERES24[j]))) != d0) h2_ok = 0u;
            if (g9_dot(zr_i, lift9(op_r45(PERES24[j]))) != d0) r45_ok = 0u;
        }
    }

    xor_diff_total |= (h2_ok ^ 1u) | (r45_ok ^ 1u);
    xor_diff_total |= ((uint64_t)n_keep ^ 8u)
                   |  ((uint64_t)n_3    ^ 8u)
                   |  ((uint64_t)n_6    ^ 8u);

    /* 4. Total Peres-24 K_4 tetrads = 24 */
    uint32_t total_k4 = count_k4(PERES24, 24);
    xor_diff_total |= ((uint64_t)total_k4 ^ 24u);

    /* 5. All 10 quadric slices + dual 24-cell jump checks */
    const uint64_t expected_slices[10] = {
        pack_slice(16, 12), /* 0: qD1 (c=0) */
        pack_slice(4,   1), /* 1: qHypParab (c=0) */
        pack_slice(6,   0), /* 2: qSphere (c=0) */
        pack_slice(8,   2), /* 3: qSphere (Tr/4) */
        pack_slice(2,   0), /* 4: qEllParab (c=0) */
        pack_slice(9,   2), /* 5: qEllParab (Tr/4) */
        pack_slice(5,   0), /* 6: qCone (c=0) */
        pack_slice(8,   2), /* 7: qCone (Tr/4) */
        pack_slice(7,   0), /* 8: qParabCyl (c=0) */
        pack_slice(0,   0)  /* 9: qParabCyl (Tr/4) */
    };

    for (size_t s_idx = 0; s_idx < 10; ++s_idx) {
        V4 buf[24];
        size_t n = 0;
        for (size_t i = 0; i < 24; ++i) {
            if ((smask_arr[i] & (1u << s_idx)) != 0u) {
                buf[n++] = PERES24[i];
                if ((s_idx == 3u || s_idx == 7u) && !is_primary(PERES24[i])) {
                    xor_diff_total |= 1u;
                }
                if (s_idx == 5u && !is_dual(PERES24[i])) {
                    xor_diff_total |= 1u;
                }
            }
        }
        uint64_t got = pack_slice(n, count_k4(buf, n));
        parity_digest = mix64(parity_digest, got);
        xor_diff_total |= (got ^ expected_slices[s_idx]);
    }

    /* 6. Universal torus 3x3 determinant over 10 x 10 grid */
    const int64_t samples[10] = {
        -10000, -997, -7, -1, 0, 1, 2, 7, 997, 10000
    };
    for (size_t i = 0; i < 10; ++i) {
        for (size_t j = 0; j < 10; ++j) {
            int64_t R = samples[i];
            int64_t r = samples[j];
            int64_t a = -(R * R + r * r);
            int64_t b = R * R - r * r;
            int64_t got = det3(1, 1, a, 1, 1, b, a, b, b * b);
            int64_t exp = -4 * (R * R * R * R);
            parity_digest = mix64(parity_digest, (uint64_t)got);
            xor_diff_total |= ((uint64_t)got ^ (uint64_t)exp);
        }
    }

    printf("C11 H2=%llu R45=%llu HALF=(%u,%u,%u) K4=%u XOR_DIFF_TOTAL=0x%016llx PARITY_DIGEST=0x%016llx\n",
           (unsigned long long)h2_ok,
           (unsigned long long)r45_ok,
           n_keep, n_3, n_6, total_k4,
           (unsigned long long)xor_diff_total,
           (unsigned long long)parity_digest);

    return (xor_diff_total == 0u) ? 0 : 1;
}
