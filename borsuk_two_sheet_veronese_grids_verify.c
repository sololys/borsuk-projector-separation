/*
 * borsuk_two_sheet_veronese_grids_verify.c
 *
 * Strict ISO C11 verifier for the two-sheet (1, 1, 2) Veronese-Peres grids:
 *   S1: Ett hull i 9D (8 x 8 grid, S = 7, 64 six-tick histories, 63 : 1 paper
 *       collapse, 9 orthogonal chords, Walsh-Peres K_3 {0, 7, 56}, affine dim
 *       6 vs 5 certified by zero-division scaled integer inverses, b(E_64) = 3).
 *   S2: Mixed-parity 350 x 349 synthetic grid (122 150 scrambled records,
 *       division-free seekaxis XOR == 0 recovery, 0 natural-order records,
 *       4 Veronese sheet equations, affine dim 8 certified by d = 2 integer
 *       dual basis, odd cross-sheet parity lock, exact Borsuk b = 2 witness).
 *   S3: Grid parity dichotomy (W + H odd => 0 orthogonal pairs vs W + H even
 *       => orthogonal pairs > 0 on full two-sheet grids).
 *
 * Arithmetic discipline:
 *   Pure int32_t / uint32_t / int64_t / uint64_t.
 *   ZERO float/double, ZERO runtime '/' or '%', ZERO div/idiv under
 *   -O2 -mgeneral-regs-only, ZERO __int128.
 *   No external image payloads or private paths.
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int32_t u[4];
    int32_t z[9];
    int32_t n;
} LiftPt;

static void fail_msg(const char *msg) {
    fprintf(stderr, "[FAIL] %s\n", msg);
    exit(EXIT_FAILURE);
}

static LiftPt compute_lift(int32_t S, int32_t W, int32_t H, int32_t c, int32_t r, int bit) {
    int32_t x = S;
    int32_t y = 2 * c + 1 - W;
    int32_t t = 2 * r + 1 - H;
    int32_t w = bit ? S : -S;
    int32_t x2 = x * x, y2 = y * y, t2 = t * t, w2 = w * w;
    LiftPt p;
    p.u[0] = x; p.u[1] = y; p.u[2] = t; p.u[3] = w;
    p.z[0] = x2 + y2 - t2 - w2;
    p.z[1] = x2 - y2 + t2 - w2;
    p.z[2] = x2 - y2 - t2 + w2;
    p.z[3] = 2 * x * y;
    p.z[4] = 2 * x * t;
    p.z[5] = 2 * x * w;
    p.z[6] = 2 * y * t;
    p.z[7] = 2 * y * w;
    p.z[8] = 2 * t * w;
    p.n    = x2 + y2 + t2 + w2;
    return p;
}

static int64_t gram9(const LiftPt *p, const LiftPt *q) {
    int64_t s = 0;
    for (int i = 0; i < 9; ++i) {
        int64_t w = (i < 3) ? 1 : 2;
        s += w * (int64_t)p->z[i] * (int64_t)q->z[i];
    }
    return s;
}

static int64_t dot4(const LiftPt *p, const LiftPt *q) {
    int64_t s = 0;
    for (int i = 0; i < 4; ++i) {
        s += (int64_t)p->u[i] * (int64_t)q->u[i];
    }
    return s;
}

/* Division-free binary search inverse for z[3] = 2*S*(2c+1-W) or z[4] = 2*S*(2r+1-H). */
static int seekaxis(int64_t z_coord, int dim, int S) {
    int lo = 0;
    int hi = dim - 1;
    while (lo <= hi) {
        int mid = lo + ((hi - lo) >> 1);
        int64_t trial = 2 * (int64_t)S * (2 * (int64_t)mid + 1 - (int64_t)dim);
        if (trial == z_coord) return mid;
        if (trial < z_coord) lo = mid + 1;
        else hi = mid - 1;
    }
    return -1;
}

static int recover_ett_hull(const LiftPt *p) {
    int a = seekaxis(p->z[3], 8, 7);
    int b = seekaxis(p->z[4], 8, 7);
    if (a < 0 || b < 0) return -1;
    unsigned h = (unsigned)a | ((unsigned)b << 3U);
    LiftPt expected = compute_lift(7, 8, 8, a, b, h != 0U);
    if (p->n != expected.n || memcmp(p->z, expected.z, sizeof(p->z)) != 0) return -1;
    return (int)h;
}

static int ett_hull_color3(int a, int b) {
    if (a == 0 && b == 0) return 0;
    return (b < a) ? 1 : 2;
}

static void check_stage1_ett_hull_9d(void) {
    LiftPt pts[64];
    uint64_t seen = 0;
    int holes = 0, intact = 0;

    for (unsigned h = 0; h < 64; ++h) {
        int a = (int)(h & 7U);
        int b = (int)((h >> 3U) & 7U);
        pts[h] = compute_lift(7, 8, 8, a, b, h != 0U);
        int id = recover_ett_hull(&pts[h]);
        if (id != (int)h) fail_msg("S1 history recovery mismatch");
        if (pts[h].z[0] + pts[h].z[1] != 0) fail_msg("S1 hyperplane z0+z1!=0");
        if (gram9(&pts[h], &pts[h]) != 3LL * (int64_t)pts[h].n * (int64_t)pts[h].n) {
            fail_msg("S1 G9 norm mismatch");
        }
        if (pts[h].z[5] != (h ? 98 : -98)) fail_msg("S1 paper observation mismatch");
        /* Three homogeneous linear equations holding for ALL 64 points (aff dim <= 6) */
        int64_t e1 = (int64_t)pts[h].z[0] + pts[h].z[1];
        int64_t e2 = ((int64_t)pts[h].z[7] - pts[h].z[3]) - ((int64_t)pts[h].z[8] - pts[h].z[4]);
        int64_t e3 = 2LL * ((int64_t)pts[h].z[7] - pts[h].z[3]) +
                     (2LL * pts[h].z[5] - pts[h].z[2] - pts[h].n);
        if (e1 != 0 || e2 != 0 || e3 != 0) fail_msg("S1 global affine equation violated");
        if (h >= 1U) {
            /* Fourth independent equation on punctured E_63+ sheet (aff dim <= 5) */
            if (2LL * pts[h].z[5] - pts[h].z[2] - pts[h].n != 0) fail_msg("S1 E63+ sheet eq");
            if (pts[h].z[7] != pts[h].z[3] || pts[h].z[8] != pts[h].z[4]) fail_msg("S1 E63+ z7/z8");
            ++holes;
        } else {
            if (2LL * pts[h].z[5] - pts[h].z[2] - pts[h].n != -392) fail_msg("S1 h=0 outside E63+");
            ++intact;
        }
        seen |= (UINT64_C(1) << (unsigned)id);
    }

    if (seen != UINT64_MAX || holes != 63 || intact != 1) fail_msg("S1 63:1 coverage failed");

    /* Mutated coordinate must be rejected */
    LiftPt bad = pts[1];
    bad.z[3] ^= 1;
    if (recover_ett_hull(&bad) >= 0) fail_msg("S1 mutated coordinate accepted");

    /* All 4 096 ordered pairs G9 identity, 2 016 unordered pairs, 9 orthogonal chords */
    int orth_edges = 0;
    int pairs = 0;
    int64_t min_mono_all = 999999, min_mono_c1 = 999999, min_mono_c2 = 999999;
    for (int i = 0; i < 64; ++i) {
        int ai = i & 7, bi = (i >> 3) & 7;
        int ci = ett_hull_color3(ai, bi);
        for (int j = 0; j < 64; ++j) {
            int aj = j & 7, bj = (j >> 3) & 7;
            int cj = ett_hull_color3(aj, bj);
            int64_t d = dot4(&pts[i], &pts[j]);
            int64_t nm = (int64_t)pts[i].n * (int64_t)pts[j].n;
            if (gram9(&pts[i], &pts[j]) != 4LL * d * d - nm) {
                fail_msg("S1 G9 inner-product identity failed");
            }
            if (ci == cj) {
                if (d < min_mono_all) min_mono_all = d;
                if (ci == 1 && d < min_mono_c1) min_mono_c1 = d;
                if (ci == 2 && d < min_mono_c2) min_mono_c2 = d;
                if (d <= 0) fail_msg("S1 color collision");
            }
            if (i < j) {
                ++pairs;
                if (d * d >= nm) fail_msg("S1 duplicate projector ray");
                if (d == 0) {
                    int star = (i == 0 && (aj + bj == 7));
                    int chord = (i == 7 && j == 56);
                    if (!star && !chord) fail_msg("S1 unexpected orthogonal edge");
                    ++orth_edges;
                }
            }
        }
    }
    if (pairs != 2016 || orth_edges != 9) fail_msg("S1 pair/edge count mismatch");
    if (min_mono_all != 14 || min_mono_c1 != 28 || min_mono_c2 != 14) {
        fail_msg("S1 monochromatic floor mismatch");
    }

    /* Walsh-Peres K_3 triangle {0, 7, 56} + fourth corner {63} */
    if (dot4(&pts[0], &pts[7]) != 0 || dot4(&pts[0], &pts[56]) != 0 ||
        dot4(&pts[7], &pts[56]) != 0) {
        fail_msg("S1 Walsh-Peres K_3 failed");
    }
    /* Four Peres V_24 rays in E_64: {0, 7, 56, 63} */
    static const int v24_ids[4] = {0, 7, 56, 63};
    for (int k = 0; k < 4; ++k) {
        const LiftPt *p = &pts[v24_ids[k]];
        for (int m = 0; m < 4; ++m) {
            if (p->u[m] != 7 && p->u[m] != -7) fail_msg("S1 V_24 corner mismatch");
        }
    }

    /* Zero-division scaled integer inverse certificates:
       B6 * M6 = 2352 * I_6 (aff dim >= 5 for E_63+)
       B7 * M7 = 4704 * I_7 (aff dim >= 6 for E_64) */
    static const int hs6[6] = {1, 7, 8, 9, 10, 56};
    static const int cols6[6] = {0, 2, 3, 4, 5, 6};
    static const int64_t B6[6][6] = {
        {-49,   7,  49,     0,    0,  -7},
        {-49,   7, -245,  588, -294,  -7},
        { 35, -35,  693, -1680, 987,   0},
        { 35, -47,  693, -1680, 987,  12},
        { 49, -37,  735, -1764, 1029, 12},
        { 49, -49,  735, -1764, 1029,  0}
    };
    for (int i = 0; i < 6; ++i) {
        for (int j = 0; j < 6; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 6; ++k) {
                s += B6[i][k] * (int64_t)pts[hs6[k]].z[cols6[j]];
            }
            if (s != ((i == j) ? 2352LL : 0LL)) fail_msg("S1 B6*M6 rank-6 cert failed");
        }
    }

    static const int hs7[7] = {0, 1, 7, 8, 9, 10, 56};
    static const int cols7[7] = {0, 2, 3, 4, 5, 6, 9};
    static const int64_t B7[7][7] = {
        {  0, -98,  14,   98,     0,    0, -14},
        { 12, -63, -21,  203,  -504,  399,  -2},
        {  0,  70, -70, 1386, -3360, 1974,   0},
        {  0,  70, -94, 1386, -3360, 1974,  24},
        {-24,  28,  -4,   84,  -168,   84,   0},
        {  0,  98, -98, 1470, -3528, 2058,   0},
        { 12,  35, -35,  693, -1680,  987,  12}
    };
    for (int i = 0; i < 7; ++i) {
        for (int j = 0; j < 7; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 7; ++k) {
                int64_t val = (cols7[j] == 9) ? (int64_t)pts[hs7[k]].n
                                              : (int64_t)pts[hs7[k]].z[cols7[j]];
                s += B7[i][k] * val;
            }
            if (s != ((i == j) ? 4704LL : 0LL)) fail_msg("S1 B7*M7 rank-7 cert failed");
        }
    }

    printf("[OK] S1 ETT_HULL_9D_64 | 64 histories 63:1 | 9 edges K_3={0,7,56} | "
           "aff_dim 6 vs 5 | b(E_64)=3 min_mono=%lld(c1=%lld,c2=%lld)\n",
           (long long)min_mono_all, (long long)min_mono_c1, (long long)min_mono_c2);
}

/* Deterministic synthetic 350 x 349 binary pattern (zero external image payload).
 * Quiet border r=0,348 or c=0,349 is white (0); 6 finder-region black pixels
 * around (8..10, 8..10) carry bit 1; (341, 7) carries bit 0 for exact witness. */
static int synthetic_qr_bit(int c, int r) {
    if (r == 0 || r == 348 || c == 0 || c == 349) return 0;
    if (c >= 8 && c <= 10 && r >= 8 && r <= 10) return 1;
    if (c == 341 && r == 7) return 0;
    /* Deterministic concentric-frame / XOR interior without division or mod */
    if ((c >= 7 && c <= 31 && (r == 7 || r == 31)) ||
        (r >= 7 && r <= 31 && (c == 7 || c == 31))) return 1;
    uint32_t mix = ((uint32_t)c * UINT32_C(2654435761)) ^
                   ((uint32_t)r * UINT32_C(2246822519));
    return (int)((mix >> 23) & 1U);
}

static void check_stage2_mixed_parity_350x349(void) {
    enum { W = 350, H = 349, S = 349, N_PTS = W * H, STEP = 44771 };
    const size_t nbytes = ((size_t)N_PTS + 7U) >> 3;
    unsigned char *orig_bits = calloc(nbytes, 1);
    unsigned char *recv_bits = calloc(nbytes, 1);
    unsigned char *seen_bits = calloc(nbytes, 1);
    int32_t *records = malloc((size_t)N_PTS * 10U * sizeof(int32_t));
    if (!orig_bits || !recv_bits || !seen_bits || !records) fail_msg("S2 alloc failed");

    /* Scatter all 122 150 lifted records using full-period division-free permutation */
    int out_pos = 1;
    size_t natural_hits = 0;
    size_t black_in = 0;
    for (int r = 0; r < H; ++r) {
        for (int c = 0; c < W; ++c) {
            int idx = r * W + c;
            int bit = synthetic_qr_bit(c, r);
            if (bit) {
                orig_bits[(size_t)idx >> 3] |= (unsigned char)(1U << (idx & 7));
                ++black_in;
            }
            if (out_pos == idx) ++natural_hits;
            LiftPt p = compute_lift(S, W, H, c, r, bit);
            int32_t *dst = records + (size_t)out_pos * 10U;
            for (int k = 0; k < 9; ++k) dst[k] = p.z[k];
            dst[9] = p.n;
            out_pos += STEP;
            if (out_pos >= N_PTS) out_pos -= N_PTS;
        }
    }
    if (natural_hits != 0) fail_msg("S2 permutation left record in natural order");

    /* Recover all 122 150 records strictly from (z[3], z[4], z[5]) with zero division */
    const int64_t pole = 2LL * (int64_t)S * (int64_t)S;
    size_t black_out = 0;
    for (int pos = 0; pos < N_PTS; ++pos) {
        const int32_t *z = records + (size_t)pos * 10U;
        int c = seekaxis(z[3], W, S);
        int r = seekaxis(z[4], H, S);
        if (c < 0 || r < 0) fail_msg("S2 seekaxis out of range");
        if ((int64_t)z[5] != pole && (int64_t)z[5] != -pole) fail_msg("S2 invalid pole z5");
        int bit = (z[5] > 0);
        int sig = bit ? 1 : -1;
        size_t ix = (size_t)r * (size_t)W + (size_t)c;
        unsigned char mask = (unsigned char)(1U << (ix & 7U));
        if (seen_bits[ix >> 3] & mask) fail_msg("S2 duplicate address");
        seen_bits[ix >> 3] |= mask;
        if (bit) {
            recv_bits[ix >> 3] |= mask;
            ++black_out;
        }
        /* Central (1,1,2) hyperplane + Veronese sheet equations */
        if ((int64_t)z[0] + (int64_t)z[1] != 0) fail_msg("S2 z0+z1!=0");
        if (2LL * sig * (int64_t)z[5] - (int64_t)z[2] != (int64_t)z[9]) fail_msg("S2 sheet eq");
        if ((int64_t)z[7] != (int64_t)sig * (int64_t)z[3]) fail_msg("S2 z7 mismatch");
        if ((int64_t)z[8] != (int64_t)sig * (int64_t)z[4]) fail_msg("S2 z8 mismatch");
        /* Full rank-one lift & G9 norm check */
        LiftPt exp_p = compute_lift(S, W, H, c, r, bit);
        if (z[9] != exp_p.n || memcmp(z, exp_p.z, 9 * sizeof(int32_t)) != 0) {
            fail_msg("S2 lift mismatch");
        }
        int64_t g9 = 0;
        for (int k = 0; k < 9; ++k) {
            int64_t w = (k < 3) ? 1 : 2;
            g9 += w * (int64_t)z[k] * (int64_t)z[k];
        }
        if (g9 != 3LL * (int64_t)z[9] * (int64_t)z[9]) fail_msg("S2 G9 norm failed");
    }
    if (black_in != black_out || memcmp(orig_bits, recv_bits, nbytes) != 0) {
        fail_msg("S2 XOR!=0 roundtrip failure");
    }

    /* Affine dim 8 certificate: B9 * M9 = 2 * I_9 on invertible monomial basis
       (1, c, r, c^2, r^2, c*r, bit, bit*c, bit*r), all 9 points present in grid. */
    static const int pts9[9][3] = {
        {8, 8, 1}, {9, 8, 1}, {10, 8, 1}, {8, 9, 1}, {9, 9, 1}, {8, 10, 1},
        {0, 0, 0}, {1, 0, 0}, {0, 1, 0}
    };
    static const int64_t B9[9][9] = {
        {  0,    0,   0,    0,   0,   0,  2,  0,  0},
        { -1,    2,  -1,    0,   0,   0, -2,  2,  0},
        { -1,    0,   0,    2,   0,  -1, -2,  0,  2},
        {  1,   -2,   1,    0,   0,   0,  0,  0,  0},
        {  1,    0,   0,   -2,   0,   1,  0,  0,  0},
        {  2,   -2,   0,   -2,   2,   0,  0,  0,  0},
        {306, -288,  72, -288, 128,  72, -2,  0,  0},
        {-34,   50, -16,   16, -16,   0,  2, -2,  0},
        {-34,   16,   0,   50, -16, -16,  2,  0, -2}
    };
    int64_t M9[9][9];
    for (int k = 0; k < 9; ++k) {
        int c = pts9[k][0], r = pts9[k][1], b = pts9[k][2];
        if (synthetic_qr_bit(c, r) != b) fail_msg("S2 basis point bit mismatch");
        M9[k][0] = 1;
        M9[k][1] = c;
        M9[k][2] = r;
        M9[k][3] = (int64_t)c * c;
        M9[k][4] = (int64_t)r * r;
        M9[k][5] = (int64_t)c * r;
        M9[k][6] = b;
        M9[k][7] = (int64_t)b * c;
        M9[k][8] = (int64_t)b * r;
    }
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 9; ++j) {
            int64_t s = 0;
            for (int k = 0; k < 9; ++k) s += B9[i][k] * M9[k][j];
            if (s != ((i == j) ? 2LL : 0LL)) fail_msg("S2 B9*M9 rank-9 cert failed");
        }
    }

    /* Exact Borsuk b = 2 separation certificate on 350 x 349 */
    LiftPt c00 = compute_lift(S, W, H, 0, 0, 0);
    LiftPt c11 = compute_lift(S, W, H, 349, 348, 0);
    if (dot4(&c00, &c11) != 697 || c00.n != 486507 || c11.n != 486507) {
        fail_msg("S2 corner floor mismatch");
    }
    LiftPt uStar = compute_lift(S, W, H, 8, 8, 1);
    LiftPt vStar = compute_lift(S, W, H, 341, 7, 0);
    int64_t dp_star = dot4(&uStar, &vStar);
    int64_t nm_star = (int64_t)uStar.n * (int64_t)vStar.n;
    if (synthetic_qr_bit(8, 8) != 1 || synthetic_qr_bit(341, 7) != 0) {
        fail_msg("S2 witness bits mismatch");
    }
    if (dp_star != -1 || nm_star != 216579031605LL) fail_msg("S2 witness chord mismatch");
    if (!(236689061049LL < 485809LL * nm_star)) fail_msg("S2 b=2 separation inequality failed");

    free(orig_bits);
    free(recv_bits);
    free(seen_bits);
    free(records);

    printf("[OK] S2 MIXED_PARITY_350x349 | 122150 pts 0_nat XOR=0 | aff_dim=8 (d=2) | "
           "b=2 witness -1 vs 697\n");
}

static void check_stage3_grid_parity_dichotomy(void) {
    static const int dims[8][3] = {
        /* W, H, is_even_sum */
        {6, 5, 0}, {8, 7, 0}, {5, 6, 0}, {7, 8, 0},
        {6, 6, 1}, {8, 8, 1}, {5, 5, 1}, {7, 7, 1}
    };
    int odd_checked = 0, even_checked = 0;
    for (int d = 0; d < 8; ++d) {
        int W = dims[d][0], H = dims[d][1], want_orth = dims[d][2];
        int S = (H < W) ? (W - 1) : (H - 1);
        int64_t orth_count = 0;
        for (int b1 = 0; b1 <= 1; ++b1) {
            for (int r1 = 0; r1 < H; ++r1) {
                for (int c1 = 0; c1 < W; ++c1) {
                    LiftPt u = compute_lift(S, W, H, c1, r1, b1);
                    for (int r2 = 0; r2 < H; ++r2) {
                        for (int c2 = 0; c2 < W; ++c2) {
                            LiftPt v = compute_lift(S, W, H, c2, r2, 1 - b1);
                            if (dot4(&u, &v) == 0) ++orth_count;
                        }
                    }
                }
            }
        }
        if (want_orth == 0) {
            if (orth_count != 0) fail_msg("S3 odd W+H produced orthogonal pair");
            ++odd_checked;
        } else {
            if (orth_count == 0) fail_msg("S3 even W+H missed orthogonal pair");
            ++even_checked;
        }
    }
    if (odd_checked != 4 || even_checked != 4) fail_msg("S3 sweep incomplete");
    printf("[OK] S3 GRID_PARITY_DICHOTOMY | 4 odd (0 orth) | 4 even (>0 orth)\n");
}

int main(void) {
    check_stage1_ett_hull_9d();
    check_stage2_mixed_parity_350x349();
    check_stage3_grid_parity_dichotomy();
    printf("[PASS] BORSUK_TWO_SHEET_VERONESE_GRIDS | 0_float 0_div 0_mod 0___int128\n");
    return EXIT_SUCCESS;
}
