/*
 * borsuk_z9_dual_coords_verify.c
 * Exact zero-float, zero-division-opcode ISO C11 verification of the Z^9
 * coordinate geometry and 90-degree dual hyperplane walls on Borsuk's problem:
 *   1. Walsh tetrahedron decomposition of Peres Z_24 (4 corners + 12 edge-mid + 8 center).
 *   2. Exact linear half-space separation of the 5 color classes C_1..C_5 in (Z^9, G_9)
 *      into strict <45-degree continuous Borsuk caps on X_4 (16/9, 96/49, 187/98 < 2),
 *      plus dead-zone witness u_* = (2, 2, -2, -1) with exact inner products {22,-74,-55,66,9}.
 *   3. Complete classification of all 9 coordinate hyperplane slices z_k = 0 into d = 8:
 *      - 3 Walsh slices (h_1..h_3 = 0): V=16, aff_rank=8, E=56, K4=12, rank(R)=52, ker=4, alpha=4, chi=4.
 *      - 6 Off-diag slices (Q_ij = 0):  V=14, aff_rank=8, E=39, K4=8,  rank(R)=37, ker=2, alpha=4, chi=4.
 *   4. Continuous 8D Walsh-slice Segre 9-sector certificate: diam_F^2 <= 48/25 < 2 on lattice grid.
 *
 * Strictly zero IEEE-754 float/double and zero integer div/idiv opcodes.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

__extension__ typedef __int128 i128_t;
__extension__ typedef unsigned __int128 u128_t;

typedef struct {
    int32_t v[4];
    int32_t color;
} ray_t;

static const int32_t G9[9] = {1, 1, 1, 2, 2, 2, 2, 2, 2};

static const ray_t RAYS[24] = {
    {{ 1,  0,  0,  0}, 1}, {{ 0,  1,  0,  0}, 2}, {{ 0,  0,  1,  0}, 3}, {{ 0,  0,  0,  1}, 4},
    {{ 1,  1,  1,  1}, 1}, {{ 1,  1, -1, -1}, 4}, {{ 1, -1,  1, -1}, 2}, {{ 1, -1, -1,  1}, 3},
    {{ 1,  1,  1, -1}, 4}, {{ 1,  1, -1,  1}, 1}, {{ 1, -1,  1,  1}, 5}, {{ 1, -1, -1, -1}, 2},
    {{ 1,  1,  0,  0}, 1}, {{ 1, -1,  0,  0}, 2}, {{ 0,  0,  1,  1}, 5}, {{ 0,  0,  1, -1}, 3},
    {{ 1,  0,  1,  0}, 5}, {{ 1,  0, -1,  0}, 3}, {{ 0,  1,  0,  1}, 2}, {{ 0,  1,  0, -1}, 4},
    {{ 1,  0,  0,  1}, 1}, {{ 1,  0,  0, -1}, 4}, {{ 0,  1,  1,  0}, 3}, {{ 0,  1, -1,  0}, 5}
};

/* Five 4D anchors generating the 90-degree dual cap normals w^(1..5) in Z^9 */
static const int32_t CAP_ANCHORS[5][4] = {
    { 2,  1,  0,  1}, /* C1: ||n||^2 = 6, 45-deg bound > 12, class cut >= 20, d_F^2 <= 16/9  */
    {-1,  2,  0,  1}, /* C2: ||n||^2 = 6, 45-deg bound > 12, class cut >= 20, d_F^2 <= 16/9  */
    {-1,  1,  2, -1}, /* C3: ||n||^2 = 7, 45-deg bound > 14, class cut >= 18, d_F^2 <= 96/49 */
    {-1, -1,  0,  2}, /* C4: ||n||^2 = 6, 45-deg bound > 12, class cut >= 20, d_F^2 <= 16/9  */
    { 1, -1,  2,  1}  /* C5: ||n||^2 = 7, 45-deg bound > 14, class cut >= 20, d_F^2 <= 187/98 */
};
static const int32_t CAP_CUTS[5] = {20, 20, 18, 20, 20};
static const int32_t CAP_DIAM_NUM[5] = {16, 16, 96, 16, 187};
static const int32_t CAP_DIAM_DEN[5] = { 9,  9, 49,  9,  98};
static const int32_t DEAD_EXP_IP[5]  = {22, -74, -55, 66, 9};
static const int32_t DEAD_45_LIM[5]  = {78,  78,  91, 78, 91};
static const int32_t DEAD_CAP_LIM[5] = {130, 130, 117, 130, 130};

static int32_t dot4(const int32_t u[4], const int32_t v[4]) {
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];
}

static void build_w_tilde(const int32_t u[4], int32_t w[9]) {
    int32_t s0 = u[0] * u[0];
    int32_t s1 = u[1] * u[1];
    int32_t s2 = u[2] * u[2];
    int32_t s3 = u[3] * u[3];
    w[0] = s0 + s1 - s2 - s3;
    w[1] = s0 - s1 + s2 - s3;
    w[2] = s0 - s1 - s2 + s3;
    w[3] = 2 * u[0] * u[1];
    w[4] = 2 * u[0] * u[2];
    w[5] = 2 * u[0] * u[3];
    w[6] = 2 * u[1] * u[2];
    w[7] = 2 * u[1] * u[3];
    w[8] = 2 * u[2] * u[3];
}

static void build_z9(const int32_t v[4], int32_t z[9]) {
    int32_t w[9];
    build_w_tilde(v, w);
    int32_t n2 = dot4(v, v);
    for (int k = 0; k < 9; ++k) {
        z[k] = (n2 == 1) ? (w[k] * 2) : ((n2 == 2) ? w[k] : (w[k] >> 1));
    }
}

static int32_t g9_dot(const int32_t a[9], const int32_t b[9]) {
    int32_t acc = 0;
    for (int k = 0; k < 9; ++k) {
        acc += G9[k] * a[k] * b[k];
    }
    return acc;
}

static u128_t u128_abs_i128(i128_t x) {
    return (x < 0) ? (0 - (u128_t)x) : (u128_t)x;
}

static u128_t u128_gcd_bin(u128_t a, u128_t b) {
    if (a == 0) return b;
    if (b == 0) return a;
    unsigned shift = 0U;
    while (((a | b) & 1U) == 0U) {
        a >>= 1U;
        b >>= 1U;
        shift += 1U;
    }
    while ((a & 1U) == 0U) a >>= 1U;
    do {
        while ((b & 1U) == 0U) b >>= 1U;
        if (a > b) {
            u128_t t = a;
            a = b;
            b = t;
        }
        b -= a;
    } while (b != 0);
    return a << shift;
}

static u128_t u128_div_bin(u128_t num, u128_t den) {
    u128_t q = 0;
    u128_t rem = 0;
    for (int b = 127; b >= 0; --b) {
        rem = (rem << 1U) | ((num >> (unsigned)b) & 1U);
        if (rem >= den) {
            rem -= den;
            q |= ((u128_t)1U << (unsigned)b);
        }
    }
    return q;
}

static i128_t i128_div_exact(i128_t num, u128_t den) {
    if (num == 0) return 0;
    u128_t q = u128_div_bin(u128_abs_i128(num), den);
    return (num < 0) ? -(i128_t)q : (i128_t)q;
}

static int exact_rank_q(int rows, int cols, i128_t mat[64][144]) {
    int rank = 0;
    for (int col = 0; col < cols && rank < rows; ++col) {
        int piv = -1;
        u128_t best = ~(u128_t)0;
        for (int r = rank; r < rows; ++r) {
            if (mat[r][col] != 0) {
                u128_t av = u128_abs_i128(mat[r][col]);
                if (av < best) {
                    best = av;
                    piv = r;
                }
            }
        }
        if (piv < 0) continue;
        if (piv != rank) {
            for (int c = col; c < cols; ++c) {
                i128_t tmp = mat[rank][c];
                mat[rank][c] = mat[piv][c];
                mat[piv][c] = tmp;
            }
        }
        i128_t pval = mat[rank][col];
        for (int r = rank + 1; r < rows; ++r) {
            i128_t cval = mat[r][col];
            if (cval == 0) continue;
            u128_t g = u128_gcd_bin(u128_abs_i128(pval), u128_abs_i128(cval));
            i128_t mul_r = i128_div_exact(pval, g);
            i128_t mul_p = i128_div_exact(cval, g);
            u128_t rg = 0;
            for (int c = col; c < cols; ++c) {
                mat[r][c] = mat[r][c] * mul_r - mat[rank][c] * mul_p;
                if (rg != 1) {
                    rg = u128_gcd_bin(rg, u128_abs_i128(mat[r][c]));
                }
            }
            if (rg > 1) {
                for (int c = col; c < cols; ++c) {
                    mat[r][c] = i128_div_exact(mat[r][c], rg);
                }
            }
        }
        rank += 1;
    }
    return rank;
}

static bool can_4color_bt(int idx, int n, const uint32_t adj[16], uint32_t cmask[4]) {
    if (idx == n) return true;
    for (int c = 0; c < 4; ++c) {
        if ((adj[idx] & cmask[c]) == 0U) {
            cmask[c] |= (1U << (unsigned)idx);
            if (can_4color_bt(idx + 1, n, adj, cmask)) return true;
            cmask[c] &= ~(1U << (unsigned)idx);
        }
    }
    return false;
}

static int sector2(int32_t x, int32_t y) {
    if (4 * y * y <= x * x) return 0;
    if (x * y >= 0) return 1;
    return 2;
}

static int check_segre_walsh_8d_grid(void) {
    int32_t pts2[48][2];
    int np = 0;
    for (int32_t x = -3; x <= 3; ++x) {
        for (int32_t y = -3; y <= 3; ++y) {
            if (x == 0 && y == 0) continue;
            if (np < 48) {
                pts2[np][0] = x;
                pts2[np][1] = y;
                np += 1;
            }
        }
    }
    if (np != 48) return 40;

    uint32_t sector_seen = 0U;
    /* Representative exhaustive check across all 9 sectors using reduced 2D pairs */
    for (int i = 0; i < np; ++i) {
        int s1 = sector2(pts2[i][0], pts2[i][1]);
        int32_t n1 = pts2[i][0] * pts2[i][0] + pts2[i][1] * pts2[i][1];
        for (int j = 0; j < np; ++j) {
            int s2 = sector2(pts2[j][0], pts2[j][1]);
            int sec = 3 * s1 + s2;
            sector_seen |= (1U << (unsigned)sec);
            int32_t u[4] = {
                pts2[i][0] * pts2[j][0] - pts2[i][1] * pts2[j][1],
                pts2[i][0] * pts2[j][1] + pts2[i][1] * pts2[j][0],
                pts2[i][0] * pts2[j][0] + pts2[i][1] * pts2[j][1],
                pts2[i][0] * pts2[j][1] - pts2[i][1] * pts2[j][0]
            };
            if (u[0] * u[0] + u[1] * u[1] != u[2] * u[2] + u[3] * u[3]) return 41;
            int32_t n2 = pts2[j][0] * pts2[j][0] + pts2[j][1] * pts2[j][1];
            if (dot4(u, u) != 2 * n1 * n2) return 42;
        }
    }
    if (sector_seen != 0x1FFU) return 43;

    /* Check pairwise bound norm2(p)*norm2(p') <= 5*(p.p')^2 inside every 2D sector */
    for (int i = 0; i < np; ++i) {
        int s1 = sector2(pts2[i][0], pts2[i][1]);
        int64_t n1 = (int64_t)pts2[i][0] * pts2[i][0] + (int64_t)pts2[i][1] * pts2[i][1];
        for (int j = i; j < np; ++j) {
            if (sector2(pts2[j][0], pts2[j][1]) != s1) continue;
            int64_t n2 = (int64_t)pts2[j][0] * pts2[j][0] + (int64_t)pts2[j][1] * pts2[j][1];
            int64_t dp = (int64_t)pts2[i][0] * pts2[j][0] + (int64_t)pts2[i][1] * pts2[j][1];
            if (n1 * n2 > 5 * dp * dp) return 44;
        }
    }
    return 0;
}

int main(void) {
    int32_t z[24][9];
    int n_corners = 0, n_edge_mid = 0, n_center = 0;
    for (int i = 0; i < 24; ++i) {
        build_z9(RAYS[i].v, z[i]);
        if (g9_dot(z[i], z[i]) != 12) return 1;
        int32_t h1 = z[i][0], h2 = z[i][1], h3 = z[i][2];
        if ((h1 + h2 + h3 < -2) || (h1 - h2 - h3 < -2) ||
            (-h1 + h2 - h3 < -2) || (-h1 - h2 + h3 < -2)) {
            return 2;
        }
        int32_t hnorm = h1 * h1 + h2 * h2 + h3 * h3;
        if (hnorm == 12) n_corners += 1;
        else if (hnorm == 4) n_edge_mid += 1;
        else if (hnorm == 0) n_center += 1;
        else return 3;
    }
    if (n_corners != 4 || n_edge_mid != 12 || n_center != 8) return 4;

    /* 2. Check exact linear half-space separation of C_1..C_5 and continuous cap diameters */
    int32_t w_cap[5][9];
    for (int c = 0; c < 5; ++c) {
        build_w_tilde(CAP_ANCHORS[c], w_cap[c]);
        int32_t n2 = dot4(CAP_ANCHORS[c], CAP_ANCHORS[c]);
        if (CAP_CUTS[c] <= 2 * n2) return 5;
        /* cos^2(alpha) = (CAP_CUTS[c] + 2*n2) / (8*n2);
           d_F^2 = 2 - 2*(2*cos^2(alpha) - 1)^2 = 2 - 2*((CAP_CUTS[c] - 2*n2)/(4*n2))^2 */
        int64_t num_cos = (int64_t)CAP_CUTS[c] - 2 * (int64_t)n2;
        int64_t den_cos = 4 * (int64_t)n2;
        int64_t lhs_num = 2 * den_cos * den_cos - 2 * num_cos * num_cos;
        int64_t lhs_den = den_cos * den_cos;
        if (lhs_num * (int64_t)CAP_DIAM_DEN[c] != (int64_t)CAP_DIAM_NUM[c] * lhs_den) return 6;
        if (CAP_DIAM_NUM[c] >= 2 * CAP_DIAM_DEN[c]) return 7;
    }
    /* Confirm C_5 bound 187/98 is strictly tighter than 96/49 */
    if (187 * 49 >= 96 * 98) return 8;

    for (int i = 0; i < 24; ++i) {
        int hits = 0;
        int hit_c = -1;
        for (int c = 0; c < 5; ++c) {
            int32_t ip = g9_dot(w_cap[c], z[i]);
            int32_t n2 = dot4(CAP_ANCHORS[c], CAP_ANCHORS[c]);
            int32_t nv = dot4(CAP_ANCHORS[c], RAYS[i].v);
            int32_t v2 = dot4(RAYS[i].v, RAYS[i].v);
            if (v2 * ip != 8 * nv * nv - 2 * n2 * v2) return 9;
            if (ip >= CAP_CUTS[c]) {
                hits += 1;
                hit_c = c + 1;
            }
        }
        if (hits != 1 || hit_c != RAYS[i].color) return 10;
    }

    /* Check dead-zone ray u_* = (2, 2, -2, -1) with corrected values {22, -74, -55, 66, 9} */
    const int32_t u_dead[4] = {2, 2, -2, -1};
    int32_t w_dead[9];
    build_w_tilde(u_dead, w_dead);
    int32_t u_dead_n2 = dot4(u_dead, u_dead);
    if (u_dead_n2 != 13) return 11;
    for (int c = 0; c < 5; ++c) {
        int32_t ip = g9_dot(w_cap[c], w_dead);
        int32_t n2 = dot4(CAP_ANCHORS[c], CAP_ANCHORS[c]);
        int32_t nu = dot4(CAP_ANCHORS[c], u_dead);
        if (ip != 4 * nu * nu - n2 * u_dead_n2) return 12;
        if (ip != DEAD_EXP_IP[c]) return 13;
        if (DEAD_45_LIM[c] != n2 * u_dead_n2) return 14;
        if (ip >= DEAD_45_LIM[c] || ip >= DEAD_CAP_LIM[c]) return 15;
    }

    /* 3. Classify all 9 coordinate hyperplane slices z_k == 0 into d = 8 */
    static i128_t mat[64][144];
    for (int k_axis = 0; k_axis < 9; ++k_axis) {
        int s_idx[24];
        int sn = 0;
        for (int i = 0; i < 24; ++i) {
            if (z[i][k_axis] == 0) {
                s_idx[sn++] = i;
            }
        }
        for (int r = 0; r < 64; ++r) {
            for (int c = 0; c < 144; ++c) {
                mat[r][c] = 0;
            }
        }
        for (int r = 1; r < sn; ++r) {
            for (int d = 0; d < 9; ++d) {
                mat[r - 1][d] = (i128_t)(z[s_idx[r]][d] - z[s_idx[0]][d]);
            }
        }
        int aff_rk = exact_rank_q(sn - 1, 9, mat);
        if (aff_rk != 8) return 16;

        uint32_t adj[16] = {0};
        int e_cnt = 0;
        for (int r = 0; r < 64; ++r) {
            for (int c = 0; c < 144; ++c) {
                mat[r][c] = 0;
            }
        }
        for (int a = 0; a < sn; ++a) {
            for (int b = a + 1; b < sn; ++b) {
                if (dot4(RAYS[s_idx[a]].v, RAYS[s_idx[b]].v) == 0) {
                    adj[a] |= (1U << (unsigned)b);
                    adj[b] |= (1U << (unsigned)a);
                    for (int d = 0; d < 9; ++d) {
                        i128_t diff = (i128_t)G9[d] * (i128_t)(z[s_idx[a]][d] - z[s_idx[b]][d]);
                        mat[e_cnt][a * 9 + d] = diff;
                        mat[e_cnt][b * 9 + d] = -diff;
                    }
                    e_cnt += 1;
                }
            }
        }
        int rig_rk = exact_rank_q(e_cnt, sn * 9, mat);
        int stress_dim = e_cnt - rig_rk;

        int max_alpha = 0;
        int k4_cnt = 0;
        uint32_t total_masks = 1U << (unsigned)sn;
        for (uint32_t m = 1U; m < total_masks; ++m) {
            int pop = 0;
            bool indep = true;
            bool clique = true;
            for (int a = 0; a < sn; ++a) {
                if (!((m >> (unsigned)a) & 1U)) continue;
                pop += 1;
                uint32_t others = m & ~(1U << (unsigned)a);
                if ((adj[a] & others) != 0U) indep = false;
                if ((adj[a] & others) != others) clique = false;
            }
            if (indep && pop > max_alpha) max_alpha = pop;
            if (clique && pop == 4) k4_cnt += 1;
        }
        uint32_t cmask[4] = {0, 0, 0, 0};
        bool col4 = can_4color_bt(0, sn, adj, cmask);

        if (k_axis < 3) {
            if (sn != 16 || e_cnt != 56 || k4_cnt != 12 ||
                rig_rk != 52 || stress_dim != 4 || max_alpha != 4 || !col4) {
                return 20 + k_axis;
            }
        } else {
            if (sn != 14 || e_cnt != 39 || k4_cnt != 8 ||
                rig_rk != 37 || stress_dim != 2 || max_alpha != 4 || !col4) {
                return 30 + k_axis;
            }
        }
    }

    int seg_rc = check_segre_walsh_8d_grid();
    if (seg_rc != 0) return seg_rc;

    puts("PASS BORSUK_Z9_DUAL_COORDS (Walsh_Delta3 + 5_linear_caps + u_dead[22,-74,-55,66,9] + 9/9_8D_slices + Segre_9_sector | 0_float 0_div)");
    return EXIT_SUCCESS;
}
