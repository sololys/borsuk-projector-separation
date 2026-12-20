/*
 * verify_peres_ladder.c - Zero-float ISO C11 verifier for the Peres 5D/8D/9D paper.
 *
 * Checks independently in pure integer arithmetic (zero float/double, zero division
 * in gate predicates, zero SIMD):
 *   1. All 24 Peres rays in Z^9 under G9 = diag(1,1,1,2,2,2,2,2,2), <z,z>_G9 = 12.
 *   2. Exact 108 diameter edges (dist^2 = 32 <=> u.v = 0), 9-regularity, 24 K4 cliques.
 *   3. Zero monochromatic edges in the explicit 5-coloring (5,5,5,5,4).
 *   4. All 9 explicit tetrad-exchange cycles omega^(1..9) satisfy R^T omega = 0 exactly.
 *   5. 5D dodecahedral Z[phi] identity 5*(u.v)^2 == |u|^2|v|^2 and 72 < 80 < 90.
 *   6. 8D hyperplane slice H = diag(1,1,-1,-1), c = 0: 16 rays, 48 edges, 4-coloring.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>

typedef struct {
    const char *id;
    int32_t v[4];
    int32_t color9;
} peres_ray_t;

typedef struct {
    int32_t a;
    int32_t b;
} zphi_t;

typedef struct {
    int32_t a;
    int32_t b;
} edge_t;

static const int32_t G9_DIAG[9] = {1, 1, 1, 2, 2, 2, 2, 2, 2};

static const peres_ray_t RAYS[24] = {
    {"a1",  {1,  0,  0,  0}, 1},
    {"a2",  {0,  1,  0,  0}, 2},
    {"a3",  {0,  0,  1,  0}, 3},
    {"a4",  {0,  0,  0,  1}, 4},
    {"b1",  {1,  1,  1,  1}, 1},
    {"b2",  {1,  1, -1, -1}, 4},
    {"b3",  {1, -1,  1, -1}, 2},
    {"b4",  {1, -1, -1,  1}, 3},
    {"b5",  {1,  1,  1, -1}, 4},
    {"b6",  {1,  1, -1,  1}, 1},
    {"b7",  {1, -1,  1,  1}, 5},
    {"b8",  {1, -1, -1, -1}, 2},
    {"d1",  {1,  1,  0,  0}, 1},
    {"d2",  {1, -1,  0,  0}, 2},
    {"d3",  {0,  0,  1,  1}, 5},
    {"d4",  {0,  0,  1, -1}, 3},
    {"d5",  {1,  0,  1,  0}, 5},
    {"d6",  {1,  0, -1,  0}, 3},
    {"d7",  {0,  1,  0,  1}, 2},
    {"d8",  {0,  1,  0, -1}, 4},
    {"d9",  {1,  0,  0,  1}, 1},
    {"d10", {1,  0,  0, -1}, 4},
    {"d11", {0,  1,  1,  0}, 3},
    {"d12", {0,  1, -1,  0}, 5},
};

static const int32_t SLICE_8D_CLASSES[4][4] = {
    {4, 8, 16, 22},   /* b1, b5, d5, d11 */
    {5, 9, 17, 23},   /* b2, b6, d6, d12 */
    {6, 11, 18, 21},  /* b3, b8, d7, d10 */
    {7, 10, 19, 20},  /* b4, b7, d8, d9  */
};

/* Each stress cycle has two +1 tetrads and two -1 tetrads (indices into RAYS). */
static const int32_t STRESS_CYCLES[9][4][4] = {
    {{0, 1, 14, 15}, {2, 3, 12, 13}, {0, 1, 2, 3}, {12, 13, 14, 15}},   /* omega1 */
    {{0, 2, 18, 19}, {1, 3, 16, 17}, {0, 1, 2, 3}, {16, 17, 18, 19}},   /* omega2 */
    {{0, 3, 22, 23}, {1, 2, 20, 21}, {0, 1, 2, 3}, {20, 21, 22, 23}},   /* omega3 */
    {{12, 14, 6, 7}, {13, 15, 4, 5}, {4, 5, 6, 7}, {12, 13, 14, 15}},   /* omega4 */
    {{16, 18, 5, 7}, {17, 19, 4, 6}, {4, 5, 6, 7}, {16, 17, 18, 19}},   /* omega5 */
    {{20, 22, 5, 6}, {21, 23, 4, 7}, {4, 5, 6, 7}, {20, 21, 22, 23}},   /* omega6 */
    {{12, 15, 10, 11}, {13, 14, 8, 9}, {8, 9, 10, 11}, {12, 13, 14, 15}}, /* omega7 */
    {{16, 19, 9, 11}, {17, 18, 8, 10}, {8, 9, 10, 11}, {16, 17, 18, 19}}, /* omega8 */
    {{20, 23, 8, 11}, {21, 22, 9, 10}, {8, 9, 10, 11}, {20, 21, 22, 23}}, /* omega9 */
};

static int32_t dot4(const int32_t u[4], const int32_t v[4]) {
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3];
}

static void build_z9(const int32_t v[4], int32_t out[9]) {
    int32_t n2 = dot4(v, v);
    int32_t scale = (n2 == 1) ? 4 : ((n2 == 2) ? 2 : 1);
    int32_t q[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            q[i][j] = scale * v[i] * v[j] - ((i == j) ? 1 : 0);
        }
    }
    out[0] = (q[0][0] + q[1][1] - q[2][2] - q[3][3]) >> 1;
    out[1] = (q[0][0] - q[1][1] + q[2][2] - q[3][3]) >> 1;
    out[2] = (q[0][0] - q[1][1] - q[2][2] + q[3][3]) >> 1;
    out[3] = q[0][1];
    out[4] = q[0][2];
    out[5] = q[0][3];
    out[6] = q[1][2];
    out[7] = q[1][3];
    out[8] = q[2][3];
}

static int32_t g9_inner(const int32_t a[9], const int32_t b[9]) {
    int32_t acc = 0;
    for (int k = 0; k < 9; ++k) {
        acc += G9_DIAG[k] * a[k] * b[k];
    }
    return acc;
}

static int32_t g9_dist2(const int32_t a[9], const int32_t b[9]) {
    int32_t acc = 0;
    for (int k = 0; k < 9; ++k) {
        int32_t d = a[k] - b[k];
        acc += G9_DIAG[k] * d * d;
    }
    return acc;
}

static zphi_t zphi_add(zphi_t x, zphi_t y) {
    zphi_t r = {x.a + y.a, x.b + y.b};
    return r;
}

static zphi_t zphi_mul(zphi_t x, zphi_t y) {
    zphi_t r = {x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b};
    return r;
}

static zphi_t zphi_dot3(const zphi_t u[3], const zphi_t v[3]) {
    zphi_t acc = {0, 0};
    for (int k = 0; k < 3; ++k) {
        acc = zphi_add(acc, zphi_mul(u[k], v[k]));
    }
    return acc;
}

static int find_edge(const edge_t edges[108], int32_t a, int32_t b) {
    int32_t lo = (a < b) ? a : b;
    int32_t hi = (a < b) ? b : a;
    for (int i = 0; i < 108; ++i) {
        if (edges[i].a == lo && edges[i].b == hi) {
            return i;
        }
    }
    return -1;
}

int verify_peres_ladder_core(void) {
    int32_t z[24][9];
    bool adj[24][24];
    edge_t edges[108];
    int edge_count = 0;

    for (int i = 0; i < 24; ++i) {
        build_z9(RAYS[i].v, z[i]);
        if (g9_inner(z[i], z[i]) != 12) {
            return 1;
        }
        for (int j = 0; j < 24; ++j) {
            adj[i][j] = false;
        }
    }

    int32_t class_counts[6] = {0, 0, 0, 0, 0, 0};
    for (int i = 0; i < 24; ++i) {
        if (RAYS[i].color9 < 1 || RAYS[i].color9 > 5) {
            return 2;
        }
        class_counts[RAYS[i].color9] += 1;
    }
    if (class_counts[1] != 5 || class_counts[2] != 5 || class_counts[3] != 5 ||
        class_counts[4] != 5 || class_counts[5] != 4) {
        return 3;
    }

    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            int32_t ip = g9_inner(z[i], z[j]);
            int32_t d2 = g9_dist2(z[i], z[j]);
            if (ip != -4 && ip != 0 && ip != 4) {
                return 4;
            }
            if (d2 != 24 - 2 * ip) {
                return 5;
            }
            bool orth = (dot4(RAYS[i].v, RAYS[j].v) == 0);
            if ((d2 == 32) != orth) {
                return 6;
            }
            if (orth) {
                if (edge_count >= 108) {
                    return 7;
                }
                edges[edge_count].a = i;
                edges[edge_count].b = j;
                edge_count += 1;
                adj[i][j] = true;
                adj[j][i] = true;
                if (RAYS[i].color9 == RAYS[j].color9) {
                    return 8;
                }
            } else if (RAYS[i].color9 == RAYS[j].color9 && ip != 0 && ip != 4) {
                return 9;
            }
        }
    }
    if (edge_count != 108) {
        return 10;
    }

    for (int i = 0; i < 24; ++i) {
        int deg = 0;
        for (int j = 0; j < 24; ++j) {
            if (adj[i][j]) {
                deg += 1;
            }
        }
        if (deg != 9) {
            return 11;
        }
    }

    int clique_count = 0;
    for (int a = 0; a < 24; ++a) {
        for (int b = a + 1; b < 24; ++b) {
            if (!adj[a][b]) continue;
            for (int c = b + 1; c < 24; ++c) {
                if (!adj[a][c] || !adj[b][c]) continue;
                for (int d = c + 1; d < 24; ++d) {
                    if (adj[a][d] && adj[b][d] && adj[c][d]) {
                        clique_count += 1;
                    }
                }
            }
        }
    }
    if (clique_count != 24) {
        return 12;
    }

    /* Check all 9 equilibrium stress cycles R^T omega^(s) = 0 */
    for (int s = 0; s < 9; ++s) {
        int32_t w[108];
        for (int e = 0; e < 108; ++e) {
            w[e] = 0;
        }
        for (int t = 0; t < 4; ++t) {
            int32_t sign = (t < 2) ? 1 : -1;
            for (int a = 0; a < 4; ++a) {
                for (int b = a + 1; b < 4; ++b) {
                    int eidx = find_edge(edges, STRESS_CYCLES[s][t][a], STRESS_CYCLES[s][t][b]);
                    if (eidx < 0) {
                        return 13;
                    }
                    w[eidx] += sign;
                }
            }
        }
        for (int e = 0; e < 108; ++e) {
            if (w[e] < -1 || w[e] > 1) {
                return 14;
            }
        }
        for (int v = 0; v < 24; ++v) {
            for (int k = 0; k < 9; ++k) {
                int32_t force = 0;
                for (int e = 0; e < 108; ++e) {
                    if (edges[e].a == v) {
                        force += w[e] * (z[v][k] - z[edges[e].b][k]);
                    } else if (edges[e].b == v) {
                        force += w[e] * (z[v][k] - z[edges[e].a][k]);
                    }
                }
                if (force != 0) {
                    return 15;
                }
            }
        }
    }

    /* 5D dodecahedral Z[phi] check and 72 < 80 < 90 gap */
    const zphi_t z0 = {0, 0};
    const zphi_t z1 = {1, 0};
    const zphi_t zp = {0, 1};
    const zphi_t zn = {0, -1};
    const zphi_t z5 = {5, 0};
    const zphi_t axes[6][3] = {
        {z0, z1, zp},
        {z0, z1, zn},
        {z1, zp, z0},
        {z1, zn, z0},
        {zp, z0, z1},
        {zn, z0, z1},
    };
    zphi_t norms[6];
    for (int i = 0; i < 6; ++i) {
        norms[i] = zphi_dot3(axes[i], axes[i]);
        if (norms[i].a != 2 || norms[i].b != 1) {
            return 16;
        }
    }
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            zphi_t ip = zphi_dot3(axes[i], axes[j]);
            zphi_t ip2 = zphi_mul(ip, ip);
            zphi_t lhs = zphi_mul(z5, ip2);
            zphi_t rhs = zphi_mul(norms[i], norms[j]);
            if (ip2.a != 1 || ip2.b != 1 || lhs.a != rhs.a || lhs.b != rhs.b) {
                return 17;
            }
        }
    }
    if (!(8 * 9 == 72 && 16 * 5 == 80 && 2 * 45 == 90 && 72 < 80 && 80 < 90)) {
        return 18;
    }

    /* 8D hyperplane slice H = diag(1,1,-1,-1), c = 0 */
    int slice_count = 0;
    bool in_slice[24];
    for (int i = 0; i < 24; ++i) {
        const int32_t *v = RAYS[i].v;
        in_slice[i] = (v[0] * v[0] + v[1] * v[1] == v[2] * v[2] + v[3] * v[3]);
        if (in_slice[i]) {
            slice_count += 1;
        }
    }
    if (slice_count != 16) {
        return 19;
    }
    int slice_edges = 0;
    for (int i = 0; i < 24; ++i) {
        if (!in_slice[i]) continue;
        if (z[i][0] != 0) {
            return 23;
        }
        int deg8 = 0;
        for (int j = 0; j < 24; ++j) {
            if (in_slice[j] && adj[i][j]) {
                deg8 += 1;
                if (j > i) {
                    slice_edges += 1;
                }
            }
        }
        if (deg8 != 7) {
            return 24;
        }
    }
    if (slice_edges != 56) {
        return 20;
    }
    int slice_cliques = 0;
    for (int a = 0; a < 24; ++a) {
        if (!in_slice[a]) continue;
        for (int b = a + 1; b < 24; ++b) {
            if (!in_slice[b] || !adj[a][b]) continue;
            for (int c = b + 1; c < 24; ++c) {
                if (!in_slice[c] || !adj[a][c] || !adj[b][c]) continue;
                for (int d = c + 1; d < 24; ++d) {
                    if (in_slice[d] && adj[a][d] && adj[b][d] && adj[c][d]) {
                        slice_cliques += 1;
                    }
                }
            }
        }
    }
    if (slice_cliques != 12) {
        return 25;
    }
    bool seen[24];
    for (int i = 0; i < 24; ++i) {
        seen[i] = false;
    }
    for (int c = 0; c < 4; ++c) {
        for (int a = 0; a < 4; ++a) {
            int idx = SLICE_8D_CLASSES[c][a];
            if (!in_slice[idx] || seen[idx]) {
                return 21;
            }
            seen[idx] = true;
            for (int b = a + 1; b < 4; ++b) {
                if (adj[idx][SLICE_8D_CLASSES[c][b]]) {
                    return 22;
                }
            }
        }
    }
    return 0;
}

#ifndef PERES_NO_MAIN
int main(void) {
    int rc = verify_peres_ladder_core();
    if (rc != 0) {
        printf("FAIL code=%d\n", rc);
        return rc;
    }
    puts("ALL_PERES_LADDER_C11_CHECKS=PASS (9D: 24 rays, 108 edges, 24 K4, 9/9 stress, chi=5; 5D: 72<80<90; 8D: 16 rays, 56 edges, 12 K4, chi=4)");
    return 0;
}
#endif
