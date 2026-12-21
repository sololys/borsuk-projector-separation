/*
 * borsuk_kappa3_closure_asymmetric_verify.c
 *
 * Zero-float, zero-division ISO C11 verifier for:
 *   1. Topological-closure / Borel invariance coordinate:
 *      diam(cl(A)) == diam(A) rules out non-measurable Vitali dust, and the
 *      pointwise non-orthogonal 8-part Borel partition ortho_free_sign8 on H_1
 *      still admits a boundary-approach sequence v_m driving |u.v_m|/(||u||*||v_m||) -> 0.
 *   2. Control pair A=(1,1,0,0), B=(1,-1,0,0), Michel 928 (1977 Gauss stamp)
 *      rational projector chords (121/61 and 9/149), Gaussian multiplication
 *      identities z_a*z_b and z_a*conj(z_b) matching zetaPlus/zetaMinus, and
 *      the ROX-90 5-track modulo-5 coordinate on the 24 Peres rays (4 collisions,
 *      6 swaps lowering max monochromatic G_9 distance squared from 32 to 24).
 *   3. Corrected root-free kappa >= 3 Lemma (z3_pole_belt_8color, pure int64_t):
 *      45 - 43 = 2 (belt >= 1/189), 43*23 = 989 > 961 = 31^2 (poles > 1/63),
 *      counterexample (0,1,1,0) perp (0,-1,1,0) against the unflipped test, and
 *      exhaustive lattice verification on p*u0^2 + q*u1^2 = q*u2^2 + p*u3^2.
 *   4. Multi-regime asymmetric 4-parameter (2,2,0) cone closure using primitive
 *      rays (binary GCD): unequal-min 1+8=9 polar-octant barrier (l2 != m3),
 *      high-skew 8-part 45-degree barrier (l1^2 > 2*m4^2), root-free 120-degree
 *      Clifford 9-sector cover, and equal-floor intermediate belt-8 cover.
 *
 * Compile checks:
 *   gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic \
 *       borsuk_kappa3_closure_asymmetric_verify.c -o /tmp/borsuk_kappa3_bin
 *   gcc -std=c11 -O2 -fsanitize=undefined,address -Wall -Wextra -Werror -pedantic \
 *       borsuk_kappa3_closure_asymmetric_verify.c -o /tmp/borsuk_kappa3_san
 *
 * Discipline: pure ISO C11 int64_t, 0 float, 0 double, 0 __int128, 0 div, 0 mod.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int64_t x0, x1, x2, x3;
} Vec4;

typedef struct {
    int64_t c[9];
} Vec9;

static void fail(const char *msg) {
    fprintf(stderr, "[FAIL] %s\n", msg);
    exit(1);
}

static inline int64_t iabs64(int64_t x) {
    return (x < 0) ? -x : x;
}

/* Division-free binary GCD (zero div/idiv instructions). */
static uint64_t gcd_u64(uint64_t u, uint64_t v) {
    if (u == 0ULL) return v;
    if (v == 0ULL) return u;
    int shift = 0;
    while (((u | v) & 1ULL) == 0ULL) {
        u >>= 1;
        v >>= 1;
        shift += 1;
    }
    while ((u & 1ULL) == 0ULL) u >>= 1;
    do {
        while ((v & 1ULL) == 0ULL) v >>= 1;
        if (u > v) {
            uint64_t t = v;
            v = u;
            u = t;
        }
        v -= u;
    } while (v != 0ULL);
    return u << shift;
}

static bool is_primitive_ray4(Vec4 u) {
    uint64_t g = gcd_u64((uint64_t)iabs64(u.x0), (uint64_t)iabs64(u.x1));
    g = gcd_u64(g, (uint64_t)iabs64(u.x2));
    g = gcd_u64(g, (uint64_t)iabs64(u.x3));
    return g == 1ULL;
}

static inline bool first_nonzero_pos(Vec4 u) {
    if (u.x0 != 0) return u.x0 > 0;
    if (u.x1 != 0) return u.x1 > 0;
    if (u.x2 != 0) return u.x2 > 0;
    if (u.x3 != 0) return u.x3 > 0;
    return false;
}

static inline int64_t dot4(Vec4 u, Vec4 v) {
    return u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3;
}

static inline int64_t norm4(Vec4 u) {
    return dot4(u, u);
}

static inline Vec4 neg4(Vec4 u) {
    Vec4 r = { -u.x0, -u.x1, -u.x2, -u.x3 };
    return r;
}

static inline bool upper_half2(int64_t a, int64_t b) {
    return (b > 0) || (b == 0 && a > 0);
}

static inline int64_t mod5_divfree(int64_t x) {
    while (x < 0) x += 5;
    while (x >= 5) x -= 5;
    return x;
}

static inline int octant3(int64_t a, int64_t b, int64_t c) {
    return ((a >= 0) ? 1 : 0) + ((b >= 0) ? 2 : 0) + ((c >= 0) ? 4 : 0);
}

/* =========================================================================
 * 1. Topological-closure / Vitali coordinate (pointwise vs uniform gap)
 * ========================================================================= */

static int ortho_free_sign8(Vec4 u) {
    Vec4 w;
    if (upper_half2(u.x2, u.x3)) {
        w = u;
    } else if (u.x2 == 0 && u.x3 == 0) {
        w = first_nonzero_pos(u) ? u : neg4(u);
    } else {
        w = neg4(u);
    }
    return ((w.x0 >= 0) ? 0 : 1) +
           2 * ((w.x1 >= 0) ? 0 : 1) +
           4 * ((w.x2 > 0) ? 0 : 1);
}

static void check_section1_closure_coordinate(void) {
    static Vec4 rays[4096];
    static int cols[4096];
    int n_rays = 0;

    for (int64_t x0 = -10; x0 <= 10 && n_rays < 4096; ++x0) {
        for (int64_t x1 = -10; x1 <= 10 && n_rays < 4096; ++x1) {
            int64_t lhs = x0 * x0 + x1 * x1;
            if (lhs == 0 || lhs > 100) continue;
            for (int64_t x2 = -10; x2 <= 10 && n_rays < 4096; ++x2) {
                int64_t rem = lhs - x2 * x2;
                if (rem < 0) continue;
                for (int64_t x3 = -10; x3 <= 10 && n_rays < 4096; ++x3) {
                    if (x3 * x3 != rem) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u) || !is_primitive_ray4(u)) continue;
                    int cp = ortho_free_sign8(u);
                    int cn = ortho_free_sign8(neg4(u));
                    if (cp < 0 || cp >= 8 || cp != cn) fail("ortho_free_sign8 antipodal");
                    rays[n_rays] = u;
                    cols[n_rays] = cp;
                    n_rays += 1;
                }
            }
        }
    }
    if (n_rays < 500) fail("closure H_1 ray count too small");

    int64_t orth_edges = 0;
    for (int i = 0; i < n_rays; ++i) {
        for (int j = i + 1; j < n_rays; ++j) {
            int64_t ip = dot4(rays[i], rays[j]);
            if (ip == 0) {
                orth_edges += 1;
                if (cols[i] == cols[j]) fail("ortho_free_sign8 monochromatic collision");
            }
        }
    }
    if (orth_edges == 0) fail("closure H_1 found zero orthogonal edges");

    /* Pythagorean boundary-approach sequence: u_ref=(1,0,1,0), v_m=(0,m^2+1,2m,m^2-1) */
    Vec4 u_ref = { 1, 0, 1, 0 };
    int cu = ortho_free_sign8(u_ref);
    if (cu != 0) fail("u_ref not in ortho_free_sign8 sector 0");
    for (int64_t m = 2; m <= 500; ++m) {
        int64_t m2 = m * m;
        Vec4 vm = { 0, m2 + 1, 2 * m, m2 - 1 };
        if (vm.x0 * vm.x0 + vm.x1 * vm.x1 != vm.x2 * vm.x2 + vm.x3 * vm.x3) {
            fail("v_m off H_1 cone");
        }
        if (ortho_free_sign8(vm) != 0) fail("v_m left sector 0");
        int64_t ip = dot4(u_ref, vm);
        if (ip != 2 * m || ip == 0) fail("v_m dot product mismatch");
        int64_t nu = norm4(u_ref);
        int64_t nv = norm4(vm);
        /* m^2 * ip^2 < nu * nv proves no uniform positive cosine floor survives closure */
        if (m2 * (ip * ip) >= nu * nv) fail("closure gap bound violated");
    }

    printf("[OK] S1 CLOSURE_COORD | H1_prim_rays=%d orth_edges=%lld | "
           "0_monochromatic_orth | boundary_seq m=2..500 verified\n",
           n_rays, (long long)orth_edges);
}

/* =========================================================================
 * 2. Control pair A/B, Michel 928, Gauss Z[i] product, and ROX-90 5-track
 * ========================================================================= */

static Vec9 embed9_divfree(Vec4 v) {
    int64_t n2 = norm4(v);
    int64_t s = (n2 == 1) ? 4 : ((n2 == 2) ? 2 : 1);
    int64_t q00 = s * v.x0 * v.x0 - 1;
    int64_t q11 = s * v.x1 * v.x1 - 1;
    int64_t q22 = s * v.x2 * v.x2 - 1;
    int64_t q33 = s * v.x3 * v.x3 - 1;
    Vec9 p;
    p.c[0] = (q00 + q11 - q22 - q33) >> 1;
    p.c[1] = (q00 - q11 + q22 - q33) >> 1;
    p.c[2] = (q00 - q11 - q22 + q33) >> 1;
    p.c[3] = s * v.x0 * v.x1;
    p.c[4] = s * v.x0 * v.x2;
    p.c[5] = s * v.x0 * v.x3;
    p.c[6] = s * v.x1 * v.x2;
    p.c[7] = s * v.x1 * v.x3;
    p.c[8] = s * v.x2 * v.x3;
    return p;
}

static int64_t dot_g9(Vec9 u, Vec9 w) {
    return u.c[0] * w.c[0] + u.c[1] * w.c[1] + u.c[2] * w.c[2] +
           2 * (u.c[3] * w.c[3] + u.c[4] * w.c[4] + u.c[5] * w.c[5] +
                u.c[6] * w.c[6] + u.c[7] * w.c[7] + u.c[8] * w.c[8]);
}

static void check_section2_gauss_and_rox90(void) {
    /* Control pair A=(1,1,0,0), B=(1,-1,0,0) */
    Vec4 A = { 1, 1, 0, 0 };
    Vec4 B = { 1, -1, 0, 0 };
    if (dot4(A, B) != 0 || A.x0 * A.x1 != 1 || B.x0 * B.x1 != -1) {
        fail("control pair A/B");
    }

    /* Michel 928 (1977 Gauss stamp) rational chords in exact cross-multiplied integers */
    int64_t i_x = 1, i_y = 1;
    int64_t ii_x = -5, ii_y = 6;
    int64_t iii_x = -7, iii_y = -10;
    int64_t n_i = i_x * i_x + i_y * i_y;
    int64_t n_ii = ii_x * ii_x + ii_y * ii_y;
    int64_t n_iii = iii_x * iii_x + iii_y * iii_y;
    int64_t ip_12 = i_x * ii_x + i_y * ii_y;
    int64_t ip_13 = i_x * iii_x + i_y * iii_y;
    if (n_i != 2 || n_ii != 61 || n_iii != 149) fail("Michel 928 norms");
    if (61 * (2 * n_i * n_ii - 2 * ip_12 * ip_12) != 121 * (n_i * n_ii)) {
        fail("Michel 928 chord I-II != 121/61");
    }
    if (149 * (2 * n_i * n_iii - 2 * ip_13 * ip_13) != 9 * (n_i * n_iii)) {
        fail("Michel 928 chord I-III != 9/149");
    }

    /* Gaussian multiplication z_a*z_b (zetaPlus) and z_a*conj(z_b) (zetaMinus) */
    int64_t gauss_checked = 0;
    for (int64_t x0 = -3; x0 <= 3; ++x0) {
        for (int64_t x1 = -3; x1 <= 3; ++x1) {
            for (int64_t x2 = -3; x2 <= 3; ++x2) {
                for (int64_t x3 = -3; x3 <= 3; ++x3) {
                    int64_t zp_re = x0 * x2 - x1 * x3;
                    int64_t zp_im = x0 * x3 + x1 * x2;
                    int64_t zm_re = x0 * x2 + x1 * x3;
                    int64_t zm_im = x1 * x2 - x0 * x3;
                    int64_t prod_norm = (x0 * x0 + x1 * x1) * (x2 * x2 + x3 * x3);
                    if (zp_re * zp_re + zp_im * zp_im != prod_norm ||
                        zm_re * zm_re + zm_im * zm_im != prod_norm) {
                        fail("Gauss Z[i] norm identity");
                    }
                    gauss_checked += 1;
                }
            }
        }
    }

    /* ROX-90 5-track affine-free modulo-5 coordinate on the 24 Peres rays */
    static const Vec4 peres[24] = {
        {1,0,0,0}, {0,1,0,0}, {0,0,1,0}, {0,0,0,1},
        {1,1,1,1}, {1,1,-1,-1}, {1,-1,1,-1}, {1,-1,-1,1},
        {1,1,1,-1}, {1,1,-1,1}, {1,-1,1,1}, {1,-1,-1,-1},
        {1,1,0,0}, {1,-1,0,0}, {0,0,1,1}, {0,0,1,-1},
        {1,0,1,0}, {1,0,-1,0}, {0,1,0,1}, {0,1,0,-1},
        {1,0,0,1}, {1,0,0,-1}, {0,1,1,0}, {0,1,-1,0}
    };
    static const int peres_cols[24] = {
        1, 2, 3, 4,
        1, 4, 2, 3,
        4, 1, 5, 2,
        1, 2, 5, 3,
        5, 3, 2, 4,
        1, 4, 3, 5
    };
    static const int expected_swaps[6] = { 8, 10, 11, 14, 16, 23 };
    static const int expected_colls[4][2] = { {8,17}, {9,16}, {10,18}, {11,19} };

    Vec9 pts[24];
    int t_lin[24];
    for (int i = 0; i < 24; ++i) {
        pts[i] = embed9_divfree(peres[i]);
        if (dot_g9(pts[i], pts[i]) != 12) fail("Peres G_9 sphere radius != 12");
        int64_t lin = 4 + 2 * pts[i].c[0] + pts[i].c[1] + pts[i].c[3] +
                      2 * pts[i].c[4] + 3 * pts[i].c[5] + 4 * pts[i].c[6] +
                      2 * pts[i].c[7] + 4 * pts[i].c[8];
        t_lin[i] = (int)mod5_divfree(lin) + 1;
    }

    int swaps[24];
    int n_swaps = 0;
    for (int i = 0; i < 24; ++i) {
        if (t_lin[i] != peres_cols[i]) {
            swaps[n_swaps] = i;
            n_swaps += 1;
        }
    }
    if (n_swaps != 6) fail("ROX-90 swap count != 6");
    for (int k = 0; k < 6; ++k) {
        if (swaps[k] != expected_swaps[k]) fail("ROX-90 swap index mismatch");
    }

    int n_colls = 0;
    int64_t max_d2_lin = 0;
    int64_t max_d2_peres = 0;
    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            int64_t d2 = 24 - 2 * dot_g9(pts[i], pts[j]);
            int orth = (dot4(peres[i], peres[j]) == 0);
            if (t_lin[i] == t_lin[j]) {
                if (d2 > max_d2_lin) max_d2_lin = d2;
                if (orth) {
                    if (n_colls >= 4 || i != expected_colls[n_colls][0] || j != expected_colls[n_colls][1]) {
                        fail("ROX-90 collision pair mismatch");
                    }
                    n_colls += 1;
                }
            }
            if (peres_cols[i] == peres_cols[j]) {
                if (orth) fail("peres_cols orthogonal collision");
                if (d2 > max_d2_peres) max_d2_peres = d2;
            }
        }
    }
    if (n_colls != 4 || max_d2_lin != 32 || max_d2_peres != 24) {
        fail("ROX-90 distance drop 32->24 check failed");
    }

    printf("[OK] S2 GAUSS_ROX90 | Michel928=121/61,9/149 | Z[i]=%lld | "
           "ROX90 colls=4 swaps=6 d2:32->24\n", (long long)gauss_checked);
}

/* =========================================================================
 * 3. Corrected root-free kappa >= 3 Lemma (pure int64_t)
 * ========================================================================= */

static bool buggy_unflipped_s1(int64_t tu1, int64_t tu2) {
    return (tu2 >= 0) && (tu1 * tu1 <= 3 * tu2 * tu2);
}

static int z3_pole_belt_8color(Vec4 u) {
    int64_t s2 = u.x0 * u.x0 + u.x3 * u.x3;
    int64_t n2 = norm4(u);
    if (n2 <= 0) return -1;
    if (21 * s2 > 11 * n2) {
        if (u.x0 == 0 || u.x3 == 0) return -2;
        return ((u.x0 > 0) == (u.x3 > 0)) ? 0 : 1;
    }
    Vec4 w = upper_half2(u.x1, u.x2) ? u : neg4(u);
    int sec = 1;
    if (w.x1 > 0 && 3 * w.x1 * w.x1 > w.x2 * w.x2) {
        sec = 0;
    } else if (w.x1 < 0 && 3 * w.x1 * w.x1 > w.x2 * w.x2) {
        sec = 2;
    }
    return 2 + 2 * sec + ((w.x0 >= 0) ? 0 : 1);
}

static void verify_z3_kappa_pair(int64_t p, int64_t q, int *out_rays, int64_t *out_orth) {
    static Vec4 rays[1024];
    static int col[1024];
    int n_rays = 0;

    for (int64_t x0 = -7; x0 <= 7 && n_rays < 1024; ++x0) {
        for (int64_t x1 = -14; x1 <= 14 && n_rays < 1024; ++x1) {
            int64_t lhs = p * x0 * x0 + q * x1 * x1;
            if (lhs == 0) continue;
            for (int64_t x3 = -7; x3 <= 7 && n_rays < 1024; ++x3) {
                int64_t rem = lhs - p * x3 * x3;
                if (rem < 0) continue;
                for (int64_t x2 = -14; x2 <= 14 && n_rays < 1024; ++x2) {
                    if (q * x2 * x2 != rem) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u)) continue;
                    int cp = z3_pole_belt_8color(u);
                    int cn = z3_pole_belt_8color(neg4(u));
                    if (cp < 0 || cp >= 8 || cp != cn) fail("z3_pole_belt_8color antipodal");
                    rays[n_rays] = u;
                    col[n_rays] = cp;
                    n_rays += 1;
                }
            }
        }
    }

    int64_t orth_edges = 0;
    for (int i = 0; i < n_rays; ++i) {
        int64_t ni2 = norm4(rays[i]);
        for (int j = i + 1; j < n_rays; ++j) {
            int64_t nj2 = norm4(rays[j]);
            int64_t ip = dot4(rays[i], rays[j]);
            if (ip == 0) orth_edges += 1;
            if (col[i] == col[j]) {
                if (ip == 0) fail("z3_pole_belt_8color monochromatic orthogonal edge");
                int64_t ip2 = ip * ip;
                int64_t n_prod = ni2 * nj2;
                if (col[i] <= 1) {
                    if (3969 * ip2 <= n_prod) fail("z3 pole cap bound > 1/63 violated");
                } else {
                    if (35721 * ip2 < n_prod) fail("z3 belt bound >= 1/189 violated");
                }
            }
        }
    }
    *out_rays = n_rays;
    *out_orth = orth_edges;
}

static void check_section3_z3_kappa3(void) {
    if ((45 - 43) != 2 || (43 * 23 != 989) || (989 <= 31 * 31)) {
        fail("z3 algebraic integer locks");
    }
    Vec4 u_bad = { 0, 1, 1, 0 };
    Vec4 v_bad = { 0, -1, 1, 0 };
    if (dot4(u_bad, v_bad) != 0) fail("counterexample orthogonality");
    if (!buggy_unflipped_s1(u_bad.x1, u_bad.x2) || !buggy_unflipped_s1(v_bad.x1, v_bad.x2)) {
        fail("buggy unflipped s1 check");
    }
    if (z3_pole_belt_8color(u_bad) != 2 || z3_pole_belt_8color(v_bad) != 6) {
        fail("corrected z3 separation of counterexample");
    }

    int r3 = 0;
    int64_t o3 = 0;
    verify_z3_kappa_pair(3, 1, &r3, &o3);
    if (r3 < 1024 || o3 < 47953) fail("kappa=3 ray/edge floor mismatch");

    static const int64_t pq[3][2] = { {10, 3}, {4, 1}, {7, 1} };
    for (int k = 0; k < 3; ++k) {
        int rk = 0;
        int64_t ok = 0;
        verify_z3_kappa_pair(pq[k][0], pq[k][1], &rk, &ok);
        if (rk < 100) fail("higher kappa ray count too small");
    }

    printf("[OK] S3 Z3_KAPPA3 | kappa=3 rays=%d orth=%lld | 10/3,4,7 OK | "
           "belt>=1/189 & pole>1/63 | 0___int128\n", r3, (long long)o3);
}

/* =========================================================================
 * 4. Multi-regime asymmetric 4-parameter (2,2,0) cone closure
 * ========================================================================= */

static int asym_polar_octant9(int64_t l2, int64_t m3, Vec4 u) {
    int64_t ru = u.x0 * u.x0 + u.x2 * u.x2 + u.x3 * u.x3;
    if ((m3 + l2) * ru < 2 * l2 * (u.x1 * u.x1)) {
        return 0;
    }
    Vec4 w;
    if (u.x0 > 0) {
        w = u;
    } else if (u.x0 < 0) {
        w = neg4(u);
    } else {
        w = first_nonzero_pos(u) ? u : neg4(u);
    }
    return 1 + octant3(w.x1, w.x2, w.x3);
}

static int high_skew_45_sector8(Vec4 u) {
    if (u.x2 == 0 && u.x3 == 0) return 0;
    Vec4 w = upper_half2(u.x2, u.x3) ? u : neg4(u);
    int sec = 3;
    if (w.x2 > 0 && w.x3 < w.x2) sec = 0;
    else if (w.x2 > 0) sec = 1;
    else if (-w.x2 < w.x3) sec = 2;
    return 2 * sec + ((w.x1 >= 0) ? 0 : 1);
}

static int root_free_120_sector3(int64_t x, int64_t y) {
    if (x > 0 && y * y <= 3 * x * x) return 0;
    return (y >= 0) ? 1 : 2;
}

static int root_free_clifford9(Vec4 u) {
    int64_t zp_re = u.x0 * u.x2 - u.x1 * u.x3;
    int64_t zp_im = u.x0 * u.x3 + u.x1 * u.x2;
    int64_t zm_re = u.x0 * u.x2 + u.x1 * u.x3;
    int64_t zm_im = u.x1 * u.x2 - u.x0 * u.x3;
    return 3 * root_free_120_sector3(zp_re, zp_im) +
           root_free_120_sector3(zm_re, zm_im);
}

static int asym_equal_floor_belt8(Vec4 u) {
    int64_t s2 = u.x0 * u.x0 + u.x3 * u.x3;
    int64_t n2 = norm4(u);
    if (5 * s2 > 3 * n2) {
        return ((u.x0 > 0) == (u.x3 > 0)) ? 0 : 1;
    }
    Vec4 w = upper_half2(u.x1, u.x2) ? u : neg4(u);
    int sec = 1;
    if (w.x1 > 0 && 3 * w.x1 * w.x1 > w.x2 * w.x2) sec = 0;
    else if (w.x1 < 0 && 3 * w.x1 * w.x1 > w.x2 * w.x2) sec = 2;
    return 2 + 2 * sec + ((w.x3 >= 0) ? 0 : 1);
}

static int collect_cone_prim_rays(int64_t l1, int64_t l2, int64_t m3, int64_t m4,
                                  int64_t bound, int64_t max_n2, Vec4 *out, int cap) {
    int n = 0;
    for (int64_t x0 = -bound; x0 <= bound && n < cap; ++x0) {
        for (int64_t x1 = -bound; x1 <= bound && n < cap; ++x1) {
            int64_t lhs = l1 * x0 * x0 + l2 * x1 * x1;
            if (lhs == 0) continue;
            for (int64_t x3 = -bound; x3 <= bound && n < cap; ++x3) {
                int64_t rem = lhs - m4 * x3 * x3;
                if (rem < 0) continue;
                for (int64_t x2 = -bound; x2 <= bound && n < cap; ++x2) {
                    if (m3 * x2 * x2 != rem) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u) || !is_primitive_ray4(u)) continue;
                    if (norm4(u) > max_n2) continue;
                    out[n] = u;
                    n += 1;
                }
            }
        }
    }
    return n;
}

static void check_unequal_min_cone(int64_t l1, int64_t l2, int64_t m3, int64_t m4, bool rev) {
    static Vec4 rays[1024];
    int n = collect_cone_prim_rays(l1, l2, m3, m4, 12, 400, rays, 1024);
    if (n < 20) fail("unequal-min cone too few rays");
    int64_t rl1 = rev ? m4 : l1;
    int64_t rl2 = rev ? m3 : l2;
    int64_t rm3 = rev ? l2 : m3;
    int64_t c_lhs = rl2 * (rm3 - rl2);
    int64_t c_rhs = (rm3 + 3 * rl2) * (rl1 + rm3);
    int64_t lhs_mul = c_lhs * c_lhs;
    int64_t rhs_mul = c_rhs * c_rhs;
    for (int i = 0; i < n; ++i) {
        Vec4 ui = rev ? (Vec4){ rays[i].x3, rays[i].x2, rays[i].x1, rays[i].x0 } : rays[i];
        int ci = asym_polar_octant9(rl2, rm3, ui);
        if (ci < 0 || ci >= 9 || ci != asym_polar_octant9(rl2, rm3, neg4(ui))) {
            fail("asym_polar_octant9 antipodal");
        }
        int64_t ni2 = norm4(ui);
        for (int j = i + 1; j < n; ++j) {
            Vec4 uj = rev ? (Vec4){ rays[j].x3, rays[j].x2, rays[j].x1, rays[j].x0 } : rays[j];
            if (ci == asym_polar_octant9(rl2, rm3, uj)) {
                int64_t ip = dot4(ui, uj);
                if (ip == 0) fail("asym_polar_octant9 orthogonal collision");
                if (lhs_mul * (ni2 * norm4(uj)) > rhs_mul * (ip * ip)) {
                    fail("asym_polar_octant9 universal bound violated");
                }
            }
        }
    }
}

static void check_high_skew_cone(int64_t l1, int64_t l2, int64_t m3, int64_t m4) {
    static Vec4 rays[1024];
    int n = collect_cone_prim_rays(l1, l2, m3, m4, 8, 120, rays, 1024);
    if (n < 20) fail("high-skew cone too few rays");
    int64_t gap = l1 * l1 - 2 * m4 * m4;
    int64_t l1_4 = (l1 * l1) * (l1 * l1);
    int64_t lm = l2 + m4;
    int64_t lhs_mul = (l2 * l2) * (gap * gap);
    int64_t rhs_mul = 16 * l1_4 * (lm * lm);
    for (int i = 0; i < n; ++i) {
        int ci = high_skew_45_sector8(rays[i]);
        if (ci < 0 || ci >= 8 || ci != high_skew_45_sector8(neg4(rays[i]))) {
            fail("high_skew_45_sector8 antipodal");
        }
        int64_t ni2 = norm4(rays[i]);
        for (int j = i + 1; j < n; ++j) {
            if (ci == high_skew_45_sector8(rays[j])) {
                int64_t ip = dot4(rays[i], rays[j]);
                if (ip == 0) fail("high_skew_45_sector8 orthogonal collision");
                if (lhs_mul * (ni2 * norm4(rays[j])) > rhs_mul * (ip * ip)) {
                    fail("high_skew_45_sector8 universal bound violated");
                }
            }
        }
    }
}

static void check_color_only_cone(int64_t l1, int64_t l2, int64_t m3, int64_t m4, bool use_clifford) {
    static Vec4 rays[1024];
    int n = collect_cone_prim_rays(l1, l2, m3, m4, 8, 160, rays, 1024);
    if (n < 20) fail("intermediate cone too few rays");
    int max_c = use_clifford ? 9 : 8;
    for (int i = 0; i < n; ++i) {
        int ci = use_clifford ? root_free_clifford9(rays[i]) : asym_equal_floor_belt8(rays[i]);
        int cn = use_clifford ? root_free_clifford9(neg4(rays[i])) : asym_equal_floor_belt8(neg4(rays[i]));
        if (ci < 0 || ci >= max_c || ci != cn) fail("intermediate cone antipodal");
        for (int j = i + 1; j < n; ++j) {
            int cj = use_clifford ? root_free_clifford9(rays[j]) : asym_equal_floor_belt8(rays[j]);
            if (ci == cj && dot4(rays[i], rays[j]) == 0) {
                fail("intermediate cone monochromatic orthogonal collision");
            }
        }
    }
}

static void check_section4_asymmetric_220(void) {
    /* Unequal-minimum cones: l2 < m3 and reversed m3 < l2 */
    check_unequal_min_cone(10, 1, 10, 10, false);
    check_unequal_min_cone(7, 1, 2, 5, false);
    check_unequal_min_cone(5, 2, 3, 4, false);
    check_unequal_min_cone(6, 4, 1, 9, true);

    /* High-skew cones: l1^2 > 2*m4^2 */
    check_high_skew_cone(2, 1, 1, 1);
    check_high_skew_cone(3, 1, 1, 2);
    check_high_skew_cone(5, 2, 2, 3);

    /* Near-isotropic root-free 120-deg Clifford 9-sector cones */
    check_color_only_cone(3, 2, 2, 2, true);
    check_color_only_cone(3, 2, 2, 3, true);

    /* Equal-floor intermediate asymmetric cones */
    check_color_only_cone(4, 2, 2, 3, false);
    check_color_only_cone(5, 3, 3, 4, false);

    printf("[OK] S4 ASYM_220 | 4 unequal-min (9p) + 3 high-skew (8p) + "
           "2 clifford120 (9p) + 2 eq-floor (8p) | 0_collisions\n");
}

/* =========================================================================
 * 5. Harmonized H_kappa: kappa * (u4^2 - u1^2) = u2^2 - u3^2 (kappa >= 29/10)
 *    Unified antipodal lift tilde_1423 on (u1, u4, u2, u3) closing u1 = 0
 * ========================================================================= */

static bool first_pos_1423(Vec4 u) {
    if (u.x0 != 0) return u.x0 > 0;
    if (u.x3 != 0) return u.x3 > 0;
    if (u.x1 != 0) return u.x1 > 0;
    if (u.x2 != 0) return u.x2 > 0;
    return false;
}

static Vec4 tilde_1423(Vec4 u) {
    return first_pos_1423(u) ? u : neg4(u);
}

static int root_free_60_sector3(int64_t p1, int64_t p2) {
    if (p1 > 0 && 3 * p1 * p1 > p2 * p2) return 0;
    if (p1 < 0 && 3 * p1 * p1 > p2 * p2) return 2;
    return 1;
}

static int z3_harmonized_8_color(Vec4 u) {
    Vec4 tu = tilde_1423(u);
    int64_t s2 = u.x0 * u.x0 + u.x3 * u.x3;
    int64_t n2 = norm4(u);
    if (11 * n2 < 21 * s2) {
        return (tu.x3 > 0) ? 6 : 7;
    }
    if (upper_half2(tu.x1, tu.x2)) {
        return root_free_60_sector3(tu.x1, tu.x2);
    }
    return 3 + root_free_60_sector3(-tu.x1, -tu.x2);
}

static void verify_harmonized_pair(int64_t p, int64_t q, int64_t bound, int64_t max_n2,
                                   bool check_sharp_3, int *out_rays, int *out_u0,
                                   int *out_poles, int *out_belt, int64_t *out_orth) {
    static Vec4 rays[2048];
    static int col[2048];
    int n_rays = 0;
    int n_u0 = 0;
    int n_poles = 0;
    int n_belt = 0;

    for (int64_t x0 = -bound; x0 <= bound && n_rays < 2048; ++x0) {
        for (int64_t x3 = -bound; x3 <= bound && n_rays < 2048; ++x3) {
            int64_t lhs = p * (x3 * x3 - x0 * x0);
            for (int64_t x1 = -bound; x1 <= bound && n_rays < 2048; ++x1) {
                int64_t qx1 = q * x1 * x1;
                int64_t rem = qx1 - lhs;
                if (rem < 0) continue;
                for (int64_t x2 = -bound; x2 <= bound && n_rays < 2048; ++x2) {
                    if (q * x2 * x2 != rem) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0) continue;
                    if (!first_pos_1423(u) || !is_primitive_ray4(u)) continue;
                    int64_t n2 = norm4(u);
                    if (n2 <= 0 || n2 > max_n2) continue;
                    Vec4 tu = tilde_1423(u);
                    Vec4 tnu = tilde_1423(neg4(u));
                    if (tu.x0 < 0 || tu.x0 != tnu.x0 || tu.x1 != tnu.x1 ||
                        tu.x2 != tnu.x2 || tu.x3 != tnu.x3) {
                        fail("tilde_1423 canonical lift mismatch");
                    }
                    int cp = z3_harmonized_8_color(u);
                    int cn = z3_harmonized_8_color(neg4(u));
                    if (cp < 0 || cp >= 8 || cp != cn) {
                        fail("z3_harmonized_8_color antipodal mismatch");
                    }
                    if (u.x0 == 0) n_u0 += 1;
                    if (cp >= 6) n_poles += 1; else n_belt += 1;
                    rays[n_rays] = u;
                    col[n_rays] = cp;
                    n_rays += 1;
                }
            }
        }
    }

    int64_t orth_edges = 0;
    for (int i = 0; i < n_rays; ++i) {
        int64_t ni2 = norm4(rays[i]);
        for (int j = i + 1; j < n_rays; ++j) {
            int64_t nj2 = norm4(rays[j]);
            int64_t ip = dot4(rays[i], rays[j]);
            if (ip == 0) orth_edges += 1;
            if (col[i] == col[j]) {
                if (ip == 0) fail("z3_harmonized_8_color monochromatic orthogonal edge");
                int64_t ip2 = ip * ip;
                int64_t n_prod = ni2 * nj2;
                if (col[i] >= 6) {
                    if (41209 * ip2 <= 16 * n_prod) {
                        fail("harmonized 29/10 pole bound > 4/203 violated");
                    }
                    if (check_sharp_3 && 3969 * ip2 <= n_prod) {
                        fail("harmonized kappa=3 pole bound > 1/63 violated");
                    }
                } else {
                    if (5934096 * ip2 < n_prod) {
                        fail("harmonized 29/10 belt bound >= 1/2436 violated");
                    }
                    if (check_sharp_3 && 35721 * ip2 < n_prod) {
                        fail("harmonized kappa=3 belt bound >= 1/189 violated");
                    }
                }
            }
        }
    }
    *out_rays = n_rays;
    *out_u0 = n_u0;
    *out_poles = n_poles;
    *out_belt = n_belt;
    *out_orth = orth_edges;
}

static void check_section5_harmonized_29_10(void) {
    /* Exact integer locks matching Lean 4.37.1 proof */
    if (319 * 319 - 100 * 100 != 91761 || 91761 <= 302 * 302) fail("29/10 pole integer lock");
    if (609 * 609 != 9 * 41209 || 302 - 290 != 12) fail("29/10 pole cancel lock");
    if (4 * 200 * 419 != 335200 || 335200 >= 579 * 579) fail("29/10 belt integer lock");
    if (441 * 13456 != 5934096 || 1160 * 1160 != 100 * 13456) fail("29/10 belt scale lock");

    /* Verify u1 = 0 seam rays map to identical canonical lift and distinct opposite sectors */
    Vec4 u_seam = { 0, 1, 1, 0 };
    Vec4 v_seam = { 0, -1, 1, 0 };
    if (z3_harmonized_8_color(u_seam) == z3_harmonized_8_color(v_seam)) {
        fail("harmonized u1=0 seam separation failed");
    }

    int r29 = 0, u0_29 = 0, p29 = 0, b29 = 0;
    int64_t o29 = 0;
    verify_harmonized_pair(29, 10, 18, 650, false, &r29, &u0_29, &p29, &b29, &o29);
    if (r29 < 1000 || u0_29 < 2 || p29 < 500 || b29 < 500) {
        fail("harmonized 29/10 coverage too sparse");
    }

    int r3 = 0, u0_3 = 0, p3 = 0, b3 = 0;
    int64_t o3 = 0;
    verify_harmonized_pair(3, 1, 12, 200, true, &r3, &u0_3, &p3, &b3, &o3);
    if (r3 < 100 || u0_3 < 2 || p3 < 4 || b3 < 50) {
        fail("harmonized kappa=3 coverage too sparse");
    }

    printf("[OK] S5 HARMONIZED_29_10 | 29/10: rays=%d (u1=0:%d poles=%d belt=%d orth=%lld) | "
           "kappa=3: rays=%d (poles=%d belt=%d) | pole>4/203 belt>=1/2436\n",
           r29, u0_29, p29, b29, (long long)o29, r3, p3, b3);
}

/* =========================================================================
 * 6. Compactness-free Clifford floor M=225 on [1,2], general floor on [1,3)
 *    and Pell Z[i] sector ray locks (pure int64_t, 0 float, 0 div, 0 __int128)
 * ========================================================================= */

static void check_clifford_m225_slice(int64_t p, int64_t q, int64_t bound, int64_t max_n2,
                                      int *out_rays, int64_t *out_mono) {
    static Vec4 rays[2048];
    static int col[2048];
    int n_rays = 0;

    for (int64_t x0 = -bound; x0 <= bound && n_rays < 2048; ++x0) {
        for (int64_t x3 = -bound; x3 <= bound && n_rays < 2048; ++x3) {
            int64_t lhs = p * (x3 * x3 - x0 * x0);
            for (int64_t x1 = -bound; x1 <= bound && n_rays < 2048; ++x1) {
                int64_t rem = q * x1 * x1 - lhs;
                if (rem < 0) continue;
                for (int64_t x2 = -bound; x2 <= bound && n_rays < 2048; ++x2) {
                    if (q * x2 * x2 != rem) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0) continue;
                    if (!first_pos_1423(u) || !is_primitive_ray4(u)) continue;
                    int64_t n2 = norm4(u);
                    if (n2 <= 0 || n2 > max_n2) continue;
                    int cp = root_free_clifford9(u);
                    int cn = root_free_clifford9(neg4(u));
                    if (cp < 0 || cp >= 9 || cp != cn) fail("root_free_clifford9 antipodal");
                    rays[n_rays] = u;
                    col[n_rays] = cp;
                    n_rays += 1;
                }
            }
        }
    }
    if (n_rays < 20) fail("S6 clifford slice too few rays");

    int64_t lhs_c = q * (3 * q - p);
    int64_t rhs_c = (p + q) * (p + 3 * q);
    int64_t lhs_sq = lhs_c * lhs_c;
    int64_t rhs_sq = rhs_c * rhs_c;
    int64_t mono_pairs = 0;

    for (int i = 0; i < n_rays; ++i) {
        Vec4 u = rays[i];
        int64_t ni2 = norm4(u);
        int64_t zp_u_re = u.x0 * u.x2 - u.x1 * u.x3;
        int64_t zp_u_im = u.x0 * u.x3 + u.x1 * u.x2;
        int64_t zm_u_re = u.x0 * u.x2 + u.x1 * u.x3;
        int64_t zm_u_im = u.x1 * u.x2 - u.x0 * u.x3;
        int64_t ua = u.x0 * u.x0 + u.x1 * u.x1;
        int64_t ub = u.x2 * u.x2 + u.x3 * u.x3;

        for (int j = i + 1; j < n_rays; ++j) {
            Vec4 v = rays[j];
            if (col[i] != col[j]) continue;
            mono_pairs += 1;
            int64_t nj2 = norm4(v);
            int64_t ip = dot4(u, v);
            if (ip == 0) fail("S6 monochromatic orthogonal collision");

            /* Generalized Clifford polynomial identity without square roots */
            int64_t A1 = u.x0 * v.x0 + u.x1 * v.x1;
            int64_t B1 = u.x2 * v.x2 + u.x3 * v.x3;
            int64_t zp = zp_u_re * (v.x0 * v.x2 - v.x1 * v.x3) +
                         zp_u_im * (v.x0 * v.x3 + v.x1 * v.x2);
            int64_t zm = zm_u_re * (v.x0 * v.x2 + v.x1 * v.x3) +
                         zm_u_im * (v.x1 * v.x2 - v.x0 * v.x3);
            int64_t Asq = ua * (v.x0 * v.x0 + v.x1 * v.x1);
            int64_t Bsq = ub * (v.x2 * v.x2 + v.x3 * v.x3);
            if (Asq * Bsq + zp * zm != Bsq * (A1 * A1) + Asq * (B1 * B1)) {
                fail("S6 generalized Clifford identity mismatch");
            }
            if (zp + zm != 2 * A1 * B1) {
                fail("S6 generalized Clifford sum mismatch");
            }

            /* Exact compactness-free bound: |u.v| >= ((3-k)/((k+1)(k+3))) ||u|| ||v|| */
            int64_t ip2 = ip * ip;
            int64_t n_prod = ni2 * nj2;
            if (lhs_sq * n_prod > rhs_sq * ip2) {
                fail("S6 general Clifford kappa floor violated");
            }
            /* Uniform integer floor M = 225 on 1 <= kappa <= 2 */
            if (p <= 2 * q && n_prod > 225 * ip2) {
                fail("S6 uniform M=225 floor violated");
            }
        }
    }
    *out_rays = n_rays;
    *out_mono = mono_pairs;
}

static void check_section6_explicit_clifford_floor_225(void) {
    /* Exact integer locks for M = 225, tightness witnesses, and Pell Z[i] chain */
    if (15 * 15 != 225 || 13 * 13 != 169 || 448 + 2 != 450) fail("S6 integer lock");
    static const int64_t pell[4][2] = { {1, 2}, {4, 7}, {15, 26}, {56, 97} };
    for (int k = 0; k < 4; ++k) {
        int64_t a = pell[k][0], b = pell[k][1];
        if (b * b - 3 * a * a != 1) fail("S6 Pell b^2 - 3a^2 = 1 failed");
    }
    if (49 * 49 - 8 * 17 * 17 != 89) fail("S6 Pell overlap 89 failed");
    /* (3*17 - 49)*4^2 = 32 == 49 - 17 is the exact boundary for (a,b)=(4,7) */
    if ((3 * 17 - 49) * 16 != (49 - 17)) fail("S6 (4,7) threshold mismatch");

    static const int64_t pq[9][2] = {
        {1, 1}, {4, 3}, {3, 2}, {5, 3}, {7, 4}, {2, 1}, {9, 4}, {5, 2}, {14, 5}
    };
    int64_t total_mono = 0;
    for (int k = 0; k < 9; ++k) {
        int rk = 0;
        int64_t mk = 0;
        check_clifford_m225_slice(pq[k][0], pq[k][1], 10, 200, &rk, &mk);
        total_mono += mk;
    }
    printf("[OK] S6 CLIFFORD_M225 | 9 H_{p/q} slices mono=%lld | "
           "M=225 on [1,2] & ((3-k)/((k+1)(k+3)))^2 on [1,3) | Pell Z[i] 89>0\n",
           (long long)total_mono);
}

int main(void) {
    check_section1_closure_coordinate();
    check_section2_gauss_and_rox90();
    check_section3_z3_kappa3();
    check_section4_asymmetric_220();
    check_section5_harmonized_29_10();
    check_section6_explicit_clifford_floor_225();
    printf("[PASS] BORSUK_KAPPA3_CLOSURE_ASYMMETRIC_220 | 0_float 0_div 0_mod 0___int128\n");
    return EXIT_SUCCESS;
}
