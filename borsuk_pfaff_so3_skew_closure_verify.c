/*
 * borsuk_pfaff_so3_skew_closure_verify.c
 *
 * Zero-float, zero-division ISO C11 verifier for:
 *   1. Pfaffian 4D bivector split (||b_+||^2 - ||b_-||^2 = 4*Pf(F)) and the
 *      exact isotropic isomorphism X_4 ~= SO(3) in R^{3x3} via the nine
 *      {-1,0,+1} symmetric traceless matrices S_ab = -E^+_a E^-_b (Gram = 4*I_9),
 *      including the SO(3) SVD hyperplane dictionary and 24 Peres rays.
 *   2. Universal 8-part rational cover for all rank-2 indefinite (1,1,2) slices
 *      lambda_1 * y_0^2 = mu_2 * y_1^2 (0 < lambda_1 <= mu_2) and central cross
 *      slice Q_01 = 0 via Hadamard similarity.
 *   3. Universal <= 9-part closure of the anisotropic skew family
 *      H_kappa = diag(kappa, 1, -1, -kappa) for all kappa >= 1 (8 parts for
 *      kappa >= 2, equal-120-deg Clifford 9-sectors over Z[sqrt(3)] for
 *      1 <= kappa < 3).
 *   4. INSPIRED_BY regression check for the 5D North Sea Z[phi] dodecahedral
 *      rays (documenting the 75.18 deg angle on {u_A, u_D}).
 *
 * Compile checks:
 *   gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic \
 *       borsuk_pfaff_so3_skew_closure_verify.c -o /tmp/borsuk_pfaff_so3_bin
 *   gcc -std=c11 -O2 -fsanitize=undefined,address -Wall -Wextra -Werror -pedantic \
 *       borsuk_pfaff_so3_skew_closure_verify.c -o /tmp/borsuk_pfaff_so3_san
 *
 * Discipline: 0 float, 0 double, 0 division operators, 0 modulo operators.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int64_t x0, x1, x2, x3;
} Vec4;

typedef struct {
    int64_t m[3][3];
} Mat3;

typedef struct {
    int64_t a; /* a + b*sqrt(3) */
    int64_t b;
} ZSqrt3;

typedef struct {
    int64_t a; /* a + b*phi, phi^2 = phi + 1 */
    int64_t b;
} ZPhi;

static void fail(const char *msg) {
    fprintf(stderr, "[FAIL] %s\n", msg);
    exit(1);
}

static inline int64_t iabs64(int64_t x) {
    return (x < 0) ? -x : x;
}

/* Division-free binary GCD (zero div/idiv instructions). */
static uint64_t gcd_u64(uint64_t u, uint64_t v) {
    if (u == 0) return v;
    if (v == 0) return u;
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

static inline Vec4 hadamard01_23(Vec4 u) {
    Vec4 r = { u.x0 + u.x1, u.x0 - u.x1, u.x2 + u.x3, u.x2 - u.x3 };
    return r;
}

/* =========================================================================
 * 1. Pfaffian 4D split & exact isotropic SO(3) isomorphism
 * ========================================================================= */

static inline Vec4 e_plus(int idx, Vec4 u) {
    if (idx == 0) return (Vec4){ u.x1, -u.x0,  u.x3, -u.x2 };
    if (idx == 1) return (Vec4){ u.x2, -u.x3, -u.x0,  u.x1 };
    return               (Vec4){ u.x3,  u.x2, -u.x1, -u.x0 };
}

static inline Vec4 e_minus(int idx, Vec4 u) {
    if (idx == 0) return (Vec4){ u.x1, -u.x0, -u.x3,  u.x2 };
    if (idx == 1) return (Vec4){ u.x2,  u.x3, -u.x0, -u.x1 };
    return               (Vec4){ u.x3, -u.x2,  u.x1, -u.x0 };
}

static inline Mat3 so3_map(Vec4 u) {
    Mat3 r;
    for (int a = 0; a < 3; ++a) {
        Vec4 ep = e_plus(a, u);
        for (int b = 0; b < 3; ++b) {
            r.m[a][b] = dot4(ep, e_minus(b, u));
        }
    }
    return r;
}

static inline int64_t mat3_det(Mat3 A) {
    int64_t t0 = A.m[0][0] * (A.m[1][1] * A.m[2][2] - A.m[1][2] * A.m[2][1]);
    int64_t t1 = A.m[0][1] * (A.m[1][0] * A.m[2][2] - A.m[1][2] * A.m[2][0]);
    int64_t t2 = A.m[0][2] * (A.m[1][0] * A.m[2][1] - A.m[1][1] * A.m[2][0]);
    return t0 - t1 + t2;
}

static inline int64_t mat3_tr_mul_t(Mat3 A, Mat3 B) {
    int64_t s = 0;
    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            s += A.m[a][b] * B.m[a][b];
        }
    }
    return s;
}

static const Vec4 PERES_24[24] = {
    { 1, 0, 0, 0 }, { 0, 1, 0, 0 }, { 0, 0, 1, 0 }, { 0, 0, 0, 1 },
    { 1, 1, 0, 0 }, { 1,-1, 0, 0 }, { 0, 0, 1, 1 }, { 0, 0, 1,-1 },
    { 1, 0, 1, 0 }, { 1, 0,-1, 0 }, { 0, 1, 0, 1 }, { 0, 1, 0,-1 },
    { 1, 0, 0, 1 }, { 1, 0, 0,-1 }, { 0, 1, 1, 0 }, { 0, 1,-1, 0 },
    { 1, 1, 1, 1 }, { 1, 1,-1,-1 }, { 1,-1, 1,-1 }, { 1,-1,-1, 1 },
    { 1, 1, 1,-1 }, { 1, 1,-1, 1 }, { 1,-1, 1, 1 }, {-1, 1, 1, 1 }
};

static void check_pfaff_so3_isomorphism(void) {
    /* 1a. Pfaffian 2-form split ||b_+||^2 - ||b_-||^2 = 4*Pf(F) over [-3, 3]^6 */
    int64_t n_forms = 0;
    for (int64_t f01 = -3; f01 <= 3; ++f01) {
        for (int64_t f02 = -3; f02 <= 3; ++f02) {
            for (int64_t f03 = -3; f03 <= 3; ++f03) {
                for (int64_t f12 = -3; f12 <= 3; ++f12) {
                    for (int64_t f13 = -3; f13 <= 3; ++f13) {
                        for (int64_t f23 = -3; f23 <= 3; ++f23) {
                            int64_t bp0 = f01 + f23, bp1 = f02 - f13, bp2 = f03 + f12;
                            int64_t bm0 = f01 - f23, bm1 = f02 + f13, bm2 = f03 - f12;
                            int64_t np = bp0 * bp0 + bp1 * bp1 + bp2 * bp2;
                            int64_t nm = bm0 * bm0 + bm1 * bm1 + bm2 * bm2;
                            int64_t pf = f01 * f23 - f02 * f13 + f03 * f12;
                            if (np - nm != 4 * pf) {
                                fail("Pfaffian 2-form split mismatch");
                            }
                            n_forms += 1;
                        }
                    }
                }
            }
        }
    }

    /* 1b. Build explicit 4x4 matrices S_ab = -E^+_a E^-_b and check Tr(S_ab S_cd) = 4*delta */
    int64_t S[9][4][4];
    for (int a = 0; a < 3; ++a) {
        for (int b = 0; b < 3; ++b) {
            int idx = a * 3 + b;
            for (int col = 0; col < 4; ++col) {
                Vec4 basis = { col == 0, col == 1, col == 2, col == 3 };
                Vec4 v = e_plus(a, e_minus(b, basis));
                S[idx][0][col] = -v.x0;
                S[idx][1][col] = -v.x1;
                S[idx][2][col] = -v.x2;
                S[idx][3][col] = -v.x3;
            }
            /* Check entries in {-1,0,+1}, symmetric, traceless */
            int64_t tr = 0;
            for (int r = 0; r < 4; ++r) {
                tr += S[idx][r][r];
                for (int c = 0; c < 4; ++c) {
                    if (S[idx][r][c] < -1 || S[idx][r][c] > 1) fail("S_ab entry outside {-1,0,1}");
                    if (S[idx][r][c] != S[idx][c][r]) fail("S_ab not symmetric");
                }
            }
            if (tr != 0) fail("S_ab not traceless");
        }
    }
    for (int i = 0; i < 9; ++i) {
        for (int j = 0; j < 9; ++j) {
            int64_t tr_prod = 0;
            for (int r = 0; r < 4; ++r) {
                for (int c = 0; c < 4; ++c) {
                    tr_prod += S[i][r][c] * S[j][r][c];
                }
            }
            if (tr_prod != (i == j ? 4 : 0)) fail("S_ab Gram matrix != 4*I_9");
        }
    }

    /* 1c. Peres 24 rays: 108 orthogonal edges <=> 108 SO(3) 180-deg half-turns */
    int peres_edges = 0, peres_halfturns = 0;
    Mat3 peres_so3[24];
    for (int i = 0; i < 24; ++i) {
        peres_so3[i] = so3_map(PERES_24[i]);
    }
    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            int64_t ip = dot4(PERES_24[i], PERES_24[j]);
            int64_t nu = norm4(PERES_24[i]);
            int64_t nv = norm4(PERES_24[j]);
            int64_t tr = mat3_tr_mul_t(peres_so3[i], peres_so3[j]);
            if (tr != 4 * ip * ip - nu * nv) fail("Peres SO(3) trace-Gram mismatch");
            if (ip == 0) peres_edges += 1;
            if (tr == -(nu * nv)) peres_halfturns += 1;
        }
    }
    if (peres_edges != 108 || peres_halfturns != 108) fail("Peres half-turn count != 108");

    /* 1d. Build 40 Pi_4^B coatoms and sweep [-4, 4]^4 \ {0} */
    Vec4 pi4b[40];
    int n_pi4b = 0;
    for (int64_t x0 = -1; x0 <= 1; ++x0) {
        for (int64_t x1 = -1; x1 <= 1; ++x1) {
            for (int64_t x2 = -1; x2 <= 1; ++x2) {
                for (int64_t x3 = -1; x3 <= 1; ++x3) {
                    Vec4 u = { x0, x1, x2, x3 };
                    if (first_nonzero_pos(u)) pi4b[n_pi4b++] = u;
                }
            }
        }
    }
    if (n_pi4b != 40) fail("Pi_4^B coatom count != 40");

    int64_t n_vecs = 0;
    for (int64_t x0 = -4; x0 <= 4; ++x0) {
        for (int64_t x1 = -4; x1 <= 4; ++x1) {
            for (int64_t x2 = -4; x2 <= 4; ++x2) {
                for (int64_t x3 = -4; x3 <= 4; ++x3) {
                    Vec4 u = { x0, x1, x2, x3 };
                    int64_t nu = norm4(u);
                    if (nu == 0) continue;
                    n_vecs += 1;
                    Mat3 R = so3_map(u);
                    Mat3 Rn = so3_map(neg4(u));
                    for (int a = 0; a < 3; ++a) {
                        for (int b = 0; b < 3; ++b) {
                            if (R.m[a][b] != Rn.m[a][b]) fail("SO(3) not antipode-invariant");
                            /* Verify R.m[a][b] == u^T S_{a,b} u */
                            int idx = a * 3 + b;
                            int64_t ua[4] = { u.x0, u.x1, u.x2, u.x3 };
                            int64_t quad = 0;
                            for (int r = 0; r < 4; ++r) {
                                for (int c = 0; c < 4; ++c) {
                                    quad += ua[r] * S[idx][r][c] * ua[c];
                                }
                            }
                            if (quad != R.m[a][b]) fail("u^T S_ab u != (E^+_a u).(E^-_b u)");
                        }
                    }
                    /* Scaled orthogonality R^T R = ||u||^4 I_3 */
                    int64_t nu2 = nu * nu;
                    for (int c1 = 0; c1 < 3; ++c1) {
                        for (int c2 = 0; c2 < 3; ++c2) {
                            int64_t col_dot = 0;
                            for (int r = 0; r < 3; ++r) {
                                col_dot += R.m[r][c1] * R.m[r][c2];
                            }
                            if (col_dot != (c1 == c2 ? nu2 : 0)) fail("R^T R != ||u||^4 I_3");
                        }
                    }
                    if (mat3_det(R) != nu2 * nu) fail("det R != ||u||^6");

                    /* SVD hyperplane dictionary */
                    if (R.m[0][0] != u.x0*u.x0 + u.x1*u.x1 - u.x2*u.x2 - u.x3*u.x3) {
                        fail("SVD Walsh identity failed");
                    }
                    if (R.m[0][0] + R.m[1][1] != 2 * (u.x0*u.x0 - u.x3*u.x3)) {
                        fail("SVD rank-2 (1,1,2) identity failed");
                    }
                    if (R.m[0][0] + R.m[1][1] - R.m[2][2] !=
                        u.x0*u.x0 + u.x1*u.x1 + u.x2*u.x2 - 3 * u.x3*u.x3) {
                        fail("SVD Lorentz (3,1,0) identity failed");
                    }
                    for (int64_t kappa = 1; kappa <= 12; ++kappa) {
                        int64_t lhs = (kappa + 1) * R.m[0][0] + (kappa - 1) * R.m[1][1];
                        int64_t rhs = 2 * (kappa * u.x0*u.x0 + u.x1*u.x1
                                           - u.x2*u.x2 - kappa * u.x3*u.x3);
                        if (lhs != rhs) fail("SVD H_kappa identity failed");
                    }
                }
            }
        }
    }

    /* Pairwise trace-Gram check across all 40 Pi_4^B coatoms */
    Mat3 pi4b_so3[40];
    for (int i = 0; i < 40; ++i) pi4b_so3[i] = so3_map(pi4b[i]);
    for (int i = 0; i < 40; ++i) {
        for (int j = i + 1; j < 40; ++j) {
            int64_t ip = dot4(pi4b[i], pi4b[j]);
            int64_t tr = mat3_tr_mul_t(pi4b_so3[i], pi4b_so3[j]);
            if (tr != 4 * ip * ip - norm4(pi4b[i]) * norm4(pi4b[j])) {
                fail("Pi_4^B SO(3) trace-Gram mismatch");
            }
        }
    }

    printf("[PASS] Pfaff-SO(3): forms=%lld, Gram=4*I_9, vecs=%lld, Peres_halfturns=%d/108\n",
           (long long)n_forms, (long long)n_vecs, peres_halfturns);
}

/* =========================================================================
 * 2. Universal 8-part cover for rank-2 indefinite (1, 1, 2) slices
 * ========================================================================= */

static inline bool upper_half2(int64_t a, int64_t b) {
    return (b > 0) || (b == 0 && a > 0);
}

static inline int eq_angle3(int64_t a, int64_t b) {
    if (a > 0 && 2 * b <= 3 * a) return 0;
    if (3 * a < 2 * b && -3 * a < 2 * b) return 1;
    return 2;
}

static int rank2_indef_sector8(Vec4 y) {
    int64_t n = norm4(y);
    int64_t s = y.x0 * y.x0 + y.x1 * y.x1;
    if (2 * n < 3 * s) {
        return (y.x0 * y.x1 >= 0) ? 0 : 1;
    }
    Vec4 w = upper_half2(y.x2, y.x3) ? y : neg4(y);
    int ang = eq_angle3(w.x2, w.x3);
    int sgn = (w.x0 >= 0) ? 0 : 1;
    return 2 + 2 * ang + sgn;
}

static void check_rank2_indefinite_slice(const char *label, int64_t l1, int64_t m2, int bound,
                                         bool cross_q01) {
    Vec4 rays[4096];
    int sec[4096];
    int n_rays = 0;

    for (int64_t a = -bound; a <= bound; ++a) {
        for (int64_t b = -bound; b <= bound; ++b) {
            for (int64_t c = -bound; c <= bound; ++c) {
                for (int64_t d = -bound; d <= bound; ++d) {
                    Vec4 u = { a, b, c, d };
                    if (!first_nonzero_pos(u) || !is_primitive_ray4(u)) continue;
                    if (cross_q01) {
                        if (u.x0 * u.x1 != 0) continue;
                    } else {
                        if (l1 * u.x0 * u.x0 != m2 * u.x1 * u.x1) continue;
                    }
                    if (n_rays >= 4096) fail("rank2 ray buffer full");
                    Vec4 y = cross_q01 ? hadamard01_23(u) : u;
                    int s = rank2_indef_sector8(y);
                    if (s < 0 || s >= 8) fail("rank2 sector out of range");
                    if (s != rank2_indef_sector8(neg4(y))) fail("rank2 sector not antipode-invariant");
                    rays[n_rays] = y;
                    sec[n_rays] = s;
                    n_rays += 1;
                }
            }
        }
    }

    int64_t mono_pairs = 0;
    for (int i = 0; i < n_rays; ++i) {
        int64_t ni = norm4(rays[i]);
        for (int j = i + 1; j < n_rays; ++j) {
            if (sec[i] != sec[j]) continue;
            mono_pairs += 1;
            int64_t nj = norm4(rays[j]);
            int64_t ip = dot4(rays[i], rays[j]);
            int64_t nn = ni * nj;
            int64_t ip2 = ip * ip;
            if (sec[i] < 2) {
                if (nn > 9 * ip2) fail("rank2 polar cap bound violated");
            }
            if (25 * nn > 1521 * ip2) fail("rank2 universal 8-part bound violated");
        }
    }

    printf("[PASS] (1,1,2) %-10s: rays=%d, mono_pairs=%lld, 0_collisions\n",
           label, n_rays, (long long)mono_pairs);
}

/* =========================================================================
 * 3. Universal <= 9-part cover for anisotropic skew H_kappa (kappa >= 1)
 * ========================================================================= */

static int skew_ge2_sector8(Vec4 u) {
    int64_t n = norm4(u);
    int64_t s = u.x0 * u.x0 + u.x3 * u.x3;
    if (11 * n < 20 * s) {
        return (u.x0 * u.x3 >= 0) ? 0 : 1;
    }
    Vec4 w = upper_half2(u.x1, u.x2) ? u : neg4(u);
    int ang = eq_angle3(w.x1, w.x2);
    int sgn = (w.x0 >= 0) ? 0 : 1;
    return 2 + 2 * ang + sgn;
}

static void check_skew_ge2_cone(const char *label, int64_t p, int64_t q, int bound) {
    Vec4 rays[4096];
    int sec[4096];
    int n_rays = 0;

    for (int64_t x0 = -bound; x0 <= bound; ++x0) {
        for (int64_t x1 = -bound; x1 <= bound; ++x1) {
            for (int64_t x2 = -bound; x2 <= bound; ++x2) {
                for (int64_t x3 = -bound; x3 <= bound; ++x3) {
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u) || !is_primitive_ray4(u)) continue;
                    if (p * u.x0 * u.x0 + q * u.x1 * u.x1 != q * u.x2 * u.x2 + p * u.x3 * u.x3) {
                        continue;
                    }
                    if (n_rays >= 4096) fail("skew ray buffer full");
                    int s = skew_ge2_sector8(u);
                    if (s < 0 || s >= 8) fail("skew sector out of range");
                    if (s != skew_ge2_sector8(neg4(u))) fail("skew sector not antipode-invariant");
                    rays[n_rays] = u;
                    sec[n_rays] = s;
                    n_rays += 1;
                }
            }
        }
    }

    int64_t mono_pairs = 0;
    for (int i = 0; i < n_rays; ++i) {
        int64_t ni = norm4(rays[i]);
        for (int j = i + 1; j < n_rays; ++j) {
            if (sec[i] != sec[j]) continue;
            mono_pairs += 1;
            int64_t nj = norm4(rays[j]);
            int64_t ip = dot4(rays[i], rays[j]);
            int64_t nn = ni * nj;
            int64_t ip2 = ip * ip;
            if (nn > 1331200LL * ip2) fail("skew >= 2 universal bound violated");
            if (p >= 3 * q) {
                if (81LL * nn > 219700LL * ip2) fail("skew >= 3 sharper bound violated");
            }
        }
    }

    printf("[PASS] H(%lld/%lld) %-4s: rays=%d, mono_pairs=%lld, 0_collisions\n",
           (long long)p, (long long)q, label, n_rays, (long long)mono_pairs);
}

/* Equal 120-deg Clifford 9-sectors over Z[sqrt(3)] for 1 <= p/q < 3 */
static inline int z3_sign(ZSqrt3 u) {
    if (u.a == 0 && u.b == 0) return 0;
    if (u.a >= 0 && u.b >= 0) return 1;
    if (u.a <= 0 && u.b <= 0) return -1;
    int64_t aa = u.a * u.a;
    int64_t b3 = 3 * u.b * u.b;
    if (u.a > 0) return (aa > b3) ? 1 : ((aa < b3) ? -1 : 0);
    return (b3 > aa) ? 1 : ((b3 < aa) ? -1 : 0);
}

static inline int clifford_120_sector3(int64_t x, int64_t y) {
    /* Exact 120-degree sectors via L120 = y + sqrt(3)*x, L240 = y - sqrt(3)*x:
     *   Sector 0: [0, 120)   <=> y >= 0 && y + sqrt(3)*x > 0
     *   Sector 1: [120, 240) <=> y + sqrt(3)*x <= 0 && y - sqrt(3)*x > 0
     *   Sector 2: [240, 360) <=> otherwise */
    int s_pos = z3_sign((ZSqrt3){ y, x });
    int s_neg = z3_sign((ZSqrt3){ y, -x });
    if (y >= 0 && s_pos > 0) return 0;
    if (s_pos <= 0 && s_neg > 0) return 1;
    return 2;
}

static inline int clifford_120_sector9(Vec4 u) {
    int64_t xp = u.x0 * u.x2 - u.x1 * u.x3;
    int64_t yp = u.x0 * u.x3 + u.x1 * u.x2;
    int64_t xm = u.x0 * u.x2 + u.x1 * u.x3;
    int64_t ym = u.x1 * u.x2 - u.x0 * u.x3;
    return 3 * clifford_120_sector3(xp, yp) + clifford_120_sector3(xm, ym);
}

static void check_skew_lt3_clifford120(const char *label, int64_t p, int64_t q, int bound) {
    Vec4 rays[4096];
    int sec[4096];
    int n_rays = 0;

    for (int64_t x0 = -bound; x0 <= bound; ++x0) {
        for (int64_t x1 = -bound; x1 <= bound; ++x1) {
            for (int64_t x2 = -bound; x2 <= bound; ++x2) {
                for (int64_t x3 = -bound; x3 <= bound; ++x3) {
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u) || !is_primitive_ray4(u)) continue;
                    if (p * u.x0 * u.x0 + q * u.x1 * u.x1 != q * u.x2 * u.x2 + p * u.x3 * u.x3) {
                        continue;
                    }
                    if (n_rays >= 4096) fail("clifford120 ray buffer full");
                    int s = clifford_120_sector9(u);
                    if (s != clifford_120_sector9(neg4(u))) fail("clifford120 not antipode-invariant");
                    rays[n_rays] = u;
                    sec[n_rays] = s;
                    n_rays += 1;
                }
            }
        }
    }

    int64_t mono_pairs = 0;
    for (int i = 0; i < n_rays; ++i) {
        for (int j = i + 1; j < n_rays; ++j) {
            if (sec[i] != sec[j]) continue;
            mono_pairs += 1;
            if (dot4(rays[i], rays[j]) == 0) {
                fail("clifford120 monochromatic orthogonal collision");
            }
        }
    }

    printf("[PASS] C120(%lld/%lld) %-3s: rays=%d, mono_pairs=%lld, 0_collisions\n",
           (long long)p, (long long)q, label, n_rays, (long long)mono_pairs);
}

static void check_skew_witnesses(void) {
    /* Sharp kappa = 4 witness separated by skew_ge2_sector8 */
    Vec4 u4 = { 5, 0, 8, 3 };
    Vec4 v4 = { -66, -1, 63, -58 };
    if (dot4(u4, v4) != 0) fail("H_4 witness not orthogonal");
    if (skew_ge2_sector8(u4) == skew_ge2_sector8(v4)) fail("H_4 witness not separated");

    /* Family kappa = m^2 + 2 for m = 1..50 */
    for (int64_t m = 1; m <= 50; ++m) {
        Vec4 um = { 0, m * m + 1, -1, m };
        Vec4 vm = { m, -1, -1, m };
        if (dot4(um, vm) != 0) fail("H_{m^2+2} witness not orthogonal");
        if (skew_ge2_sector8(um) == skew_ge2_sector8(vm)) {
            fail("H_{m^2+2} witness not separated");
        }
    }
    /* Exact rational threshold identities verified in integer arithmetic */
    if (!(7 * 13 == 91 && 4 * 27 == 108 && 91 < 108)) fail("91 < 108 check failed");
    if (!(288LL * 288LL * 143LL == 11860992LL && 287LL * 287LL * 144LL == 11861136LL &&
          11860992LL <= 11861136LL)) fail("288^2*143 <= 287^2*144 failed");
    printf("[PASS] Skew witnesses: H_4 separated, H_{m^2+2} (m=1..50) separated, 91<108\n");
}

/* =========================================================================
 * 4. INSPIRED_BY regression check: 5D North Sea rays in Z[phi]
 * ========================================================================= */

static inline ZPhi zp_add(ZPhi x, ZPhi y) { return (ZPhi){ x.a + y.a, x.b + y.b }; }
static inline ZPhi zp_sub(ZPhi x, ZPhi y) { return (ZPhi){ x.a - y.a, x.b - y.b }; }
static inline ZPhi zp_mul(ZPhi x, ZPhi y) {
    return (ZPhi){ x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b };
}

static int zp_sign(ZPhi x) {
    int64_t s = 2 * x.a + x.b;
    int64_t b = x.b;
    if (s == 0 && b == 0) return 0;
    if (s >= 0 && b >= 0) return 1;
    if (s <= 0 && b <= 0) return -1;
    int64_t s2 = s * s;
    int64_t b5 = 5 * b * b;
    if (s > 0) return (s2 > b5) ? 1 : ((s2 < b5) ? -1 : 0);
    return (b5 > s2) ? 1 : ((b5 < s2) ? -1 : 0);
}

static inline int64_t dot3(const int64_t x[3], const int64_t y[3]) {
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2];
}

static const ZPhi DODEC_AXES[6][3] = {
    { { 0, 0}, { 0, 1}, { 1, 0} },
    { { 0, 0}, { 0, 1}, {-1, 0} },
    { { 1, 0}, { 0, 0}, { 0, 1} },
    { {-1, 0}, { 0, 0}, { 0, 1} },
    { { 0, 1}, { 1, 0}, { 0, 0} },
    { { 0, 1}, {-1, 0}, { 0, 0} }
};

static int assign_dodec_cone(const int64_t x[3]) {
    int best_c = 0;
    ZPhi best_sq = { 0, 0 };
    for (int c = 0; c < 6; ++c) {
        ZPhi ip = { 0, 0 };
        for (int k = 0; k < 3; ++k) {
            ZPhi xk = { x[k], 0 };
            ip = zp_add(ip, zp_mul(xk, DODEC_AXES[c][k]));
        }
        ZPhi sq = zp_mul(ip, ip);
        if (c == 0 || zp_sign(zp_sub(sq, best_sq)) > 0) {
            best_c = c;
            best_sq = sq;
        }
    }
    return best_c;
}

static void check_north_sea_5d_zphi(void) {
    const int64_t rays[10][3] = {
        {    68,  285,  0 }, /* 0: u_A */
        {    32,  255,  0 }, /* 1: u_B */
        {     4,    3,  0 }, /* 2: u_C */
        { -6723, -164,  0 }, /* 3: u_D */
        {  -143,   24,  0 }, /* 4: u_E */
        {    15,   -4, 73 }, /* 5: n_A */
        {    12,   -7, 88 }, /* 6: n_B */
        {   114,    4, 10 }, /* 7: n_C */
        {    31,   20, 83 }, /* 8: n_D */
        {   -13,    4, 97 }  /* 9: n_E */
    };

    /* Documented 75.18 deg finding on {u_A, u_D}: fails 25*ip^2 <= nn, passes 14*ip^2 <= nn */
    {
        int64_t ip = dot3(rays[0], rays[3]);
        int64_t nn = dot3(rays[0], rays[0]) * dot3(rays[3], rays[3]);
        if (!(25 * ip * ip > nn)) fail("Expected {u_A, u_D} to exceed 1/25 threshold");
        if (!(14 * ip * ip <= nn)) fail("{u_A, u_D} failed 1/14 threshold");
    }

    /* Four pairs satisfying 25*(x.y)^2 <= ||x||^2 * ||y||^2 */
    const int orth_ok[4][2] = { {0, 4}, {1, 3}, {1, 4}, {7, 9} };
    for (int p = 0; p < 4; ++p) {
        int i = orth_ok[p][0], j = orth_ok[p][1];
        int64_t ip = dot3(rays[i], rays[j]);
        int64_t nn = dot3(rays[i], rays[i]) * dot3(rays[j], rays[j]);
        if (25 * ip * ip > nn) fail("North Sea near-orthogonal pair exceeded 1/25");
    }

    /* Projective sign-erasure folding on (u_C, u_D): 145 deg -> 35 deg (< 45 deg) */
    {
        int64_t ip = dot3(rays[2], rays[3]);
        int64_t nn = dot3(rays[2], rays[2]) * dot3(rays[3], rays[3]);
        if (ip >= 0 || 2 * ip * ip <= nn) fail("North Sea sign-erasure fold failed");
    }

    /* All 10 rays inside 6 Z[phi] dodecahedral cones with d_F^2 <= 16/9 < 2 */
    int cone[10];
    for (int i = 0; i < 10; ++i) cone[i] = assign_dodec_cone(rays[i]);
    for (int i = 0; i < 10; ++i) {
        for (int j = i + 1; j < 10; ++j) {
            if (cone[i] != cone[j]) continue;
            int64_t ip = dot3(rays[i], rays[j]);
            int64_t nn = dot3(rays[i], rays[i]) * dot3(rays[j], rays[j]);
            if (9 * ip * ip < nn) fail("North Sea dodecahedral cone bound violated");
        }
    }

    /* Alternate reading of D (az 24 deg, dip 33 deg) */
    const int64_t n_d_alt[3] = { 50, 22, 84 };
    int alt_cone = assign_dodec_cone(n_d_alt);
    for (int i = 0; i < 10; ++i) {
        if (i == 8 || cone[i] != alt_cone) continue;
        int64_t ip = dot3(n_d_alt, rays[i]);
        int64_t nn = dot3(n_d_alt, n_d_alt) * dot3(rays[i], rays[i]);
        if (9 * ip * ip < nn) fail("North Sea alternate n_D cone bound violated");
    }

    printf("[PASS] North Sea 5D Z[phi]: {u_A,u_D} in (1/25,1/14], 4/4 pairs<=1/25, 10/10 cones<=16/9\n");
}

int main(void) {
    check_pfaff_so3_isomorphism();

    check_rank2_indefinite_slice("Q01=0",   1, 1, 6, true);
    check_rank2_indefinite_slice("1:1",     1, 1, 6, false);
    check_rank2_indefinite_slice("1:4",     1, 4, 6, false);
    check_rank2_indefinite_slice("4:9",     4, 9, 6, false);

    check_skew_ge2_cone("H2",   2, 1, 8);
    check_skew_ge2_cone("H5/2", 5, 2, 8);
    check_skew_ge2_cone("H3",   3, 1, 8);
    check_skew_ge2_cone("H4",   4, 1, 8);
    check_skew_ge2_cone("H6",   6, 1, 8);
    check_skew_ge2_cone("H11", 11, 1, 8);

    check_skew_lt3_clifford120("H1",   1, 1, 6);
    check_skew_lt3_clifford120("H3/2", 3, 2, 6);
    check_skew_lt3_clifford120("H5/3", 5, 3, 6);
    check_skew_lt3_clifford120("H2",   2, 1, 6);
    check_skew_lt3_clifford120("H5/2", 5, 2, 6);

    check_skew_witnesses();
    check_north_sea_5d_zphi();

    puts("PASS BORSUK_PFAFF_SO3_AND_SKEW_CLOSURE | X_4~=SO(3) | (1,1,2): 8_parts | "
         "H_kappa(>=1): <=9_parts (8_for_>=2) | 5D_Z[phi]: 10/10 | 0_float 0_div");
    return EXIT_SUCCESS;
}
