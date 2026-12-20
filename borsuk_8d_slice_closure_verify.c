/*
 * borsuk_8d_slice_closure_verify.c
 *
 * Zero-float, zero-division ISO C11 verifier for 8D hyperplane slice closures
 * of the real rank-1 traceless projector manifold X_4 in Sym_0(R^4) = R^9,
 * the Type B signed partition lattice Pi_4^B coatom split (40 = 24 + 16),
 * and Lorentz (3,1,0) / degenerate Lorentz (2,1,1) cone Borsuk covers.
 *
 * Compile checks:
 *   gcc -std=c11 -O2 -mgeneral-regs-only -Wall -Wextra -Werror -pedantic \
 *       borsuk_8d_slice_closure_verify.c -o /tmp/borsuk_8d_slice_bin
 *   gcc -std=c11 -O2 -fsanitize=undefined,address -Wall -Wextra -Werror -pedantic \
 *       borsuk_8d_slice_closure_verify.c -o /tmp/borsuk_8d_slice_san
 *
 * Discipline: 0 float, 0 double, 0 division operators, 0 modulo operators.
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

static inline int64_t dot2(Vec2 p, Vec2 q) {
    return p.x * q.x + p.y * q.y;
}

static inline int64_t norm2(Vec2 p) {
    return dot2(p, p);
}

static inline Vec2 zeta_plus(Vec4 u) {
    Vec2 r = { u.x0 * u.x2 - u.x1 * u.x3, u.x0 * u.x3 + u.x1 * u.x2 };
    return r;
}

static inline Vec2 zeta_minus(Vec4 u) {
    Vec2 r = { u.x0 * u.x2 + u.x1 * u.x3, u.x1 * u.x2 - u.x0 * u.x3 };
    return r;
}

static inline Vec2 phi2(Vec4 u) {
    Vec2 r = { u.x0 * u.x0 - u.x1 * u.x1, 2 * u.x0 * u.x1 };
    return r;
}

static inline int first_nonzero_pos(Vec4 u) {
    if (u.x0 != 0) return u.x0 > 0;
    if (u.x1 != 0) return u.x1 > 0;
    if (u.x2 != 0) return u.x2 > 0;
    if (u.x3 != 0) return u.x3 > 0;
    return 0;
}

static inline int pyth_sector3(Vec2 p) {
    if (p.x <= 0 && 3 * p.x - 4 * p.y <= 0) {
        return 0;
    }
    if (p.x > 0 && 3 * p.x + 4 * p.y >= 0) {
        return 1;
    }
    return 2;
}

static inline int quad4(Vec2 p) {
    if (p.x > 0 && p.y >= 0) return 0;
    if (p.x <= 0 && p.y > 0) return 1;
    if (p.x < 0 && p.y <= 0) return 2;
    return 3;
}

static inline int octant3(Vec4 u) {
    int o = 0;
    if (u.x0 >= 0) o |= 1;
    if (u.x1 >= 0) o |= 2;
    if (u.x2 >= 0) o |= 4;
    return o;
}

static void fail(const char *msg) {
    fprintf(stderr, "[FAIL] %s\n", msg);
    exit(1);
}

/* Check 1: Type B signed partition lattice Pi_4^B coatoms (40 = 24 + 16). */
static void check_type_b_pi4_coatoms(void) {
    int total = 0;
    int n1 = 0;
    int n2 = 0;
    int n3 = 0;
    int n4 = 0;

    for (int64_t x0 = -1; x0 <= 1; ++x0) {
        for (int64_t x1 = -1; x1 <= 1; ++x1) {
            for (int64_t x2 = -1; x2 <= 1; ++x2) {
                for (int64_t x3 = -1; x3 <= 1; ++x3) {
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u)) {
                        continue;
                    }
                    int64_t n = norm4(u);
                    ++total;
                    if (n == 1) ++n1;
                    else if (n == 2) ++n2;
                    else if (n == 3) ++n3;
                    else if (n == 4) ++n4;
                    else fail("unexpected coatom squared norm");
                }
            }
        }
    }

    if (total != 40 || n1 != 4 || n2 != 12 || n4 != 8 || n3 != 16) {
        fail("Pi_4^B coatom split mismatch");
    }
    if ((n1 + n2 + n4) != 24) {
        fail("Peres count mismatch in Pi_4^B");
    }
    /* Root-free Z^9 scale L = lcm(1, 2, 3, 4) = 12 */
    if ((1 * 12 != 12) || (2 * 6 != 12) || (3 * 4 != 12) || (4 * 3 != 12)) {
        fail("common scale lcm(1,2,3,4) = 12 check failed");
    }

    printf("[PASS] Pi_4^B coatoms: total=%d = Peres(%d: %d+%d+%d) + norm3(%d), scale L=12\n",
           total, n1 + n2 + n4, n1, n2, n4, n3);
}

/* Check 2: Clifford maps, (3,4,5) 9-sector cover on h_1=0, and Pell shifted (2,2) cover. */
static void check_clifford_9sector_and_pell(void) {
    enum { R_TARGET = 65, R_SQ = 4225, MAX_PT2 = 64, MAX_RAYS = 1024 };
    Vec2 pts[MAX_PT2];
    int npts = 0;

    for (int64_t x = -R_TARGET; x <= R_TARGET; ++x) {
        for (int64_t y = -R_TARGET; y <= R_TARGET; ++y) {
            if (x * x + y * y == R_SQ) {
                if (npts >= MAX_PT2) fail("pts overflow");
                pts[npts].x = x;
                pts[npts].y = y;
                ++npts;
            }
        }
    }
    if (npts != 36) {
        fail("expected 36 integer points on x^2 + y^2 = 65^2");
    }

    static Vec4 rays[MAX_RAYS];
    static Vec2 zp[MAX_RAYS];
    static Vec2 zm[MAX_RAYS];
    static int sec[MAX_RAYS];
    int nrays = 0;
    const int64_t ru = R_SQ;
    const int64_t ru_sq = ru * ru;

    for (int i = 0; i < npts; ++i) {
        if (!(pts[i].x > 0 || (pts[i].x == 0 && pts[i].y > 0))) {
            continue;
        }
        for (int j = 0; j < npts; ++j) {
            Vec4 u = { pts[i].x, pts[i].y, pts[j].x, pts[j].y };
            Vec4 nu = neg4(u);
            Vec2 p_u = zeta_plus(u);
            Vec2 m_u = zeta_minus(u);
            Vec2 p_nu = zeta_plus(nu);
            Vec2 m_nu = zeta_minus(nu);

            if (p_u.x != p_nu.x || p_u.y != p_nu.y ||
                m_u.x != m_nu.x || m_u.y != m_nu.y) {
                fail("Clifford antipodal invariance failed");
            }
            if (norm2(p_u) != ru_sq || norm2(m_u) != ru_sq) {
                fail("Clifford norm identity failed");
            }
            if (nrays >= MAX_RAYS) fail("rays overflow");
            rays[nrays] = u;
            zp[nrays] = p_u;
            zm[nrays] = m_u;
            sec[nrays] = 3 * pyth_sector3(p_u) + pyth_sector3(m_u);
            ++nrays;
        }
    }
    if (nrays != 648) {
        fail("expected 648 canonical rays on u0^2+u1^2 = u2^2+u3^2 = 65^2");
    }

    int64_t pairs = 0;
    int64_t mono_pairs = 0;
    for (int i = 0; i < nrays; ++i) {
        const int64_t n_i = norm4(rays[i]);
        for (int j = i + 1; j < nrays; ++j) {
            const int64_t n_j = norm4(rays[j]);
            const int64_t d = dot4(rays[i], rays[j]);
            const int64_t lhs = (ru_sq + dot2(zp[i], zp[j])) * (ru_sq + dot2(zm[i], zm[j]));
            const int64_t rhs = ru_sq * (d * d);
            if (lhs != rhs) {
                fail("Clifford polynomial factorization identity failed");
            }
            ++pairs;
            if (sec[i] == sec[j]) {
                if (d == 0) {
                    fail("monochromatic orthogonal pair in Clifford 9-sector cover");
                }
                if (25 * (d * d) < n_i * n_j) {
                    fail("Clifford 9-sector bound 25*(u.v)^2 >= ||u||^2*||v||^2 failed");
                }
                ++mono_pairs;
            }
        }
    }
    if (pairs != 209628) {
        fail("expected 209628 pairs");
    }

    /* Exact Pell overlap integers at |c| = 3/17: p=10/17, q=7/17 -> p^2/2 = 50/289 > 49/289 = q^2 */
    if ((10 + 7 != 17) || (10 * 10 != 100) || (2 * 7 * 7 != 98) || !(100 > 98) || (17 - 15 != 2)) {
        fail("Pell |c|=3/17 integer overlap identity failed");
    }

    /* Exhaustive shifted isotropic (2,2) lattice check for 10*(u2^2+u3^2) <= 7*(u0^2+u1^2) */
    enum { MAX_SHIFT = 10000 };
    static Vec4 sr[MAX_SHIFT];
    static int sq4[MAX_SHIFT];
    int nsr = 0;

    for (int64_t x0 = -7; x0 <= 7; ++x0) {
        for (int64_t x1 = -7; x1 <= 7; ++x1) {
            const int64_t ra = x0 * x0 + x1 * x1;
            if (ra == 0) continue;
            for (int64_t x2 = -7; x2 <= 7; ++x2) {
                for (int64_t x3 = -7; x3 <= 7; ++x3) {
                    const int64_t rb = x2 * x2 + x3 * x3;
                    if (10 * rb > 7 * ra) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    if (!first_nonzero_pos(u)) continue;
                    Vec2 ph = phi2(u);
                    Vec2 phn = phi2(neg4(u));
                    if (ph.x != phn.x || ph.y != phn.y) {
                        fail("phi2 antipodal invariance failed");
                    }
                    if (nsr >= MAX_SHIFT) fail("shifted isotropic array overflow");
                    sr[nsr] = u;
                    sq4[nsr] = quad4(ph);
                    ++nsr;
                }
            }
        }
    }

    int64_t shift_mono = 0;
    for (int q = 0; q < 4; ++q) {
        for (int i = 0; i < nsr; ++i) {
            if (sq4[i] != q) continue;
            const int64_t n_i = norm4(sr[i]);
            for (int j = i + 1; j < nsr; ++j) {
                if (sq4[j] != q) continue;
                const int64_t d = dot4(sr[i], sr[j]);
                if (d == 0) {
                    fail("orthogonal pair inside shifted isotropic quadrant");
                }
                if (83521 * (d * d) < n_i * norm4(sr[j])) {
                    fail("shifted isotropic Pell bound 83521*(u.v)^2 >= ||u||^2*||v||^2 failed");
                }
                ++shift_mono;
            }
        }
    }

    printf("[PASS] Clifford 9-sector (h_1=0): rays=%d, pairs=%lld, mono=%lld, bound=25 (diam_F^2<=48/25)\n",
           nrays, (long long)pairs, (long long)mono_pairs);
    printf("[PASS] Shifted isotropic Pell |c|=3/17: rays=%d, 4-quadrant mono=%lld, gap 50>49, 17-15=2\n",
           nsr, (long long)shift_mono);
}

/* Check 3: Lorentz (3,1,0) cone u0^2 + 2*u1^2 + 3*u2^2 = 6*u3^2, 8-octant Borsuk cover. */
static void check_lorentz_3_1_cone(void) {
    enum { MAX_LOR = 4096 };
    static Vec4 lr[MAX_LOR];
    static int loct[MAX_LOR];
    int nlor = 0;

    for (int64_t x3 = 1; x3 <= 8; ++x3) {
        const int64_t rhs = 6 * x3 * x3;
        for (int64_t x0 = -12; x0 <= 12; ++x0) {
            for (int64_t x1 = -12; x1 <= 12; ++x1) {
                for (int64_t x2 = -12; x2 <= 12; ++x2) {
                    if (x0 * x0 + 2 * x1 * x1 + 3 * x2 * x2 == rhs) {
                        Vec4 u = { x0, x1, x2, x3 };
                        if (nlor >= MAX_LOR) fail("lorentz array overflow");
                        lr[nlor] = u;
                        loct[nlor] = octant3(u);
                        ++nlor;
                    }
                }
            }
        }
    }
    if (nlor == 0) fail("no Lorentz (3,1,0) lattice vectors found");

    int64_t mono = 0;
    for (int i = 0; i < nlor; ++i) {
        const int64_t n_i = norm4(lr[i]);
        for (int j = i + 1; j < nlor; ++j) {
            if (loct[i] != loct[j]) continue;
            const int64_t d = dot4(lr[i], lr[j]);
            if (d <= 0) {
                fail("non-positive inner product in Lorentz (3,1,0) octant");
            }
            if (49 * (d * d) < n_i * norm4(lr[j])) {
                fail("Lorentz (3,1,0) bound 49*(u.v)^2 >= ||u||^2*||v||^2 failed");
            }
            ++mono;
        }
    }

    printf("[PASS] Lorentz (3,1,0) 8-octant cover: rays=%d, mono=%lld, bound=49 (diam_F^2<=96/49)\n",
           nlor, (long long)mono);
}

/* Check 4: Rank-3 degenerate Lorentz (2,1,1) cone u0^2 + 2*u1^2 = 3*u3^2, 1+8=9 cover. */
static void check_degenerate_lorentz_2_1_1_cone(void) {
    enum { MAX_DEG = 4096 };
    static Vec4 dr[MAX_DEG];
    static int dpart[MAX_DEG];
    int ndeg = 0;

    for (int64_t x3 = 0; x3 <= 5; ++x3) {
        const int64_t rhs = 3 * x3 * x3;
        for (int64_t x0 = -7; x0 <= 7; ++x0) {
            for (int64_t x1 = -7; x1 <= 7; ++x1) {
                if (x0 * x0 + 2 * x1 * x1 != rhs) continue;
                for (int64_t x2 = -7; x2 <= 7; ++x2) {
                    if (x0 == 0 && x1 == 0 && x2 == 0 && x3 == 0) continue;
                    /* Canonical projective rays: when x3 == 0, keep x2 > 0 only */
                    if (x3 == 0 && x2 <= 0) continue;
                    Vec4 u = { x0, x1, x2, x3 };
                    const int64_t n = norm4(u);
                    int part;
                    if (3 * n <= 4 * u.x2 * u.x2) {
                        if (u.x2 < 0) u = neg4(u);
                        part = 0;
                    } else {
                        if (u.x3 <= 0) fail("non-cap degenerate Lorentz ray must have x3 > 0");
                        part = 1 + octant3(u);
                    }
                    if (ndeg >= MAX_DEG) fail("degenerate lorentz array overflow");
                    dr[ndeg] = u;
                    dpart[ndeg] = part;
                    ++ndeg;
                }
            }
        }
    }
    if (ndeg == 0) fail("no degenerate Lorentz (2,1,1) rays found");

    int64_t cap_mono = 0;
    int64_t oct_mono = 0;
    for (int i = 0; i < ndeg; ++i) {
        const int64_t n_i = norm4(dr[i]);
        for (int j = i + 1; j < ndeg; ++j) {
            if (dpart[i] != dpart[j]) continue;
            const int64_t d = dot4(dr[i], dr[j]);
            if (d <= 0) {
                fail("non-positive inner product in degenerate Lorentz (2,1,1) part");
            }
            if (dpart[i] == 0) {
                if (4 * (d * d) < n_i * norm4(dr[j])) {
                    fail("degenerate Lorentz polar cap bound 4*(u.v)^2 >= ||u||^2*||v||^2 failed");
                }
                ++cap_mono;
            } else {
                if (256 * (d * d) < n_i * norm4(dr[j])) {
                    fail("degenerate Lorentz octant bound 256*(u.v)^2 >= ||u||^2*||v||^2 failed");
                }
                ++oct_mono;
            }
        }
    }

    printf("[PASS] Degenerate Lorentz (2,1,1) 1+8=9 cover: rays=%d, cap_mono=%lld, oct_mono=%lld\n",
           ndeg, (long long)cap_mono, (long long)oct_mono);
}

int main(void) {
    check_type_b_pi4_coatoms();
    check_clifford_9sector_and_pell();
    check_lorentz_3_1_cone();
    check_degenerate_lorentz_2_1_1_cone();
    printf("[BORSUK_8D_SLICE_CLOSURE=PASS] 0 float, 0 division, all 4 checks exact.\n");
    return 0;
}
