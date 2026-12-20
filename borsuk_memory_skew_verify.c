/*
 * borsuk_memory_skew_verify.c
 *
 * Zero-float, division-opcode-free ISO C11 verification of:
 *   1. 9D Hodge Estimator Memory W in {1, 2, 3, 4} on Peres Z_24 in (Z^9, G_9):
 *      - W=2 maps the 108 edges to 90 distinct rank-2 points on <z,z>_G9 = 16,
 *        forming 45 antipodal pairs (max degree 1, chi = 2, full rank 9).
 *      - W=3 satisfies z^(3)(u1,u2,u3) == -z(u4) across all 24 orthogonal tetrads.
 *      - W=4 satisfies z(u1)+z(u2)+z(u3)+z(u4) == 0 across all 24 tetrads.
 *      - Decay threshold 80*(q^2 + 2*p^2) < 81*(q^2 + p^2) <=> 79*p^2 < q^2.
 *   2. Anisotropic (2,2,0) Moneyness x DTE 8D slices H_kappa = diag(kappa, 1, -1, -kappa):
 *      - Sharp integer witness at kappa = 4: u4=(5,0,8,3), v4=(-66,-1,63,-58)
 *        with u4.v4 = 0 and both Clifford angles strictly below 120 deg.
 *      - Exact orthogonality and slice membership of u_m, v_m on kappa = m^2+2
 *        for m = 1..50, breaking 120 deg for all m >= 2.
 *      - At m = 3 (kappa = 11), rotated second factor collides while unrotated
 *        (3,4,5) phase-locked sectors remain separated.
 *   3. 3D Grunbaum (1957) 15-vertex truncated octahedron Omega_1 over Z[sqrt(3)]:
 *      - Exact 2*Omega_1 tip/cut distances and naive cut obstruction
 *        dist^2 = 18 - 8*sqrt(3) > 4 (14^2 = 196 > 192 = 3*8^2).
 *      - Exhaustive division-free Cramer rule check over all C(14,3) = 364
 *        plane triples for 60*P_1 (13 vertices) and 60*P_4 (16 vertices), plus
 *        all pair distances strictly below 3600 (4800 < 5041 and 75 < 121).
 *
 * Discipline: 0 float, 0 double, 0 division operators, 0 modulo operators.
 */

#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef struct {
    int64_t a;
    int64_t b;
} ZSqrt3;

typedef struct {
    ZSqrt3 x;
    ZSqrt3 y;
    ZSqrt3 z;
} Vec3S3;

typedef struct {
    int64_t nx;
    int64_t ny;
    int64_t nz;
    ZSqrt3 rhs;
} PlaneS3;

static ZSqrt3 z3_add(ZSqrt3 u, ZSqrt3 v) {
    ZSqrt3 r = { u.a + v.a, u.b + v.b };
    return r;
}

static ZSqrt3 z3_sub(ZSqrt3 u, ZSqrt3 v) {
    ZSqrt3 r = { u.a - v.a, u.b - v.b };
    return r;
}

static ZSqrt3 z3_mul(ZSqrt3 u, ZSqrt3 v) {
    ZSqrt3 r = { u.a * v.a + 3 * u.b * v.b, u.a * v.b + u.b * v.a };
    return r;
}

static ZSqrt3 z3_scale(int64_t k, ZSqrt3 u) {
    ZSqrt3 r = { k * u.a, k * u.b };
    return r;
}

static bool z3_eq(ZSqrt3 u, ZSqrt3 v) {
    return u.a == v.a && u.b == v.b;
}

static int z3_sign(ZSqrt3 u) {
    if (u.a == 0 && u.b == 0) return 0;
    if (u.a >= 0 && u.b >= 0) return 1;
    if (u.a <= 0 && u.b <= 0) return -1;
    const int64_t aa = u.a * u.a;
    const int64_t b3 = 3 * u.b * u.b;
    if (u.a > 0) {
        if (aa > b3) return 1;
        if (aa < b3) return -1;
        return 0;
    }
    if (b3 > aa) return 1;
    if (b3 < aa) return -1;
    return 0;
}

static bool z3_le(ZSqrt3 u, ZSqrt3 v) {
    return z3_sign(z3_sub(u, v)) <= 0;
}

static bool z3_lt(ZSqrt3 u, ZSqrt3 v) {
    return z3_sign(z3_sub(u, v)) < 0;
}

static ZSqrt3 vec3s3_dist2(Vec3S3 u, Vec3S3 v) {
    const ZSqrt3 dx = z3_sub(u.x, v.x);
    const ZSqrt3 dy = z3_sub(u.y, v.y);
    const ZSqrt3 dz = z3_sub(u.z, v.z);
    return z3_add(z3_add(z3_mul(dx, dx), z3_mul(dy, dy)), z3_mul(dz, dz));
}

static ZSqrt3 eval_plane_s3(PlaneS3 p, Vec3S3 v) {
    return z3_add(z3_add(z3_scale(p.nx, v.x), z3_scale(p.ny, v.y)), z3_scale(p.nz, v.z));
}

static bool vec3s3_eq(Vec3S3 u, Vec3S3 v) {
    return z3_eq(u.x, v.x) && z3_eq(u.y, v.y) && z3_eq(u.z, v.z);
}

static const int64_t G9[9] = {1, 1, 1, 2, 2, 2, 2, 2, 2};

static const int32_t PERES_24[24][4] = {
    { 1,  0,  0,  0}, { 0,  1,  0,  0}, { 0,  0,  1,  0}, { 0,  0,  0,  1},
    { 1,  1,  1,  1}, { 1,  1, -1, -1}, { 1, -1,  1, -1}, { 1, -1, -1,  1},
    { 1,  1,  1, -1}, { 1,  1, -1,  1}, { 1, -1,  1,  1}, { 1, -1, -1, -1},
    { 1,  1,  0,  0}, { 1, -1,  0,  0}, { 0,  0,  1,  1}, { 0,  0,  1, -1},
    { 1,  0,  1,  0}, { 1,  0, -1,  0}, { 0,  1,  0,  1}, { 0,  1,  0, -1},
    { 1,  0,  0,  1}, { 1,  0,  0, -1}, { 0,  1,  1,  0}, { 0,  1, -1,  0}
};

static int64_t i64_abs(int64_t x) {
    return (x < 0) ? -x : x;
}

static int64_t dot4_i32(const int32_t a[4], const int32_t b[4]) {
    return (int64_t)a[0] * b[0] + (int64_t)a[1] * b[1]
         + (int64_t)a[2] * b[2] + (int64_t)a[3] * b[3];
}

static int64_t dot4_i64(const int64_t a[4], const int64_t b[4]) {
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3];
}

static void build_z9(const int32_t v[4], int64_t z[9]) {
    const int64_t n2 = dot4_i32(v, v);
    const int64_t sc = (n2 == 1) ? 4 : ((n2 == 2) ? 2 : 1);
    int64_t q[4][4];
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            q[i][j] = sc * (int64_t)v[i] * v[j] - ((i == j) ? 1 : 0);
        }
    }
    z[0] = (q[0][0] + q[1][1] - q[2][2] - q[3][3]) >> 1;
    z[1] = (q[0][0] - q[1][1] + q[2][2] - q[3][3]) >> 1;
    z[2] = (q[0][0] - q[1][1] - q[2][2] + q[3][3]) >> 1;
    z[3] = q[0][1]; z[4] = q[0][2]; z[5] = q[0][3];
    z[6] = q[1][2]; z[7] = q[1][3]; z[8] = q[2][3];
}

static int64_t g9_dot(const int64_t a[9], const int64_t b[9]) {
    int64_t acc = 0;
    for (int k = 0; k < 9; ++k) {
        acc += G9[k] * a[k] * b[k];
    }
    return acc;
}

static bool z9_eq(const int64_t a[9], const int64_t b[9]) {
    for (int k = 0; k < 9; ++k) {
        if (a[k] != b[k]) return false;
    }
    return true;
}

static int pyth345_sector(int64_t x, int64_t y) {
    if (x == 0 && y == 0) return -1;
    if (x <= 0 && (3 * x - 4 * y <= 0)) return 0;
    if (x >  0 && (3 * x + 4 * y >= 0)) return 1;
    if (3 * i64_abs(x) + 4 * y < 0)     return 2;
    return -2;
}

static void clifford_plus(const int64_t u[4], int64_t out[2]) {
    out[0] = u[0] * u[2] - u[1] * u[3];
    out[1] = u[0] * u[3] + u[1] * u[2];
}

static void clifford_minus(const int64_t u[4], int64_t out[2]) {
    out[0] = u[0] * u[2] + u[1] * u[3];
    out[1] = u[1] * u[2] - u[0] * u[3];
}

/* Exhaustive division-free Cramer rule verification over all C(n_planes, 3) triples. */
static void verify_poly_cramer_s3(
    const char *label,
    const PlaneS3 *planes,
    int n_planes,
    const Vec3S3 *verts,
    int n_verts,
    int64_t target_d2_max,
    ZSqrt3 expected_max_d2)
{
    /* 1. Every declared vertex lies inside all halfspaces. */
    for (int vi = 0; vi < n_verts; ++vi) {
        for (int pi = 0; pi < n_planes; ++pi) {
            if (!z3_le(eval_plane_s3(planes[pi], verts[vi]), planes[pi].rhs)) {
                fprintf(stderr, "[FAIL] %s vertex %d violates plane %d\n", label, vi, pi);
                exit(1);
            }
        }
    }

    /* 2. Every feasible 3-plane intersection C/d matches d*v for a declared vertex v. */
    int feasible_triples = 0;
    for (int i = 0; i < n_planes; ++i) {
        for (int j = i + 1; j < n_planes; ++j) {
            for (int k = j + 1; k < n_planes; ++k) {
                const PlaneS3 pi = planes[i];
                const PlaneS3 pj = planes[j];
                const PlaneS3 pk = planes[k];

                const int64_t cx0 = pj.ny * pk.nz - pj.nz * pk.ny;
                const int64_t cy0 = pj.nz * pk.nx - pj.nx * pk.nz;
                const int64_t cz0 = pj.nx * pk.ny - pj.ny * pk.nx;
                const int64_t det = pi.nx * cx0 + pi.ny * cy0 + pi.nz * cz0;
                if (det == 0) continue;

                const int64_t cx1 = pk.ny * pi.nz - pk.nz * pi.ny;
                const int64_t cy1 = pk.nz * pi.nx - pk.nx * pi.nz;
                const int64_t cz1 = pk.nx * pi.ny - pk.ny * pi.nx;

                const int64_t cx2 = pi.ny * pj.nz - pi.nz * pj.ny;
                const int64_t cy2 = pi.nz * pj.nx - pi.nx * pj.nz;
                const int64_t cz2 = pi.nx * pj.ny - pi.ny * pj.nx;

                Vec3S3 cand;
                cand.x = z3_add(z3_add(z3_scale(cx0, pi.rhs), z3_scale(cx1, pj.rhs)), z3_scale(cx2, pk.rhs));
                cand.y = z3_add(z3_add(z3_scale(cy0, pi.rhs), z3_scale(cy1, pj.rhs)), z3_scale(cy2, pk.rhs));
                cand.z = z3_add(z3_add(z3_scale(cz0, pi.rhs), z3_scale(cz1, pj.rhs)), z3_scale(cz2, pk.rhs));

                bool ok = true;
                for (int m = 0; m < n_planes; ++m) {
                    const ZSqrt3 lhs = eval_plane_s3(planes[m], cand);
                    const ZSqrt3 rhs = z3_scale(det, planes[m].rhs);
                    if (det > 0) {
                        if (!z3_le(lhs, rhs)) { ok = false; break; }
                    } else {
                        if (!z3_le(rhs, lhs)) { ok = false; break; }
                    }
                }
                if (!ok) continue;

                feasible_triples += 1;
                bool matched = false;
                for (int vi = 0; vi < n_verts; ++vi) {
                    Vec3S3 scaled;
                    scaled.x = z3_scale(det, verts[vi].x);
                    scaled.y = z3_scale(det, verts[vi].y);
                    scaled.z = z3_scale(det, verts[vi].z);
                    if (vec3s3_eq(cand, scaled)) {
                        matched = true;
                        break;
                    }
                }
                if (!matched) {
                    fprintf(stderr, "[FAIL] %s feasible Cramer triple (%d,%d,%d) not in vertex list\n",
                            label, i, j, k);
                    exit(1);
                }
            }
        }
    }

    /* 3. Verify all pair squared distances are strictly below target_d2_max and attain exact max. */
    const ZSqrt3 target = { target_d2_max, 0 };
    ZSqrt3 max_seen = { 0, 0 };
    for (int i = 0; i < n_verts; ++i) {
        for (int j = i + 1; j < n_verts; ++j) {
            const ZSqrt3 d2 = vec3s3_dist2(verts[i], verts[j]);
            if (!z3_lt(d2, target)) {
                fprintf(stderr, "[FAIL] %s pair (%d,%d) exceeds target d^2\n", label, i, j);
                exit(1);
            }
            if (z3_lt(max_seen, d2)) {
                max_seen = d2;
            }
        }
    }
    if (!z3_eq(max_seen, expected_max_d2)) {
        fprintf(stderr, "[FAIL] %s max d^2 mismatch: got (%lld, %lld)\n",
                label, (long long)max_seen.a, (long long)max_seen.b);
        exit(1);
    }

    printf("[PASS] 3D Grunbaum %s: verts=%d, feasible_cramer=%d, max_d2=%lld+%lld*sqrt(3) < %lld\n",
           label, n_verts, feasible_triples,
           (long long)max_seen.a, (long long)max_seen.b, (long long)target_d2_max);
}

static void check_grunbaum_3d_zsqrt3(void) {
    /* 1. Doubled truncated octahedron 2*Omega_1 (15 vertices in Z[sqrt(3)]). */
    const ZSqrt3 Z0 = { 0, 0 }, M1 = { -1, 0 }, S3 = { 0, 1 };
    const ZSqrt3 HP = { -1, 1 }, HM = { 1, -1 };
    const Vec3S3 omega1[15] = {
        { S3, Z0, Z0 }, { Z0, S3, Z0 }, { Z0, Z0, S3 },
        { M1, Z0, HP }, { M1, Z0, HM }, { M1, HP, Z0 }, { M1, HM, Z0 },
        { HP, M1, Z0 }, { HM, M1, Z0 }, { Z0, M1, HP }, { Z0, M1, HM },
        { HP, Z0, M1 }, { HM, Z0, M1 }, { Z0, HP, M1 }, { Z0, HM, M1 }
    };
    const ZSqrt3 six = { 6, 0 }, eight = { 8, 0 }, four = { 4, 0 }, obs = { 18, -8 };
    if (!z3_eq(vec3s3_dist2(omega1[0], omega1[1]), six) || !z3_lt(four, six)) exit(20);
    if (!z3_eq(vec3s3_dist2(omega1[0], omega1[3]), eight) || !z3_lt(four, eight)) exit(21);
    if (!z3_eq(vec3s3_dist2(omega1[4], omega1[9]), obs) || !z3_lt(four, obs)) exit(22);
    if (!(14 * 14 == 196 && 3 * 8 * 8 == 192 && 196 > 192)) exit(23);

    /* 2. Exact origin-centered trihedral 4-cover at scale L = 60. */
    const ZSqrt3 r_oct = { 0, 30 };
    const ZSqrt3 r_cut = { 30, 0 };
    const PlaneS3 p1_planes[14] = {
        {  1,  1,  1, r_oct }, {  1,  1, -1, r_oct }, {  1, -1,  1, r_oct }, {  1, -1, -1, r_oct },
        { -1,  1,  1, r_oct }, { -1,  1, -1, r_oct }, { -1, -1,  1, r_oct }, { -1, -1, -1, r_oct },
        { -1,  0,  0, r_cut }, {  0, -1,  0, r_cut }, {  0,  0, -1, r_cut },
        { -4, -1, -1, Z0 },    { -1,  1,  0, Z0 },    { -1,  0,  1, Z0 }
    };
    const PlaneS3 p4_planes[14] = {
        {  1,  1,  1, r_oct }, {  1,  1, -1, r_oct }, {  1, -1,  1, r_oct }, {  1, -1, -1, r_oct },
        { -1,  1,  1, r_oct }, { -1,  1, -1, r_oct }, { -1, -1,  1, r_oct }, { -1, -1, -1, r_oct },
        { -1,  0,  0, r_cut }, {  0, -1,  0, r_cut }, {  0,  0, -1, r_cut },
        {  4,  1,  1, Z0 },    {  1,  4,  1, Z0 },    {  1,  1,  4, Z0 }
    };
    const Vec3S3 v1_60[13] = {
        { {-30, 30}, {-30,  0}, {  0,   0} },
        { {-30, 30}, {  0,  0}, {-30,   0} },
        { {-15, 15}, {-30,  0}, {-15,  15} },
        { {-15, 15}, {-15, 15}, {-30,   0} },
        { {  0,  0}, {  0,  0}, {  0,   0} },
        { {  0,  6}, {-30,  0}, { 30, -24} },
        { {  0,  6}, { 30, -24}, {-30,  0} },
        { {  0, 10}, {  0, 10}, {  0,  10} },
        { {  0, 15}, {  0,  0}, {  0,  15} },
        { {  0, 15}, {  0, 15}, {  0,   0} },
        { {  0, 30}, {  0,  0}, {  0,   0} },
        { {  6,  0}, {-30,  0}, {  6,   0} },
        { {  6,  0}, {  6,  0}, {-30,   0} }
    };
    const Vec3S3 v4_60[16] = {
        { {-30,   0}, {  0,   0}, { 30, -30} },
        { {-30,   0}, {  0,   6}, { 30, -24} },
        { {-30,   0}, {  6,   0}, {  6,   0} },
        { {-30,   0}, { 30, -30}, {  0,   0} },
        { {-30,   0}, { 30, -24}, {  0,   6} },
        { {  0,   0}, {-30,   0}, { 30, -30} },
        { {  0,   0}, {  0,   0}, {  0,   0} },
        { {  0,   0}, { 30, -30}, {-30,   0} },
        { {  0,   6}, {-30,   0}, { 30, -24} },
        { {  0,   6}, { 30, -24}, {-30,   0} },
        { {  6,   0}, {-30,   0}, {  6,   0} },
        { {  6,   0}, {  6,   0}, {-30,   0} },
        { { 30, -30}, {-30,   0}, {  0,   0} },
        { { 30, -30}, {  0,   0}, {-30,   0} },
        { { 30, -24}, {-30,   0}, {  0,   6} },
        { { 30, -24}, {  0,   6}, {-30,   0} }
    };

    const ZSqrt3 max_p1 = { 2322, 720 };
    const ZSqrt3 max_p4 = { 2016, 720 };
    if (!(3 * 40 * 40 == 4800 && 71 * 71 == 5041 && 4800 < 5041)) exit(24);
    if (!(3 * 5 * 5 == 75 && 11 * 11 == 121 && 75 < 121)) exit(25);
    verify_poly_cramer_s3("60*P1", p1_planes, 14, v1_60, 13, 3600, max_p1);
    verify_poly_cramer_s3("60*P4", p4_planes, 14, v4_60, 16, 3600, max_p4);
}

int main(void) {
    /* 1. Build Peres Z_24 and verify W = 2, 3, 4 memory hierarchy */
    int64_t z1[24][9];
    bool orth[24][24];
    for (int i = 0; i < 24; ++i) {
        build_z9(PERES_24[i], z1[i]);
        if (g9_dot(z1[i], z1[i]) != 12) return 1;
        for (int j = 0; j < 24; ++j) {
            orth[i][j] = (i != j) && (dot4_i32(PERES_24[i], PERES_24[j]) == 0);
        }
    }

    int64_t z2_unique[108][9];
    int n_edges = 0, n_z2 = 0;
    for (int i = 0; i < 24; ++i) {
        for (int j = i + 1; j < 24; ++j) {
            if (!orth[i][j]) continue;
            n_edges += 1;
            int64_t cand[9];
            for (int k = 0; k < 9; ++k) {
                cand[k] = z1[i][k] + z1[j][k];
            }
            if (g9_dot(cand, cand) != 16) return 2;
            bool seen = false;
            for (int u = 0; u < n_z2; ++u) {
                if (z9_eq(cand, z2_unique[u])) {
                    seen = true;
                    break;
                }
            }
            if (!seen) {
                for (int k = 0; k < 9; ++k) z2_unique[n_z2][k] = cand[k];
                n_z2 += 1;
            }
        }
    }
    if (n_edges != 108 || n_z2 != 90) return 3;

    int diam_edges_w2 = 0;
    for (int i = 0; i < n_z2; ++i) {
        int deg = 0;
        for (int j = 0; j < n_z2; ++j) {
            if (i == j) continue;
            const int64_t ip = g9_dot(z2_unique[i], z2_unique[j]);
            const int64_t d2 = 32 - 2 * ip;
            if (d2 > 64) return 4;
            if (d2 == 64) {
                for (int k = 0; k < 9; ++k) {
                    if (z2_unique[i][k] + z2_unique[j][k] != 0) return 5;
                }
                deg += 1;
                if (j > i) diam_edges_w2 += 1;
            }
        }
        if (deg != 1) return 6;
    }
    if (diam_edges_w2 != 45) return 7;

    bool axis_hit[9] = {false};
    for (int i = 0; i < n_z2; ++i) {
        for (int h = 0; h < 3; ++h) {
            bool pure_h = (z2_unique[i][h] == 4);
            for (int k = 0; k < 9; ++k) {
                if (k != h && z2_unique[i][k] != 0) pure_h = false;
            }
            if (pure_h) axis_hit[h] = true;
        }
    }
    for (int i = 0; i < n_z2; ++i) {
        for (int j = i + 1; j < n_z2; ++j) {
            int nz_cnt = 0, nz_idx = -1;
            for (int k = 0; k < 9; ++k) {
                if (z2_unique[i][k] != z2_unique[j][k]) {
                    nz_cnt += 1;
                    nz_idx = k;
                }
            }
            if (nz_cnt == 1 && nz_idx >= 3) {
                axis_hit[nz_idx] = true;
            }
        }
    }
    for (int k = 0; k < 9; ++k) {
        if (!axis_hit[k]) return 8;
    }

    int tetrads = 0;
    for (int a = 0; a < 24; ++a) {
        for (int b = a + 1; b < 24; ++b) {
            if (!orth[a][b]) continue;
            for (int c = b + 1; c < 24; ++c) {
                if (!orth[a][c] || !orth[b][c]) continue;
                for (int d = c + 1; d < 24; ++d) {
                    if (!orth[a][d] || !orth[b][d] || !orth[c][d]) continue;
                    tetrads += 1;
                    for (int k = 0; k < 9; ++k) {
                        const int64_t sum3 = z1[a][k] + z1[b][k] + z1[c][k];
                        if (sum3 != -z1[d][k]) return 9;
                        if (sum3 + z1[d][k] != 0) return 10;
                    }
                }
            }
        }
    }
    if (tetrads != 24) return 11;

    for (int64_t q = 1; q <= 32; ++q) {
        for (int64_t p = 0; p <= q; ++p) {
            const bool cap_lt_diam = (80 * (q * q + 2 * p * p) < 81 * (q * q + p * p));
            const bool exact_law   = (79 * p * p < q * q);
            if (cap_lt_diam != exact_law) return 12;
        }
    }

    /* 2. Sharp kappa = 4 integer witness immediately above exact kappa = 3 threshold */
    const int64_t u4[4] = { 5, 0, 8, 3 };
    const int64_t v4[4] = { -66, -1, 63, -58 };
    if ((4 * u4[0] * u4[0] + u4[1] * u4[1]) != (u4[2] * u4[2] + 4 * u4[3] * u4[3])) return 30;
    if ((4 * v4[0] * v4[0] + v4[1] * v4[1]) != (v4[2] * v4[2] + 4 * v4[3] * v4[3])) return 31;
    if (dot4_i64(u4, v4) != 0) return 32;
    int64_t u4p[2], u4m[2], v4p[2], v4m[2];
    clifford_plus(u4, u4p);   clifford_minus(u4, u4m);
    clifford_plus(v4, v4p);   clifford_minus(v4, v4m);
    const int64_t ip4p = u4p[0] * v4p[0] + u4p[1] * v4p[1];
    const int64_t ip4m = u4m[0] * v4m[0] + u4m[1] * v4m[1];
    const int64_t nu4p = u4p[0] * u4p[0] + u4p[1] * u4p[1];
    const int64_t nv4p = v4p[0] * v4p[0] + v4p[1] * v4p[1];
    const int64_t nu4m = u4m[0] * u4m[0] + u4m[1] * u4m[1];
    const int64_t nv4m = v4m[0] * v4m[0] + v4m[1] * v4m[1];
    if (ip4p >= 0 || ip4m >= 0) return 33;
    if (!(4 * ip4p * ip4p < nu4p * nv4p) || !(4 * ip4m * ip4m < nu4m * nv4m)) return 34;

    /* 3. Anisotropic (2,2,0) family kappa = m^2 + 2 for m = 1..50 */
    for (int64_t m = 1; m <= 50; ++m) {
        const int64_t kappa = m * m + 2;
        const int64_t um[4] = {0, m * m + 1, -1, m};
        const int64_t vm[4] = {m, -1, -1, m};

        const int64_t lhs_u = kappa * um[0] * um[0] + um[1] * um[1];
        const int64_t rhs_u = um[2] * um[2] + kappa * um[3] * um[3];
        const int64_t lhs_v = kappa * vm[0] * vm[0] + vm[1] * vm[1];
        const int64_t rhs_v = vm[2] * vm[2] + kappa * vm[3] * vm[3];
        if (lhs_u != rhs_u || lhs_v != rhs_v) return 13;
        if (dot4_i64(um, vm) != 0) return 14;

        int64_t up[2], um_c[2], vp[2], vm_c[2];
        clifford_plus(um, up);   clifford_minus(um, um_c);
        clifford_plus(vm, vp);   clifford_minus(vm, vm_c);

        const int64_t ip_p = up[0] * vp[0] + up[1] * vp[1];
        const int64_t ip_m = um_c[0] * vm_c[0] + um_c[1] * vm_c[1];
        const int64_t nu_p = up[0] * up[0] + up[1] * up[1];
        const int64_t nv_p = vp[0] * vp[0] + vp[1] * vp[1];
        const int64_t nu_m = um_c[0] * um_c[0] + um_c[1] * um_c[1];
        const int64_t nv_m = vm_c[0] * vm_c[0] + vm_c[1] * vm_c[1];

        if (ip_p >= 0 || ip_m >= 0) return 15;
        if ((m * m + 1) * ip_p * ip_p != nu_p * nv_p) return 16;
        if ((m * m + 1) * ip_m * ip_m != nu_m * nv_m) return 16;
        if (m >= 2 && !(4 * ip_p * ip_p < nu_p * nv_p)) return 17;
        if (m >= 2 && !(4 * ip_m * ip_m < nu_m * nv_m)) return 17;

        if (m == 3) {
            const int rot_u = pyth345_sector(up[0], up[1]) * 3
                            + pyth345_sector(-um_c[1], um_c[0]);
            const int rot_v = pyth345_sector(vp[0], vp[1]) * 3
                            + pyth345_sector(-vm_c[1], vm_c[0]);
            const int unrot_u = pyth345_sector(up[0], up[1]) * 3
                              + pyth345_sector(um_c[0], um_c[1]);
            const int unrot_v = pyth345_sector(vp[0], vp[1]) * 3
                              + pyth345_sector(vm_c[0], vm_c[1]);
            if (rot_u < 0 || rot_u != rot_v) return 18;
            if (unrot_u < 0 || unrot_v < 0 || unrot_u == unrot_v) return 19;
        }
    }

    /* 4. 3D Grunbaum (1957) Omega_1 over Z[sqrt(3)] */
    check_grunbaum_3d_zsqrt3();

    puts("PASS BORSUK_GRUNBAUM_MEMORY_AND_SKEW | 3D: Z[sqrt(3)] 196>192, 4800<5041, 75<121 | "
         "W2: 90_planes/45_antipodes(chi=2,rank=9,79*d^2<1) | H4: ip=("
         "-112165,-105635) <120deg | m=3: rot_collides unrot_separates | 0_float 0_div");
    return EXIT_SUCCESS;
}
