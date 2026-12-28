/*
 * verify_cp2_9balls_c11.c — Strict ISO C11 (0 float, 0 div, 0 __int128) verifier
 * of the 3-chart 8 302-leaf exact integer proof that b(CP^2) <= 9 in R^8.
 *
 * Compile and verify (0 xmm, 0 div/idiv):
 *   gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic -mgeneral-regs-only \
 *       -fsanitize=undefined,address verify_cp2_9balls_c11.c -o /tmp/cp2_9balls_c11
 */

#include <stdint.h>
#include <stdio.h>

enum {
    A_NUM = 200,
    B_DEN = 101,
    MAX_STACK = 256
};

typedef struct {
    int64_t r;
    int64_t i;
} GInt;

typedef struct {
    GInt c[3];
    int64_t norm2;
} Ray;

typedef struct {
    int32_t depth;
    int64_t S;
    int64_t c[4];
    int64_t h[4];
} Box;

static const Ray V_RAYS[9] = {
    { { { -1, -1 }, { -8, -1 }, {  9,  0 } }, 148 },
    { { {  0,  1 }, {  3,  7 }, {  9,  0 } }, 140 },
    { { { -2,  0 }, {  5, -7 }, {  9,  0 } }, 159 },
    { { { 10,  0 }, {  0, -2 }, { -7,  0 } }, 153 },
    { { {  9,  0 }, {  1,  0 }, {  4,  7 } }, 147 },
    { { {  9,  0 }, { -1,  1 }, {  4, -7 } }, 148 },
    { { { -8, -1 }, {  9,  0 }, { -1, -1 } }, 148 },
    { { {  3,  7 }, {  9,  0 }, {  2,  1 } }, 144 },
    { { {  5, -6 }, {  9,  0 }, {  0,  0 } }, 142 }
};

static inline int64_t iabs64(int64_t x) {
    return (x < 0) ? -x : x;
}

static inline int outside_disk(int64_t c0, int64_t h0, int64_t c1, int64_t h1, int64_t S) {
    int64_t a0 = iabs64(c0);
    int64_t a1 = iabs64(c1);
    int64_t m0 = (a0 <= h0) ? 0 : (a0 - h0);
    int64_t m1 = (a1 <= h1) ? 0 : (a1 - h1);
    return (m0 * m0 + m1 * m1) > (S * S);
}

static inline uint64_t fnv_mix(uint64_t h, uint64_t val) {
    return (h ^ val) * 0x100000001B3ULL;
}

int main(void) {
    for (int m = 0; m < 9; ++m) {
        int64_t n2 = 0;
        for (int j = 0; j < 3; ++j) {
            n2 += V_RAYS[m].c[j].r * V_RAYS[m].c[j].r + V_RAYS[m].c[j].i * V_RAYS[m].c[j].i;
        }
        if (n2 != V_RAYS[m].norm2) {
            fprintf(stderr, "NORM_MISMATCH m=%d\n", m);
            return 1;
        }
    }

    int32_t cert_leaves = 0;
    int32_t pruned_leaves = 0;
    int32_t max_depth = 0;
    int32_t per_ray[9] = { 0 };
    uint64_t parity_hash = 0xCBF29CE484222325ULL;

    static const int var_map[3][2] = { { 1, 2 }, { 0, 2 }, { 0, 1 } };

    for (int chart = 0; chart < 3; ++chart) {
        Box stack[MAX_STACK];
        int sp = 0;
        Box root = { 0, 1, { 0, 0, 0, 0 }, { 1, 1, 1, 1 } };
        stack[sp++] = root;

        while (sp > 0) {
            Box b = stack[--sp];
            if (outside_disk(b.c[0], b.h[0], b.c[1], b.h[1], b.S) ||
                outside_disk(b.c[2], b.h[2], b.c[3], b.h[3], b.S)) {
                pruned_leaves++;
                parity_hash = fnv_mix(parity_hash,
                    ((uint64_t)chart << 24) | ((uint64_t)(uint32_t)b.depth << 16) | 0xFFULL);
                continue;
            }

            GInt U[3];
            if (chart == 0) {
                U[0] = (GInt){ b.S, 0 };
                U[1] = (GInt){ b.c[0], b.c[1] };
                U[2] = (GInt){ b.c[2], b.c[3] };
            } else if (chart == 1) {
                U[0] = (GInt){ b.c[0], b.c[1] };
                U[1] = (GInt){ b.S, 0 };
                U[2] = (GInt){ b.c[2], b.c[3] };
            } else {
                U[0] = (GInt){ b.c[0], b.c[1] };
                U[1] = (GInt){ b.c[2], b.c[3] };
                U[2] = (GInt){ b.S, 0 };
            }

            int64_t u_norm2 = b.S * b.S + b.c[0] * b.c[0] + b.c[1] * b.c[1]
                            + b.c[2] * b.c[2] + b.c[3] * b.c[3];
            int64_t h2_sum = b.h[0] * b.h[0] + b.h[1] * b.h[1]
                           + b.h[2] * b.h[2] + b.h[3] * b.h[3];

            int winner = -1;
            int j0 = var_map[chart][0];
            int j1 = var_map[chart][1];

            for (int m = 0; m < 9; ++m) {
                int64_t nm = V_RAYS[m].norm2;
                int64_t dr = 0;
                int64_t di = 0;
                for (int j = 0; j < 3; ++j) {
                    int64_t vr = V_RAYS[m].c[j].r;
                    int64_t vi = V_RAYS[m].c[j].i;
                    dr += vr * U[j].r + vi * U[j].i;
                    di += vr * U[j].i - vi * U[j].r;
                }
                int64_t fm = A_NUM * (dr * dr + di * di) - B_DEN * nm * u_norm2;
                int64_t qterm = B_DEN * nm * h2_sum;
                if (fm <= qterm) {
                    continue;
                }
                int64_t vr0 = V_RAYS[m].c[j0].r, vi0 = V_RAYS[m].c[j0].i;
                int64_t gr0 = A_NUM * (dr * vr0 - di * vi0) - B_DEN * nm * U[j0].r;
                int64_t gi0 = A_NUM * (dr * vi0 + di * vr0) - B_DEN * nm * U[j0].i;
                int64_t vr1 = V_RAYS[m].c[j1].r, vi1 = V_RAYS[m].c[j1].i;
                int64_t gr1 = A_NUM * (dr * vr1 - di * vi1) - B_DEN * nm * U[j1].r;
                int64_t gi1 = A_NUM * (dr * vi1 + di * vr1) - B_DEN * nm * U[j1].i;

                int64_t lin = 2 * (
                    iabs64(gr0) * b.h[0] + iabs64(gi0) * b.h[1] +
                    iabs64(gr1) * b.h[2] + iabs64(gi1) * b.h[3]
                );
                if (fm > lin + qterm) {
                    winner = m;
                    break;
                }
            }

            if (winner >= 0) {
                cert_leaves++;
                per_ray[winner]++;
                if (b.depth > max_depth) {
                    max_depth = b.depth;
                }
                parity_hash = fnv_mix(parity_hash,
                    ((uint64_t)chart << 24) | ((uint64_t)(uint32_t)b.depth << 16) | (uint64_t)winner);
                parity_hash = fnv_mix(parity_hash,
                    ((uint64_t)b.S << 32) ^ ((uint64_t)b.c[0] & 0xFFFFULL) ^ (((uint64_t)b.c[1] & 0xFFFFULL) << 16));
                parity_hash = fnv_mix(parity_hash,
                    ((uint64_t)b.c[2] & 0xFFFFULL) ^ (((uint64_t)b.c[3] & 0xFFFFULL) << 16));
                continue;
            }

            if (b.depth >= 32 || sp + 2 > MAX_STACK) {
                fprintf(stderr, "UNRESOLVED_OR_STACK_OVERFLOW depth=%d sp=%d\n", b.depth, sp);
                return 2;
            }

            int axis = b.depth & 3;
            int64_t S2 = b.S;
            int64_t cs[4] = { b.c[0], b.c[1], b.c[2], b.c[3] };
            int64_t hs[4] = { b.h[0], b.h[1], b.h[2], b.h[3] };
            if (hs[axis] & 1) {
                S2 *= 2;
                for (int r = 0; r < 4; ++r) {
                    cs[r] *= 2;
                    hs[r] *= 2;
                }
            }
            int64_t nh = hs[axis] >> 1;
            Box left = { b.depth + 1, S2, { cs[0], cs[1], cs[2], cs[3] }, { hs[0], hs[1], hs[2], hs[3] } };
            Box right = left;
            left.c[axis] -= nh;
            left.h[axis] = nh;
            right.c[axis] += nh;
            right.h[axis] = nh;
            stack[sp++] = left;
            stack[sp++] = right;
        }
    }

    if (cert_leaves != 8302 || pruned_leaves != 259 || max_depth != 25) {
        fprintf(stderr, "COUNT_MISMATCH cert=%d pruned=%d max_depth=%d\n",
                cert_leaves, pruned_leaves, max_depth);
        return 3;
    }

    printf("C11_CP2_9BALLS=PASS (ratio=101/200, cert_leaves=%d, pruned=%d, max_depth=%d, PARITY_HASH=0x%016llx)\n",
           cert_leaves, pruned_leaves, max_depth, (unsigned long long)parity_hash);
    return 0;
}
