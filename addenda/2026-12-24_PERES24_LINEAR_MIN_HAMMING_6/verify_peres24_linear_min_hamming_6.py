"""Standalone 0-float verifier for addenda/2026-12-24_PERES24_LINEAR_MIN_HAMMING_6.

Checks:
  1. Peres-24 in (Z^9, G_9): 24 points, norm^2 = 12, 108 diameter edges (d^2 = 32).
  2. 64-triple F_4 obstruction proving alpha(Peres-24) <= 5 (96 indep. 5-sets, 0 of size 6).
  3. Linear rule a = (2, 1, 0, 1, 2, -2, -1, 2, -1) mod 5: empty track 5, 4 Bo-C2 conflicts.
  4. Exact global minimum Hamming distance min d_H(c_lin, c_valid) = 6 (d = 4, 5 impossible).
  5. Exact 60-grid ROX-90 torus bijection (XOR == 0, 24/24 distinct points) on both maps.
"""

from itertools import combinations

G9 = (1, 1, 1, 2, 2, 2, 2, 2, 2)
A_VEC = (2, 1, 0, 1, 2, -2, -1, 2, -1)

TETRADS = [
    ("A",  [(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]),
    ("Be", [(1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]),
    ("Bo", [(1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (-1, 1, 1, 1)]),
    ("C2", [(1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1)]),
    ("C1", [(1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1)]),
    ("C3", [(1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0)]),
]


def dot4(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def z9_of(v):
    n2 = dot4(v, v)
    assert n2 in (1, 2, 4)
    s = 4 if n2 == 1 else (2 if n2 == 2 else 1)
    q = [[s * v[i] * v[j] - (1 if i == j else 0) for j in range(4)] for i in range(4)]
    return (
        q[0][0] + q[1][1],
        q[0][0] + q[2][2],
        q[0][0] + q[3][3],
        q[0][1],
        q[0][2],
        q[0][3],
        q[1][2],
        q[1][3],
        q[2][3],
    )


def dist2_g9(a, b):
    return sum(w * (x - y) * (x - y) for w, x, y in zip(G9, a, b))


def norm2_g9(a):
    return sum(w * x * x for w, x in zip(G9, a))


def main():
    rays = [v for _, blk in TETRADS for v in blk]
    zpts = [z9_of(v) for v in rays]
    assert len(rays) == 24 and len(set(zpts)) == 24
    assert all(norm2_g9(z) == 12 for z in zpts)

    adj = [set() for _ in range(24)]
    edges = []
    for i in range(24):
        for j in range(i + 1, 24):
            d2 = dist2_g9(zpts[i], zpts[j])
            is_orth = dot4(rays[i], rays[j]) == 0
            assert (d2 == 32) == is_orth
            if is_orth:
                adj[i].add(j)
                adj[j].add(i)
                edges.append((i, j))
    assert len(edges) == 108

    # Six disjoint K_4 tetrads and 64-triple obstruction (alpha <= 5)
    for b in range(6):
        blk = range(4 * b, 4 * b + 4)
        for i, j in combinations(blk, 2):
            assert j in adj[i]

    wiped_triples = 0
    for i0 in range(0, 4):
        for i1 in range(4, 8):
            for i2 in range(8, 12):
                wiped = False
                for c_blk in (12, 16, 20):
                    if all((v in adj[i0]) or (v in adj[i1]) or (v in adj[i2]) for v in range(c_blk, c_blk + 4)):
                        wiped = True
                        break
                assert wiped
                wiped_triples += 1
    assert wiped_triples == 64

    indep5 = sum(
        1 for s in combinations(range(24), 5)
        if all(j not in adj[i] for i, j in combinations(s, 2))
    )
    indep6 = sum(
        1 for s in combinations(range(24), 6)
        if all(j not in adj[i] for i, j in combinations(s, 2))
    )
    assert indep5 == 96 and indep6 == 0

    # Linear rule c_lin in {0..4} (0 = unused track 5)
    c_lin = [sum(ai * zi for ai, zi in zip(A_VEC, z)) % 5 for z in zpts]
    assert all(c != 0 for c in c_lin)
    for k in (1, 2, 3, 4):
        assert c_lin.count(k) == 6
    conflicts = [(i, j) for (i, j) in edges if c_lin[i] == c_lin[j]]
    assert conflicts == [(8, 13), (9, 12), (10, 14), (11, 15)]
    assert all(dist2_g9(zpts[i], zpts[j]) == 32 for i, j in conflicts)

    # Exact branch-and-bound confirming d_H <= 5 impossible
    conf_verts = sorted(set(v for e in conflicts for v in e))
    order = conf_verts + [v for v in range(24) if v not in conf_verts]

    def can_color_within(budget):
        col = list(c_lin)
        assigned = [False] * 24

        def dfs(idx, used):
            if used > budget:
                return False
            if idx == 24:
                return True
            v = order[idx]
            orig = c_lin[v]
            if all((not assigned[u]) or (col[u] != orig) for u in adj[v]):
                col[v] = orig
                assigned[v] = True
                rem = sum(1 for a, b in conflicts if (not assigned[a]) and (not assigned[b]))
                if used + rem <= budget and dfs(idx + 1, used):
                    return True
                assigned[v] = False
            if used + 1 <= budget:
                for cn in (0, 1, 2, 3, 4):
                    if cn == orig:
                        continue
                    if all((not assigned[u]) or (col[u] != cn) for u in adj[v]):
                        col[v] = cn
                        assigned[v] = True
                        rem = sum(1 for a, b in conflicts if (not assigned[a]) and (not assigned[b]))
                        if used + 1 + rem <= budget and dfs(idx + 1, used + 1):
                            return True
                        assigned[v] = False
            return False

        return dfs(0, 0)

    assert not can_color_within(4)
    assert not can_color_within(5)

    # Explicit attaining proper 5-coloring at exact Hamming distance 6
    overrides = {1: 0, 4: 0, 11: 0, 12: 2, 13: 1, 14: 0}
    c_valid = [overrides.get(i, c_lin[i]) for i in range(24)]
    assert all(c_valid[i] != c_valid[j] for i, j in edges)
    assert sum(1 for i in range(24) if c_valid[i] != c_lin[i]) == 6
    max_intra = [
        max(dist2_g9(zpts[i], zpts[j]) for i, j in combinations(range(24), 2) if c_valid[i] == c_valid[j] == k)
        for k in range(5)
    ]
    assert max_intra == [24, 24, 24, 24, 24]

    # Exact 60-grid ROX-90 torus bijection (XOR == 0)
    xor_err = 0
    for col in (c_lin, c_valid):
        seen = set()
        for i in range(24):
            j = (i >> 2) + 1
            k = 5 if col[i] == 0 else col[i]
            u = 5 * (2 * j - 1)
            r = 6 * (2 * k - 1)
            x = (2 * u + 60 - r) % 60
            r_rec = (2 * u + 60 - x) % 60
            xor_err |= (r ^ r_rec)
            seen.add((x, u))
        assert len(seen) == 24
    assert xor_err == 0

    print(
        "[PASS] PERES24_LINEAR_MIN_HAMMING_6 | 24 pts 108 edges | "
        "64/64 triples wipe C-tetrad (alpha<=5, n5=96, n6=0) | "
        "min_dH=6 (d<=5 impossible, max_intra=24) | ROX-90 60-grid XOR=0 (24/24)"
    )


if __name__ == "__main__":
    main()
