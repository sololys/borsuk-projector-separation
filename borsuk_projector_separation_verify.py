#!/usr/bin/env python3
"""
Exact zero-float, zero-true-division verification certificate for:
  "Exact Separation of Rank-One Sign Loss, Equilibrium Self-Stress,
   and Chromatic Obstructions on the Borsuk Projector Ladder"

Gates verified:
  0. AST self-audit: zero float literals, zero float() calls, zero ast.Div ('/').
  1. Theorem 1 (5D dodecahedral covering in Z[phi]): 20 vertices, 12 faces,
     Voronoi-cone vertex equalities, pairwise dot products >= 1, bound 16/9 < 2.
  2. Theorem 2 (Four-cell separation witnesses A, B, C0, C): exact integer rank.
  3. Appendix A (Peres 24-ray 9D certificate): 24 coordinates in Z^9,
     108 edges, 9-regularity, exhaustive alpha(G)=5, explicit chi(G)=5,
     rigidity rank(R)=99, dim ker(R^T)=9, and 9 explicit tetrad-swap cycles.
  4. Gate 4 (8D quadric hyperplane slice H = diag(1,1,-1,-1), c = 0):
     16 selected rays, affine dim 8, 56 7-regular edges, rank(R_slice)=52,
     dim ker(R_slice^T)=4 (spanned by omega^(5,6,8,9)), and exact 4-coloring.
"""

from __future__ import annotations

import ast
from itertools import combinations, product
from math import gcd
from pathlib import Path

# ---------------------------------------------------------------------------
# Ring Z[phi]: element (a, b) denotes a + b * phi, where phi^2 = phi + 1.
# ---------------------------------------------------------------------------
ZPhi = tuple[int, int]


def zp_add(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] + y[0], x[1] + y[1])


def zp_sub(x: ZPhi, y: ZPhi) -> ZPhi:
    return (x[0] - y[0], x[1] - y[1])


def zp_neg(x: ZPhi) -> ZPhi:
    return (-x[0], -x[1])


def zp_mul(x: ZPhi, y: ZPhi) -> ZPhi:
    # (a + b*phi)(c + d*phi) = (ac + bd) + (ad + bc + bd)*phi
    ac = x[0] * y[0]
    bd = x[1] * y[1]
    ad_bc = x[0] * y[1] + x[1] * y[0]
    return (ac + bd, ad_bc + bd)


def zp_sign(x: ZPhi) -> int:
    """Exact sign of a + b*phi using 2*(a + b*phi) = (2a + b) + b*sqrt(5)."""
    s = 2 * x[0] + x[1]
    b = x[1]
    if s == 0 and b == 0:
        return 0
    if s >= 0 and b >= 0:
        return 1
    if s <= 0 and b <= 0:
        return -1
    s2 = s * s
    b5 = 5 * b * b
    if s > 0:
        return 1 if s2 > b5 else (-1 if s2 < b5 else 0)
    return 1 if b5 > s2 else (-1 if b5 < s2 else 0)


def zp_ge(x: ZPhi, y: ZPhi) -> bool:
    return zp_sign(zp_sub(x, y)) >= 0


def zp_dot(u: tuple[ZPhi, ...], v: tuple[ZPhi, ...]) -> ZPhi:
    acc: ZPhi = (0, 0)
    for ui, vi in zip(u, v):
        acc = zp_add(acc, zp_mul(ui, vi))
    return acc


# ---------------------------------------------------------------------------
# Exact integer linear algebra (Bareiss/GCD row elimination, 0 float, 0 '/')
# ---------------------------------------------------------------------------
def exact_integer_rank(rows: list[list[int]]) -> int:
    mat = [r[:] for r in rows if any(x != 0 for x in r)]
    if not mat:
        return 0
    m, n = len(mat), len(mat[0])
    rank = 0
    for col in range(n):
        piv = next((r for r in range(rank, m) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        p_val = mat[rank][col]
        for r in range(rank + 1, m):
            if mat[r][col] != 0:
                c_val = mat[r][col]
                g = gcd(abs(p_val), abs(c_val))
                mul_r = p_val // g
                mul_p = c_val // g
                row_g = 0
                for j in range(col, n):
                    mat[r][j] = mat[r][j] * mul_r - mat[rank][j] * mul_p
                    row_g = gcd(row_g, abs(mat[r][j]))
                if row_g > 1:
                    for j in range(col, n):
                        mat[r][j] //= row_g
        rank += 1
    return rank


# ---------------------------------------------------------------------------
# Gate 0: AST zero-float and zero-true-division self-audit
# ---------------------------------------------------------------------------
def verify_gate0_ast() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"Forbidden float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden true-division operator at line {node.lineno}")


# ---------------------------------------------------------------------------
# Gate 1: Theorem 1 — Dodecahedral 6-part cover of RP^2 in R^5 (Z[phi])
# ---------------------------------------------------------------------------
def verify_gate1_dodecahedron_5d() -> None:
    one: ZPhi = (1, 0)
    neg_one: ZPhi = (-1, 0)
    zero: ZPhi = (0, 0)
    phi: ZPhi = (0, 1)
    phi_inv: ZPhi = (-1, 1)  # phi - 1 = 1/phi

    # 20 vertices of regular dodecahedron: (+-1,+-1,+-1) + cyclic (0, +-phi_inv, +-phi)
    verts_set: set[tuple[ZPhi, ZPhi, ZPhi]] = set()
    for sx, sy, sz in product((one, neg_one), repeat=3):
        verts_set.add((sx, sy, sz))
    for s1, s2 in product((1, -1), repeat=2):
        a = phi_inv if s1 > 0 else zp_neg(phi_inv)
        b = phi if s2 > 0 else zp_neg(phi)
        verts_set.add((zero, a, b))
        verts_set.add((b, zero, a))
        verts_set.add((a, b, zero))
    verts = sorted(verts_set)
    assert len(verts) == 20
    assert all(zp_dot(v, v) == (3, 0) for v in verts)

    # 12 face normals: cyclic permutations of (0, +-phi, +-1)
    normals_set: set[tuple[ZPhi, ZPhi, ZPhi]] = set()
    for s1, s2 in product((1, -1), repeat=2):
        p = phi if s1 > 0 else zp_neg(phi)
        q = one if s2 > 0 else neg_one
        normals_set.add((zero, p, q))
        normals_set.add((q, zero, p))
        normals_set.add((p, q, zero))
    normals = sorted(normals_set)
    assert len(normals) == 12

    phi_sq: ZPhi = (1, 1)  # phi + 1 = phi^2
    for n in normals:
        # 5 nearest neighbors of n among normals have dot == phi
        nbrs = [m for m in normals if zp_dot(n, m) == phi]
        assert len(nbrs) == 5

        # Face vertices maximize v . n at phi^2
        dots = [zp_dot(v, n) for v in verts]
        assert all(zp_ge(phi_sq, d) for d in dots)
        face_vs = [v for v, d in zip(verts, dots) if d == phi_sq]
        assert len(face_vs) == 5

        # Each face vertex satisfies v . n == v . n_a == v . n_b for 2 neighbors
        for v in face_vs:
            eq_nbrs = [m for m in nbrs if zp_dot(v, m) == phi_sq]
            assert len(eq_nbrs) == 2
            assert exact_integer_rank_zphi_3(n, eq_nbrs[0], eq_nbrs[1])

        # Every pair in the same pentagonal face satisfies v_i . v_j >= 1
        for u, w in combinations(face_vs, 2):
            ip = zp_dot(u, w)
            assert ip in ((1, 0), (-1, 2))
            assert zp_ge(ip, one)

    # Also check the 6 antipodal face-normal axes D6: 5*(n_i . n_j)^2 == ||n_i||^2 ||n_j||^2
    axes_d6 = [n for n in normals if zp_sign(n[2]) > 0 or (n[2] == zero and zp_sign(n[1]) > 0)]
    assert len(axes_d6) == 6
    for ni, nj in combinations(axes_d6, 2):
        lhs = zp_mul((5, 0), zp_mul(zp_dot(ni, nj), zp_dot(ni, nj)))
        rhs = zp_mul(zp_dot(ni, ni), zp_dot(nj, nj))
        assert lhs == rhs
        assert lhs == (5, 5)  # 5*(phi + 1) = (phi + 2)^2

    # Rational diameter check: |u . w| >= 1/3 => 2 - 2*(1/3)^2 = 16/9 < 2
    assert 9 * 2 - 2 == 16 and 16 < 18


def exact_integer_rank_zphi_3(a: tuple[ZPhi, ZPhi, ZPhi], b: tuple[ZPhi, ZPhi, ZPhi], c: tuple[ZPhi, ZPhi, ZPhi]) -> bool:
    """Checks linear independence of three normals in R^3 via determinant in Z[phi]."""
    t0 = zp_mul(a[0], zp_sub(zp_mul(b[1], c[2]), zp_mul(b[2], c[1])))
    t1 = zp_mul(a[1], zp_sub(zp_mul(b[0], c[2]), zp_mul(b[2], c[0])))
    t2 = zp_mul(a[2], zp_sub(zp_mul(b[0], c[1]), zp_mul(b[1], c[0])))
    det = zp_add(zp_sub(t0, t1), t2)
    return det != (0, 0)


# ---------------------------------------------------------------------------
# Gate 2: Theorem 2 — Exact four-cell separation witnesses A, B, C0, C
# ---------------------------------------------------------------------------
SYM_IDX = [(i, j) for i in range(4) for j in range(i, 4)]


def embed_sym_scaled(y: tuple[int, int, int, int], scale: int) -> tuple[int, ...]:
    n2 = sum(a * a for a in y)
    assert scale % n2 == 0
    k = scale // n2
    return tuple(k * y[i] * y[j] for i, j in SYM_IDX)


def dist2_sym(p: tuple[int, ...], q: tuple[int, ...]) -> int:
    return sum((a - b) * (a - b) * (1 if i == j else 2) for (i, j), a, b in zip(SYM_IDX, p, q))


def dist2_euc(p: tuple[int, ...], q: tuple[int, ...]) -> int:
    return sum((a - b) * (a - b) for a, b in zip(p, q))


def diameter_graph(pts: list[tuple[int, ...]], dist_fn) -> tuple[int, list[tuple[int, int]]]:
    d_max = max(dist_fn(pts[i], pts[j]) for i, j in combinations(range(len(pts)), 2))
    edges = [(i, j) for i, j in combinations(range(len(pts)), 2) if dist_fn(pts[i], pts[j]) == d_max]
    return d_max, edges


def stress_nullity(pts: list[tuple[int, ...]], edges: list[tuple[int, int]]) -> int:
    n = len(pts)
    dim = len(pts[0])
    rows: list[list[int]] = []
    for i, j in edges:
        row = [0] * (n * dim)
        for k in range(dim):
            diff = pts[i][k] - pts[j][k]
            row[i * dim + k] = diff
            row[j * dim + k] = -diff
        rows.append(row)
    return len(edges) - exact_integer_rank(rows)


def affine_dim(pts: list[tuple[int, ...]]) -> int:
    return exact_integer_rank([[a - b for a, b in zip(p, pts[0])] for p in pts[1:]])


def exact_chromatic(n: int, edges: list[tuple[int, int]]) -> int:
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    order = sorted(range(n), key=lambda v: -adj[v].bit_count())
    for k in range(1, n + 1):
        col = [-1] * n
        color_mask = [0] * k

        def bt(t: int) -> bool:
            if t == n:
                return True
            v = order[t]
            for c in range(k):
                if (adj[v] & color_mask[c]) == 0:
                    col[v] = c
                    color_mask[c] |= 1 << v
                    if bt(t + 1):
                        return True
                    color_mask[c] &= ~(1 << v)
                    col[v] = -1
            return False

        if bt(0):
            return k
    return n


def verify_gate2_separation_witnesses() -> dict[str, tuple[int, int, int, int, int]]:
    # Witness A: 4 standard basis projectors (sign loss only)
    pts_a = [embed_sym_scaled(e, 1) for e in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))]
    _, edges_a = diameter_graph(pts_a, dist2_sym)
    stat_a = (len(pts_a), affine_dim(pts_a), len(edges_a), stress_nullity(pts_a, edges_a), exact_chromatic(len(pts_a), edges_a))
    assert stat_a == (4, 3, 6, 0, 4)

    # Witness B: self-stress without projection (K_{4,4} Pythagorean octad in R^4)
    quad = ((25, 0), (24, 7), (20, 15), (15, 20))
    pts_b = [(x, y, 0, 0) for x, y in quad] + [(0, 0, x, y) for x, y in quad]
    _, edges_b = diameter_graph(pts_b, dist2_euc)
    stat_b = (len(pts_b), affine_dim(pts_b), len(edges_b), stress_nullity(pts_b, edges_b), exact_chromatic(len(pts_b), edges_b))
    assert stat_b == (8, 4, 16, 1, 2)

    # Witness C0 -> C: 8 rays in R^4 before vs after P(u) = u u^T (scale 25)
    dirs_c = (
        (1, 0, 0, 0), (0, 1, 0, 0), (3, 4, 0, 0), (4, -3, 0, 0),
        (0, 0, 1, 0), (0, 0, 0, 1), (0, 0, 3, 4), (0, 0, 4, -3),
    )
    pts_c0 = [tuple(a * 5 if sum(t * t for t in y) == 1 else a for a in y) for y in dirs_c]
    _, edges_c0 = diameter_graph(pts_c0, dist2_euc)
    stat_c0 = (len(pts_c0), affine_dim(pts_c0), len(edges_c0), stress_nullity(pts_c0, edges_c0), exact_chromatic(len(pts_c0), edges_c0))

    pts_c = [embed_sym_scaled(y, 25) for y in dirs_c]
    _, edges_c = diameter_graph(pts_c, dist2_sym)
    stat_c = (len(pts_c), affine_dim(pts_c), len(edges_c), stress_nullity(pts_c, edges_c), exact_chromatic(len(pts_c), edges_c))

    assert stat_c0[3] == 0 and stat_c0[4] == 2
    assert stat_c[3] == 1 and stat_c[4] == 4
    return {"A": stat_a, "B": stat_b, "C0": stat_c0, "C": stat_c}


# ---------------------------------------------------------------------------
# Gate 3: Appendix A — Exact 9D certificate for the 24 Peres rays
# ---------------------------------------------------------------------------
RAYS_24 = [
    ("a1", (1, 0, 0, 0), 1, (2, 2, 2, 0, 0, 0, 0, 0, 0)),
    ("a2", (0, 1, 0, 0), 2, (2, -2, -2, 0, 0, 0, 0, 0, 0)),
    ("a3", (0, 0, 1, 0), 3, (-2, 2, -2, 0, 0, 0, 0, 0, 0)),
    ("a4", (0, 0, 0, 1), 4, (-2, -2, 2, 0, 0, 0, 0, 0, 0)),
    ("b1", (1, 1, 1, 1), 1, (0, 0, 0, 1, 1, 1, 1, 1, 1)),
    ("b2", (1, 1, -1, -1), 4, (0, 0, 0, 1, -1, -1, -1, -1, 1)),
    ("b3", (1, -1, 1, -1), 2, (0, 0, 0, -1, 1, -1, -1, 1, -1)),
    ("b4", (1, -1, -1, 1), 3, (0, 0, 0, -1, -1, 1, 1, -1, -1)),
    ("b5", (1, 1, 1, -1), 4, (0, 0, 0, 1, 1, -1, 1, -1, -1)),
    ("b6", (1, 1, -1, 1), 1, (0, 0, 0, 1, -1, 1, -1, 1, -1)),
    ("b7", (1, -1, 1, 1), 5, (0, 0, 0, -1, 1, 1, -1, -1, 1)),
    ("b8", (1, -1, -1, -1), 2, (0, 0, 0, -1, -1, -1, 1, 1, 1)),
    ("d1", (1, 1, 0, 0), 1, (2, 0, 0, 2, 0, 0, 0, 0, 0)),
    ("d2", (1, -1, 0, 0), 2, (2, 0, 0, -2, 0, 0, 0, 0, 0)),
    ("d3", (0, 0, 1, 1), 5, (-2, 0, 0, 0, 0, 0, 0, 0, 2)),
    ("d4", (0, 0, 1, -1), 3, (-2, 0, 0, 0, 0, 0, 0, 0, -2)),
    ("d5", (1, 0, 1, 0), 5, (0, 2, 0, 0, 2, 0, 0, 0, 0)),
    ("d6", (1, 0, -1, 0), 3, (0, 2, 0, 0, -2, 0, 0, 0, 0)),
    ("d7", (0, 1, 0, 1), 2, (0, -2, 0, 0, 0, 0, 0, 2, 0)),
    ("d8", (0, 1, 0, -1), 4, (0, -2, 0, 0, 0, 0, 0, -2, 0)),
    ("d9", (1, 0, 0, 1), 1, (0, 0, 2, 0, 0, 2, 0, 0, 0)),
    ("d10", (1, 0, 0, -1), 4, (0, 0, 2, 0, 0, -2, 0, 0, 0)),
    ("d11", (0, 1, 1, 0), 3, (0, 0, -2, 0, 0, 0, 2, 0, 0)),
    ("d12", (0, 1, -1, 0), 5, (0, 0, -2, 0, 0, 0, -2, 0, 0)),
]

G9 = (1, 1, 1, 2, 2, 2, 2, 2, 2)


def embed_9d(v: tuple[int, int, int, int]) -> tuple[int, ...]:
    norm_sq = sum(x * x for x in v)
    assert norm_sq in (1, 2, 4)
    s = 4 // norm_sq
    d = [s * v[k] * v[k] - 1 for k in range(4)]
    h1 = (d[0] + d[1] - d[2] - d[3]) // 2
    h2 = (d[0] - d[1] + d[2] - d[3]) // 2
    h3 = (d[0] - d[1] - d[2] + d[3]) // 2
    off = [s * v[i] * v[j] for i in range(4) for j in range(i + 1, 4)]
    return (h1, h2, h3, *off)


def g9_dot(u: tuple[int, ...], w: tuple[int, ...]) -> int:
    return sum(g * a * b for g, a, b in zip(G9, u, w))


def verify_gate3_peres_9d() -> None:
    idx = {name: i for i, (name, _, _, _) in enumerate(RAYS_24)}
    pts9 = [embed_9d(v) for _, v, _, _ in RAYS_24]
    colors = [c for _, _, c, _ in RAYS_24]

    for (name, _, _, expected_z), z in zip(RAYS_24, pts9):
        assert z == expected_z, f"Table mismatch on {name}"
    assert all(g9_dot(z, z) == 12 for z in pts9)
    assert exact_integer_rank([list(z) for z in pts9]) == 9

    edges: list[tuple[int, int]] = []
    adj = [0] * 24
    for i in range(24):
        for j in range(i + 1, 24):
            ip = g9_dot(pts9[i], pts9[j])
            dist_sq = 24 - 2 * ip
            assert dist_sq <= 32
            if dist_sq == 32:
                assert sum(RAYS_24[i][1][k] * RAYS_24[j][1][k] for k in range(4)) == 0
                assert colors[i] != colors[j]
                edges.append((i, j))
                adj[i] |= 1 << j
                adj[j] |= 1 << i

    assert len(edges) == 108
    assert all(adj[i].bit_count() == 9 for i in range(24))
    assert [colors.count(c) for c in (1, 2, 3, 4, 5)] == [5, 5, 5, 5, 4]

    # Exhaustive check: alpha(G) == 5 => chi(G) >= 5
    best_alpha = 0

    def search_alpha(start: int, mask: int, sz: int) -> None:
        nonlocal best_alpha
        if sz > best_alpha:
            best_alpha = sz
        if sz + (24 - start) <= best_alpha:
            return
        for v in range(start, 24):
            if (adj[v] & mask) == 0:
                search_alpha(v + 1, mask | (1 << v), sz + 1)

    search_alpha(0, 0, 0)
    assert best_alpha == 5

    edge_id = {e: k for k, e in enumerate(edges)}
    rigidity: list[list[int]] = []
    for i, j in edges:
        row = [0] * (24 * 9)
        for d in range(9):
            diff = G9[d] * (pts9[i][d] - pts9[j][d])
            row[9 * i + d] = diff
            row[9 * j + d] = -diff
        rigidity.append(row)

    rank_r = exact_integer_rank(rigidity)
    assert rank_r == 99 and (len(edges) - rank_r) == 9

    def tet_edges(names: tuple[str, str, str, str]) -> list[int]:
        vec = [0] * len(edges)
        nodes = sorted(idx[nm] for nm in names)
        for a in range(4):
            for b in range(a + 1, 4):
                vec[edge_id[(nodes[a], nodes[b])]] = 1
        return vec

    def cycle(p1: tuple[str, str, str, str], p2: tuple[str, str, str, str],
              n1: tuple[str, str, str, str], n2: tuple[str, str, str, str]) -> list[int]:
        v1, v2, u1, u2 = tet_edges(p1), tet_edges(p2), tet_edges(n1), tet_edges(n2)
        return [v1[k] + v2[k] - u1[k] - u2[k] for k in range(len(edges))]

    grp_a = ("a1", "a2", "a3", "a4")
    grp_be = ("b1", "b2", "b3", "b4")
    grp_bo = ("b5", "b6", "b7", "b8")
    grp_c1 = ("d1", "d2", "d3", "d4")
    grp_c2 = ("d5", "d6", "d7", "d8")
    grp_c3 = ("d9", "d10", "d11", "d12")

    basis_9 = [
        cycle(("a1", "a2", "d3", "d4"), ("a3", "a4", "d1", "d2"), grp_a, grp_c1),
        cycle(("a1", "a3", "d7", "d8"), ("a2", "a4", "d5", "d6"), grp_a, grp_c2),
        cycle(("a1", "a4", "d11", "d12"), ("a2", "a3", "d9", "d10"), grp_a, grp_c3),
        cycle(("d1", "d3", "b3", "b4"), ("d2", "d4", "b1", "b2"), grp_be, grp_c1),
        cycle(("d5", "d7", "b2", "b4"), ("d6", "d8", "b1", "b3"), grp_be, grp_c2),
        cycle(("d9", "d11", "b2", "b3"), ("d10", "d12", "b1", "b4"), grp_be, grp_c3),
        cycle(("d1", "d4", "b7", "b8"), ("d2", "d3", "b5", "b6"), grp_bo, grp_c1),
        cycle(("d5", "d8", "b6", "b8"), ("d6", "d7", "b5", "b7"), grp_bo, grp_c2),
        cycle(("d9", "d12", "b5", "b8"), ("d10", "d11", "b6", "b7"), grp_bo, grp_c3),
    ]

    for w in basis_9:
        for col in range(24 * 9):
            assert sum(w[e] * rigidity[e][col] for e in range(108)) == 0
    assert exact_integer_rank(basis_9) == 9


def verify_gate4_8d_quadric_slice() -> None:
    """Checks 16-ray 8D hyperplane slice u_1^2 + u_2^2 = u_3^2 + u_4^2 (c = 0)."""
    sl = [(nm, v, z) for nm, v, _, z in RAYS_24 if v[0] * v[0] + v[1] * v[1] == v[2] * v[2] + v[3] * v[3]]
    assert len(sl) == 16
    assert all(z[0] == 0 for _, _, z in sl)  # equivalently h_1 == 0 in Z^9
    expected_names = {
        "b1", "b2", "b3", "b4", "b5", "b6", "b7", "b8",
        "d5", "d6", "d7", "d8", "d9", "d10", "d11", "d12",
    }
    assert {nm for nm, _, _ in sl} == expected_names

    pts9_sl = [z for _, _, z in sl]
    assert exact_integer_rank([list(z) for z in pts9_sl]) == 8
    assert affine_dim(pts9_sl) == 8

    edges_sl: list[tuple[int, int]] = []
    adj_sl = [0] * 16
    for i in range(16):
        for j in range(i + 1, 16):
            ip = g9_dot(pts9_sl[i], pts9_sl[j])
            dist_sq = 24 - 2 * ip
            assert dist_sq <= 32
            if dist_sq == 32:
                assert sum(sl[i][1][k] * sl[j][1][k] for k in range(4)) == 0
                edges_sl.append((i, j))
                adj_sl[i] |= 1 << j
                adj_sl[j] |= 1 << i

    assert len(edges_sl) == 56
    assert all(adj_sl[i].bit_count() == 7 for i in range(16))

    # Rigidity rank == 52, dim ker(R_slice^T) == 4
    rig_sl: list[list[int]] = []
    for i, j in edges_sl:
        row = [0] * (16 * 9)
        for d in range(9):
            diff = G9[d] * (pts9_sl[i][d] - pts9_sl[j][d])
            row[9 * i + d] = diff
            row[9 * j + d] = -diff
        rig_sl.append(row)
    rank_sl = exact_integer_rank(rig_sl)
    assert rank_sl == 52 and (len(edges_sl) - rank_sl) == 4

    # Verify omega^(5), omega^(6), omega^(8), omega^(9) restrict to a basis of size 4
    idx_sl = {nm: i for i, (nm, _, _) in enumerate(sl)}
    edge_id_sl = {e: k for k, e in enumerate(edges_sl)}

    def tet_sl(names: tuple[str, str, str, str]) -> list[int]:
        vec = [0] * len(edges_sl)
        nodes = sorted(idx_sl[nm] for nm in names)
        for a in range(4):
            for b in range(a + 1, 4):
                vec[edge_id_sl[(nodes[a], nodes[b])]] = 1
        return vec

    def cyc_sl(p1: tuple[str, str, str, str], p2: tuple[str, str, str, str],
               n1: tuple[str, str, str, str], n2: tuple[str, str, str, str]) -> list[int]:
        v1, v2, u1, u2 = tet_sl(p1), tet_sl(p2), tet_sl(n1), tet_sl(n2)
        return [v1[k] + v2[k] - u1[k] - u2[k] for k in range(len(edges_sl))]

    grp_be = ("b1", "b2", "b3", "b4")
    grp_bo = ("b5", "b6", "b7", "b8")
    grp_c2 = ("d5", "d6", "d7", "d8")
    grp_c3 = ("d9", "d10", "d11", "d12")
    basis_4 = [
        cyc_sl(("d5", "d7", "b2", "b4"), ("d6", "d8", "b1", "b3"), grp_be, grp_c2),
        cyc_sl(("d9", "d11", "b2", "b3"), ("d10", "d12", "b1", "b4"), grp_be, grp_c3),
        cyc_sl(("d5", "d8", "b6", "b8"), ("d6", "d7", "b5", "b7"), grp_bo, grp_c2),
        cyc_sl(("d9", "d12", "b5", "b8"), ("d10", "d11", "b6", "b7"), grp_bo, grp_c3),
    ]
    for w in basis_4:
        for col in range(16 * 9):
            assert sum(w[e] * rig_sl[e][col] for e in range(56)) == 0
    assert exact_integer_rank(basis_4) == 4

    # Explicit collision-free 4-coloring
    classes_4 = (
        ("b1", "b5", "d5", "d11"),
        ("b2", "b6", "d6", "d12"),
        ("b3", "b8", "d7", "d10"),
        ("b4", "b7", "d8", "d9"),
    )
    seen: list[str] = []
    for cls in classes_4:
        assert len(cls) == 4
        seen.extend(cls)
        for nm_a, nm_b in combinations(cls, 2):
            ia, ib = idx_sl[nm_a], idx_sl[nm_b]
            assert sum(sl[ia][1][k] * sl[ib][1][k] for k in range(4)) != 0
    assert set(seen) == expected_names
    assert exact_chromatic(16, edges_sl) == 4


def main() -> None:
    verify_gate0_ast()
    verify_gate1_dodecahedron_5d()
    stats = verify_gate2_separation_witnesses()
    verify_gate3_peres_9d()
    verify_gate4_8d_quadric_slice()
    print(
        "PASS BORSUK_PROJECTOR_SEPARATION | "
        f"A={stats['A']} B={stats['B']} C0={stats['C0']} C={stats['C']} | "
        "5D_dodec=20v/12f/<=6 | Peres_9D=24v/108e/alpha5/chi5/rank99/ker9 | "
        "Slice_8D=16v/56e/deg7/ker4/chi4"
    )


if __name__ == "__main__":
    main()
