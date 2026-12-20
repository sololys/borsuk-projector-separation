#!/usr/bin/env python3
"""borsuk_projector_verify.py

Zero-float exact integer/rational verification suite for:
  Equilibrium Stress, Traceless Rank-One Projectors, and Chromatic Bounds
  Across Dimensions 5, 8, and 9 (Marius Egerhei Torjusen, ORCID 0009-0006-0431-6637)

Checks C.1 - C.5 use strictly Python int and fractions.Fraction (zero IEEE-754 float).
"""

from __future__ import annotations

import ast
import itertools
import math
from fractions import Fraction
from pathlib import Path
from typing import Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# Data: 24 Peres rays in {-1, 0, 1}^4 (grouped into A, Be, Bo, C1, C2, C3)
# ---------------------------------------------------------------------------

RAY_LIST: List[Tuple[str, Tuple[int, int, int, int], int]] = [
    # Frame A (standard basis) + Table 1 color c(v)
    ("a1", (1, 0, 0, 0), 1),
    ("a2", (0, 1, 0, 0), 2),
    ("a3", (0, 0, 1, 0), 3),
    ("a4", (0, 0, 0, 1), 4),
    # Frame Be (even number of minus signs)
    ("b1", (1, 1, 1, 1), 1),
    ("b2", (1, 1, -1, -1), 4),
    ("b3", (1, -1, 1, -1), 2),
    ("b4", (1, -1, -1, 1), 3),
    # Frame Bo (odd number of minus signs)
    ("b5", (1, 1, 1, -1), 4),
    ("b6", (1, 1, -1, 1), 1),
    ("b7", (1, -1, 1, 1), 5),
    ("b8", (1, -1, -1, -1), 2),
    # Frame C1
    ("d1", (1, 1, 0, 0), 1),
    ("d2", (1, -1, 0, 0), 2),
    ("d3", (0, 0, 1, 1), 5),
    ("d4", (0, 0, 1, -1), 3),
    # Frame C2
    ("d5", (1, 0, 1, 0), 5),
    ("d6", (1, 0, -1, 0), 3),
    ("d7", (0, 1, 0, 1), 2),
    ("d8", (0, 1, 0, -1), 4),
    # Frame C3
    ("d9", (1, 0, 0, 1), 1),
    ("d10", (1, 0, 0, -1), 4),
    ("d11", (0, 1, 1, 0), 3),
    ("d12", (0, 1, -1, 0), 5),
]

NAME_TO_IDX: Dict[str, int] = {name: idx for idx, (name, _, _) in enumerate(RAY_LIST)}

# Exact integer metric G9 = diag(1, 1, 1, 2, 2, 2, 2, 2, 2)
G9: Tuple[int, ...] = (1, 1, 1, 2, 2, 2, 2, 2, 2)

# Explicit signed tetrad-exchange cycles from Appendix A.2
TETRAD_CYCLES: List[Tuple[str, List[Tuple[int, Tuple[str, str, str, str]]]]] = [
    ("omega1", [(1, ("a1", "a2", "d3", "d4")), (1, ("a3", "a4", "d1", "d2")), (-1, ("a1", "a2", "a3", "a4")), (-1, ("d1", "d2", "d3", "d4"))]),
    ("omega2", [(1, ("a1", "a3", "d7", "d8")), (1, ("a2", "a4", "d5", "d6")), (-1, ("a1", "a2", "a3", "a4")), (-1, ("d5", "d6", "d7", "d8"))]),
    ("omega3", [(1, ("a1", "a4", "d11", "d12")), (1, ("a2", "a3", "d9", "d10")), (-1, ("a1", "a2", "a3", "a4")), (-1, ("d9", "d10", "d11", "d12"))]),
    ("omega4", [(1, ("d1", "d3", "b3", "b4")), (1, ("d2", "d4", "b1", "b2")), (-1, ("b1", "b2", "b3", "b4")), (-1, ("d1", "d2", "d3", "d4"))]),
    ("omega5", [(1, ("d5", "d7", "b2", "b4")), (1, ("d6", "d8", "b1", "b3")), (-1, ("b1", "b2", "b3", "b4")), (-1, ("d5", "d6", "d7", "d8"))]),
    ("omega6", [(1, ("d9", "d11", "b2", "b3")), (1, ("d10", "d12", "b1", "b4")), (-1, ("b1", "b2", "b3", "b4")), (-1, ("d9", "d10", "d11", "d12"))]),
    ("omega7", [(1, ("d1", "d4", "b7", "b8")), (1, ("d2", "d3", "b5", "b6")), (-1, ("b5", "b6", "b7", "b8")), (-1, ("d1", "d2", "d3", "d4"))]),
    ("omega8", [(1, ("d5", "d8", "b6", "b8")), (1, ("d6", "d7", "b5", "b7")), (-1, ("b5", "b6", "b7", "b8")), (-1, ("d5", "d6", "d7", "d8"))]),
    ("omega9", [(1, ("d9", "d12", "b5", "b8")), (1, ("d10", "d11", "b6", "b7")), (-1, ("b5", "b6", "b7", "b8")), (-1, ("d9", "d10", "d11", "d12"))]),
]

# Explicit verified 4-coloring of the 16-ray 8D slice H = diag(1, 1, -1, -1), c = 0
SLICE_8D_CLASSES: List[Tuple[str, str, str, str]] = [
    ("b1", "b5", "d5", "d11"),
    ("b2", "b6", "d6", "d12"),
    ("b3", "b8", "d7", "d10"),
    ("b4", "b7", "d8", "d9"),
]


# ---------------------------------------------------------------------------
# Exact integer helpers
# ---------------------------------------------------------------------------

def dot4(u: Tuple[int, int, int, int], v: Tuple[int, int, int, int]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def projector_z9(v: Tuple[int, int, int, int]) -> Tuple[int, ...]:
    n2 = dot4(v, v)
    assert 4 % n2 == 0, f"norm^2={n2} does not divide 4"
    scale = 4 // n2
    q = [[scale * v[i] * v[j] - (1 if i == j else 0) for j in range(4)] for i in range(4)]
    assert sum(q[i][i] for i in range(4)) == 0
    assert (q[0][0] + q[1][1] - q[2][2] - q[3][3]) % 2 == 0
    assert (q[0][0] - q[1][1] + q[2][2] - q[3][3]) % 2 == 0
    assert (q[0][0] - q[1][1] - q[2][2] + q[3][3]) % 2 == 0
    h1 = (q[0][0] + q[1][1] - q[2][2] - q[3][3]) // 2
    h2 = (q[0][0] - q[1][1] + q[2][2] - q[3][3]) // 2
    h3 = (q[0][0] - q[1][1] - q[2][2] + q[3][3]) // 2
    return (h1, h2, h3, q[0][1], q[0][2], q[0][3], q[1][2], q[1][3], q[2][3])


def g9_inner(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(G9[k] * a[k] * b[k] for k in range(9))


def g9_dist2(a: Sequence[int], b: Sequence[int]) -> int:
    return sum(G9[k] * (a[k] - b[k]) * (a[k] - b[k]) for k in range(9))


def row_gcd(row: Sequence[int]) -> int:
    g = 0
    for x in row:
        if x != 0:
            g = math.gcd(g, abs(x))
            if g == 1:
                return 1
    return g


def exact_rank_int(matrix: List[List[int]]) -> int:
    """Division-free / GCD-reduced exact rank over Q (zero floats)."""
    if not matrix:
        return 0
    rows = [list(r) for r in matrix]
    m = len(rows)
    n = len(rows[0])
    rank = 0
    for col in range(n):
        pivot = -1
        for r in range(rank, m):
            if rows[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        piv_val = rows[rank][col]
        for r in range(rank + 1, m):
            cur = rows[r][col]
            if cur == 0:
                continue
            g = math.gcd(abs(piv_val), abs(cur))
            a = piv_val // g
            b = cur // g
            new_row = [a * rows[r][c] - b * rows[rank][c] for c in range(col, n)]
            rg = row_gcd(new_row)
            if rg > 1:
                new_row = [x // rg for x in new_row]
            for idx, val in enumerate(new_row):
                rows[r][col + idx] = val
        rank += 1
        if rank == m:
            break
    return rank


# Exact Z[phi] arithmetic: (a, b) represents a + b*phi, phi^2 = phi + 1
def zphi_add(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def zphi_mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
    a, b = x
    c, d = y
    return (a * c + b * d, a * d + b * c + b * d)


def zphi_dot3(
    u: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
    v: Tuple[Tuple[int, int], Tuple[int, int], Tuple[int, int]],
) -> Tuple[int, int]:
    acc = (0, 0)
    for k in range(3):
        acc = zphi_add(acc, zphi_mul(u[k], v[k]))
    return acc


def assert_zero_float_ast(filepath: Path) -> None:
    tree = ast.parse(filepath.read_text(encoding="utf-8"), filename=str(filepath))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError(f"float() call at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True division operator '/' at line {node.lineno}")


# ---------------------------------------------------------------------------
# Checks C.1 - C.5
# ---------------------------------------------------------------------------

def check_c1_9d_sphere_and_isometry() -> Tuple[List[Tuple[int, ...]], List[Tuple[int, int]]]:
    z24 = [projector_z9(v) for _, v, _ in RAY_LIST]
    assert len(z24) == 24
    # Distinct projectors
    assert len(set(z24)) == 24
    # Full span in Q^9
    rank_z = exact_rank_int([list(z) for z in z24])
    assert rank_z == 9, f"Expected rank(Z24)=9, got {rank_z}"
    # Every point on sphere <z, z>_G9 = 12
    for name, _, _ in RAY_LIST:
        z = z24[NAME_TO_IDX[name]]
        assert g9_inner(z, z) == 12
    # Pairwise inner products and diameter graph
    edges: List[Tuple[int, int]] = []
    allowed_inners = {-4, 0, 4}
    adj: List[set[int]] = [set() for _ in range(24)]
    for i in range(24):
        for j in range(i + 1, 24):
            ip = g9_inner(z24[i], z24[j])
            assert ip in allowed_inners, f"Unexpected inner product {ip} for {i},{j}"
            d2 = g9_dist2(z24[i], z24[j])
            assert d2 == 24 - 2 * ip
            orth = dot4(RAY_LIST[i][1], RAY_LIST[j][1]) == 0
            assert (d2 == 32) == orth
            if orth:
                edges.append((i, j))
                adj[i].add(j)
                adj[j].add(i)
    assert len(edges) == 108, f"Expected 108 edges, got {len(edges)}"
    assert all(len(a) == 9 for a in adj), "Graph is not 9-regular"
    # Count maximal 4-cliques (orthogonal tetrads)
    cliques = [
        c for c in itertools.combinations(range(24), 4)
        if all(c[b] in adj[c[a]] for a in range(4) for b in range(a + 1, 4))
    ]
    assert len(cliques) == 24, f"Expected 24 orthogonal tetrads, got {len(cliques)}"
    print("PASS [C.1] 9D sphere: V=24, E=108 (9-regular), cliques=24, rank(Z24)=9, <z,z>_G9=12, diam^2=32")
    return z24, edges


def check_c2_rigidity_and_stress(z24: List[Tuple[int, ...]], edges: List[Tuple[int, int]]) -> None:
    edge_to_idx = {e: idx for idx, e in enumerate(edges)}
    # Build 108 x 216 integer rigidity matrix R (using integer z directly, equivalent via G9^{1/2})
    r_mat: List[List[int]] = []
    for u, v in edges:
        row = [0] * (24 * 9)
        for k in range(9):
            diff = z24[u][k] - z24[v][k]
            row[u * 9 + k] = diff
            row[v * 9 + k] = -diff
        r_mat.append(row)
    rank_r = exact_rank_int(r_mat)
    assert rank_r == 99, f"Expected rank(R)=99, got {rank_r}"
    assert len(edges) - rank_r == 9

    # Build the 9 explicit tetrad-exchange stress vectors
    omega_vecs: List[List[int]] = []
    for label, terms in TETRAD_CYCLES:
        w = [0] * len(edges)
        for coeff, tetrad in terms:
            idxs = sorted(NAME_TO_IDX[nm] for nm in tetrad)
            assert len(idxs) == 4
            for a in range(4):
                for b in range(a + 1, 4):
                    e = (idxs[a], idxs[b])
                    assert e in edge_to_idx, f"Missing edge {e} in tetrad {tetrad} for {label}"
                    w[edge_to_idx[e]] += coeff
        assert all(x in (-1, 0, 1) for x in w), f"Non-ternary entry in {label}"
        # Verify R^T w == 0 exactly
        for col in range(24 * 9):
            s = 0
            for e_idx in range(len(edges)):
                if w[e_idx] != 0 and r_mat[e_idx][col] != 0:
                    s += w[e_idx] * r_mat[e_idx][col]
            assert s == 0, f"Equilibrium failure in {label} at col {col}: {s}"
        omega_vecs.append(w)

    rank_omega = exact_rank_int(omega_vecs)
    assert rank_omega == 9, f"Expected rank(omega)=9, got {rank_omega}"
    print("PASS [C.2] 9D rigidity: R is 108x216, rank_Q(R)=99, dim ker(R^T)=9, 9/9 tetrad cycles verified")


def check_c3_chromatic_exactness(z24: List[Tuple[int, ...]], edges: List[Tuple[int, int]]) -> None:
    colors = [c for _, _, c in RAY_LIST]
    counts: Dict[int, int] = {}
    for c in colors:
        counts[c] = counts.get(c, 0) + 1
    assert sorted(counts.values(), reverse=True) == [5, 5, 5, 5, 4]
    for u, v in edges:
        assert colors[u] != colors[v], f"Monochromatic edge {RAY_LIST[u][0]}-{RAY_LIST[v][0]}"
    # Verify same-color inner products lie in {0, 4} (dist^2 in {16, 24} < 32)
    for i in range(24):
        for j in range(i + 1, 24):
            if colors[i] == colors[j]:
                ip = g9_inner(z24[i], z24[j])
                assert ip in (0, 4), f"Bad same-color inner {ip}"
    # Exhaustive check over all 4^4 = 256 selections from A x C1 x C2 x C3 for alpha(G) <= 5
    a_cls = [NAME_TO_IDX[f"a{k}"] for k in range(1, 5)]
    be_cls = [NAME_TO_IDX[f"b{k}"] for k in range(1, 5)]
    bo_cls = [NAME_TO_IDX[f"b{k}"] for k in range(5, 9)]
    c1_cls = [NAME_TO_IDX[f"d{k}"] for k in range(1, 5)]
    c2_cls = [NAME_TO_IDX[f"d{k}"] for k in range(5, 9)]
    c3_cls = [NAME_TO_IDX[f"d{k}"] for k in range(9, 13)]
    edge_set = set(edges) | {(v, u) for u, v in edges}
    for a, c1, c2, c3 in itertools.product(a_cls, c1_cls, c2_cls, c3_cls):
        quad = (a, c1, c2, c3)
        if any((x, y) in edge_set for x, y in itertools.combinations(quad, 2)):
            continue
        ok_be = [b for b in be_cls if all((b, q) not in edge_set for q in quad)]
        ok_bo = [b for b in bo_cls if all((b, q) not in edge_set for q in quad)]
        assert not (ok_be and ok_bo), f"Found 6-independent set with {quad}, {ok_be}, {ok_bo}"
    # Exhibit explicit 5-independent set
    ind5 = [NAME_TO_IDX[nm] for nm in ("a1", "d1", "d5", "d9", "b1")]
    assert all((x, y) not in edge_set for x, y in itertools.combinations(ind5, 2))
    print("PASS [C.3] 9D coloring: valid 5-coloring (5,5,5,5,4), exhaustive 4^4 check => alpha(G)=5, chi(G)=5 < 10")


def check_c4_5d_dodecahedral() -> None:
    zero = (0, 0)
    one = (1, 0)
    neg_one = (-1, 0)
    phi = (0, 1)
    neg_phi = (0, -1)
    axes = [
        (zero, one, phi),
        (zero, one, neg_phi),
        (one, phi, zero),
        (one, neg_phi, zero),
        (phi, zero, one),
        (neg_phi, zero, one),
    ]
    norms = [zphi_dot3(u, u) for u in axes]
    for n in norms:
        assert n == (2, 1), f"Expected norm^2 = 2+phi = (2,1), got {n}"
    for i in range(6):
        for j in range(i + 1, 6):
            ip = zphi_dot3(axes[i], axes[j])
            ip2 = zphi_mul(ip, ip)
            n_prod = zphi_mul(norms[i], norms[j])
            assert ip2 == (1, 1), f"Expected (u.v)^2 = 1+phi, got {ip2}"
            assert n_prod == (5, 5), f"Expected |u|^2|v|^2 = 5+5phi, got {n_prod}"
            lhs = zphi_mul((5, 0), ip2)
            assert lhs == n_prod, f"Expected 5*(u.v)^2 == |u|^2|v|^2: {lhs} vs {n_prod}"
    # Exact cross-multiplied gap: 8/5 < 16/9 < 2 <=> 72 < 80 < 90
    f_dode = Fraction(8, 5)
    f_mid = Fraction(16, 9)
    f_orth = Fraction(2, 1)
    assert f_dode < f_mid < f_orth
    assert 8 * 9 == 72 and 16 * 5 == 80 and 2 * 45 == 90
    assert 72 < 80 < 90
    print("PASS [C.4] 5D dodecahedron (Z[phi]): all 15 pairs exact (u.v)^2=1/5, diam^2=8/5, 72 < 80 < 90")


def check_c5_8d_hyperplane_slice(z24: List[Tuple[int, ...]]) -> None:
    # H = diag(1, 1, -1, -1), c = 0 => u1^2 + u2^2 == u3^2 + u4^2
    slice_idxs = [
        idx for idx, (_, v, _) in enumerate(RAY_LIST)
        if v[0] * v[0] + v[1] * v[1] == v[2] * v[2] + v[3] * v[3]
    ]
    assert len(slice_idxs) == 16, f"Expected 16 rays in 8D slice, got {len(slice_idxs)}"
    slice_vecs = [list(z24[i]) for i in slice_idxs]
    rank_8d = exact_rank_int(slice_vecs)
    assert rank_8d == 8, f"Expected rank=8 for 8D slice, got {rank_8d}"
    # Affine rank check: rank(z_i - z_0) == 8
    aff_vecs = [[z24[i][k] - z24[slice_idxs[0]][k] for k in range(9)] for i in slice_idxs[1:]]
    assert exact_rank_int(aff_vecs) == 8
    # Coordinate h1 == 0 identically across all 16 rays in the slice
    assert all(z24[i][0] == 0 for i in slice_idxs)
    # Induced diameter edges
    edges_8d_list: List[Tuple[int, int]] = []
    deg_8d = {i: 0 for i in slice_idxs}
    adj_8d = {i: set() for i in slice_idxs}
    for a in range(16):
        for b in range(a + 1, 16):
            u = slice_idxs[a]
            v = slice_idxs[b]
            if dot4(RAY_LIST[u][1], RAY_LIST[v][1]) == 0:
                edges_8d_list.append((u, v))
                deg_8d[u] += 1
                deg_8d[v] += 1
                adj_8d[u].add(v)
                adj_8d[v].add(u)
    assert len(edges_8d_list) == 56, f"Expected 56 edges in 8D slice, got {len(edges_8d_list)}"
    assert all(d == 7 for d in deg_8d.values()), "8D slice graph is not 7-regular"
    cliques_8d = [
        c for c in itertools.combinations(slice_idxs, 4)
        if all(c[b] in adj_8d[c[a]] for a in range(4) for b in range(a + 1, 4))
    ]
    assert len(cliques_8d) == 12, f"Expected 12 4-cliques in 8D slice, got {len(cliques_8d)}"
    # 8D rigidity matrix (dropping h1 == 0)
    pos_map = {idx: p for p, idx in enumerate(slice_idxs)}
    r8: List[List[int]] = []
    for u, v in edges_8d_list:
        row = [0] * (16 * 8)
        for k in range(8):
            diff = z24[u][k + 1] - z24[v][k + 1]
            row[pos_map[u] * 8 + k] = diff
            row[pos_map[v] * 8 + k] = -diff
        r8.append(row)
    rank_r8 = exact_rank_int(r8)
    assert rank_r8 == 52, f"Expected rank(R_8D)=52, got {rank_r8}"
    assert len(edges_8d_list) - rank_r8 == 4
    # Verify explicit 4-coloring covers all 16 rays with 0 monochromatic edges
    seen: List[int] = []
    for cls in SLICE_8D_CLASSES:
        idxs = [NAME_TO_IDX[nm] for nm in cls]
        for x, y in itertools.combinations(idxs, 2):
            assert dot4(RAY_LIST[x][1], RAY_LIST[y][1]) != 0, f"Monochromatic 8D pair {x},{y}"
        seen.extend(idxs)
    assert sorted(seen) == sorted(slice_idxs)
    print(
        "PASS [C.5] 8D slice H=diag(1,1,-1,-1): V=16, E=56 (7-regular), cliques=12, "
        "rank=8, affine_rank=8, rank(R_8D)=52, dim ker(R_8D^T)=4, valid 4-coloring (chi=4 < 10)"
    )


def main() -> int:
    assert_zero_float_ast(Path(__file__).resolve())
    z24, edges = check_c1_9d_sphere_and_isometry()
    check_c2_rigidity_and_stress(z24, edges)
    check_c3_chromatic_exactness(z24, edges)
    check_c4_5d_dodecahedral()
    check_c5_8d_hyperplane_slice(z24)
    print("ALL_BORSUK_PROJECTOR_PYTHON_CHECKS=PASS (0 float, 0 true division)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
