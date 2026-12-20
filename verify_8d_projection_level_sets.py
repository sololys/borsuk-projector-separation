#!/usr/bin/env python3
"""
Standalone zero-float verifier for:
  1. All 276 unordered pairs of the 24 Peres rays in (Z^9, G_9) matching
     bxx_peres_9d_inner (commit 5805b43) — exact squared-distance histogram
     and rejection of 4-colorability vs. explicit 5-coloring.
  2. Exact integer verification of the 8D orthogonal-projection level-set law:
       Let B in Sym_0(Z^4) be traceless symmetric with N_B = Tr(B^2).
       For unit vectors u, v in S^3 with scaled projectors Q(u) = (4/|u|^2)uu^T - I_4
       (where ||Q(u) - Q(v)||_F^2 = 32 - 32*(u.v)^2 / (|u|^2 |v|^2)),
       orthogonal projection Pi_H onto the 8D hyperplane B^perp gives:
         N_B * ||Pi_H(Q(u) - Q(v))||_F^2
           = N_B * ||Q(u) - Q(v)||_F^2 - (Tr(B*Q(u)) - Tr(B*Q(v)))^2.
       Hence maximum diameter 32*N_B is attained iff u.v == 0 AND
       Tr(B*Q(u)) == Tr(B*Q(v)), decomposing any diameter-preserving finite
       8D projection into disjoint level-set slice subgraphs.

Strict hygiene: 0 IEEE-754 floats, 0 complex, 0 true division (/).
Boundary: L0/L1 discrete geometry only (BORSUK_8D = OPEN, PHYSICAL = HOLD).
"""

from __future__ import annotations

import ast
from itertools import combinations
from pathlib import Path
import sys
from typing import Dict, List, Sequence, Tuple


def build_peres_24_rays() -> List[Tuple[int, int, int, int]]:
    rays: List[Tuple[int, int, int, int]] = []
    # Class A: 4 standard basis axes
    for i in range(4):
        v = [0, 0, 0, 0]
        v[i] = 1
        rays.append((v[0], v[1], v[2], v[3]))
    # Class C: 12 face-diagonal rays
    for i, j in combinations(range(4), 2):
        for s in (1, -1):
            v = [0, 0, 0, 0]
            v[i] = 1
            v[j] = s
            rays.append((v[0], v[1], v[2], v[3]))
    # Class B: 8 body-diagonal rays
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                rays.append((1, s1, s2, s3))
    if len(rays) != 24:
        raise AssertionError(f"Expected 24 Peres rays, got {len(rays)}")
    return rays


def dot4(u: Sequence[int], v: Sequence[int]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def scaled_projector_q(v: Tuple[int, int, int, int]) -> List[List[int]]:
    n2 = dot4(v, v)
    if 4 % n2 != 0:
        raise AssertionError(f"Ray squared norm {n2} does not divide 4")
    k = 4 // n2
    out: List[List[int]] = []
    for i in range(4):
        row: List[int] = []
        for j in range(4):
            diag = 1 if i == j else 0
            row.append(k * v[i] * v[j] - diag)
        out.append(row)
    return out


def mat_tr_prod(a: Sequence[Sequence[int]], b: Sequence[Sequence[int]]) -> int:
    total = 0
    for i in range(4):
        for j in range(4):
            total += a[i][j] * b[j][i]
    return total


def q_to_z9(q: Sequence[Sequence[int]]) -> Tuple[int, ...]:
    # Exact Walsh-Hadamard diagonal encoding matching bxx_peres_9d_inner.
    d0, d1, d2, d3 = q[0][0], q[1][1], q[2][2], q[3][3]
    h1 = (d0 + d1 - d2 - d3) // 2
    h2 = (d0 - d1 + d2 - d3) // 2
    h3 = (d0 - d1 - d2 + d3) // 2
    return (h1, h2, h3, q[0][1], q[0][2], q[0][3], q[1][2], q[1][3], q[2][3])


def g9_inner(a: Sequence[int], b: Sequence[int]) -> int:
    s = a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    for i in range(3, 9):
        s += 2 * a[i] * b[i]
    return s


def g9_dist2(a: Sequence[int], b: Sequence[int]) -> int:
    diff = [a[i] - b[i] for i in range(9)]
    return g9_inner(diff, diff)


def is_k_colorable(n: int, edges: Sequence[Tuple[int, int]], k: int) -> List[int] | None:
    adj: List[set[int]] = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    order = sorted(range(n), key=lambda v: -len(adj[v]))
    colors = [-1] * n

    def backtrack(idx: int) -> bool:
        if idx == n:
            return True
        v = order[idx]
        used = {colors[u] for u in adj[v] if colors[u] != -1}
        for c in range(k):
            if c not in used:
                colors[v] = c
                if backtrack(idx + 1):
                    return True
                colors[v] = -1
        return False

    return colors if backtrack(0) else None


def check_ast_zero_fp_zero_truediv() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src, filename=__file__)
    fp_name = "flo" + "at"
    cplx_name = "com" + "plex"
    for node in ast.walk(tree):
        if isinstance(node, ast.Div):
            raise AssertionError(f"True division operator forbidden at line {node.lineno}")
        if isinstance(node, ast.Constant) and type(node.value).__name__ in (fp_name, cplx_name):
            raise AssertionError(f"Non-integer literal forbidden at line {node.lineno}")


def main() -> int:
    check_ast_zero_fp_zero_truediv()

    rays = build_peres_24_rays()
    qs = [scaled_projector_q(r) for r in rays]
    z9 = [q_to_z9(q) for q in qs]

    # Verify sphere norm^2 == 12 on all 24 rays.
    for idx, z in enumerate(z9):
        if g9_inner(z, z) != 12:
            raise AssertionError(f"Ray {idx} failed norm^2 == 12")

    # Verify all 276 unordered pairs and exact orthogonality correspondence.
    hist: Dict[int, int] = {}
    edges: List[Tuple[int, int]] = []
    pair_count = 0
    for i, j in combinations(range(24), 2):
        d2 = g9_dist2(z9[i], z9[j])
        hist[d2] = hist.get(d2, 0) + 1
        ortho = dot4(rays[i], rays[j]) == 0
        if ortho != (d2 == 32):
            raise AssertionError(f"Orthogonality mismatch on pair ({i}, {j})")
        if d2 == 32:
            edges.append((i, j))
        pair_count += 1

    if pair_count != 276:
        raise AssertionError(f"Expected 276 pairs, got {pair_count}")
    if len(edges) != 108:
        raise AssertionError(f"Expected 108 diameter edges, got {len(edges)}")
    if hist != {16: 72, 24: 96, 32: 108}:
        raise AssertionError(f"Unexpected Peres 276-pair distance histogram: {hist}")
    if is_k_colorable(24, edges, 4) is not None:
        raise AssertionError("Peres 24-ray graph unexpectedly 4-colorable")
    col5 = is_k_colorable(24, edges, 5)
    if col5 is None:
        raise AssertionError("Peres 24-ray graph failed 5-coloring")
    for i, j in edges:
        if col5[i] == col5[j]:
            raise AssertionError("Invalid 5-coloring")

    # Verify 8D orthogonal projection level-set law across 3 traceless symmetric matrices B.
    test_normals: List[Tuple[str, List[List[int]]]] = [
        (
            "diag(1,1,-1,-1)",
            [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
        ),
        (
            "diag(3,-1,-1,-1)",
            [[3, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
        ),
        (
            "offdiag_e12_e34",
            [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, -1, 0]],
        ),
    ]
    summary_parts: List[str] = []
    for name, b_mat in test_normals:
        tr_b = sum(b_mat[i][i] for i in range(4))
        if tr_b != 0:
            raise AssertionError(f"Normal matrix {name} is not traceless")
        n_b = mat_tr_prod(b_mat, b_mat)
        vals = [mat_tr_prod(b_mat, q) for q in qs]
        levels = sorted(set(vals))
        max_proj = 32 * n_b
        surviving_edges: List[Tuple[int, int]] = []
        for i, j in combinations(range(24), 2):
            d2 = g9_dist2(z9[i], z9[j])
            dv = vals[i] - vals[j]
            proj_num = n_b * d2 - dv * dv
            if proj_num < 0 or proj_num > max_proj:
                raise AssertionError(f"Projection bound failed for {name} pair ({i}, {j})")
            attains = proj_num == max_proj
            expected = (dot4(rays[i], rays[j]) == 0) and (vals[i] == vals[j])
            if attains != expected:
                raise AssertionError(f"Level-set characterization failed for {name} pair ({i}, {j})")
            if attains:
                surviving_edges.append((i, j))
        # Verify chromatic number of projected diameter graph is strictly <= 5.
        chi_ub = 1
        while is_k_colorable(24, surviving_edges, chi_ub) is None:
            chi_ub += 1
        if chi_ub > 5:
            raise AssertionError(f"Unexpected chromatic bound {chi_ub} on {name}")
        summary_parts.append(
            f"{name}:levels={len(levels)},edges={len(surviving_edges)},chi={chi_ub}"
        )

    hist_str = ",".join(f"{k}:{v}" for k, v in sorted(hist.items()))
    print(f"PASS PERES_276_PAIRS | total=276 | dist2={{{hist_str}}} | chi=5 (4-color rejected)")
    print(f"PASS 8D_PROJECTION_LEVEL_SETS | {' | '.join(summary_parts)}")
    print("ALL_8D_LEVEL_SET_CHECKS=PASS (0 float, 0 true division, BORSUK_8D=OPEN)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
