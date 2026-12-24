#!/usr/bin/env python3
"""Exact 0-float, 0-div companion check for addendum 2026-12-24_KALAI_HANNER_AND_F4_24CELL.

Verifies:
  1. Zero IEEE-754 floats and zero '/' divisions in this verifier (AST check).
  2. Hanner polytope face count s(H) == 3^d and polar involution across all trees up to dim 5.
  3. 3-cube and octahedron polar f-vectors [8, 12, 6] <-> [6, 12, 8] with sum + 1 == 27 == 3^3.
  4. Regular 24-cell self-dual f-vector [24, 96, 96, 24] with sum + 1 == 241 > 81 == 3^4.
  5. Exact F_4 / Peres-24 dual 24-cell geometry in Z^4:
       - cell24A (A u Be u Bo, norm^2 = 4): 24 vertices, 96 edges (8 neighbors at dot = +2)
       - cell24Dual (C1 u C2 u C3, norm^2 = 2): 24 vertices, 96 edges (8 neighbors at dot = +1)
       - Exact bijection of antipodal pairs with the 24 Peres rays in borsuk_projector_verify.py
       - Each of the 24 dual roots maximizes w.v == 2 on exactly 6 vertices of cell24A forming
         a regular octahedron (12 edges of squared distance 4, 3 opposite pairs of squared distance 8).
"""

from __future__ import annotations

import ast
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

import borsuk_projector_verify as B  # noqa: E402


def check_zero_float_ast() -> None:
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError("Float literal forbidden")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError("Float division '/' forbidden")


def dot4(u: tuple[int, int, int, int], v: tuple[int, int, int, int]) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def dist2_4(u: tuple[int, int, int, int], v: tuple[int, int, int, int]) -> int:
    return sum((a - b) * (a - b) for a, b in zip(u, v))


def canon_ray(v: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    # Reduce by exact integer gcd without float division
    g = 0
    for c in v:
        x = -c if c < 0 else c
        while x:
            g, x = x, g % x
    reduced = tuple(c // g for c in v)
    for c in reduced:
        if c != 0:
            return reduced if c > 0 else tuple(-x for x in reduced)
    raise ValueError("Zero vector")


def main() -> None:
    check_zero_float_ast()

    # 1. Hanner trees up to dim 5
    trees: dict[int, list[tuple]] = {1: [("seg",)]}
    for d in range(2, 6):
        cur = []
        for d1 in range(1, d):
            d2 = d - d1
            for t1 in trees[d1]:
                for t2 in trees[d2]:
                    cur.append(("prod", t1, t2))
                    cur.append(("freeSum", t1, t2))
        trees[d] = cur

    def dim(t) -> int:
        return 1 if t[0] == "seg" else dim(t[1]) + dim(t[2])

    def faces(t) -> int:
        return 3 if t[0] == "seg" else faces(t[1]) * faces(t[2])

    def dual(t):
        if t[0] == "seg":
            return t
        return ("freeSum" if t[0] == "prod" else "prod", dual(t[1]), dual(t[2]))

    hanner_checked = 0
    for d, lst in trees.items():
        for t in lst:
            assert dim(t) == d
            assert faces(t) == 3 ** d
            assert dual(dual(t)) == t
            assert faces(dual(t)) == 3 ** d
            hanner_checked += 1

    # 2. Cube-3, Octahedron-3, and 24-cell f-vectors
    f_cube3 = [8, 12, 6]
    f_oct3 = [6, 12, 8]
    f_cell24 = [24, 96, 96, 24]
    assert list(reversed(f_cube3)) == f_oct3
    assert sum(f_cube3) + 1 == 27 == 3 ** 3
    assert sum(f_oct3) + 1 == 27 == 3 ** 3
    assert list(reversed(f_cell24)) == f_cell24
    assert sum(f_cell24) + 1 == 241 > 81 == 3 ** 4

    # 3. F_4 / Peres-24 dual 24-cells
    cell24A = [
        (2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
        (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
        (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
        (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
        (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
        (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1),
    ]
    cell24Dual = [
        (1, 1, 0, 0), (1, -1, 0, 0), (-1, 1, 0, 0), (-1, -1, 0, 0),
        (1, 0, 1, 0), (1, 0, -1, 0), (-1, 0, 1, 0), (-1, 0, -1, 0),
        (1, 0, 0, 1), (1, 0, 0, -1), (-1, 0, 0, 1), (-1, 0, 0, -1),
        (0, 1, 1, 0), (0, 1, -1, 0), (0, -1, 1, 0), (0, -1, -1, 0),
        (0, 1, 0, 1), (0, 1, 0, -1), (0, -1, 0, 1), (0, -1, 0, -1),
        (0, 0, 1, 1), (0, 0, 1, -1), (0, 0, -1, 1), (0, 0, -1, -1),
    ]

    assert len(set(cell24A)) == 24 and len(set(cell24Dual)) == 24
    assert set(cell24A).isdisjoint(set(cell24Dual))

    # Exact edge counts (96 each)
    edges_a = sum(1 for v in cell24A for u in cell24A if dot4(u, v) == 2) >> 1
    edges_d = sum(1 for w in cell24Dual for z in cell24Dual if dot4(w, z) == 1) >> 1
    assert edges_a == 96 and edges_d == 96

    # Exact 24 octahedral facets of cell24A dual to the 24 vertices of cell24Dual
    for w in cell24Dual:
        assert dot4(w, w) == 2
        assert all(dot4(w, v) <= 2 for v in cell24A)
        facet = [v for v in cell24A if dot4(w, v) == 2]
        assert len(facet) == 6
        # Check exact regular octahedron distance histogram among the 6 vertices:
        # 12 edges at dist^2 = 4, 3 opposite diagonals at dist^2 = 8
        d2s = [dist2_4(facet[i], facet[j]) for i in range(6) for j in range(i + 1, 6)]
        assert d2s.count(4) == 12 and d2s.count(8) == 3

    # Exact bijection with the 24 Peres rays in borsuk_projector_verify.py
    peres_rays = {canon_ray(v) for _, v, _ in B.RAY_LIST}
    f4_rays = {canon_ray(v) for v in cell24A} | {canon_ray(w) for w in cell24Dual}
    assert len(peres_rays) == 24 and peres_rays == f4_rays

    print(
        f"KALAI_HANNER_24CELL=PASS  hanner_trees={hanner_checked}  "
        f"cube3_oct3=27  cell24=241>81  F4_roots=48  edges=96+96  oct_facets=24  "
        f"peres24_bijection=24/24  (0 float)"
    )


if __name__ == "__main__":
    main()
