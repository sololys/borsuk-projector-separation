"""Standalone 0-float verifier for addenda/2026-12-24_PERES24_F4_EDGE_SPLIT_18_18_72.

Verifies the exact decomposition of the 108 orthogonal diameter edges of Peres-24
across the two dual 24-cells of the F_4 root system:
  - S_long  (A u Be u Bo, 12 rays, 24 roots of norm^2 = 4)  : 18 edges (3 x K_4)
  - S_short (C1 u C2 u C3, 12 rays, 24 roots of norm^2 = 2) : 18 edges (3 x K_4)
  - Crossing (S_long <-> S_short)                           : 72 edges (6-regular bipartite)
  - Total: 18 + 18 + 72 = 108 (explicitly refuting 36 + 36 + 36 = 108).
"""

from itertools import combinations

RAYS_LONG = [
    # A
    (2, 0, 0, 0), (0, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 2),
    # Be
    (1, 1, 1, 1), (1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1),
    # Bo
    (1, 1, 1, -1), (1, 1, -1, 1), (1, -1, 1, 1), (-1, 1, 1, 1),
]

RAYS_SHORT = [
    # C1
    (1, 1, 0, 0), (1, -1, 0, 0), (0, 0, 1, 1), (0, 0, 1, -1),
    # C2
    (1, 0, 1, 0), (1, 0, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1),
    # C3
    (1, 0, 0, 1), (1, 0, 0, -1), (0, 1, 1, 0), (0, 1, -1, 0),
]


def dot4(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def main():
    assert len(RAYS_LONG) == 12 and len(RAYS_SHORT) == 12
    assert all(dot4(u, u) == 4 for u in RAYS_LONG)
    assert all(dot4(u, u) == 2 for u in RAYS_SHORT)

    all_rays = RAYS_LONG + RAYS_SHORT
    for i, j in combinations(range(24), 2):
        d = dot4(all_rays[i], all_rays[j])
        assert d * d < dot4(all_rays[i], all_rays[i]) * dot4(all_rays[j], all_rays[j])

    e_long = [(i, j) for i, j in combinations(range(12), 2) if dot4(RAYS_LONG[i], RAYS_LONG[j]) == 0]
    e_short = [(i, j) for i, j in combinations(range(12), 2) if dot4(RAYS_SHORT[i], RAYS_SHORT[j]) == 0]
    e_cross = [(i, j) for i in range(12) for j in range(12) if dot4(RAYS_LONG[i], RAYS_SHORT[j]) == 0]
    e_total = [(i, j) for i, j in combinations(range(24), 2) if dot4(all_rays[i], all_rays[j]) == 0]

    assert len(e_long) == 18
    assert len(e_short) == 18
    assert len(e_cross) == 72
    assert len(e_total) == 108
    assert len(e_long) + len(e_short) + len(e_cross) == len(e_total)
    assert len(e_long) != 36 and len(e_short) != 36 and len(e_cross) != 36

    # Exact 3 x K_4 internal characterization
    for i, j in combinations(range(12), 2):
        same_t = (i >> 2) == (j >> 2)
        assert (dot4(RAYS_LONG[i], RAYS_LONG[j]) == 0) == same_t
        assert (dot4(RAYS_SHORT[i], RAYS_SHORT[j]) == 0) == same_t

    # 6-regular bipartite crossing: 2 orthogonal neighbors in every opposite tetrad
    for i in range(12):
        nb_s = [j for j in range(12) if dot4(RAYS_LONG[i], RAYS_SHORT[j]) == 0]
        nb_l = [j for j in range(12) if dot4(RAYS_SHORT[i], RAYS_LONG[j]) == 0]
        assert len(nb_s) == 6 and len(nb_l) == 6
        for t in range(3):
            assert sum(1 for j in nb_s if (j >> 2) == t) == 2
            assert sum(1 for j in nb_l if (j >> 2) == t) == 2

    # Full 24-vertex angle spectra on both 24-cells
    v_long = RAYS_LONG + [tuple(-c for c in u) for u in RAYS_LONG]
    v_short = RAYS_SHORT + [tuple(-c for c in u) for u in RAYS_SHORT]
    for u in v_long:
        dots = [dot4(u, v) for v in v_long]
        assert (dots.count(4), dots.count(-4), dots.count(2), dots.count(-2), dots.count(0)) == (1, 1, 8, 8, 6)
    for u in v_short:
        dots = [dot4(u, v) for v in v_short]
        assert (dots.count(2), dots.count(-2), dots.count(1), dots.count(-1), dots.count(0)) == (1, 1, 8, 8, 6)

    print(
        "[PASS] PERES24_F4_EDGE_SPLIT_18_18_72 | long=18 (3xK4) | short=18 (3xK4) | "
        "cross=72 (6-reg bip, 2/tetrad) | total=108 | 24-cell spectrum (1,1,8,8,6) OK"
    )


if __name__ == "__main__":
    main()
