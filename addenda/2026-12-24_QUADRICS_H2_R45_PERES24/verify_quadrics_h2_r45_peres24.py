"""Standalone 0-float, 0-div verifier mirroring QuadricsH2R45Peres24.lean."""

import ast
from itertools import combinations
from pathlib import Path


def assert_zero_float_and_div(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float at {path}:{node.lineno}")
        if isinstance(node, (ast.Div, ast.FloorDiv, ast.Mod)):
            raise AssertionError(f"Div/Mod at {path}:{node.lineno}")


def build_peres24() -> list:
    rays = []
    for i in range(4):
        v = [0, 0, 0, 0]
        v[i] = 1
        rays.append(tuple(v))
    for s1 in (1, -1):
        for s2 in (1, -1):
            for s3 in (1, -1):
                rays.append((1, s1, s2, s3))
    for i, j in combinations(range(4), 2):
        for s in (1, -1):
            v = [0, 0, 0, 0]
            v[i] = 1
            v[j] = s
            rays.append(tuple(v))
    assert len(rays) == 24
    return rays


def dot4(u: tuple, v: tuple) -> int:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def canon_ray(v: tuple) -> tuple:
    a = list(v)
    while all((c & 1) == 0 for c in a) and any(c != 0 for c in a):
        a = [c >> 1 for c in a]
    for c in a:
        if c != 0:
            if c < 0:
                a = [-x for x in a]
            break
    return tuple(a)


def lift9(u: tuple) -> tuple:
    n2 = dot4(u, u)
    s = 4 if n2 == 1 else (2 if n2 == 2 else 1)
    q = [[s * u[i] * u[j] - (1 if i == j else 0) for j in range(4)] for i in range(4)]
    h1 = (q[0][0] + q[1][1] - q[2][2] - q[3][3]) >> 1
    h2 = (q[0][0] - q[1][1] + q[2][2] - q[3][3]) >> 1
    h3 = (q[0][0] - q[1][1] - q[2][2] + q[3][3]) >> 1
    return (h1, h2, h3, q[0][1], q[0][2], q[0][3], q[1][2], q[1][3], q[2][3])


def g9_dot(a: tuple, b: tuple) -> int:
    w = (1, 1, 1, 2, 2, 2, 2, 2, 2)
    return sum(w[i] * a[i] * b[i] for i in range(9))


def count_k4(sub: list) -> int:
    n = len(sub)
    hits = 0
    for i in range(n):
        for j in range(i + 1, n):
            if dot4(sub[i], sub[j]) != 0:
                continue
            for k in range(j + 1, n):
                if dot4(sub[i], sub[k]) != 0 or dot4(sub[j], sub[k]) != 0:
                    continue
                for l in range(k + 1, n):
                    if dot4(sub[i], sub[l]) == 0 and dot4(sub[j], sub[l]) == 0 and dot4(sub[k], sub[l]) == 0:
                        hits += 1
    return hits


def det3(M: tuple) -> int:
    return (
        M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
        - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
        + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])
    )


def main() -> None:
    assert_zero_float_and_div(Path(__file__).resolve())
    rays = build_peres24()
    primary = {u for u in rays if dot4(u, u) in (1, 4)}
    dual = {u for u in rays if dot4(u, u) == 2}
    z_map = {u: lift9(u) for u in rays}

    # 1. H_2 (+) H_2 (order 2) and R_45 (+) R_45 (order 4)
    for exp_order, fn, neg in [
        (2, lambda u: (u[0] + u[1], u[0] - u[1], u[2] + u[3], u[2] - u[3]), False),
        (4, lambda u: (u[0] - u[1], u[0] + u[1], u[2] - u[3], u[2] + u[3]), True),
    ]:
        img = {u: canon_ray(fn(u)) for u in rays}
        assert set(img.values()) == set(rays)
        assert all((img[u] in dual) if (u in primary) else (img[u] in primary) for u in rays)
        assert all(z_map[img[u]][0] == z_map[u][0] for u in rays)
        assert all(g9_dot(z_map[img[u]], z_map[img[v]]) == g9_dot(z_map[u], z_map[v]) for u in rays for v in rays)
        for u in rays:
            zu, z1 = z_map[u], z_map[img[u]]
            sgn = -1 if neg else 1
            assert z1[1] == sgn * (zu[3] + zu[8])
            assert z1[2] == sgn * (zu[3] - zu[8])
        order = 1
        cur = dict(img)
        while any(cur[u] != u for u in rays):
            cur = {u: img[cur[u]] for u in rays}
            order += 1
        assert order == exp_order

    # 2. Half-twist I_2 (+) H_2 -> 8 + 8 + 8
    half_imgs = [(u[0], u[1], u[2] + u[3], u[2] - u[3]) for u in rays]
    n_keep = sum(1 for v in half_imgs if dot4(canon_ray(v), canon_ray(v)) in (1, 2))
    n_3 = sum(1 for v in half_imgs if dot4(v, v) == 3)
    n_6 = sum(1 for v in half_imgs if dot4(v, v) == 6)
    assert (n_keep, n_3, n_6) == (8, 8, 8)

    # 3. Peres-24 total K_4 = 24 and 6 quadrics table
    assert count_k4(rays) == 24
    d1_0 = [u for u in rays if u[0] * u[0] + u[1] * u[1] - u[2] * u[2] - u[3] * u[3] == 0]
    hp_0 = [u for u in rays if -2 * u[0] * u[0] + 2 * u[1] * u[1] - 2 * u[2] * u[3] == 0]
    sp_0 = [u for u in rays if u[0] * u[0] + u[1] * u[1] + u[2] * u[2] - u[3] * u[3] == 0]
    sp_tr = [u for u in rays if 2 * (u[0] * u[0] + u[1] * u[1] + u[2] * u[2] - u[3] * u[3]) == dot4(u, u)]
    ep_0 = [u for u in rays if 2 * u[0] * u[0] + 2 * u[1] * u[1] - 2 * u[2] * u[3] == 0]
    ep_tr = [u for u in rays if 2 * u[0] * u[0] + 2 * u[1] * u[1] - 2 * u[2] * u[3] == dot4(u, u)]
    cn_0 = [u for u in rays if u[0] * u[0] + u[1] * u[1] - u[2] * u[2] == 0]
    cn_tr = [u for u in rays if 4 * (u[0] * u[0] + u[1] * u[1] - u[2] * u[2]) == dot4(u, u)]
    pc_0 = [u for u in rays if u[0] * u[0] - 2 * u[2] * u[3] == 0]
    pc_tr = [u for u in rays if 4 * (u[0] * u[0] - 2 * u[2] * u[3]) == dot4(u, u)]

    assert len(d1_0) == 16 and count_k4(d1_0) == 12
    assert len(hp_0) == 4 and count_k4(hp_0) == 1
    assert count_k4(sp_0) == 0 and len(sp_tr) == 8 and count_k4(sp_tr) == 2 and all(u in primary for u in sp_tr)
    assert count_k4(ep_0) == 0 and len(ep_tr) == 9 and count_k4(ep_tr) == 2 and all(u in dual for u in ep_tr)
    assert count_k4(cn_0) == 0 and len(cn_tr) == 8 and count_k4(cn_tr) == 2 and all(u in primary for u in cn_tr)
    assert count_k4(pc_0) == 0 and len(pc_tr) == 0

    # 4. Torus 3x3 determinant = -4 R^4 independent of r
    for R, r in [(3, 1), (5, 2), (7, 3), (11, 4)]:
        s = R * R + r * r
        d = R * R - r * r
        assert det3(((1, 1, -s), (1, 1, d), (-s, d, d * d))) == -4 * R * R * R * R

    print("QUADRICS_H2_R45_PERES24_VERIFY_PASS (6/6 theorems mirrored, 0 float, 0 div)")


if __name__ == "__main__":
    main()
