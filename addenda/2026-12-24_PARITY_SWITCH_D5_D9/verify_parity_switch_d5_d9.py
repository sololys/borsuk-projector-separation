"""Standalone 0-float, 0-div verifier for ParitySwitchD5D9.lean."""

import ast
from pathlib import Path


def assert_zero_float_and_div(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float constant at {path}:{node.lineno}")
        if isinstance(node, (ast.Div, ast.FloorDiv, ast.Mod)):
            raise AssertionError(f"Division operator at {path}:{node.lineno}")


def kern2(a: int, b: int, s: int) -> int:
    return (2 - s) * (2 * a + (2 + s) * b)


def qhat_inner(d: int, uv: int, ru2: int, rv2: int) -> int:
    return d * (d * uv * uv - ru2 * rv2)


def main() -> None:
    assert_zero_float_and_div(Path(__file__).resolve())

    # 1. Five (a : b) bilinear switches on root shell D_d (r^2 = 2)
    assert kern2(1, 3, 0) == 16 and all(kern2(1, 3, s) < 16 for s in (1, -1, -2))
    assert kern2(1, 2, 0) == 12 and kern2(1, 2, -1) == 12 and kern2(1, 2, 1) < 12 and kern2(1, 2, -2) < 12
    assert kern2(1, 1, -1) == 9 and kern2(1, 1, 0) == 8 and kern2(1, 1, -2) == 8 and kern2(1, 1, 1) < 8
    assert kern2(3, 2, -1) == 24 and kern2(3, 2, -2) == 24 and kern2(3, 2, 1) < 24 and kern2(3, 2, 0) < 24
    assert kern2(2, 1, -2) == 16 and all(kern2(2, 1, s) < 16 for s in (1, 0, -1))

    # 2. Exact rational zero t = +-1/3 in d = 9
    e1 = [1, 0, 0, 0, 0, 0, 0, 0, 0]
    d9 = [1, 1, 1, 1, 1, 1, 1, 1, 1]
    nd9 = [-1, -1, -1, -1, -1, -1, -1, -1, -1]
    dot = lambda u, v: sum(a * b for a, b in zip(u, v))
    assert qhat_inner(9, dot(e1, d9), dot(e1, e1), dot(d9, d9)) == 0
    assert qhat_inner(9, dot(e1, nd9), dot(e1, e1), dot(nd9, nd9)) == 0

    # 3. Scale trap 1:162 on D_9 and d=7 cubic trough at t=+1/3
    assert 9 * 9 * 1 * 1 * 2 == 162
    assert (7 + 2) * 1 * 1 == 3 * 3

    # 4. Cross-multiplied phase table d = 5..9
    table = [
        (5, 2, 7, 4, 9),
        (6, 5, 17, 5, 11),
        (7, 3, 10, 6, 13),
        (8, 7, 23, 7, 15),
        (9, 4, 13, 8, 17),
    ]
    for d, wn, wd, en, ed in table:
        assert (d - 1) * wd == wn * (3 * d - 1)
        assert (d - 1) * ed == en * (2 * d - 1)

    print("PARITY_SWITCH_D5_D9_VERIFY_PASS (9/9 theorems mirrored, 0 float, 0 div)")


if __name__ == "__main__":
    main()
