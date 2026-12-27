"""Check the finite-state solver against Lean results and explicit tree witnesses."""

from itertools import combinations
from math import gcd, inf
from pathlib import Path
import sys

# Keep the test runnable under python3 -I, with only our local modules added.
sys.path.insert(0, str(Path(__file__).resolve().parent))
from menu_solver import cycle_size
from check_menus import graceful


def check(got, expected, case):
    if got != expected:
        raise AssertionError((case, got, expected))


def high4(a):
    """Normalize consecutive gaps up to reflection as in FourExact.lean."""
    i, j, k, t = a
    gaps = (j-i, k-j, t-k)
    d = gcd(gcd(gaps[0], gaps[1]), gaps[2])
    shape = tuple(x//d for x in gaps)
    return {(1, 1, 1): 2, (1, 1, 2): 4, (1, 2, 2): 7}.get(min(shape, shape[::-1]), inf)


def check_linear_core(menu, x, d):
    """Build the 3N tree and check both completions of a mixed-label cycle."""
    if len(set(x)) != len(x) or len(set(d)) != len(d) or len(x) != len(d):
        raise AssertionError("duplicate or unequal coordinates")
    n = max(menu + x + d)
    m = 3*n
    cols = set(d)
    rows = set(x)
    if rows & set(menu) or min(x+d) < 1:
        raise AssertionError("invalid labels")
    fixed = {i: 0 for i in range(1, m+1) if i not in rows}
    for y, z in zip(sorted(cols-rows), sorted(rows-cols)):
        u = 2*n + 1 - min(y, z)
        fixed[y] = u + y
        fixed[u] = u + z
    check({abs(v-w) for v, w in fixed.items()}, set(range(1, m+1))-cols, "core")
    for i, v in enumerate(x):
        check({abs(v-a) for a in menu} & cols, {d[i-1], d[i]}, ("cycle", v))
    for shift in (-1, 0):
        assignment = [(v, min(a for a in menu if abs(v-a) == d[i+shift]))
                      for i, v in enumerate(x)]
        check(graceful(m, list(fixed.items()) + assignment, x), True, "tree")


def main():
    cases = 0
    for q in range(2, 8):
        for p in range(1, q):
            a = (0, p, q)
            g = gcd(p, q)
            s = q//g
            high = {2: 2, 3: 4}.get(s, inf)
            mixed = high
            if s == 3:
                mixed = ((4, 5, 9) if p//g == 1 else (4, 4, 8))[min(g, 3)-1]
            check(cycle_size(a), high, a)
            check(cycle_size(a, mixed=True), mixed, a)
            cases += 2
        for p, r in combinations(range(1, q), 2):
            a = (0, p, r, q)
            check(cycle_size(a), high4(a), a)
            cases += 1
    check(cycle_size((7, 9, 13, 17)), 7, "translated")
    print(f"Solver agrees with the proved three- and four-parent bounds in {cases+1} cases.")

    # g = 1, 2 and the non-self-inverse residue pair at g = 3.
    # Lean proves these as lower bounds. The upper checks below use Python.
    for base, expected in [
        ((0, 1, 2, 4), (4, 5, 10)),
        ((0, 2, 3, 4), (4, 4, 8)),
        ((0, 1, 3, 5), (7, 8, 16)),
        ((0, 2, 4, 5), (8, 8, 16)),
    ]:
        for g, budget in enumerate(expected, 1):
            a = tuple(g*i for i in base)
            check(cycle_size(a, mixed=True), budget, a)
        print(f"Mixed search {base} at spacings 1, 2, 3 gives {expected}.")

    check_linear_core(
        (0, 3, 9, 15),
        (1, 7, 2, 28, 40, 43, 37, 31, 19, 5, 4, 26, 38, 41, 35, 29),
        (8, 7, 13, 25, 40, 34, 22, 16, 10, 5, 11, 23, 38, 32, 20, 14),
    )
    check_linear_core(
        (0, 6, 12, 15),
        (1, 5, 22, 34, 49, 43, 31, 25, 2, 4, 23, 35, 50, 44, 32, 26),
        (1, 7, 22, 34, 37, 31, 25, 13, 2, 8, 23, 35, 38, 32, 26, 14),
    )
    print("Both 16-row cycles yield graceful trees using the linear construction.")


if __name__ == "__main__":
    main()
