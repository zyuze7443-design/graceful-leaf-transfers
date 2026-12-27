"""Check concrete four-parent cycles and their graceful trees with Python 3.

Run with "python3 check_menus.py". Only the standard library is used.
Each row i must meet exactly columns i and i+1, with indices taken cyclically.
For at most seven movable vertices, test all parent tuples independently on
the full edge list. Larger examples check the cycle and both
alternating trees directly. These finite checks do not prove upper bounds.
"""

from itertools import product


# Parent labels, movable labels, missing lengths, all before translation.
# The cyclic orders are the square, octagon and 14-cycle from FourLower.lean.
WITNESSES = (
    ((0, 1, 2, 3), (4, 5), (3, 4)),
    ((0, 1, 2, 4), (1, 5, 6, 4), (0, 1, 5, 2)),
    ((0, 1, 3, 5), (1, 6, 10, 11, 9, 7, 3), (0, 1, 5, 10, 8, 4, 2)),
)


def five_long(t):
    """FiveLong.lean: even gaps, increasing by four and then decreasing."""
    up = list(range(0, 4*t + 1, 4))
    down = list(range(4*t - 2, 0, -4))
    rows = [d + 5 for d in up[:-1]] + [4*t] + [d + 1 for d in down[:-1]] + [2]
    return (0, 1, 2, 5), rows, up + down


def symmetric_four(t):
    """SymmetricFour.lean: progressions of residues 2 and 0 modulo 4."""
    up = list(range(2, 4*t, 4))
    down = list(range(4*t, 0, -4))
    rows = [x + 4 for x in up] + down + [3]
    gaps = up + [4*t - 1] + [x - 4 for x in down]
    return (0, 1, 3, 4), rows, gaps


def realize(menu, rows, gaps):
    """Construct the translated star core in MenuCore.lean.

    The arbitrary bijection in the proof is fixed here by sorting both sets.
    Redirecting y from 0 to y+z replaces the difference y by z.
    """
    n = 1 + max(max(menu), max(rows), max(gaps))
    m = 4*n
    leaves = tuple(n + x for x in rows)
    missing = tuple(n + d for d in gaps)
    x_set, d_set = set(leaves), set(missing)
    if len(x_set) != len(rows) or len(d_set) != len(gaps) or len(rows) != len(gaps):
        raise AssertionError("cycle entries must be distinct within each part")
    redirect = {y: y + z for y, z in zip(sorted(d_set - x_set), sorted(x_set - d_set))}
    core = [(y, redirect.get(y, 0)) for y in range(1, m + 1) if y not in x_set]
    fixed = {abs(y - z) for y, z in core}
    if len(fixed) != len(core) or fixed != set(range(1, m + 1)) - d_set:
        raise AssertionError("core has the wrong differences")
    if any(z in x_set or z > m for _, z in core):
        raise AssertionError("a fixed edge has an invalid endpoint")
    return m, leaves, missing, core


def graceful(m, edges, leaves):
    """Check the undirected tree on labels 0 through m and its edge lengths."""
    if len(edges) != m or {abs(x - y) for x, y in edges} != set(range(1, m + 1)):
        return False
    neighbors = [[] for _ in range(m + 1)]
    for x, y in edges:
        if not (0 <= x <= m and 0 <= y <= m):
            return False
        neighbors[x].append(y)
        neighbors[y].append(x)
    if any(len(neighbors[x]) != 1 for x in leaves):
        return False
    seen = {0}
    stack = [0]
    while stack:
        for y in neighbors[stack.pop()]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    # A connected graph on m+1 vertices with m distinct lengths is a tree.
    return len(seen) == m + 1


def check(example, k):
    menu, rows, gaps = example
    m, leaves, missing, core = realize(menu, rows, gaps)
    context = (menu, k)
    if len(leaves) != k or len(set(menu)) != 4 or min(leaves) <= max(menu):
        raise AssertionError(("invalid high-leaf example", context))

    # Compute actual eligible parents from the missing lengths. The full list
    # must agree with the two cyclic neighbors, ruling out every chord.
    gap_set = set(missing)
    rotated = missing[1:] + missing[:1]
    for x, d, e in zip(leaves, missing, rotated):
        allowed = {a for a in menu if abs(x - a) in gap_set}
        if len(allowed) != 2 or allowed != {x - d, x - e}:
            raise AssertionError(("unexpected parent choices", context, x, allowed))

    def valid(parents):
        return graceful(m, core + list(zip(leaves, parents)), leaves)

    first = tuple(x - d for x, d in zip(leaves, missing))
    second = tuple(x - d for x, d in zip(leaves, rotated))
    if not valid(first) or not valid(second):
        raise AssertionError(("alternating tree failed", context))
    if sum(a != b for a, b in zip(first, second)) != k:
        raise AssertionError(("some leaf kept its parent", context))

    trials = 0
    if k <= 7:
        # Do not prune with the incidence test or the list of missing lengths.
        actual = {ps for ps in product(menu, repeat=k) if valid(ps)}
        if actual != {first, second}:
            raise AssertionError(("unexpected graceful completions", context, len(actual)))
        trials = len(menu)**k
    return m, trials


def main():
    examples = [(example, k) for example, k in zip(WITNESSES, (2, 4, 7))]
    for family, start in ((five_long, 1), (symmetric_four, 2)):
        examples.extend((family(t), 2*t + 1) for t in (*range(start, 4), 8, 31, 1024))

    total = 0
    print("parent menu     leaves    edges   exhaustive trials")
    for example, k in examples:
        m, trials = check(example, k)
        total += trials
        print(f"{str(example[0]):<15} {k:>6} {m:>8} {trials or '-':>19}")
    print(f"Verified {len(examples)} cycles and both alternating trees for each.")
    print(f"Tested {total:,} parent tuples. Each exhaustive case had exactly two completions.")


if __name__ == "__main__":
    main()
