"""Independent finite checks of FixedAnchors and WideTriple. Run with Python 3."""

from itertools import accumulate, product
from math import gcd


def even_family(t):
    """Trace the two chains from 5, joined by the label 4t+4."""
    a = [5, 6] + list(range(7, 4*t + 4, 4))
    b = list(range(5, 4*t + 6, 4))
    bridge = [4*t + 4]
    leaves = a[1:] + bridge + b[:0:-1]
    gaps = a + bridge + b[-2:0:-1]
    return (0, 1, 4), leaves, gaps


def odd_family(p, q, n):
    """Walk the two paths in opposite directions, translated by q+1."""
    start = q + 1
    a = list(accumulate([start, p, p] + [q]*n))
    b = list(accumulate([start] + [q]*n + [p, p]))
    if a[-1] != b[-1]:
        raise AssertionError("paths must have a common endpoint")
    return (0, p, q), a[1:] + b[-2:0:-1], a[:-1] + b[-2:0:-1]


def graceful_tree(m, edges):
    """Check labels 0,...,m, all differences, and connectivity of the actual graph."""
    if len(edges) != m or {abs(x - y) for x, y in edges} != set(range(1, m+1)):
        return False
    adj = [[] for _ in range(m+1)]
    for x, y in edges:
        if not (0 <= x <= m and 0 <= y <= m):
            return False
        adj[x].append(y)
        adj[y].append(x)
    seen = {0}
    todo = [0]
    while todo:
        for x in adj[todo.pop()]:
            if x not in seen:
                seen.add(x)
                todo.append(x)
    # Connected with m edges and m+1 vertices implies a tree.
    return len(seen) == m+1


def check(instance, count, exhaustive=False):
    """Check the incidence cycle and its two alternating tree completions."""
    anchors, leaves, gaps = instance
    r = anchors[-1] + 1
    m = max(leaves) + r
    movable = set(leaves)
    context = (anchors, count)
    if len(leaves) != count or len(movable) != count or min(leaves) <= r:
        raise AssertionError(("leaf labels", context))
    core = [(0, x) for x in range(1, m+1) if x != r and x not in movable]
    core.append((r, m))
    missing = set(range(1, m+1)) - {abs(x - y) for x, y in core}
    if len(gaps) != count or len(missing) != count or missing != set(gaps):
        raise AssertionError(("missing differences", context))

    # Each leaf has exactly its two cyclic neighbors among the actual gaps.
    rotated = gaps[1:] + gaps[:1]
    for x, d, e in zip(leaves, gaps, rotated):
        if {abs(x - p) for p in anchors} & missing != {d, e}:
            raise AssertionError(("incidence", context, x))
    first = tuple(x - d for x, d in zip(leaves, gaps))
    second = tuple(x - d for x, d in zip(leaves, rotated))
    if any(a == b for a, b in zip(first, second)):
        raise AssertionError(("unchanged parent", context))

    def valid(ps):
        return graceful_tree(m, core + list(zip(leaves, ps)))

    if not (valid(first) and valid(second)):
        raise AssertionError(("invalid alternating tree", context))
    if exhaustive:
        actual = {ps for ps in product(anchors, repeat=count) if valid(ps)}
        if actual != {first, second}:
            raise AssertionError(("unexpected completion", context, len(actual)))


def sharp_examples():
    """Exhaustively check all three small normalized cases on actual trees."""
    examples = [
        (5, (0, 1, 2), [(0, 5), (5, 1), (1, 2)], (3, 4),
         {(1, 1), (0, 2)}),
        (10, (0, 1, 3), [(10, 0), (10, 1), (10, 3), (1, 2), (1, 4), (4, 6)],
         (5, 7, 8, 9), {(1, 1, 3, 1), (0, 3, 0, 3)}),
        (9, (0, 2, 3), [(0, 9), (1, 9), (0, 7), (0, 3), (1, 2)],
         (4, 5, 6, 8), {(2, 0, 2, 2), (0, 3, 0, 3)}),
    ]
    for m, anchors, core, leaves, expected in examples:
        for g in (1, 2, 3, 7):
            movable = [g*x for x in leaves]
            menu = [g*x for x in anchors]
            fixed = [(g*u, g*v) for u, v in core]
            fixed.extend((0, v) for v in range(1, g*m + 1) if v % g)
            actual = {ps for ps in product(menu, repeat=len(movable))
                      if graceful_tree(g*m, fixed + list(zip(movable, ps)))}
            if actual != {tuple(g*x for x in ps) for ps in expected}:
                raise AssertionError(("small-span assignments", anchors, g))
            first, second = actual
            if any(a == b for a, b in zip(first, second)):
                raise AssertionError(("small-span unchanged leaf", anchors, g))
    print("Small spans: all three normalized examples at scales 1, 2, 3 and 7 passed.")


def main():
    sharp_examples()
    # Do not prune the exhaustive search by any incidence or matching test.
    small = [(even_family(t), 2*t + 2) for t in (2, 3, 4)]
    for p, q in [(1, 4), (3, 4), (2, 5), (3, 5), (2, 8), (6, 8)]:
        small.extend((odd_family(p, q, n), 2*n + 3) for n in (2, 3))
    for example, count in small:
        check(example, count, exhaustive=True)
    trials = sum(3**count for _, count in small)
    print(f"Exhaustive: {len(small)} instances, 6–10 leaves, {trials:,} assignments. "
          "Exactly two graceful completions per instance.")

    pairs = [(p, q) for q in range(4, 21) for p in range(1, q) if q // gcd(p, q) >= 4]
    sizes = (2, 3, 17, 101)
    counts = []
    for p, q in pairs:
        for n in sizes:
            check(odd_family(p, q, n), 2*n + 3)
            counts.append(2*n + 3)
    for t in (*range(2, 65), 1024):
        check(even_family(t), 2*t + 2)
        counts.append(2*t + 2)
    check(odd_family(1, 4, 1024), 2051)
    counts.append(2051)
    print(f"Cycle and tree checks: {len(pairs)} wide triples with q <= 20, "
          f"{len(counts)} instances, up to {max(counts):,} leaves.")


if __name__ == "__main__":
    main()
