"""Compute the maximum number of rows in an induced incidence cycle.

Each selected row has degree two. Suppress it to an edge on its two columns.
The partial graph is a disjoint union of paths, recorded by their endpoints.
An isolated column is a path whose endpoints coincide. Parallel edges between
two columns encode a four-cycle in the original bipartite graph.

Only columns still visible to a future row are retained. The resulting
finite transition graph has unbounded accepted weight exactly when a
productive state cycle exists. The number of states can grow exponentially
with the effective span. This is an independent Python implementation.
"""

import argparse
from collections import defaultdict, deque
from functools import reduce
from itertools import combinations
from math import gcd, inf


def join(paths, neighbors):
    """Insert all incidences of one row. Return () on closure, None on failure."""
    if len(neighbors) != 2:
        return None
    u, v = neighbors
    i = next((i for i, pair in enumerate(paths) if u in pair), None)
    j = next((j for j, pair in enumerate(paths) if v in pair), None)
    if i is None or j is None:
        return None
    if i == j:
        return () if len(paths) == 1 else None
    new = tuple(sorted((sum(paths[i]) - u, sum(paths[j]) - v)))
    rest = [pair for k, pair in enumerate(paths) if k != i and k != j]
    return tuple(sorted(rest + [new]))


def prefixes(menu, g, residues, limit):
    """All nonempty choices of columns up to the largest parent and low rows."""
    q = max(menu)
    # Every nonempty subset may be selected before any row. Count these
    # starts before allocating them, just as for the later state graph.
    if (q // g) * len(residues) >= (limit + 1).bit_length():
        raise RuntimeError("Prefix limit exceeded. No conclusion for this input.")
    labels = [i for i in range(1, q+1) if i % g in residues]
    low = [{abs(x-a) for a in menu} for x in labels if x not in menu]
    for k in range(1, len(labels)+1):
        for subset in combinations(labels, k):
            cols = frozenset(subset)
            configs = {tuple((d, d) for d in subset)}
            for neighborhood in low:
                seen = neighborhood & cols
                if len(seen) == 2:
                    more = {join(paths, seen) for paths in configs if paths}
                    configs.update(more - {None})
                    if len(configs) > limit:
                        raise RuntimeError("Prefix limit exceeded. No conclusion for this input.")
            for paths in configs:
                cost = k - len(paths)
                if not paths:
                    yield None, cost
                    continue
                ages = frozenset(q+1-d for d in cols)
                endpoints = tuple(sorted((q+1-v, q+1-u) for u, v in paths))
                yield (ages, endpoints, (q+1) % g), cost


def viable(state, menu, g):
    """Each unfilled incidence needs a distinct future row at that column."""
    ages, paths, _ = state
    ends = [u for pair in paths for u in pair]
    if g > 1:
        # Each future row joins columns of the same residue. Each new
        # column adds two ends of one residue.
        if any(sum((v-u) % g == 0 for v in ends) % 2 for u in set(ends)):
            return False
        if len({u % g for u in ends}) > 1 and not any((u-v) % g for u, v in paths):
            return False
    for u in set(ends):
        need = ends.count(u)
        for a in menu:
            delay = a - u
            if delay < 0:
                continue
            fixed = [v for v in ages if v + delay in menu]
            if len(fixed) <= 2 and all(v in ends for v in fixed):
                need -= 1
                if not need:
                    break
        if need:
            return False
    return True


def advance(state, menu, g, residues):
    """Process time t, using ages t-d. All future rows have label above max A."""
    ages, paths, phase = state
    q = max(menu)
    # No new component in a residue lacking an open end can ever join
    # the already chosen paths, since all further edges stay in one residue.
    visible = phase in residues and any(u % g == 0 for pair in paths for u in pair)
    for put_column in ((False, True) if visible else (False,)):
        cols = ages | {0} if put_column else ages
        ps = ((0, 0),) + paths if put_column else paths
        for put_row in ((0, 1) if visible else (0,)):
            nxt = join(ps, cols & menu) if put_row else ps
            if nxt is None:
                continue
            if not nxt:
                yield None, put_row
                continue
            if any(q in pair for pair in nxt):
                continue  # A forgotten endpoint can never be saturated.
            window = frozenset(a+1 for a in cols if a < q)
            ends = tuple((u+1, v+1) for u, v in nxt)
            yield (window, ends, (phase+1) % g), put_row


def solve(starts, menu, g, residues, limit):
    """Longest accepted path, ignoring states from which a cycle cannot close."""
    best = defaultdict(int)
    for state, w in starts:
        best[state] = max(best[state], w)
        if len(best) > limit:
            raise RuntimeError("Prefix limit exceeded. No conclusion for this input.")
    pending = [s for s in best if s is not None and viable(s, menu, g)]
    seen = set(pending)
    graph, reverse = {}, defaultdict(list)
    while pending:
        if len(seen) > limit:
            raise RuntimeError("State limit exceeded. No conclusion for this input.")
        s = pending.pop()
        graph[s] = [(t, w) for t, w in advance(s, menu, g, residues)
                    if t is None or t in seen or viable(t, menu, g)]
        for t, _ in graph[s]:
            reverse[t].append(s)
            if t is not None and t not in seen:
                pending.append(t)
                seen.add(t)
    live = {None}
    pending = [None]
    while pending:
        for s in reverse[pending.pop()]:
            if s not in live:
                live.add(s)
                pending.append(s)
    indegree = {s: sum(t in live for t in reverse[s]) for s in live}
    queue = deque(s for s in live if not indegree[s])
    count = 0
    while queue:
        s = queue.popleft()
        count += 1
        for t, w in graph.get(s, ()):
            if t in live:
                best[t] = max(best[t], best[s] + w)
                indegree[t] -= 1
                if not indegree[t]:
                    queue.append(t)
    # Without new rows every open endpoint ages out within q+1 steps.
    # Thus every directed state cycle has strictly positive weight.
    return inf if count < len(live) else best[None]


def cycle_size(parents, mixed=False, limit=500000):
    """Return 0 for no cycle, infinity for unbounded, or the exact row maximum.

    For mixed labels the input must contain 0. For the directed case the
    smallest parent is subtracted first. Always use at least two parents.
    """
    menu = frozenset(parents)
    if len(menu) < 2 or min(menu) < 0:
        raise ValueError("Use at least two distinct nonnegative parent labels.")
    if mixed and min(menu):
        raise ValueError("The mixed-label solver requires a parent at 0.")
    base = min(menu)
    menu = frozenset(a-base for a in menu)
    g = reduce(gcd, menu)
    reduced = frozenset(a//g for a in menu)
    # Translate the smallest selected column to zero. A row at zero would
    # have at most one neighbor, so advance starts at time 1.
    first = (frozenset({1}), ((1, 1),), 0)
    high = solve([(first, 0)], reduced, 1, {0}, limit)
    if not mixed or high == inf:
        return high
    # A connected cycle uses one pair of opposite residues. There are only
    # three types: zero, a nonzero self-inverse residue, or two distinct ones.
    components = [(1, {0})]
    if g % 2 == 0:
        components.append((2, {1}))
    if g >= 3:
        components.append((3, {1, 2}))
    ans = high
    for scale, residues in components:
        a = frozenset(scale*i for i in reduced)
        ans = max(ans, solve(prefixes(a, scale, residues, limit), a, scale, residues, limit))
    return ans


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("parents", type=int, nargs="+")
    cli.add_argument("--mixed", action="store_true")
    cli.add_argument("--limit", type=int, default=500000, help="state cap per component")
    args = cli.parse_args()
    value = cycle_size(args.parents, args.mixed, args.limit)
    print("Unbounded" if value == inf else f"Maximum induced cycle size per side: {value}")
