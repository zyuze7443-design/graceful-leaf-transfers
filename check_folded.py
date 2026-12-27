"""Exhaustive finite checks for mixed leaf labels and absolute differences.

For anchors (0, a*g, 3*g) with a in {1, 2}, the leaf labels can lie on
either side of an anchor. A pair of anchors can give the same difference.
Cycle enumeration merges such parallel edges. The separate tree enumeration
keeps all parent choices distinct and computes the least move size needed
to connect all graceful completions of each specific core.

The cycle search uses the explicit cutoff 10*g. This program by itself
makes no assertion about labels beyond the cutoff. Python standard library only.
"""

from itertools import product


# (g, a, maximum vertex label, movable labels, replacements, expected move size).
# On the non-movable vertices begin with a star at 0. For each pair (u, v)
# in replacements, remove the edge (0, u) and add (u, v).
EXAMPLES = (
    (1, 1, 7, (2, 4, 5, 6), ((3, 7), (1, 7)), 4),
    (1, 2, 10, (4, 5, 6, 8), ((2, 10),), 4),
    (2, 1, 20, (1, 3, 9, 11, 13), ((5, 14), (7, 20)), 5),
    (2, 2, 14, (5, 7, 9, 13), ((1, 14),), 4),
    (3, 1, 30, (1, 2, 4, 13, 14, 16, 17, 19, 20),
     ((5, 6), (8, 27), (10, 30), (11, 24), (7, 21)), 9),
    (3, 2, 27, (1, 2, 10, 11, 13, 14, 19, 20), ((8, 27), (7, 27)), 8),
)


def maximum_cycle(anchors, cutoff):
    """Return the largest leaf count of any induced cycle in this finite graph.

    Use positive numbers for leaves and negative numbers for gap vertices.
    Start at the least signed vertex of a cycle and extend an induced path.
    Close it immediately when a new vertex is adjacent to the start, since
    any further extension would make this edge a chord.
    """
    adj = {}
    for x in range(1, cutoff + 1):
        if x in anchors:
            continue
        adj[x] = {-abs(x - a) for a in anchors}
        for y in adj[x]:
            adj.setdefault(y, set()).add(x)

    def search(start, end, seen):
        best = 0
        for v in adj[end]:
            if v <= start or v in seen:
                continue
            prior = adj[v] & seen
            if prior == {end}:
                best = max(best, search(start, v, seen | {v}))
            elif start != end and prior == {end, start}:
                best = max(best, (len(seen) + 1) // 2)
        return best

    return max(search(d, d, {d}) for d in adj if d < 0)


def graceful_tree(m, edges):
    """Verify all differences and connectivity on the fixed vertex set 0,...,m."""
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
    return len(seen) == m+1  # Connected with exactly m edges.


def completions(anchors, m, leaves, replacements):
    """Test every parent assignment against the actual tree, without pruning."""
    if set(anchors) & set(leaves) or len(set(leaves)) != len(leaves):
        raise ValueError("anchors and movable leaves must be disjoint and distinct")
    core = {(0, x) for x in range(1, m+1) if x not in leaves}
    for u, v in replacements:
        if v in leaves:
            raise ValueError("a fixed edge cannot meet a movable leaf")
        core.remove((0, u))
        core.add((u, v))
    fixed = list(core)
    return [ps for ps in product(anchors, repeat=len(leaves))
            if graceful_tree(m, fixed + list(zip(leaves, ps)))]


def minimum_move_size(states):
    """Smallest Hamming-distance threshold making the state graph connected."""
    if not states:
        raise ValueError("no valid states")
    for limit in range(len(states[0]) + 1):
        seen = {states[0]}
        todo = [states[0]]
        while todo:
            x = todo.pop()
            for y in states:
                if y not in seen and sum(a != b for a, b in zip(x, y)) <= limit:
                    seen.add(y)
                    todo.append(y)
        if len(seen) == len(states):
            return limit
    raise AssertionError("complete state graph is disconnected")


def main():
    print("anchors    cutoff  max_cycle_leaves  all_assignments  graceful  min_move")
    for g, a, m, leaves, replacements, expected in EXAMPLES:
        anchors = (0, a*g, 3*g)
        bound = maximum_cycle(anchors, 10*g)
        states = completions(anchors, m, leaves, replacements)
        step = minimum_move_size(states)
        if bound != expected or step != expected:
            raise AssertionError((anchors, bound, step, expected))
        print(f"{str(anchors):<11} {10*g:>5} {bound:>17} {3**len(leaves):>16} "
              f"{len(states):>9} {step:>9}")


if __name__ == "__main__":
    main()
