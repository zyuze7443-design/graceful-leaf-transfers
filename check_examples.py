"""独立检查两例。只用 Python 标准库，直接枚举父节点的选择。"""
from itertools import product


def graceful(m, core, leaves, parents):
    edges = core + list(zip(leaves, parents))
    if sorted(abs(u - v) for u, v in edges) != list(range(1, m + 1)):
        return False
    seen = {0}
    for _ in range(m):
        for u, v in edges:
            if u in seen or v in seen:
                seen.update([u, v])
    return seen == set(range(m + 1))


def main():
    # 始于星形树，保留边 0–6。枚举所有叶子接到 0 或 6 的方案。
    leaves = (1, 2, 3, 4, 5)
    valid = {tuple(x for x, p in zip(leaves, ps) if p == 6)
             for ps in product((0, 6), repeat=5) if graceful(6, [(0, 6)], leaves, ps)}
    predicted = {tuple(sorted((1, 5) * a + (2, 4) * b + (3,) * c))
                 for a, b, c in product((0, 1), repeat=3)}
    assert valid == predicted
    print(f"星形树的 32 种方案中，恰有 {len(valid)} 种优美，和对称判据给出的集合相同。")

    # 这里放宽到每片叶子可选 0 到 7 中任一标号为父节点。
    core = [(0, 7), (7, 1), (1, 3), (3, 2)]
    leaves = (4, 6, 5)
    start, end = (0, 1, 2), (1, 2, 0)
    options = [ps for ps in product(range(8), repeat=3) if graceful(7, core, leaves, ps)]
    assert start in options and end in options
    def changed_parents(ps):
        return {i for x, y in zip(start, ps) if x != y for i in (x, y)}
    first = [ps for ps in options if ps != start and len(changed_parents(ps)) <= 2]
    assert not first and len(changed_parents(end)) == 3
    print("八顶点树的 512 种方案中，起点没有可行的非平凡两父节点改接。")
    print("三片叶子 4、6、5 的父节点可同时从 (0, 1, 2) 变为 (1, 2, 0)。")

    for k in range(2, 10):
        m = 2*k + 1
        core = [(0, m), (1, m)] + [(1, x) for x in range(2, k+1)]
        leaves = tuple(range(k+1, 2*k+1))
        valid = {ps for ps in product((0, 1, k), repeat=k) if graceful(m, core, leaves, ps)}
        assert valid == {(1,) * k, (0,) * (k-1) + (k,)}
    print("三父节点构造在 k = 2 到 9 的每个规模上恰有两种优美配置。")


if __name__ == "__main__":
    main()
