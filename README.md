# Leaf transfers in gracefully labeled trees

[中文说明与证明](README.zh-CN.md) · [Prior work](PRIOR_ART.md) · [Lean theorem](Exact.lean) · [Tree constructions](FixedTrees.lean)

**How many leaves must move at once?** Fix a tree whose vertices have distinct labels from 0 through $m$, and whose edge lengths are exactly $1,\ldots,m$. Keep every label and every edge of the core fixed. Each designated leaf can change its parent, and each intermediate tree must still be graceful. A step costs the number of leaves whose parents change. The number of steps is unrestricted.

Suppose the same three parents $0,p,q$ are available to each movable leaf, with $0<p<q$, and **every movable label is greater than $q$**. There are no constraints on parent degrees. Put $s=q/\gcd(p,q)$.

| Normalized span $s$ | Smallest uniform bound per step | Example parent labels |
|---|---|---|
| 2 | 2 leaves | 0, 1, 2 |
| 3 | 4 leaves | 0, 1, 3 or 0, 2, 3 |
| at least 4 | No finite bound | 0, 1, 4 |

The bound is uniform across core sizes, leaf sets and pairs of graceful completions for the given triple. In particular, **for each $k\ge 6$ the same triple $0,1,4$ admits an instance with exactly two graceful completions, differing at all $k$ movable leaves.** Any route between them has to change all $k$ parents in one step.

This concerns reconfiguration under fixed labels. The [Graceful Tree Conjecture](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/GracefulLabeling.lean) asks for the existence of a graceful labeling of an arbitrary tree. That question remains open here. Allowing other core edges to change or placing movable labels below the largest parent changes the model.

## A six-leaf example

Use vertices $0,\ldots,18$. Remove the six designated leaves in the table. On the remaining vertices form a star at 0 and replace edge $(0,5)$ by $(5,18)$. This leaves six lengths to supply. In the order shown, each leaf can produce only the length in its own column or the next one, wrapping around at the end.

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Leaf label | 6 | 7 | 11 | 12 | 13 | 9 |
| Missing length | 5 | 6 | 7 | 11 | 12 | 9 |
| Parent in solution A | 1 | 1 | 4 | 1 | 1 | 0 |
| Parent in solution B | 0 | 0 | 0 | 0 | 4 | 4 |

For instance, 6 could produce lengths 6, 5 or 2. The core already uses 2. If leaf 6 supplies 5, leaf 9 has to supply 9, forcing leaf 13 to supply 12, and so on. If leaf 6 supplies 6, the forced choices propagate in the other direction. These are the two perfect matchings of a 12-cycle.

## Proof outline and formalization

**Reduction.** Let $X$ be the movable labels and $D$ the lengths missing from the core. A legal completion gives a bijection from $X$ to $D$ whose entries satisfy

$$
x=d \quad\text{or}\quad x=d+p \quad\text{or}\quad x=d+q.
$$

Conversely, connect each $x$ to the parent $x-d$. These edges add leaves to the fixed tree and supply exactly the missing lengths. Because $x>q$, changing the matched length is equivalent to changing that leaf's parent. The argument applies to any core admitting at least one graceful completion.

**Small spans.** A cycle with a chord can be split into smaller changes of perfect matchings. [MatchingBound.lean](MatchingBound.lean) proves that a bound on the number of rows of each induced cycle suffices. All coordinates on a cycle have a common residue modulo $\gcd(p,q)$. Dividing out this factor and, when needed, reflecting gives offsets $0,1,2$ or $0,1,3$. Their induced cycles have at most two or four rows respectively. See [SpanThree.lean](SpanThree.lean), [SmallMoves.lean](SmallMoves.lean) and [Normalized.lean](Normalized.lean).

Here are sharp examples. Each row gives a fixed tree on the complementary labels, and exactly two completions in the displayed leaf order. Both change every leaf relative to the other.

| Parents | Fixed edges | Movable labels | Parent assignments |
|---|---|---|---|
| 0, 1, 2 | (0,5) (5,1) (1,2) | 3, 4 | (1,1) and (0,2) |
| 0, 1, 3 | (10,0) (10,1) (10,3) (1,2) (1,4) (4,6) | 5, 7, 8, 9 | (1,1,3,1) and (0,3,0,3) |
| 0, 2, 3 | (0,9) (1,9) (0,7) (0,3) (1,2) | 4, 5, 6, 8 | (2,0,2,2) and (0,3,0,3) |

Multiply all labels by any positive integer $g$ and attach every new nonmultiple of $g$ up to $gm$ to 0 as a fixed leaf. This supplies all the nonmultiple lengths, preserving exactly the original choices at scaled labels.

**Large spans.** For $n\ge 2$, take two paths from 0 to $2p+nq$. The first has steps $p,p$ followed by $n$ steps of size $q$. The second takes those steps in reverse order. Translate both paths by $r=q+1$. Use all positions except the start as leaves and all except the end as missing lengths. When $s\ge 4$, the incidences form a single induced cycle with $2n+3$ leaves. The key is that $up+vq$ for $0\le u\le 3$ has unique coordinates in this strip. See [WideTriple.lean](WideTriple.lean) and [WideMatch.lean](WideMatch.lean).

For the even sizes $k=2t+2$ with $t\ge 2$ and parents $0,1,4$, take 6, $4t+4$ and the odd numbers from 7 through $4t+5$ as leaves. Replace the largest leaf label by 5 to obtain the missing lengths. [FixedAnchors.lean](FixedAnchors.lean) verifies the cyclic incidence pattern in this case.

**Actual trees.** With $b$ the largest movable label and $r=q+1$, take labels $0,\ldots,b+r$. Form a star at 0 on the core and reroute $(0,r)$ to $(r,b+r)$. This frees length $r$ and supplies length $b$. [StarCore.lean](StarCore.lean) proves the tree property, pendant adjacency and the graceful-labeling criterion in mathlib's `SimpleGraph` for this construction.

### What Lean checks

- [`Dichotomy.exact_iff`](Exact.lean) gives the exact minimum step budgets in the table for every fixed triple in the matching model, including all positive scales and both span-three orientations.
- [`Dichotomy.uniform_iff`](Dichotomy.lean) proves the uniform-bound criterion for all finite matching instances with $x>q$. The reduction for an arbitrary fixed core is the elementary argument above.
- [`FixedTrees.unbounded`, `path_iff` and `every_size`](FixedTrees.lean) work with actual graphs, with the vertex labels given by `Fin.val`. The path theorem covers the odd family. The all-sizes theorem counts the two possible assignments on the designated indices.
- [LeafTransfer.lean](LeafTransfer.lean) proves the two-parent symmetry criterion for signed distance counts and a $2^k$ count of valid choices. [ThreeParents.lean](ThreeParents.lean) checks an eight-vertex obstruction to using only two parent vertices per move. This restriction counts participating parents, whereas the table above counts changed leaves. [Unbounded.lean](Unbounded.lean) treats the simpler family with varying parents $0,1,k$ in an explicit difference model.

## Reproduce locally

With Lean's elan toolchain manager, Git and Python 3 installed, run the following from the repository root.

```sh
lake exe cache get
./verify.sh
```

The toolchain and mathlib are pinned to v4.36.0. The script builds the project, imports [GracefulTransfers.lean](GracefulTransfers.lean) and checks the axiom dependencies of marked results against `propext`, `Classical.choice` and `Quot.sound`. The independent Python checks reconstruct edges and test finite instances. They include 197,559 assignments across 15 large-span examples and 737 cycle and tree checks with up to 2,051 movable leaves.

The proofs and supporting material were developed with assistance from OpenAI Codex and checked locally. [Prior work](PRIOR_ART.md) explains which arguments follow known theory and where the search was inconclusive. No claim of priority is made.
