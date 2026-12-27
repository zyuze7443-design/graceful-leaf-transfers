# Leaf transfers in gracefully labeled trees

[中文说明与证明](README.zh-CN.md) · [Prior work](PRIOR_ART.md) · [Lean classification](FoldExact.lean) · [Tree constructions](TreeThresholds.lean)

**How many leaves must move at once?** Fix a tree whose vertices have distinct labels from 0 through $m$, and whose edge lengths are exactly $1,\ldots,m$. Keep every label and every edge of the core fixed. Each designated leaf can change its parent, and each intermediate tree must still be graceful. A step costs the number of leaves whose parents change. The number of steps is unrestricted.

## Three parents with unrestricted leaf labels

The parents are $0,p,q$ with $0<p<q$. Every movable leaf has this same menu. There are no degree constraints. Put $g=\gcd(p,q)$ and $s=q/g$. The entries are the smallest step budgets that work across all sizes, all fixed cores and all pairs of graceful completions for the prescribed parents.

| Span | Parents | $g=1$ | $g=2$ | $g\ge3$ |
|---|---|---:|---:|---:|
| 2 | $0,g,2g$ | 2 | 2 | 2 |
| 3 | $0,g,3g$ | 4 | 5 | 9 |
| 3 | $0,2g,3g$ | 4 | 4 | 8 |
| at least 4 | $0,p,q$ | unbounded | unbounded | unbounded |

Thus the span determines whether a uniform bound exists. The size of the bound can depend on the spacing and on the order of the two gaps. For example, $0,3,9$ needs nine leaves in the worst case, whereas $0,6,9$ needs eight. The assumption that one parent has label zero matters. The [Graceful Tree Conjecture](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/GracefulLabeling.lean) asks for the existence of a graceful labeling for every prescribed tree shape. It remains open here.

### A nine-leaf obstruction on 31 vertices

Take labels $0,\ldots,30$ and put aside the nine leaves below. Form a star at 0 on the remaining labels. Replace the edges from 5, 8, 10, 11 and 7 to 0 by edges from these vertices to 6, 27, 30, 24 and 21, respectively. Fix this core. The movable vertices may attach to 0, 3 or 9.

| | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Leaf | 17 | 1 | 2 | 16 | 19 | 13 | 4 | 14 | 20 |
| Parent A | 0 | 9 | 0 | 9 | 3 | 3 | 0 | 9 | 9 |
| Length A | 17 | 8 | 2 | 7 | 16 | 10 | 4 | 5 | 11 |
| Parent B | 9 | 3 | 9 | 0 | 9 | 9 | 9 | 3 | 3 |
| Length B | 8 | 2 | 7 | 16 | 10 | 4 | 5 | 11 | 17 |

Each leaf has precisely the two available lengths shown. The last row is a cyclic shift of the third. Once one leaf chooses a length, every other choice is forced. Consequently there are just two completions and all nine parents must change together.

### Why these bounds are exact

1. Match each leaf $x$ to a missing length in $x,\lvert x-p\rvert,\lvert x-q\rvert$. Different parents can produce the same length. Within any one matching, such parent choices can change independently one leaf at a time. [ParentMoves.lean](ParentMoves.lean) proves the equivalence of parent and matching reachability for every positive budget.
2. [MatchingBound.lean](MatchingBound.lean) reduces the problem to induced cycles. For equally spaced parents, the largest row forces a square. For span three, if the maximum length is at least $6g$ for $p=g$ or $5g$ for $p=2g$, its neighbors force the cycle to close within four rows. See [FoldTwo.lean](FoldTwo.lean), [FoldTop.lean](FoldTop.lean) and [FoldTopTwo.lean](FoldTopTwo.lean).
3. In each induced cycle, all labels and lengths belong to one pair of opposite residue classes modulo $g$. Below the cutoffs, each class contributes at most five columns for $p=g$, and the two classes cannot both attain five. For $p=2g$, each class contributes at most four columns. [FoldResidue.lean](FoldResidue.lean), [FoldMiddle.lean](FoldMiddle.lean) and [FoldTiny.lean](FoldTiny.lean) formalize these counts, including the sharper small-spacing cases.
4. [FoldWitness.lean](FoldWitness.lean) proves three lower bounds at specific spacings. [FoldLower.lean](FoldLower.lean) sends $3j$ to $gj$ and $3j\pm1$ to $gj\pm1$, taking the eight- and nine-leaf obstructions to every $g\ge3$. The one-sided examples below give the remaining lower bounds.

[Folded.parent_exact_iff](FoldExact.lean) proves the table for parent assignments over arbitrary finite leaf and missing-length sets. Any fixed core with a graceful completion reduces to that model by canceling its fixed edges. [FoldTrees.lean](FoldTrees.lean) formalizes this correspondence for the shallow cores used in the new examples. [TreeThresholds.lean](TreeThresholds.lean) proves the precise path thresholds on actual trees in mathlib's `SimpleGraph`. The five-leaf example has 20 edges. The eight- and nine-leaf families have $9g$ and $10g$ edges, respectively.

## Special case with all movable labels above the parents


Suppose the same three parents $0,p,q$ are available to each movable leaf, with $0<p<q$, and **every movable label is greater than $q$**. There are no constraints on parent degrees. Put $s=q/\gcd(p,q)$.

| Normalized span $s$ | Smallest uniform bound per step | Example parent labels |
|---|---|---|
| 2 | 2 leaves | 0, 1, 2 |
| 3 | 4 leaves | 0, 1, 3 or 0, 2, 3 |
| at least 4 | No finite bound | 0, 1, 4 |

The bound is uniform across core sizes, leaf sets and pairs of graceful completions for the given triple. In particular, **for each $k\ge 6$ the same triple $0,1,4$ admits an instance with exactly two graceful completions, differing at all $k$ movable leaves.** Any route between them has to change all $k$ parents in one step.

### A six-leaf example

Use vertices $0,\ldots,18$. Remove the six designated leaves in the table. On the remaining vertices form a star at 0 and replace edge $(0,5)$ by $(5,18)$. This leaves six lengths to supply. In the order shown, each leaf can produce only the length in its own column or the next one, wrapping around at the end.

| | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Leaf label | 6 | 7 | 11 | 12 | 13 | 9 |
| Missing length | 5 | 6 | 7 | 11 | 12 | 9 |
| Parent in solution A | 1 | 1 | 4 | 1 | 1 | 0 |
| Parent in solution B | 0 | 0 | 0 | 0 | 4 | 4 |

For instance, 6 could produce lengths 6, 5 or 2. The core already uses 2. If leaf 6 supplies 5, leaf 9 has to supply 9, forcing leaf 13 to supply 12, and so on. If leaf 6 supplies 6, the forced choices propagate in the other direction. These are the two perfect matchings of a 12-cycle.

### Proof outline and formalization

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

### Lean statements for the one-sided case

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

The toolchain and mathlib are pinned to v4.36.0. The script builds the project, imports [GracefulTransfers.lean](GracefulTransfers.lean) and checks the axiom dependencies of marked results against `propext`, `Classical.choice` and `Quot.sound`. The independent Python checks reconstruct edges and test finite instances. They include 197,559 assignments across 15 large-span examples and 737 cycle and tree checks with up to 2,051 movable leaves. [check_folded.py](check_folded.py) also exhausts all 26,730 parent assignments across six mixed-label trees and separately enumerates induced cycles with leaf labels up to $10g$. The Lean bounds cover all sizes.

The proofs and supporting material were developed with assistance from OpenAI Codex and checked locally. [Prior work](PRIOR_ART.md) explains which arguments follow known theory and where the search was inconclusive. No claim of priority is made.
