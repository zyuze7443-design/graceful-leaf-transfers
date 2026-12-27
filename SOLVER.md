# Finding the largest induced cycle for a fixed set of parents

[menu_solver.py](menu_solver.py) is an independent Python implementation using only the standard library. It searches a finite graph of states. Its outputs are computational results. The Lean proofs of [the cycle criterion](MenuCriterion.lean), [the high-leaf four-parent classification](FourExact.lean) and [the mixed-label lower bounds](MixedScale.lean) do not depend on this program.

## Run

~~~sh
python3 menu_solver.py 0 3 9 15
python3 menu_solver.py --mixed 0 3 9 15
python3 menu_solver.py 0 1 2 5
~~~

The first two examples return 7 and 16, respectively. The third returns **Unbounded**. Give at least two distinct nonnegative parent labels. By default all movable labels exceed the greatest parent. The mixed mode requires a parent at 0 and admits every positive leaf label outside the parent set.

The answer counts vertices **on one side** of a bipartite induced cycle. Thus a 32-cycle gives 16. For a positive budget $B$, the criterion says that all pairs of completions are connected precisely when every induced cycle has at most $B$ rows. A return value of 0 means there is no cycle. Two parents may yield the same length on one leaf, so zero alone does not decide whether a zero budget works.

The search can grow exponentially with the effective span. The default limit of 500,000 applies to the prefix and state counts checked by the program. Pass e.g. `--limit 1000000` to increase it. Hitting a limit or interrupting the search gives **no conclusion**.

## Reduce the label range

Let $A$ be the parents. A row $x$ is incident to column $d$ if $d=|x-a|$ for some $a\in A$. Both labels are positive. A single incidence is recorded even if two different parents produce it.

**High leaves.** The incidences satisfy $x=d+a$. Subtract the smallest parent from every parent and row. Divide the resulting offsets by their gcd $g$. On a connected cycle every row and column has the same residue modulo $g$, so we can subtract the least selected column from all coordinates before division. Conversely a finite pattern in reduced coordinates can be scaled and translated far enough to make every row high and every column positive. Fix the first column at 0. A row at 0 would have only one neighbor. Start scanning at time 1.

**Mixed labels.** Here $0\in A$. Write the parents as $g a$ with $g$ their gcd. Along any edge $d\equiv \pm x\pmod g$. A connected cycle therefore stays in a single pair of opposite residue classes. The following changes of coordinates preserve all incidences, positivity and the exclusion of parent labels.

| Residues used | Coordinate change on both sides | New parents |
|---|---|---|
| 0 | $gk\mapsto k$ | $a$ |
| $g/2$ for even $g$ | $gk+g/2\mapsto 2k+1$ | $2a$ |
| $r,-r$ with $0<2r<g$ | $gk\pm r\mapsto 3k\pm1$ | $3a$ |

For example, in the last row the sign of $g(k-a)\pm r$ is preserved under the change. Taking absolute values commutes with the map if a negative sign exchanges the two residues. Each map has an inverse on the indicated classes. The third type occurs for every $g\ge3$. Even $g\ge4$ also requires the second type. For each of the four base sets in the [table](README.md), the largest value at spacing 3 dominates those at spacings 1 and 2. This explains why the last column applies to all larger spacings.

## State and transitions

Write $q$ for the largest reduced parent in the current component. Suppress each selected degree-two row to an edge between its two selected columns. Two parallel edges encode a bipartite four-cycle. Before closure the graph on columns is a union of paths. Record each path by its two ends, repeating the end for an isolated column. Each open end represents one unused incidence.

For mixed labels, enumerate all nonempty choices of columns at most $q$ in this component and all compatible choices of nonparent rows up to $q$. These rows cannot see columns above $q$. The number of rows already selected is the number of columns minus the number of open paths. A closed cycle has zero paths. If the least column exceeds $q$, all rows must be high, a case already covered by the high-leaf run.

The remaining rows always use $x=d+a$. At time $t$, remember each selected column $d$ by its age $t-d$, together with the pairs of endpoint ages and the time modulo the component scale. Even a column of degree two stays visible while its age is at most $q$.

1. Choose whether to add the column at $t$. It starts as a path of length zero.
2. Choose whether to add row $t$. Its **entire** intersection with selected columns must consist of exactly two distinct open columns. A third neighbor, including one already saturated, would create a chord. No future column can meet this row.
3. The new edge merges two paths or closes the only remaining path. Reject premature closure. Give the step weight one if a row was added and zero otherwise.
4. Advance the ages. A column older than $q$ can be forgotten only if it has no open ends.

No earlier incidence can affect the future except through the visible columns and path endpoints. This gives finitely many states even though the label range of the input problem has no bound.

The search discards a state if an endpoint lacks enough distinct possible future rows. Each future row joins columns of the same residue and each new column adds two ends of one residue. Consequently each residue must have an even number of open ends. Two active residues must already be linked by a path, and a newly started component in a residue without any live ends can never join the previous paths. These tests are necessary conditions only.

## Decide boundedness

Explore all reachable states. A reverse traversal from closure discards states that cannot finish. A directed cycle in the remaining graph can be traversed arbitrarily many times before completing a single induced cycle. It adds positive weight because without any new rows an open end would age out within $q+1$ steps. If there is no directed cycle, a topological traversal computes the longest accepted weight including the initial prefix.

[check_solver.py](check_solver.py) compares 78 cases with existing Lean results, checks the twelve mixed-label values and constructs the two 16-row examples as actual trees. These tests can catch implementation errors. The four-parent mixed upper bounds still need a separate formal proof.
