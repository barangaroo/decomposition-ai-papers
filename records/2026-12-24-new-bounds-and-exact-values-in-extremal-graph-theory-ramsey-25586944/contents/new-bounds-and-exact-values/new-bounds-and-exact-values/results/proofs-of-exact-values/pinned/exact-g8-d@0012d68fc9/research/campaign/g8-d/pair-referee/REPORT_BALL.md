# Referee report: g8-b's ball split (`ball.py`, `encode_loc.build(..., ball=...)`, 06ece44)

**Verdict: PASS. No defect found.** g8-d wrote none of these files. g8-b's own referee was still at work when this was written.

## Proof (own reading)
1. *The ball is a tree.* Two paths of length <= 3 from v to one vertex would give a cycle of length <= 6; no edge joins two vertices of one level because the graph is bipartite.
2. *The list is complete.* Choose v in the root class. Label the ball by degrees. A vertex at distance < L shows all its other neighbours, so it has degree-1 children (the root: degree). `types()`
   builds every such tree with children as multisets, and discards one only if it uses a degree class more often than it has members. All ball vertices are distinct, so a real ball never does.
   Every index for one root is needed; any non-empty root class is allowed.
3. *Labels.* Vertices of one degree class are interchangeable, so the ball vertices can take the first indices of their classes in traversal order. For distance < L the whole matrix line is then known: these are the units.
4. *Symmetry outside the ball.* Permute unused rows within a class, and unused columns within a class. A fixed line is 0 on every unused vertex, so all units stay true. Among the images take the
   one with the largest row-major string. Swapping two unused rows or columns that are out of order would enlarge it. The unused members of a class are consecutive after the used ones, and lex is imposed only between them.
5. Root class of degree 0 cannot occur in the cells (all minima >= 2).

## Tests (`ref_ball.py`, own code)
| test | result |
|---|---|
| Own enumeration of the trees with class limits, compared up to isomorphism | 53 lists, 23,568 trees, all equal; no list has a duplicate |
| 3x3 and 3x4: every (D,R) with degrees >= 1, every root class, depth 2 and 3: realised iff some index is SAT | 424 cases, 0 mismatches |
| Planted graphs (Tutte's 8-cage, trees with a high-degree vertex, leaves, random, published witnesses), every root class, depths 2 and 3, random root vertex: the ball is listed exactly once, and the relabelled graph satisfies that CNF | 1,064 checks over 2 seeds, 0 failures; 148 cases skipped because the list exceeded 3,000 types |
| Mutants of `ball.py` and of the lex change | 11 of 11 caught |

Without the `ball` argument, `encode_loc.py` is unchanged against the version refereed before (bfa9970), read from the diff.

## For the ledger
`run_pairs.balls_done` takes the number of types from the ledger key. `chain.py` does not: it recomputes N with `ball.types` and needs every index 0..N-1 of one root.

## Not checked
The choice of root (any root is sound), `sample_roots.py`, `run_pairs.py` after 06ece44, and any ball row of a ledger, since none has been pushed yet.
