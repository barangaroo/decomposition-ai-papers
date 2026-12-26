# Adaptive splitting of coarse cubes (`benc.py`, `adapt.py`)

Used for (23,32), where the hard coarse cubes of PLEVEL.md have up to 60,000 type distributions. Notation as in README.md and PLEVEL.md.

**Node.** Fix a profile and a p-distribution, so a coarse cube. A node is a partial map `fixed` from row types to exact numbers of rows. The root is the
empty map. When a node reaches its time limit, one more type t is chosen and the node is replaced by its children `fixed + {t = k}`, for every k that
occurs in some type distribution of the node. If only one type distribution is left, all types are fixed at once.

**CNF of a node (`benc.py`).** The rows with a given p are listed in blocks: first one block for each fixed type with a non-zero count, then one block
for the remaining rows of that p, whose types are the allowed types of that p that are not fixed. A graph with these counts can be numbered this way.
The clauses are those of `penc.py` with "allowed types of that p" replaced by "types of the block". The symmetry breaking compares only
neighbouring rows of the same block; the constraints are invariant under permuting rows inside a block, so the proof of Lemma 5 applies.
There are redundant clauses: each row has one indicator for each type of its block, exactly one is true, and it fixes all counts of the row (s and
every b_i). They hold in every graph because the type of a row determines these counts.

**Leaf cover.** For each coarse cube one more CNF says: m rows sorted by type, with allowed types, the row counts of the p-distribution and the totals
of Lemma 5, and for no refuted node do all its fixed counts agree. `cake_lpr` refutes it. So every type distribution of the coarse cube
agrees with some refuted node, and the choice of children or of the split type needs no trust.

## Outcome: abandoned
On the trial cube (23,32), 4x3;5x18;6x2, the nodes refuted in about 720 solver-seconds covered 273 of 2679 type distributions. Plain exact-type cubes
do that in about 100 seconds. The method passed its tests (`validate3.py`) but is slower, and no result uses it. (23,32) moved to g10-theory's method.
`runs_23_32.csv` keeps the 107 verified coarse cubes of the 127; it is NOT a proof of the cell.
