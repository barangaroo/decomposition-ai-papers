# Thread zar, second share: three hard girth >= 8 cells

ex(m,n) = largest number of edges of an m x n bipartite graph (m rows, n columns) with no C4 and no C6. Results: `certified.csv`.
**Everything here is an implication.** The hypotheses are upper bounds on strictly smaller cells, listed in `assumes_*.csv`. A cell becomes
unconditional only once each of its hypotheses is proved. None of them is taken as proved here.

## Method for "ex(m,n) <= e-1"
Assume a graph with exactly e edges (delete edges if there are more).

**1. Deletion bounds** (`bounds.py`). Let U(a,b) be the hypothesis for ex(a,b), closed under deleting a vertex of least degree. Any a rows and
b columns together meet at least req(a,b) = e - U(m-a,n-b) edges, since the rest is a graph on (m-a,n-b).

**2. Degree pairs.** Sort the row degrees and the column degrees. The a smallest row degrees plus the b smallest column degrees must be at least
req(a,b) for all a,b. `audit.py` and `filter_pairs.py` enumerate all pairs of sequences with this property, with different code.

**3. Root types** (`rooted.types`). The type of a row of degree D is the multiset, over its D columns, of (column degree; degrees of the other rows
in it); the same for columns. By girth >= 8 all rows and columns within distance 3 of the root are distinct. A type is dropped only if it
needs too many vertices, or if some connected subtree meets fewer than req(a,b) edges.

**4a. Star LP** (`star_lp.py`). A small relaxation in which a type is only the degree multiset of the neighbours; its docstring lists the constraints. It
already refutes almost all degree pairs. Its certificates have the same form as below.

**4b. Neighbourhood LP** (`nbhd_lp.py`). The variables are the numbers of rows and columns of each type. The constraints are:
- class sizes;
- every edge has a label (degrees around its row, degrees around its column), and counting edges per label from the two sides must agree;
- at most all pairs of rows (columns) of given degrees are at distance 2;
- edges plus 3-paths between a row class and a column class are at most the number of pairs.

Any graph gives a nonnegative integer solution. Infeasibility is proved by an integer vector y with y.A >= 0 and y.h < 0 (Farkas).

**5. Removing types.** For one degree pair a type can be fixed to count 0 in two ways:
- *LP step*: the LP together with "at least one vertex of this type" has a Farkas certificate. Counts are integers, so the count is 0.
- *SAT step*: the CNF `rooted.build` ("a graph with these degrees and a root of this type") is refuted by CaDiCaL, with the LRAT proof accepted by
  `cake_lpr`. The docstring of `rooted.py` proves the layout and the symmetry breaking sound.

A degree pair is refuted when the LP without the removed types has a Farkas certificate.

## Files
- `pairs_m_n_e.txt`: degree pairs that need step 5. `pairfar_m_n_e.jsonl(.gz)`: certificates for all other pairs, by the LP alone.
- `farkas_m_n_e.jsonl`: LP steps and final certificate for each pair in `pairs_*`. `ad_m_n_e.csv`: ledger of SAT steps, with CNF and proof sha256.
- `audit.py m n e`: exact re-check of the whole argument except the LRAT proofs themselves (these were checked when produced and not kept).
- `adaptive.py`, `certify_pairs.py`, `filter_pairs.py`: search programs. Their output is what `audit.py` checks.
- `validate.py`: ground-truth tests, see `validation_log.txt`.
- `encode_pair.py`: plain CNF for a degree pair, used only in validation.

## Status
- **(23,26) <= 80: finished and refereed.** It needs only the 6 bounds in `minimal_23_26.csv`; all six are on the proved list of `claude/exact-g8-theory`
  (`research/campaign/g8-theory/certified.csv`), so with that list the value ex(23,26) = 80 is unconditional.
- **(23,32) <= 93: finished and refereed, as an implication** from the 5 bounds in `minimal_23_32.csv`. (23,28) <= 84 and (23,31) <= 92 are not on that list yet.
- **(26,34) <= 104: finished, as an implication.** `audit.py` PASS (also on c4star's machine), `referee_check.py --sha` PASS. 160 SAT rows used, 17 of them computed by c4star; all 25 rows
  taken from c4star were run again here with identical CNF and proof hashes (`rerun_26_34_105.csv`). The certificates and ledger were then
  extended so that (26,29), (26,30) and (26,32) are not needed as inputs: `minimal_26_34.csv`, 43099 degree pairs, 185 SAT rows used; `audit.py` PASS with
  `G8BOUNDS=$PWD/minimal_26_34.csv`, here and at the coordinator's. According to the coordinator all 63 inputs are proved; its second run of the ledger and the audit thread's own check are pending.
  Remark: `audit.py` also passes with only 51 of these inputs, namely without (15,21), (23,26), (23,27), (23,31), (24,25), (24,26), (24,29), (25,25), (25,28), (25,29), (26,26), (26,27).
- **(26,32) <= 100: finished, as an implication, with no SAT step.** All 22590 degree pairs have LP certificates; inputs `minimal_26_32.csv` (61 bounds, not reduced; (26,29) and (26,30) are
  not among them). `audit.py` and `referee_check.py` PASS, and so does the audit thread's own check of the whole
  argument, which also found all 61 inputs in the proved chain. `farkas_26_32_101.jsonl` and the ledger are empty on purpose.
- **(27,31) <= 100: finished, as an implication.** 111474 degree pairs: 111465 by LP certificates alone, 9 with SAT steps (58 of 60 ledger rows used). `audit.py` and `referee_check.py --sha` PASS.
  Inputs `minimal_27_31.csv` (58 bounds, not reduced), without (26,29), (26,30), (27,27); all are also inputs of (26,34). For `referee_check.py`, unpack `pairfar_27_31_101.jsonl.gz` into a copy
  of the folder and use `--dir`.
- **(29,32) <= 107: finished, as an implication; the bound itself waits for unproved inputs.** 60984 degree pairs, 100 of 104 ledger rows used (83 rows of the ledger were found by c4star and all re-run here:
  same CNF and proof hashes, `s VERIFIED UNSAT`, `rerun_29_32_108.csv`; its one `rc=-9` line is a run I stopped myself, repeated in the last line). `audit.py` and `referee_check.py --sha` PASS.
  Inputs `minimal_29_32.csv` (71 bounds, without (29,29), not reduced further). Not proved when this list was made: (26,29), (26,30), (28,29), (28,30), (28,32), (29,31). By g10-c's lists
  (`g8-m26-29-lp/minimal_*.csv`, branch `claude/exact-g10-c`) (28,32) follows from (26,29), (26,30), (27,31) and (29,31) from (26,30), (28,30); so (26,29), (26,30), (28,29), (28,30) remain.
- **(30,30) <= 105: finished, as an implication; waits for unproved inputs.** 53361 degree pairs: 53360 star-LP certificates, one pair (3^14 4^16 on both sides) with one SAT row: root type `3 | 4:3.3.4 4:3.3.4 4:3.3.4`
  (rows, option `br`, 106 s); with it the LP is infeasible. `audit.py` and `referee_check.py --sha` PASS. Inputs `assumes_30_30.csv` (64 bounds, all table values in range, not reduced), among them the
  open or recent cells (26,29), (26,30), (28,29), (28,30), (29,29). The SAT row has not been run on a second machine. For `referee_check.py`, unpack `pairfar_30_30_106.jsonl.gz` into a copy of the folder and use `--dir`.
  (26,29) <= 93: handed over to g8-b; the files here are a partial snapshot.

`G8BOUNDS=$PWD/minimal_23_26.csv python3 audit.py 23 26 81` repeats the audit, CNF hashes included, with only those bounds as input. `assumes_*.csv` lists all bounds
that were loaded originally. `minimize.py` finds such small sets greedily.

Ledger column `opt`: `b` means `rooted.build(..., blk=True)` (whole-branch symmetry breaking); `k` means the class caps of `caps_m_n_e.jsonl` were added
(`caps.py`: the LP bounds how many vertices of a degree pair can have a given neighbour degree multiset, each with an exact certificate that `audit.py` checks);
`r` means caps computed for this one root (`caps.compute_rooted`, stored in `rcaps_m_n_e.jsonl`): they use that a vertex of the root type exists and that types refuted in
earlier ledger rows of the same pair do not occur; empty means the default. Both are reviewed, by our
referee and by the audit thread. `audit.py` accepts no other options. `rounds.sh` runs everything in rounds. `merge.py` takes in another thread's rows; `rerun.py` repeats refutations; `test_audit.py` holds the
permanent negative tests. Final check of a cell: `audit.py m n e` and `referee_check.py m n e --sha`. `bulk.py` and `live.py` choose and run root types in
parallel. `count.py` is for planning.
