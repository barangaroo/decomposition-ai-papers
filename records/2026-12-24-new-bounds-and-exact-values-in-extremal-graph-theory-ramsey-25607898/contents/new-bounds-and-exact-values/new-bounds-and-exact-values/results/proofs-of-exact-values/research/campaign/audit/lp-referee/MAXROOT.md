# Splitting a degree pair by its largest root type (`maxroot.py`, `maxsat.py`, `maxcheck.py`)

Own method of the audit, used to refute degree pairs that the certificates of other threads leave open or hand to SAT. The idea of rooting at the vertex with the largest ball is g10-c's
(`g8-m26-29`, Lemma 3); here it is combined with root types and with the neighbourhood LP. No code of the other threads is used in what is *checked*.

**Setting.** A girth-8 graph with fixed degree sequences R, C and e edges. The type T of a vertex v: for each neighbour w its degree and the degrees of the other neighbours of w.
Put W(T) = sum over neighbours w and the other neighbours x of w of (deg x - 1). By girth >= 8 this is the number of vertices of the opposite side at distance 3 from v, so deg v + W(T) <= size of that side.

**Lemma.** Order the possible types of one side by W (ties by degree, then by position in the list). Suppose that for every type T of this side one of the following holds:
(L) there are integers y with y >= 0 on inequality rows, y.A_t >= 0 for all types t of the other side and for all types t of this side up to and including T, and y.(h - A_T) < 0;
(S) the CNF of `maxsat.py` for root type T is unsatisfiable.
Then no such graph exists.
*Proof.* Let T be the largest type of this side that occurs, x_t >= 0 the numbers of vertices of type t. Then x_T >= 1 and x_t = 0 for larger t. The vector x' = x - e_T is nonnegative and satisfies the
LP rows with right side h - A_T, so 0 <= y.A.x' <= y.(h - A_T), which contradicts (L). And the graph, rooted at a vertex of type T, satisfies the CNF, which contradicts (S). QED

**The CNF** is that of `refute_types.py` (exact degrees, root with its fixed tree, order constraints between single rows and columns) with three additions:
1. Ball counts. For every row a: deg a + sum of (deg b - 1) over the rows b sharing a column with a is at most n; same for columns with m. The opposite vertices counted are distinct by girth >= 8.
2. For vertices of the root's side the sum is at most W(T), since T has the largest W that occurs.
3. Exchange of two adjacent inner rows of equal degree on one root column with their children, and of two adjacent root columns of equal type with everything on them. Both keep the fixed part. The two
   column blocks are adjacent and equally long, so the first outer row where they differ decides the row-major order. A labelling with the largest outer part satisfies all order constraints together.
Share literals are only forced to be true, so their least values satisfy all added clauses for a real graph. The deletion bounds used are those in the thread's `minimal_*.csv`, through the table U.

**Tests.** `maxplant.py`: random girth-8 graphs, rooted at a vertex with the largest W, in a maximal labelling found by own code, fixed completely: 144 of 144 CNFs accept them. Control with the limit in 2
lowered by one while another vertex attains it: 73 of 73 rejected. `maxsat.py plant`: 12 of 12 satisfiable. `maxcheck.py` re-checks a finished pair with Python integers: list of types complete and ordered,
every certificate, every CNF hash. The verdicts `s VERIFIED UNSAT` come from `cake_lpr`.

## Results
- **(26,26) at 88 edges: refuted**, so ex(26,26) <= 87 *given the bounds in g10-c's `assumes_26_26.csv`* (f7012a5), among them (24,26) <= 82, which was not proved when this was written. 1761 of 1764 degree pairs have
  valid LP certificates (REPORT.md). Of the 3 others, pair 0 is closed by 234 LP certificates and 4 CNFs, pair 2 by 90 and 14; pair 1 is the transpose of pair 0 and the bounds are symmetric. All 18 CNFs `s VERIFIED UNSAT`,
  the slowest after 1056 s. This does not use the 257 cases of `g8-m26-29`. `maxcheck.py`: PASS for both.
- **(24,26) at 83 edges: refuted**, so ex(24,26) <= 82 *given the 46 bounds of `assumes_24_26.csv`* (g8-b e4c293b). 3068 of 3080 degree pairs have LP certificates that need no SAT, checked with own lists (REPORT.md); the other 12 are
  closed here by 187 CNFs, all `s VERIFIED UNSAT`, the slowest after 861 s. `maxcheck.py` passes on all 12 (`maxcheck_24_26_83_log.txt`). This uses neither the 300 root types of the thread's ledger nor g8-e's col4.
  All 46 inputs are proved: 19 by own certificates of this audit, 27 through g8-chain's strict derivation (`../chain-referee/inputs_24_26_log.txt`).
- **(24,27) at 85 edges: refuted**, so ex(24,27) <= 84 *given (23,27) <= 82 and (24,26) <= 82* (g8-b f97d52f, `minimal_24_27.csv`). 501 of 505 degree pairs have LP certificates that need no SAT (REPORT.md); the other 4 are closed
  here by 4 + 7 + 3 + 15 CNFs. This uses neither the 28 root types of the thread's ledger nor g8-e's col4. In pair 3 (4x13,3x11 | 4x4,3x23) the split by columns stopped at one type (3:3.3 3:3.3 3:3.4 4:3.3.3, no answer
  after 2400 s, which proves nothing), so the split by rows is the one that counts there.
- **(23,27) at 83 and (23,28) at 85**: closed pairs 0, 1 of 5 and pair 5 of 7; stopped there, not needed.
Certificates of closed pairs: `max_*.json.gz`; CNF ledgers: `maxsat_*.csv` (fields: type; CNF hash; proof hash; proof bytes; verdict; seconds).
- **(25,30) at 94 edges** (g8-theory 4dbf45d, minimal inputs): the one pair that needs SAT there, rows 4x19,3x6, columns 4x4,3x26, is closed by columns with 41 LP certificates and 2 CNFs, both verified; `maxcheck.py` PASS. The thread's two root types are not used.
