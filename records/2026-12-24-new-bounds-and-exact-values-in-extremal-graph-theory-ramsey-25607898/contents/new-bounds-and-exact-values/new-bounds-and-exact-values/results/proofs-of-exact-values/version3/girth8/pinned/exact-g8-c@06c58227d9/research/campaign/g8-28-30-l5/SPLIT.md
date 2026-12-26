# Splitting a row root type by column degrees (line 5 of (28,30)@101)

**Not refereed yet.** Setting: rows {3:11, 4:17}, columns {3:19, 4:11}, girth >= 8. Inputs are those of `rooted.types` and of the LP: table values of smaller cells, among them the open (26,29) <= 93
and (27,27) <= 91.

**S1 (vectors).** Let the root be a row of degree D with root type ty. Its columns, the inner rows and their child columns are all distinct (girth >= 8). For each inner row let c be the number
of degree-4 columns among its d-1 child columns, and f the number among the columns outside the tree. Then sum c + f = 11 - (degree-4 root columns). The vector (c,..;f) fixes the degree of every column up to
names. `splitlp.vectors` lists all vectors. Root columns with equal (k; row degrees) may be renamed, so their entries are taken in sorted order; inner rows of equal degree on one
root column likewise.

**S2 (LP pruning).** For a root column j, the vector gives its full root type: its degree k, and for each of its rows the degrees of the row's other columns (the root's are given by ty). So the graph has at least that many columns of
each such type, one row of type ty, and at least the counted number of rows with (degree d, own column degrees o). The neighbourhood LP of `nbhd_lp.py` with these lower bounds, and with every type
already proved absent set to 0, must have an integer solution. `splitlp.certificate` gives integer multipliers (y,w), w >= 0; `check` verifies in integers that they contradict this: with v = lo + u and 0 <= u <= U,
y.(h - A lo) + w.(x - G lo) <= (yA + wG).u <= sum of max(0, (yA + wG)_i) U_i. U is 30 for a count and the largest cap for a slack.

**S3 (the CNF of a vector, `enc_full.py`).** All row and column degrees are now fixed. Mode 'p' is `../g8-hard2/encode_block.py`, transposed: points are columns, blocks are rows, the root block is the root row, and the
full degree cube is the vector. S1-S5, S7 and C6 of that README apply; its other cuts are off. Three deletion cuts are added; each says that a small tree would meet fewer ones than the bounds require
(`cuts_ok` checks the numbers). A tree with a rows and b columns and no further edge between its vertices meets (degree sum) - (a+b-1) ones, and trees this small in a graph of girth >= 8 have no further edge:
an extra edge in a tree of 7 vertices with 4 rows and 3 columns would close a cycle of length <= 6. The largest cut uses the tree: a row w, three of its columns, and one degree-3 row on each.
Mode 'r' is `rooted.py` with the column degrees fixed. Siblings and far columns are lex ordered only inside a degree class, and branches are swapped only if their column degrees agree, so every swap still preserves the
prescribed data and the largest-string argument of `rooted.py` applies. `extra()` adds: sum over rows q sharing a column with row y of (deg q - 1) <= n - deg y, for outer and inner rows y, and for a column z:
sum over rows y on z and columns w != z on y of (deg w - 1) <= m - deg z. Both hold because the counted vertices are distinct (girth >= 8).

**S4 (order).** `split_log.jsonl` lists the types proved absent in order: by `ad_` rows (one CNF per type), by LP, or by split. Each proof uses only types that come earlier. When the LP with all of them set to 0 is infeasible, or a class of
rows has no type left, the pair is refuted.

`run_split.py`: driver; it writes to `live/` (ignored), and snapshots of its two files are committed here. `split_leaves.csv`: one verified row per vector. `validate_split.py`: tests of `rooted_full.py`.

**S5 (live types, mode 'l').** Every row and column of the graph has a root type in the list of `rooted.types`, and none of the types already proved absent. Mode 'l' adds this for all rows and columns. The CNF uses a coarser form: a type is
replaced by its multiset of (degree of the neighbour, number of degree-3 rows on it) for a row, and of (degree, number of degree-4 columns on it) for a column. Every live type satisfies its own coarse form, so no graph is lost.
The column `after` of `split_leaves.csv` says that the types of the first `after` lines of `split_log.jsonl` were taken as absent. The type being split is never among them, so the order in S4 is respected.
