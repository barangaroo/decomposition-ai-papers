# (26,29) <= 93, cell 26,8,92,3,1: c4star's part of the case split

In progress, NOT a proof. Encoder and case list: claude/exact-g8-e 7a093a6, `g8-e/col4` (unchanged). Driver: `passC_c4star.py` = the coordinator's `passC.py` with order C[1::2] from the end and one more ledger to skip.
Before the start six cases of the ledgers of g8-e and g8-b were repeated: CNF and proof hashes equal in all six.
`run_U_26_29_c4star.csv` lists every case tried here; only rows with `s VERIFIED UNSAT` count. A time limit (300 s) refutes nothing.

**New order (18:35 UTC).** g8-e (5834a88): the LP allows the size-2 column only with rows of degree 4 or 5. After its deletion every row then has degree >= 3 (Lemma D1), so a case with a 2 in the root degrees (last field of the name) is void. 4,941 of the 21,897 cases remain (counted again here).
No LP is needed: if a row of degree 3 were on the size-2 column, deleting both would leave a girth-8 graph of type (25,28) with 94-3-2+1 = 90 edges, but ex(25,28) <= 89 (cited from the campaign, not proved here). Mode `no2` of the driver: sorted names with index % 5 == 3 first, then the other classes. Rows of the ledger with a 2 come from the time before; they are true but no longer needed.
**Second run.** Mode `again`: the cases of the 4,941 verified in exactly one pushed ledger other than this one are repeated (index % 5 == 4 first), and both hashes are compared with that ledger; a difference would be printed as HASH DIFFERS.
Slow cases with root degrees 3333 that timed out here were stopped: g8-e replaces their patterns by cases with another root (Lemma D6 in its PROOF5.md, `runW.py`).
