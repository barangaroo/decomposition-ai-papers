# Referee report: g8-b's ex(23,27) <= 82 and ex(23,28) <= 84 (`g8-b/lp/certified_mixed.csv`, f97d52f)

**Verdict: PASS for both, as implications. One SAT step of (23,27) still has only one run: see "Open".** (24,27) <= 84 is not judged, since it rests on g8-e's `col4` encoder, which has no referee yet.

Inputs, assumed here:
- (23,27): (19,25)<=69, (21,26)<=76, (22,24)<=74, (22,25)<=76, (22,26)<=78, (23,26)<=80
- (23,28): (19,25)<=69, (21,26)<=76, (22,26)<=78, (23,27)<=82

| check | (23,27) @83 | (23,28) @85 |
|---|---|---|
| degree pairs, listed by zar's reviewed code and by the audit thread's `lpcheck2.py` | 622 | 528 |
| LP certificates valid, both programs | 618 of 618 | 523 of 523 |
| root types left to SAT (audit's own type lists) | 3, all in the ledger | 19: 18 in the ledger and the g8-e lemma |
| ledger root types solved again here (`resat.py`), CNF and proof hash equal, `cake_lpr` | 11 of 11 | 20 of 20 |
| degree pairs without a certificate | 4 | 5 |
| of these, pair CNFs made and solved again here, both hashes equal, `cake_lpr` | 3 of 3 | 5 of 5 |
| plain CNF made by g8-d (rows 4x14,3x9, columns 4x2,3x25) | 1, see below | - |

**Assembly.** I did not use `coverage.py` or `coverage_*.csv`. `adapters.mixed` in `../../g8-chain/` finds a route for every degree pair from the raw records and gets the same split.
`selftest_mixed.py` damages the (23,28) records in 17 ways.

**The g8-e lemma in (23,28)** is the root type "size-4 column, all four rows of degree 3" of the pair 4x16,3x7 | 4x1,3x27. This is exactly the statement of `g8-e/r23_28/PROOF.md`: with one column of size 4 all other columns
through its rows have size 3. It has a separate referee report there, with a second, unrelated encoder. I read the statement and checked that it matches, and did not repeat the proofs.

**Open.** The plain CNF for rows 4x14,3x9 was solved by me (1514 s, `s VERIFIED UNSAT`, `../../g8-chain/pairs/hard_23_27_83.csv`) and taken over by g8-b. Nobody has repeated it on another machine.

**Extra.** Rows 4x17,3x5,2x1 with columns 4x1,3x27 (g8-b: 10 root types) also has a plain CNF proof made here (2546 s, `pairs/hard_23_28_85.csv`), by another encoder.

The LP code is zar's at 88d2be5 for one check and the audit thread's own program for the other. I ran both, and wrote neither.

# Review of `coverage.py` (g8-b, f97d52f)

**Verdict: no way found for a wrong lemma entry to give COVERAGE PASS. One gap in the ledger check (blank proof hashes), which does not affect the present files.** Read line by line and attacked with `cov_attack.py`: 12 of 12 changes to the lemma files end without PASS.

**Lemma root types (`lemma_types_*.csv`).** The script builds the CNF of the named type for the pair with the given index and enters its hash as if it were a ledger row. `audit.chk` then builds the CNF again from the rows and columns
*in the certificate*, and compares. So the entry counts only if
- pair: both degree sequences give the same CNF. A wrong index fails (tried);
- side, root degree and type: the key (side, D, type) must equal the name that `audit.chk` gives the type, as a string. Wrong side, misspelt side, wrong degree, another type or a missing leaf all fail (tried).
  An entry that is also in the ledger stops the script (tried).

**Lemma pairs (`lemma_pairs_*.csv`).** The key is the pair of strings (rows, columns) in the order of `nm`, largest degree first. Exchanged sides, another pair, or the same degrees in another order leave the pair OPEN (tried). It is used only if no LP certificate covers the pair.

**What it trusts, as its docstring says:** the lemma itself. Whether g8-e proved exactly this statement is not checked by the script. I compared by hand: r23_28 is `col,4,3:3.3 3:3.3 3:3.3 3:3.3` of rows 4x16,3x7, columns 4x1,3x27; col4's run is for rows 4x13,3x11
and four columns of size 4, which with 27 columns and 85 edges means 4x4,3x23. `adapters.mixed` checks in addition that g8-e's own case list is complete and verified.

**Findings**
1. *Gap.* A ledger row without proof hash is accepted: with the proof hash and size blanked in one pair CNF and one root type the script still says COVERAGE PASS. The CNF hash and the verdict are checked. All rows of the present files have a proof hash.
   My `adapters.mixed` had the same gap for root types. It is closed, with two new tests in `selftest_mixed.py`.
2. *Minor.* The output gives the number of input bounds, not the bounds, and does not say if `G8BOUNDS` was set. Without it the bounds of `exact_table.csv` are used. For (23,28) that run ends in COVERAGE INCOMPLETE, so nothing false comes out, but the inputs should be printed.
3. *Minor.* The label "incl. lemma" is set for a pair that has a lemma entry, whether or not the certificate uses it.
4. *Minor.* The first verified row of a pair is taken. If its hash is wrong, a later correct row is not tried. This can only make it stricter.
Transposed ledgers (`pairs_n_m_e.csv`): the exchange of D and R was checked by reading. No present cell uses one.
