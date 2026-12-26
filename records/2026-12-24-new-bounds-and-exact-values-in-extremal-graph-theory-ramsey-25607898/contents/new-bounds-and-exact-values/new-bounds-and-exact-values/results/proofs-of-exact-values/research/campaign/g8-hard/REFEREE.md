# Referee report: ex(23,32) <= 93 (implication) and the method

**Verdict.** The implication "bounds in `assumes_23_32.csv` => ex(23,32) <= 93" holds; no mathematical error found. The method is sound for the other
two cells as well, but (23,26) and (26,34) were unfinished when this was written and are **not** confirmed here.

## Checked by hand
- Deletion: a subtree with a rows and b columns meets at most (degree sum) - (a+b-1) edges, so requiring this to be >= req(a,b) is necessary. Types,
  stars and all `forbid`/`ge` clauses of `colpat` are instances of it (monotone in the column degree, so the least admissible degree is correct).
- Layout: rows at distance 2 and columns at distance 3 from the root are distinct by girth >= 8. All clauses through fixed rows are C4s or C6s.
- Symmetry: swapping adjacent outer rows of equal degree, siblings, or far columns keeps the fixed part. Column degrees are only counted, so column
  swaps are allowed. A string-maximal solution satisfies all lex constraints at once.
- LP: `cnt`, `lab`, `two` hold. `three`: a row and a column have at most one 3-path, and none if adjacent; each path is counted once, at its middle
  edge. Star `three`: for a column w of degree k, the k rows of w contribute k(k-1) and rows at distance 3 at most m-k, total m+k(k-2).
- LP step: with x_t >= 1 put x_t = 1 + x'_t; a certificate for the reduced right side forces the integer x_t = 0. Steps use only earlier kills.
- `bounds.py`: `core(m,n)` equals `assumes_*.csv` for all three cells, and the closure rebuilt from the csv alone gives the same req table except the
  entry (0,0), where `bounds.py` uses the target value itself. That entry is never used (setting it to 10^9 changes nothing). All hypotheses are strictly inside.

## Checked by machine (`referee_check.py`, standard library, no shared code)
- (23,32), e=94: 866 degree pairs, 866 certificates accepted (860 star, 6 neighbourhood), 31293 types/stars evaluated, 0 LP steps, 24 of 24 ledger
  types used, under 1 s. Without the deletion filter on types (`--weak`) 865 of 866 are rejected: the certificates do rely on that filter.
- All 24 ledger types: refuted again by CaDiCaL from a separately written CNF **without any deletion clause**, so these refutations need no
  hypothesis (0.3 to 57 s each). No LRAT proof was made for these 24 runs.
- Package CNFs: all 24 sha256 reproduced. 3 rows re-run with `--lrat` and `cake_lpr`: verified, proof sha256 and size equal to the ledger. The other 21
  LRAT proofs were not re-checked.
- Greedy reduction: the (23,32) check still passes with only 5 hypotheses: (6,11)<=20, (19,25)<=69, (21,26)<=76, (23,28)<=84, (23,31)<=92.
- Partial snapshots, not a confirmation: (23,26) 2284 certificates accepted, 943 LP steps, 21 pairs still missing (7 s); (26,34) 16403 accepted,
  13 missing (27 s). No certificate was rejected.
- Soundness tests on 182 known extremal graphs: 8713 LP constraints, 0 violations. Graphs brought to the symmetry-broken form and inserted in the CNFs as
  units: 382 of 382 cases (two random samples) satisfiable for the package encoder and for the referee encoder, (23,32), (23,26), (26,34) included.
- Mutations of copies: 19. `audit.py` caught 16 (two by an exception); it missed a changed `proof_sha` and two edits of `assumes_23_32.csv`.

## Gaps (none affects the (23,32) implication)
1. `audit.py` never reads `assumes_*.csv`; it takes the hypotheses from `exact_table.csv`. Weakening a line of the csv goes unnoticed. It should compare.
2. `audit.py` does not notice a changed `proof_sha`. The LRAT proofs are not kept, so that step rests on the ledger or on re-running.
3. `audit.py` uses the same model code as the search, so it cannot find modelling errors. `referee_check.py` closes this.
4. `README.md` cites `certified.csv`, which does not exist yet, and does not describe the star LP, which certifies almost all pairs.

## Run
`python3 referee_check.py m n e [--jobs 2]` must end with `REFEREE PASS (given the ledger)`.
`python3 referee_check.py m n e --sat --timeout 100 [--rows 0,1,..] [--cuts]` refutes the used ledger types again (`--cuts` adds deletion clauses).

# Second round: ex(23,26) <= 80 (implication), option `blk`

**Verdict.** The implication "bounds in `assumes_23_26.csv` => ex(23,26) <= 80" holds; no error found. This refers to `farkas_23_26_81.jsonl` with sha256
93011dd0... and `ad_23_26_81.csv` with sha256 39c01fa9.... It replaces the partial snapshot of (23,26) above; (26,34) is still not confirmed.

- **`blk`, by hand.** Exchanging two equal-degree rows of one root column with their children, or two root columns of equal type with all that hangs
  from them, preserves the fixed part, the row degrees and the number of columns of each degree (which column has which degree is not fixed). Blocks have
  equal length and A lies before B, so in the first outer row where they differ the first differing place of A decides the row-major comparison; this is
  the lex constraint used. A string that is largest under the group generated by old and new swaps satisfies all constraints together.
- **`blk`, by test.** Real extremal graphs in maximal form under all swaps, inserted as units: 302 of 302 cases satisfiable for the package encoder
  and for the referee encoder (over all encoder runs 2877 branch swaps were available and 2018 performed).
- `cyc`: no ledger row has it. All 614 ledger `cnf_sha` values are reproduced with `cyc` off (601 rows without option, 13 with `b`).
- **Certificates.** 2305 degree pairs, 2305 accepted (2263 star, 42 neighbourhood), 1251 LP steps, 439 different ledger types used of 593 (21 of the 614
  rows are repeats), 12 of them with `b`. LP steps: exact integers, only earlier kills used, none repeated, none on a type of the ledger. On copies: all 19 long step
  lists rejected when reversed, 23 of 23 rejected with a non-integer multiplier. Ledger types are looked up by pair, and the pair number is checked against R, C.
- **SAT.** All 439 used types were refuted again with the referee's own CNF (`--cuts --branch`, most with `--greatest`), at most 102 s each. Two (pair 10, col 4,
  `3:3.3 3:3.3 3:3.3 4:2.3.4` and `... 4:3.3.3`) timed out at 300 s in the least-string form and were refuted in 19 s and 42 s in the greatest-string form.
  These runs have no LRAT proof. 3 `b` rows re-run with `--lrat` and `cake_lpr`: verified, cnf and proof sha256 equal to the ledger. Other proofs not re-checked.
- **Hypotheses.** 6 of 43 suffice (greedy, not unique): (18,23)<=63, (19,25)<=69, (21,26)<=76, (22,23)<=72, (22,24)<=74, (22,25)<=76. This includes the CNFs: they read
  only req(s,1) for a row root and req(1,s) for a column root, s <= 3. Of the 439 used CNFs, req(1,1) [from (22,25)] changes 419, req(3,1) [(20,25)] 255 of 266,
  req(1,2) [(22,24)] and req(1,3) [(22,23)] 162 of 173 each, req(2,1) [(21,25)] none. 20 CNFs contain no effect of any hypothesis. With the 6 bounds every used CNF is unchanged.
- **`audit.py`** passes and now compares `assumes_*.csv` with `bounds.core`: weakening, strengthening, deleting or adding a line, or changing the table, all stop it
  (6 of 6). Erasing a `b` flag gives AUDIT FAIL. Gap 1 above is closed. Gap 2 (`proof_sha` not checked, proofs not kept) remains.
- `certified.csv` says 521 SAT steps are used for (23,26); the current files use 439 (`audit.py` and `referee_check.py` agree). Correct the number.

# Third round: option `k` (class caps)

**Verdict.** The class caps are sound: the certificates prove them, and every clause of `rooted.classcaps` follows from them. No error found. This is about
the method; (26,34), (29,32) and (26,29) were unfinished when this was written and are **not** confirmed.

- **Certificates, by hand.** With type counts N >= 0 and slacks >= 0, y.A_v >= mu on the class and >= 0 on all other columns gives mu*|class| <= y.h < mu(M+1), so
  |class| <= M. All arithmetic is in integers. The LP used is the one without any removed type, so nothing is circular. The caps depend on the hypotheses through
  the deletion filter on types. `caps.check` tests every column, slacks included, the total, and that all keys exist; it does not need M to be optimal.
- **Clauses, by hand.** The counters are forced upwards only, which is enough for "at most". A column of unknown degree is in the class (g, T) only if it is not of degree >= g+1 and has
  the required number of rows of each degree; |T| = g, so these conditions are exact. A child column already has its inner row, which is subtracted (and the class is
  excluded if that row's degree is not in T). The root and the root columns have fixed classes and are counted in `base`. Leaving out inner rows only weakens the
  constraint. For a column root `caps.oriented` exchanges the sides. Caps are invariant under relabelling, so they fit the lex and `blk` constraints.
- **Certificates, by machine (own code).** All accepted: 185 for (26,34), 69 for (29,32), 188 for (26,29). On 120 random changes of a certificate entry `caps.check` and
  `referee_check.py` agree every time (77 changed ones are still valid certificates).
- **Real graphs.** For 154 known extremal graphs (maximal degree <= 5; all three target shapes included) `caps.compute` gives 1876 caps; none is violated, 597 are attained.
  With caps and `blk`, 314 of 314 graphs in maximal form satisfy the package CNF, and also the referee CNF in both orders (row and column roots). When an attained cap is lowered by one,
  70 of 70 referee CNFs and 47 of 70 package CNFs become unsatisfiable (the package does not count inner rows), so the test does exercise the caps.
- **`audit.py`** on copies (pairs 15, 16; `chk` called directly). Rejected: M-1, a changed `cnt` entry, mu doubled, side flipped, class replaced, caps of another pair, caps
  missing (all by the certificate check or an exception); M+1, order of all caps reversed, one cap removed, flag `k` erased (by the CNF hash). Accepted, correctly:
  one changed entry that leaves a valid certificate, and an exchange of the first two caps that leaves the CNF unchanged.
- **SAT without caps.** 8 `k` rows of (26,34) (three of pair 15, one of pair 16, four of pair 18) refuted by the referee CNF without caps, 1.6 to 97 s, no timeout. All 45
  `cnf_sha` values in the ledger at that time are reproduced (27 with `k`); 2 `k` rows re-run with `--lrat` and `cake_lpr` give the ledger's proof sha256.
- `referee_check.py` now checks `caps_*.jsonl` itself, ignores ledger rows with `k` whose pair has no accepted caps, and has `--caps` for `--sat`.

Small gaps in `audit.py`, none affecting a result so far:
1. The cap check is an `assert`, so `python3 -O` would skip it (as it would the comparison with `assumes_*.csv`). Use an explicit test.
2. With `G8BOUNDS` set, the comparison with `assumes_*.csv` is skipped, and from 12 hypotheses on only their number is printed. The output should always name the file and list them.

Also seen during this round: `nbhd_lp.py` and `star_lp.py` now keep the row `cnt` of a degree class that has no type left. It reads 0 = (number of such vertices), which is true, so
this only strengthens the LP; `referee_check.py` accepts such a multiplier too. `audit.py 23 32 94` still passes with that change.

# Fourth round: option `r` (root caps)

**Verdict.** Root caps are sound, and the recursive check in `audit.verify_rows` closes the hole that the outside auditor found: no forged ledger that would matter was accepted.
(26,34), (29,32) and (26,29) were unfinished at this time (3 open degree pairs for (26,34)) and are **not** confirmed.

- **Lemma, by hand.** If a vertex of the root type exists, the other vertices have type counts x >= 0 with A x = h - A_root, and x = 0 on types already refuted for this pair. So
  mu*(class size without the root) <= y.h' < mu(M'+1) and the class has at most M' + [root in class] vertices. The root type is never treated as absent. The caps are
  invariant under relabellings that fix the root, so they fit the symmetry breaking.
- **No circle.** A row at position i uses a record with `upto` <= i, and that record leans only on rows at positions < `upto`. Positions strictly decrease.
- **Several rows or records of one type.** `audit.py` takes the first verified row and the last record. This cannot accept anything wrong: order, certificate, and CNF hash are all tested for the
  combination it takes. It can reject a correct ledger (first row `br`, later repeated with a new record). No type is repeated in the snapshots of the three cells.
- **`referee_check.py`** has its own check of root caps and follows the chain; it tries every verified row and every record of a type, and rejects options other than b, k, r. `--sha`
  recomputes `cnf_sha` of all rows followed (with the package encoder); without it the output says NOT CHECKED. `--ledger` follows every verified row, also of open pairs.
  With `--ledger --sha`: (26,34) 188 of 188 types justified (94 lean on earlier rows), (29,32) 11 of 11, (26,29) 51 of 51 (30 lean on earlier rows). The field `needs` is right in all 66
  records that have it. (23,32) and (23,26) pass with `--sha` (24 and 439 rows).
- **Forged ledgers.** 27 variants of a real chain of depth 2 (pair 9 of (26,34)). Made-up hashes, wrong pair, hash of another pair, wrong order, `upto` changed, record missing, `needs` forged or
  incomplete, cap lowered, verdict changed: all rejected by `audit.verify_rows` and by `referee_check.py --sha`. Without `--sha` the referee accepts made-up hashes, as it says. Accepted
  by both, correctly: correct `needs`, a forged duplicate after the good row, options written `rb`. `test_audit.py 26 34 105` passes.
- **Real graphs.** 136 known extremal graphs (degrees <= 5, the target shapes (26,34), (23,26), (23,32) included), root caps for the actual root with dead = []: 3633 caps, none violated, 1224 attained;
  278 of 278 insertions in maximal form satisfiable for the package CNF and for the referee CNF in both orders.
- **SAT without caps**, 8 `br` rows, limit 200 s: 5 refuted (four of (26,34), 1.7 to 101 s; the one of (29,32) in 12 s). **3 timed out**: (26,34) pair 9 `3:3.4 3:3.4 3:3.5 3:3.5 3:3.5`,
  pair 10 `2:5 3:3.4 3:3.4 3:3.4 3:4.4`, pair 19 `3:3.3 3:3.4 3:3.5 3:4.4 3:4.5`. With the root caps added by the referee's own encoder these three are refuted in 0.3, 2.3 and 14 s.
  A first run of the pair 9 row ended without a result after 139 s for an unknown reason; the repeat reached the 200 s limit. No LRAT proof was re-checked in this round.

Small gaps:
1. `audit.py` ignores unknown option letters (`brq` is accepted) and still accepts `c`, which no referee has checked beyond "not used". Harmless for `brq`, since the hash is
   tested against the CNF actually rebuilt, but it should allow only b, k, r.
2. `audit.py` should try all records of a type, or store the ledger position, so that a repeated type cannot cause a false failure.
3. `proof_sha` is still not checked and the proofs are not kept.
