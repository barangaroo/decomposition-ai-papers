# Assembly of (26,29) at 94 edges and (26,30) at 96 edges

**Neither cell is proved yet.** This folder lets both be checked in one command each, once the last cases are in:

    ZAR=<g8-hard at claude/exact-zar 516ea7f> COL4=<research/campaign/g8-e/col4 of claude/exact-g8-e> python3 assemble.py 26 29 94 26_29 routes_26_29.json --jobs 4
    ZAR=... COL4=... python3 assemble.py 26 30 96 26_30 routes_26_30.json --jobs 4

- `assemble.py`: enumerates all degree pairs, re-checks every LP certificate and root-type CNF hash with zar's `audit.py` code, and accepts a remaining pair only if a complete case split of g8-e
  covers it (that the split's statement fits the pair is tested here; that all cases are there and every CNF regenerates is tested by g8-e's own `--check`). It writes `coverage_*.csv` with one route per pair.
  Tested (`test_assemble.py`): 14 fit/no-fit examples, and six damaged copies of a complete split, all rejected. Second reader: g8-d, whose three findings
  (new last line of `runC.py --check`, rows with verdict SAT, hash of an empty file) are fixed.
- `26_29/`: zar's certificates for 8539 pairs (516ea7f), and pairs 4, 5, 6 closed here (30 further root types). `26_30/`: g8-e's `lp_26_30/` files, copied.
- State, 15:36 UTC: (26,29): 8547 pairs, 5 open, one with all 2272 cases verified, four waiting for the 21897-case run. (26,30): 4235 pairs, 3 open, two with all cases verified, one waiting for a 965-case run.
- (26,30) <= 95 needs (26,29) <= 93: with 94 instead, 16 pairs survive the LP step instead of 5.
- The case splits rest on `PROOF4.md` and `PROOF5.md` of g8-e. Both are refereed with no error found: PROOF4 in g8-e's `referee/REPORT_C.md`, PROOF5 in `../REFEREE_U.md` and g8-e's `referee/REPORT_U.md`.
- **Fewer cases (g8-e, PROOF5, Lemma D0).** No row of degree 3 lies on the size-2 column: deleting the column and such a row removes 4 edges and leaves 90 on (25,28), but ex(25,28) <= 89. So after deleting the column
  no row has degree 2, and the cases with a 2 in the root degrees are not needed: 4941 of 21897 remain. `assemble.py` checks the inequality with the input bounds and regenerates the CNF of each needed case (`"only": "no2"` in
  the routes file). `fact2_lp.py PAIR` is a second, independent proof of the same fact (integer Farkas steps `26_29/fact2_*`, with cake_lpr rows of `ad_26_29_94.csv`); the assembly does not need it. Set LEDGERS to a folder with the ledgers of zar, the coordinator and c4star. This part is not refereed.
- **Option `--runs`**: counts, per needed case, the ledgers (one per machine) with a verified row and the same CNF hash, and lists the cases with only one in `$WORK/runs_<cell>.txt`.

## Partial data (no claims)
- `26_29/ad_26_29_94.csv` also holds the root types refuted for the open pairs 0-3 and 7, which the final certificates do not use.
- `partial/ad_26_30_96_pair2.csv`: root types refuted for (26,30) rows 5x2,4x14,3x10 (53 rows: 43 from g8-e, 10 made here). The pair was **not** closed this way: two degree-5 row types are left.
- `partial/relive_26_30_pair2.py` (exact LP steps), `rounds_26_29.sh` (driver), `run_rooted_*.diff` (changes to zar's run_rooted.py: checker heap from CAKEHEAP, message on failure; CNFs unchanged), logs.
- `run_U_26_29_b.csv`: complete ledger of this machine for the coarse split of (26,29): first runs and second runs. It replaces the former `run_U_26_29_b_partial.csv.gz`.

## Status of (26,29)@94, 23 Dec 2026
`26_29/ASSEMBLY_26_29.txt`: ASSEMBLY PASS, no open pair. So ex(26,29) <= 93, given the 55 input bounds of `26_29/assumes_26_29.csv` (their own proofs are not checked here) and the recorded cake_lpr verdicts (CNFs regenerated, proofs not re-run by this command).
Every coarse case that is needed has two or more machines with equal CNF hash (see `--runs` in the output). According to the coordinator the audit has read Lemmas D6, D7 and this program (a2496ad6) without finding a gap; D8 was read by the coordinator.

## Status of (26,30)@96, 23 Dec 2026
`26_30/ASSEMBLY_26_30.txt`: ASSEMBLY PASS, no open pair. So ex(26,30) <= 95, given the 58 input bounds of `26_30/assumes_26_30.csv`, which include ex(26,29) <= 93 (status above). The three open pairs use g8-e's C tables; label U is not needed.
Every solver row has two machines with equal CNF hash (C tables: counted in the output; the 74 root types of pairs 0 and 1: g8-d 31e58baf).
