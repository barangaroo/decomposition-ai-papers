# (26,29) at 94 edges and (26,30) at 96 edges: LP side, case splits and assembly

State 23 Dec, 20:10 UTC. **Both cells are complete in `chain.py`: every degree pair has a proof.** (26,29) <= 93 rests on 55 bounds, all strictly proved. (26,30) <= 95 rests on 58, of which only (26,29) <= 93 was open.

| | (26,29) at 94 | (26,30) at 96 |
|---|---|---|
| data (g8-b `assembly/`, c5f2e6e) | `26_29/` | `26_30/` |
| degree pairs, own list of the audit's `lpcheck2.py` | 8547 | 4235 |
| valid star certificates | 8512 | 4210 |
| valid neighbourhood certificates without SAT | 27 | 20 |
| pairs closed with SAT root types | 3 (10 types) | 2 (74 types) |
| pairs left to case splits | 5 | 3 |
| bad certificates, certificates off the list | 0 | 0 |

- Root caps of (26,29): `capcheck.py`, all valid, each leans on earlier rows only. With the rows that the caps lean on, 11 rows are needed (`closure.py`), all in the ledger, all CNF hashes equal. g10-c has solved these 11 again with equal hashes (4cd746f). (26,30) uses no caps.
- The case splits are those of g8-e, `col4/PROOF4.md` and `PROOF5.md`. Which split fits which pair is decided by own code in `../../g8-chain/adapters.py` (`split_fits`), written from the statements of the two files.
  PROOF4: referee report `g8-e/col4/referee/REPORT_C.md`, no error found. PROOF5: outside review by the coordinator's readers (`coordinator-checks/review_PROOF45/`) and two referee reports, `g8-b/REFEREE_U.md` (036fba5) and `g8-e/col4/referee/REPORT_U.md` (7a093a6), both without an error; both leave the full `--check` of the ledgers open.
- (26,30): the three pairs are closed by 5335 + 1242 + 172 cases, all verified. The cell rests on (26,29) <= 93.
- (26,29): one pair is closed by 2272 cases (C split). The other four are closed by one U split: of its 21897 cases Lemma D0 leaves 4941; 13 patterns are closed by other roots (Lemmas D6, D7, D8), so other cases replace theirs. In all 7283 SAT steps are used, each in the tables of five machines as `s VERIFIED UNSAT`, no SAT row,
  no two different CNF hashes for a case. The adapter lists the cases again with g8-e's generators; it decides by own code which split fits which pair and which cases D0 and D8 remove. Hash check of 23 Dec, 20:15 UTC: 7272 of 7272 CNFs regenerated from the encoders with the recorded sha256; the 11 root types of the LP part are rebuilt by `audit.py` in every run.
- Lemmas read by me: D0, D6, D7, D8: correct. D6: its case list was checked by own brute force over all 8! renamings, 148 of 148 cases for the 11 slow patterns (`../maxroot-referee/ref_d6.py`). (25,28) <= 89, which D0 needs, is among the inputs and is proved without (26,29).
- Second runs: 1888 cases by me (`../second_U_26_29.csv`), the others by g8-b, g8-e, c4star, zar and the coordinator; the 74 root types of (26,30) by me (`resat_26_30_96.txt`), all equal.
- g8-b's `assemble.py`: three findings sent on 23 Dec (route C never accepted after a change of `runC.py`; SAT rows dropped before the merge; hash of an empty proof accepted), fixed by g8-b the same day. It is a cross-check only.
