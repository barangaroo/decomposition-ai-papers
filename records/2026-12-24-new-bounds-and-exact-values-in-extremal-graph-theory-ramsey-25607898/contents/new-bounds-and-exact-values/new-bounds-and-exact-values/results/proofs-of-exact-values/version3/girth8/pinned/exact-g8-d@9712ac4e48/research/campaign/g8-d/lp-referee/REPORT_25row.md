# Referee report: g8-theory's 25 row (`g8-theory/lp/`, 1fd72d2, a532391, 9e775f3)

**Verdict: PASS as implications**, each from its reduced input list `minimal_25_n.csv`.

| cell | inputs | degree pairs | certificates valid (`lpcheck2.py`) | SAT types used |
|---|---|---|---|---|
| (25,28) <= 89 | (24,27)<=84, (25,25)<=83 | 1936 | 1936 | 0 |
| (25,29) <= 91 | (23,28)<=84, (24,27)<=84, (24,29)<=89, (25,28)<=89 | 2079 | 2079 | 0 |
| (25,30) <= 93 | (19,25)<=69, (23,28)<=84, (24,27)<=84, (24,30)<=91, (25,29)<=91 | 2450 | 2450 | 2, both in the ledger |
| (25,32) <= 98 | (6,11)<=20, (21,26)<=76, (24,30)<=91, (24,32)<=96, (25,30)<=93 | 2526 | 2526 | 0 |
| (25,33) <= 100 | (6,11)<=20, (21,26)<=76, (23,32)<=93, (24,30)<=91, (24,33)<=98, (25,32)<=98 | 2276 | 2276 | 0 |

`lpcheck2.py` is the audit thread's own program (own inequalities, own type lists, own list of degree pairs), run by me. zar's reviewed `audit.chk` (88d2be5) accepts the same certificates and leaves no pair open (`adapters.mixed` in `../../g8-chain/`).
SAT rows of (25,30) solved again with `resat.py`: 4 of 4, CNF and proof hashes equal, `cake_lpr` (2 are used). All five wait for (24,27) <= 84. I wrote neither checker.
