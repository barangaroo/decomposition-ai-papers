# Referee report: g8-b's ex(25,25) <= 83 and ex(25,29) <= 91 (`g8-b/lp/`, data as at e980543)

**Verdict: PASS for both, as implications.** The inputs are assumptions here:
- (25,25): ex(22,23) <= 72, ex(22,24) <= 74, ex(23,25) <= 78
- (25,29): ex(23,28) <= 84, ex(24,27) <= 84, ex(24,29) <= 89, ex(25,28) <= 89

g8-b made the certificates with zar's programs. I used zar's code at 88d2be5 (copied in `../../g8-d-hard/`), so the checks in the first two rows are not my own code. The independent
check of the LP side is the audit thread's: `claude/exact-audit`, `research/campaign/audit/lp-referee/REPORT.md`, own inequalities, own type lists and own integer checker, PASS for both cells on files with the same hashes.

| check | (25,25) @84 | (25,29) @92 |
|---|---|---|
| `audit.py` | AUDIT PASS, 900 degree pairs | AUDIT PASS, 2079 degree pairs |
| `referee_check.py` (shares no code with the prover) | REFEREE PASS | REFEREE PASS |
| SAT steps used | 7 | 0 |
| SAT steps repeated here with `resat.py`: CNF hash equal, solved again, `cake_lpr` | 7 of 7 `s VERIFIED UNSAT` (`resat_25_25_84.log`) | - |

**A second encoder on the seven types** (`referee_check.py 25 25 84 --sat --timeout 600`; bare solver answers, no proof checked, so only a consistency test and not part of the verdict):
five of the seven types UNSAT (5 to 47 s), two with no answer within 600 s. A timeout shows nothing either way. Those two are among the seven that
`resat.py` refuted with a verified proof.

sha256, first 12 digits (inputs, pairfar, farkas, ad): (25,25) 70685d3f94df 2c736fe725f9 b838ea532b1f 9ef07bb1ef65.

(25,29): d88ce0696506 181e696bf53f be03ee93e6ff (inputs, pairfar, ad; farkas is empty). Of its inputs, (23,28) <= 84 and (24,27) <= 84 are not proved yet, so ex(25,29) <= 91 is still conditional.
