# g10-e: (22,27)=66, (22,29)=69, (23,26)=66 (bipartite, girth >= 10)

**(22,27)=66 and (22,29)=69 are certified and refereed; (23,26) is not yet.** `scan/` holds conditional results only (`scan/SCAN.md`). Only rows in `bounds.csv` (auxiliary upper
bounds, not claimed exact values) and `certified.csv` (targets, once it exists) have been accepted by `cake_lpr`.

Plan: (22,23)<=61 -> (22,24)<=62 -> (22,25)<=63 -> (22,26)<=65 -> (22,27)<=66 -> (22,28)<=68 -> (22,29)<=69, and
(22,25), (22,26) -> (23,25)<=65 -> (23,26)<=66. This chain uses no m=21 target of another thread. `queue.sh` runs it.

- `SOUNDNESS.md`: proofs for the encoder. Refereed: sections 1-5 (`referee/REPORT.md`), and section 6 in round 2. The ball-counting identity is from thread g10-c.
- `enc2.py` encoder, `cert.py` single CNF, `cube2.py` profiles and cubes, `chain.py` scheduling, `ledger.py` citable bounds.
- `validate2.py`: tests on witnesses and small cells.
- `bounds.csv`, `deps.csv`, `cubes.csv`: verified bounds, what each cites, every leaf.
- `audit.py`: rebuilds every CNF hash from `deps.csv` and checks citations and their order. `referee/REPORT.md`: referee report.
- `multi.py`, `g10c/`: optional cross-check with g10-c's encoder. No bound rests on it.
- `leaf_cache.csv` (not in git): local work cache by CNF sha256. Verified leaves end up in `cubes.csv`.
