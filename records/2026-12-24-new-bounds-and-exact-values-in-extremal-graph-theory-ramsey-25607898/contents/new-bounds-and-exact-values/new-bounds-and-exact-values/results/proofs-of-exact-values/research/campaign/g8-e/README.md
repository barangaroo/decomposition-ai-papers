# Thread g8-e: ex(m,n;{C4,C6}) for m = 17..19, n >= 21

See `certified.csv` for what is certified. A cell that is not listed there is not certified.

**Method.** `PROOF.md` reduces the eight target cells to three SAT roots, (17,25), (18,23) and (19,25), plus the aux root (19,22).
Columns become lines on m points. The CNF lives on the collinearity graph (m(m-1)/2 main variables), so the
columns need no labels and no column symmetry has to be broken. Each root is split by the line sizes through a point of maximum
collinearity degree. Columns of degree <= 1 are removed by an exchange argument, so the roots need no colmin bound.

**(18,23) is incomplete here: 1,110 of 1,116 cases, stopped by hand on 23 Dec.** The six missing cases are listed by `check.py`. None failed or
timed out; they were stopped because g8-theory had already proved ex(18,23)=63. So this thread does not prove (18,23) to (18,27), and it did
not start (19,25), (19,26). See g8-theory's ledger for those seven values.

**Inputs from other threads.** (17,25) needs none. (18,23) needs ex(17,18)<=52. (19,22) and (19,25) need ex(18,18)<=54,
ex(18,19)<=56 and ex(18,20)<=58. (19,25) also needs our (18,23). All of these external bounds belong to g8-d.
At commit a84fd89 all of them are certified there; we re-ran its `check.py` and regenerated its 301 CNF hashes.
`check.py` reads its `certified.csv` and lists a cell only when its inputs are there.

| file | content |
|---|---|
| `PROOF.md` | all lemmas, with the soundness proof of every encoder option |
| `encode_pts.py` | the encoder; production uses only `--gamma` and `--amin` |
| `run_cert.py`, `queue.sh` | driver: cadical --unsat --lrat -> hashed FIFO -> cake_lpr; resumable |
| `cases/*.csv` | one row per case: arguments, CNF and proof sha256, proof bytes, verdict, seconds |
| `check.py` | audit: cover completeness, CNF hashes, witnesses, inputs; writes `certified.csv`, `deps.csv` |
| `validate.py`, `validate2.py` | encoder tests: brute force on small cells, planted published witnesses |
| `referee/` | report and independent tests by a separate agent |

Reproduce: `python3 validate.py; python3 validate2.py; WK=4 bash queue.sh; python3 check.py --hashes all`.
The `proof_sha` of a case is the hash of the bytes sent to `cake_lpr`.
