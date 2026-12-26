# Second proof of the three SAT steps of g8-d, run by the coordinator

Degree-pair method of thread g8-b (`pairs.py`, `encode_loc.py --rows`, commit bfa9970): fix the column degrees and the row degrees, and drop
pairs that break the distance-3 count or the multi-deletion bound. Every remaining pair is `s VERIFIED UNSAT`.

| cell | edges ruled out | min degrees (columns, rows) | pairs |
|---|---|---|---|
| (16,16) | 48 | 2, 2 | 4 |
| (17,18) | 53 | 2, 2 | 16 |
| (20,20) | 63 | 3, 3 | 1 |

Inputs: g8-a's certified table (m <= 14), g8-b's rows with m = 15, and what one min-degree deletion or Lemma M of `../README.md` gives from
them and from the cells already proved in this order. No bound of the first proof is used as an input.
The filters and the encoder are a different route from the 295-type proof, but both use the same base encoder `encode_type.py`.
