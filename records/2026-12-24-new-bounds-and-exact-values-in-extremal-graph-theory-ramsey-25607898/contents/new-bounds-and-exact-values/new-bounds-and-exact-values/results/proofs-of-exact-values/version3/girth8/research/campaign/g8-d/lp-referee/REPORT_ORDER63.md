# Last cells of the table and cells of 62 and 63 vertices, LP certificates of g8-theory (`order63/`) and the audit thread

Each checked by me with the audit's `lpcheck2.py` (own degree pairs, own types, own LP rows, exact integers) on the listed inputs, bounds outside the cell left out.
| cell | data | degree pairs | star | neighbourhood | SAT types | result |
|---|---|---|---|---|---|---|
| (30,30) <= 105 | `lp3030/` | 53361 | 53360 | 1 | 8 | PASS |
| (31,31) <= 110 | `lp3131/` | 148225 | 148225 | 0 | 0 | PASS |
| (27,35) <= 110 | `lp_counting/` | 33 | 33 | 0 | 0 | PASS |
| (28,34) <= 110 | audit `theorem63/lp_28_34/` | 30 | 30 | 0 | 0 | PASS |
| (27,36) <= 112 | `lp_counting/` | 49 | 49 | 0 | 0 | PASS |
| (28,35) <= 112 | `lp_counting/` | 43384 | 43384 | 0 | 0 | PASS |
| (29,34) <= 112 | `lp/`, list without (29,29) | 79968 | 79965 | 3 | 0 | PASS |
| (30,33) <= 112 | `lp3033/` | 169425 | 169424 | 1 | 2 | PASS; both SAT types solved again here, equal (`resat_30_33_113.txt`) |
| (31,32) <= 112 | `lp3132/` | 186219 | 186205 | 13 | 0 | PASS; the last pair, rows 3x11,4x20, columns 3x15,4x17, by c4star with live types: 59 LP steps, 37 CNFs, replayed in `chain.py` with g10-c's `livegen.py`, all CNF hashes regenerated; second run of the 37 by the audit thread |

No bad certificate, none missing, none off the list. The 8 SAT types of (30,30) solved again by me: 8 of 8 CNF hash, proof hash and size equal, all verified (`resat_30_30_106.txt`).
The cells count in `chain.py` only when their inputs are proved. (31,31): the list of `lp3131/inputs.csv` uses (29,29) <= 101 and (30,30) <= 105.
