# ex(14,18)=46 and ex(14,19)=48 (girth >= 8), second proof

Made with the g8-b tools, unchanged: `../g8-b/run_types.py` and `../g8-b/encode_type.py`. It shares no code with the g8-a thread,
which proved ex(14,17) <= 44 first with a rooted encoding (branch claude/exact-g8-a).

| step | bound | proof |
|---|---|---|
| (14,15) | <= 42 | row deletion from the certified (13,15) <= 39: 43 edges have a row of degree <= 3 |
| (14,16) | <= 43 | `run_types.py 14 16 44 2`: 77 column types, all `s VERIFIED UNSAT` (`types_14_16_44.csv`) |
| (14,17) | <= 44 | `run_types.py 14 17 45 2`: 56 column types, all `s VERIFIED UNSAT` (`types_14_17_45.csv`) |
| **(14,18)** | **<= 46** | column deletion: 47 edges have a column of degree <= 2, leaving >= 45 on (14,17) |
| **(14,19)** | **<= 48** | column deletion: 49 edges have a column of degree <= 2, leaving >= 47 on (14,18) |

The minimum column degree 2 is 44-42 and 45-43. The number of types was recounted with a separate partition count. The graphs reaching 46 and 48 are
in `../../results/bipartite-girth8-rect/certs/` and were re-checked (sides, edges, girth). As in g8-b, the encoder and the split into
types are proved on paper, not by `cake_lpr`.

Consequence of g8-b's (15,21) <= 53, also by column deletion: **ex(15,22) <= 55** (56 edges leave >= 54) and **ex(15,23) <= 57**
(58 edges leave >= 56). Graphs reaching both values are in the same directory.

Third proof, 23 Dec: the audit thread (branch claude/exact-audit) refuted (13,16) at 41 and (14,17) at 45 with its own encoder and its own
smaller bounds, all `s VERIFIED UNSAT`, without reading g8-a's code. It reported this by message; its ledger file is not merged here yet.
