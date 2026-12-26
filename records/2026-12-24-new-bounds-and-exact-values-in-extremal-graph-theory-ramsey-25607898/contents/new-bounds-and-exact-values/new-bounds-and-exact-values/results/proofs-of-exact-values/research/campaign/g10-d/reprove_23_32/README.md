# Second solve of the SAT parts of ex(23,32) <= 75

Source: `claude/exact-g10-a` commit 3f81211, `combo_23_32/`. Theory code and inputs: `claude/exact-g10-theory` f09e3b9 with `imp_23_32/`. Run on a machine that produced none of the source results.

| part | done | CNF hash equal | proof hash and size equal | `s VERIFIED UNSAT` | different | not done |
|---|---|---|---|---|---|---|
| root refutations | 840 of 840 | 840 | 840 | 840 | 0 | 0 |
| cubes that the source had run only once | 67 of 67 | 67 | 67 | 67 | 0 | 0 |

47 GB of proofs were streamed through sha256 into `cake_lpr`; none are stored. The other 52 of the 119 cubes were not run here: the source already has them from two machines.
`check119.py` and `check.py` of the source pass here (`check119.txt`, `check.txt`). The mathematical argument and the smaller cells it uses were not re-refereed in this run.
`reprove.py` does the runs; `roots.csv` and `cubes.csv` have one line per CNF.
