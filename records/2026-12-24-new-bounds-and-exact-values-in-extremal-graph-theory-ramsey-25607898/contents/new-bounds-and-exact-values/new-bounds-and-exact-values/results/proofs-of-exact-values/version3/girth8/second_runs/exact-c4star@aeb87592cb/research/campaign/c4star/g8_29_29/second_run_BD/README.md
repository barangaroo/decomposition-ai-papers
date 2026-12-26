# (29,29) at 101 edges, pair 7: second run of g10-a's split cases (types B and D) and of seven base CNFs

First run and proof: thread g10-a, 8158b949, `g10-a/g8_29_29/subv/pair7/`. Here on another machine.
`second_subv.py` derives each case again from the json (integer LP steps), builds the CNF, asserts its sha256 against json and ledger, and solves it with CaDiCaL `--lrat` and `cake_lpr`. The seven base CNFs (states k = 1 to 7, first solved by g10-a) are run with g10-a's `second_run.py`.
- `second_subv_*_334_344_344_4334.csv`: type B; `second_subv_*_344_344_344_4333.csv`: type D. Columns: case;cnf_sha;proof_sha;same proof hash;verdict;seconds.
- `second_29_29_101_7.csv`: base CNFs, columns side;type;state;cnf_sha;proof_sha;same proof hash;verdict;seconds.
- `check7_c4star.log`: `final7.py .. check` on this machine: PAIR PASS (base 52 steps, 13 + 13 cases, 44 LP steps).
The other 36 base CNFs were first solved here (34), by g10-a (k = 45) and by zar (k = 51); they are not repeated here.
