# (29,29) at 101 edges, degree pair 7 (rows and columns 3x15, 4x14): closed
**Implication** from the bounds in `b/minimal_29_29.csv`; that file assumes (26,29) <= 93 and (28,29) <= 98.

Check, from this folder: `python3 final7.py AUDDIR b 29 29 101 7 check` (about 3 minutes; AUDDIR = the audit's lp-referee folder at 89c5fd8f, with research/f42-work/bin in that checkout). Result: `check7.log`, PAIR PASS.
1. `live_29_29_101_7.json/.csv`: shared base of 52 steps by c4star, zar and g10-a (43 CNFs, 9 LP steps; copy of c4star 8cc1a0fa). Step 52 is zar's type F.
2. `subv_*`: types B = `3:3.4 3:4.4 3:4.4 4:3.3.4` and D = `3:4.4 3:4.4 3:4.4 4:3.3.3` refuted from the 51-step state, 13 cases each by the type of the neighbour of degree 4 (`../SUBV.md`). Case D 10 was solved by g10-c (54342d58), the others here; B 11, B 12, D 11, D 12 at both places with equal hashes.
3. `pair_29_29_101_7_final.json`: 44 LP steps after that; no degree-4 row is left.
All CNFs `s VERIFIED UNSAT`. Refereed by g8-c: SUBV.md, subv.py, final7.py at e027467c; later changes in final7.py: k1 (more base steps than the V steps use), and `make` sets the global list. Second runs in progress: c4star (B, D), g10-a (base).
