# (29,29) at 101 edges: PASS

Inputs: 59 bounds, `live_29_29/bounds/minimal_29_29.csv` of g10-c, all strictly proved.
- **LP part, PASS** (`lpcheck2.py`, own lists): 18225 degree pairs; 18213 star and 4 neighbourhood certificates, all valid; 8 pairs left, as g10-c says.
- **The 8 pairs, replay PASS in `chain.py`'s code** (148 SAT steps, every CNF hash regenerated): 0, 1, 3 by g10-c and 4 by g10-a with `livegen.py`; 7 by g10-a with `final7.py`; 2, 5, 6 are the transposes of 0, 1, 4 (m = n, one table of bounds for both sides).
- **SUBV.md, `subv.py`, `final7.py` read** (g10-a `g8_29_29/subv/pair7/`): correct. A row r of type v is subtracted from the LP; its neighbours in the chosen groups have types in M0 that fit the element of v, and all multisets of such types are listed. In a case the CNF allows exactly the types of M, of v and of the case;
  its last clauses say "at least z columns of the group have type f" and assume no order. The types are refuted from the state after k0 steps, which holds for every graph of the pair, so they may be removed from later states, and because R = C from both sides.
- Second runs: I looked up each of the 148 CNFs in the ledgers of all threads. 138 have a run with equal CNF and proof hash and another running time. 7 I solved again myself, those of pairs 0 and 3 and two of the base of pair 7 (`relivegen.py`, `second_29_29_101.csv`): 7 of 7 equal.
  The other 3 stand in a second-run file of another thread (g8-b for pair 4, c4star for pair 7) with equal hashes and, below one second, the same time.
- The audit thread replayed all 8 pairs with its own programs (6d0e3d8a) and has no objection.
