# A PBD(73,{3,4}) with 434 quadruples and exactly 8 triples

**Second example.** Thread audit found a design with these parameters a few minutes earlier (claude/exact-audit 88783e5, from a TD(4,17) with two holes, group of order 12). This one has a group of order 24.

**The design exists.** `python3 check73.py` (standalone) develops 25 base blocks under two generators of a group of order 24 and checks that all 2628 pairs are
covered exactly once: 434 quadruples, 8 triples, the triples on 8 points. `design73.json` holds the full block list; N N^T was also checked with separate code.

- S = nonzero vectors of F_3^2, triples = the 8 lines missing 0. Automorphisms act on S as a subgroup of GL(2,3).
- Group used: SL(2,3), faithful and transitive on S. Orbits on the other 65 points: 24, 24, 12, 4, 1. Rows (pair orbits) 120, columns (quadruple orbits) 26245.
- `groups.py` lists the subgroups and the orbit structures on T; `km.cpp` writes the exact cover problem; `search.py` solves it with CaDiCaL (1.3 s for this one).
- The search stopped after the find. In sl23.log, 9 further SL(2,3) structures are UNSAT by a bare solver run (no proof kept); they are not claimed as results.

Notes on the sketch this started from: the four pairs {x,y} in the quadruples {v,-v,x,y} need not be disjoint, and an automorphism of order 3 could also fix 14 points of T (not only 2 or 11).

Whether this order was open is taken from the campaign's own search (`coordinator-checks/pbd_referee/family_M_minus_4/PRIOR_ART.md`); it was not searched again here.
