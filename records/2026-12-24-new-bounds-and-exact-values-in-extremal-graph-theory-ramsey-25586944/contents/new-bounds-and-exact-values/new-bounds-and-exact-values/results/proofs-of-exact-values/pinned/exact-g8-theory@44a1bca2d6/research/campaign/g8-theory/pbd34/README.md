# PBD(v,{3,4}) with a given number s of quadruples, v = 42, 43, 45, 46

Values undecided in zar-sweep's `OPEN.md` (claude/exact-zar-sweep): v=42: 129 130 131 135; 43: 135 136 142 143 144 145; 45: 143 149 152 156; 46: 157 158 164 165 166 167.
`cyc.py` prescribes a cyclic automorphism group and solves the exact cover of pair orbits by orbits of triples and quadruples (`km34.cpp`, CaDiCaL), number of triples fixed.
Designs: `pbd_V_S.txt`. `python3 check.py` checks all of them with separate code (N N^T = J off the diagonal). A structure that failed or timed out proves nothing about a value.
Novelty has not been searched for these values; OPEN.md only says they do not follow from published 4-GDDs by its rules.
