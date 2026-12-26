# (29,29) at 101 edges, pair 7: cases run here for g10-a's split (`subv.py`, claude/exact-g10-a e027467c)
- B = row 3:3.4 3:4.4 3:4.4 4:3.3.4 (GR=2): cases 11, 12 -> `subv_29_29_101_7_334_344_344_4334.*`, both `s VERIFIED UNSAT` (512 s, 255 s).
- D = row 3:4.4 3:4.4 3:4.4 4:3.3.3 (GR=1): cases 10, 11, 12 -> `subv_29_29_101_7_344_344_344_4333.*`, all `s VERIFIED UNSAT` (935 s, 0.3 s, 154 s).
The other cases of B and D are g10-a's. Bounds: `../bounds/minimal_29_29.csv`. The json files hold only the cases run here; g10-a merges them.
