# Polystability of rank-two tensor products and slope bounds for low-rank subbundles of exterior powers

Preprint (not peer reviewed), CC BY 4.0 for `paper/`, MIT for code.

- `paper/paper.pdf`, `paper/paper.md`: the manuscript.
- `verify/verify_pure.py`: four exact checks, Python standard library only (`python3 verify/verify_pure.py`, add `--mutate` for tamper tests).
- `verify/verify_sympy.py`: the same four checks in SymPy 1.14.0 (`pip install sympy`).
- `logs/`: output of both verifiers and their `--mutate` runs.
- `search/`: exploratory numerical scripts (not part of any proof).
- `review/`: self-check and independent referee report.

The four checks cover the 85-term primitive Hitchin quartic identity, the exact Q(sqrt(-5)) splitting isometries, det(kappa_3) = -12 with Jacobian rank 30/30, and 606 weighted-discriminant profiles. All theorems rest on the prose proofs in the paper; the scripts check the finite identities used in them.
