# Covering spheres by sets with nonnegative inner products: K(6,0) <= 54 from E6*, and K(m,0) <= 2^(m-1) + 2m^2 for m >= 9

Preprint, not peer reviewed. Paper: `paper/nonobtuse-spherical-partitions.pdf` (source `.md`).

K(m,0) (Tolmachev, arXiv:2611.16775, Definition 3.1) is the least number of closed sets covering the
unit sphere S^(m-1) such that any two vectors in the same set have nonnegative inner product.

- **Computational result 1.** The normal cones of the 54 minimal vectors of E6* are nonobtuse, so
  K(6,0) <= 54. Checked by two independent exact programs, `verify/check_e6.py` (Weyl orbits in
  Dynkin coordinates, symmetry reduction to one cone) and `verify/replay_e6_dd.py` (E6* as a
  projection of E8, exact double description of all 54 cones, no symmetry used).
- **Theorem 2 (hand proof, paper Section 3).** For m >= 9 the normal cones of the half-cube vectors,
  the vectors +-2e_i+-2e_j and the axes +-3e_i are nonobtuse, so K(m,0) <= 2^(m-1) + 2m^2.
  `verify/replay_roots_dd.py m` checks the statement for one given m by exact double description; it
  does not check the general proof. The archive includes runs at m = 9 (boundary case of the theorem),
  m = 8 (outside the theorem) and m = 7 (negative control: an axis cone is obtuse, the run fails).

## How to verify

Python 3 standard library only (exact integer and Fraction arithmetic). From this folder:

    sh run_all.sh

(`run_all.sh` uses `/usr/bin/time -p` for timings.)

Expected: every line reports the expected exit code and the last line is
`ALL CHECKS GAVE THE EXPECTED EXIT CODES`. The individual commands are listed in `run_all.sh`.
`verify/mutate_e6.py` is a mutation test: it deletes one site in a copy of `replay_e6_dd.py` and exits 0
only if the nonobtuseness assertion then fails. Runtimes on an Apple M5 Max (Python 3.9.6, one process) depend on machine load: about 0.5 s, 4 s and 0.3 s for the E6* checks, 19 s for m = 8 and 127 s for m = 9 on a lightly loaded machine, and up to 2 s, 21 s, 2 s, 103 s and 808 s on a heavily loaded one; expect minutes, not hours, on a comparable machine. Logs of the run from a fresh unzip of this archive are in `logs/`.

## Licence

Text: CC BY 4.0. Code: MIT. See `LICENSE`.
