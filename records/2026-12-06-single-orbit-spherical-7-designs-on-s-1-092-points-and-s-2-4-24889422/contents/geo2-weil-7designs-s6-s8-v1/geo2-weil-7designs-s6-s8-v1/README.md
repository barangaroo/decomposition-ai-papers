# Single-orbit spherical 7-designs on S^6 (1,092 points) and S^8 (2,448 points) and multi-orbit 9-designs from real Weil representations of PSL_2(F_p) (computer-assisted)

Preprint, not peer reviewed. Author: Aditya Reddy Pullagurla (decomposition.ai). Date: 2026-12-06. Licence: CC BY 4.0 (see `LICENSE`).

## Contents

- `paper/paper.md`, `paper/geo2-weil-7designs-s6-s8.pdf`: the manuscript (Theorems 1-5, proofs, dated prior-work search, verification, scope and limits, references).
- `verify/`: the verifiers and the five exact certificates they check.
  - `verify_exact_python.py` (Python, `python-flint`, `sympy`, `fractions`), `verify_exact_cpp.cpp` (C++17, no libraries); the two share no code.
  - `prove_molien_family_law.py` with `molien_and_structure.py`: symbolic Molien law of Theorem 1, checked for the 20 primes 13 <= p < 200 with p = 1 mod 4.
  - `test_tamper.py`: 17 corrupted certificates, each of which both verifiers must reject.
  - `cert_p5_s2_9design.json`, `cert_p13_s6_7design.json`, `cert_p17_s8_7design.json`, `cert_p13_s6_2orbit_9design.json`, `cert_p17_s8_3orbit_9design.json`: integer polynomials, rational Krawczyk boxes, and for p = 5, 13 the elimination and Nullstellensatz data.
- `tools/`: scripts that searched for and generated the certificates (floating-point search, then exact reconstruction). Provenance only; not rerun for this release; not needed for verification.
- `logs/`: output of every verifier, run from a fresh unzip of this archive.
- `REFEREE.md`, `REFEREE_ROUND2.md`: the two independent referee reports (local paths and internal identifiers removed).
- `SELF_CHECK.md`: revision record, claim and citation checks.

## Results (see the paper for exact statements and scope)

1. Theorem 1: closed forms for dim H_4 and dim H_6 of the G*-invariant harmonics for every prime p = 1 mod 4 (p >= 13); the codimension vanishes exactly for p in {5, 13, 17}.
2. Theorem 2: Galois rationality of the restricted invariants on Fix(J); exact integer bases.
3. Theorem 3: p = 13, S^6. All complex Fix(J) single-orbit 7-designs come from the 48 roots of an irreducible degree-48 polynomial; exactly 8 real PSL_2(F_13)-orbits of 1,092 points (546 antipodal lines).
4. Theorem 4: p = 17, S^8. 12 certified real PSL_2(F_17)-orbits of 2,448 points that are 7-designs. Global completeness is not proved. The 2,448-point design is single-orbit and is 48 points larger than the 2,400-point multi-orbit design of Delchev and Yordanov (arXiv:2610.12767v1).
5. Theorem 5: a 2-orbit 9-design on S^6 with 2,184 points, a 3-orbit 9-design on S^8 with 7,344 points, and the 60-point A_5 design on S^2 as a baseline (Goethals and Seidel 1981).

## How to verify

Needs Python 3 with `python-flint` and `sympy`, and a C++17 compiler. Tested on Apple M5 Max (macOS), Python 3.14.4, python-flint 0.9.0, sympy 1.14.0, Apple clang 21.0.0.

```bash
cd verify
python3 prove_molien_family_law.py
python3 verify_exact_python.py
clang++ -O3 -std=c++17 -Wall -Wextra -Werror verify_exact_cpp.cpp -o verify_exact_cpp
./verify_exact_cpp
python3 test_tamper.py          # needs ./verify_exact_cpp
```

Expected: exit code 0 for each. The two verifiers end with `PASSED ALL CHECKS` (printed after all assertions hold); `test_tamper.py` ends with `17/17 MUTATIONS REJECTED BY BOTH VERIFIERS`. Runtimes: 2.5 s (user), 9.0 s, 42.2 s, 85.3 s respectively.

## What the verifiers check and do not check

They check the representation relations, polynomial homogeneity, the reproducing-kernel identities (C++), the number-field and Nullstellensatz identities for p = 5, 13, rational Krawczyk contraction, separation and minimal stabiliser on every listed orbit, strict strength, and pairwise distinctness. They do not formalise Molien's theorem, Banach's fixed-point theorem, Bezout's theorem, the Projective Dimension Theorem or the Bombieri-Weyl identity, and do not prove global completeness of the orbit lists at p = 17 or for the multi-orbit 9-designs. The prose proofs of Theorems 1 and 2 are not machine-checked.
