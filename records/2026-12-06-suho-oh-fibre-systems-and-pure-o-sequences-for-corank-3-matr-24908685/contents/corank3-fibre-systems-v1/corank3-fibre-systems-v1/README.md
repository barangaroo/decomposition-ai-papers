# Corank-$3$ Matroid Fibre Systems and Stanley's Conjecture (Release Package)

**Author:** Aditya Reddy Pullagurla (`decomposition.ai`)  
**Date:** `2026-12-07` · Preprint, not peer reviewed

This package accompanies `paper/paper.md`, *"Suho Oh fibre systems and pure $O$-sequences for corank-$3$ matroids: weighted classes and bounded-line cosimple duals (computer-assisted)"*.

## Contents

| File | Role |
|---|---|
| `paper/paper.md` | Full preprint manuscript source (Theorems 1–8, Proposition 6, complete proofs, verification protocol, scope and limits, references). |
| `paper/corank3-fibre-systems.pdf` | Compiled PDF of `paper.md` (built via `pandoc --pdf-engine=tectonic -V geometry:margin=1in -V 'header-includes=\AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}'`). |
| `verify/verify_all.py` | Standalone Python 3 standard-library exact verifier (`0` external packages, exact integer and `fractions.Fraction` arithmetic, explicit assertions on every check, plus $5$ mutation tests). |
| `verify/s7_farkas_certs.json` | Exported exact rational Farkas certificates ($51$ non-`Min-Q` orbits) and symbolic box/ordering witnesses ($48$ unconditional orbits + $6$ `Min-Q`/split trees) covering all $23$ simple rank-$3$ matroids on $s = 7$ points ($112$ orbits, $680$ triangles). |
| `logs/verify.log` | Fresh execution log of `python3 verify/verify_all.py` on Apple M5 Max (`18` CPU cores, single-threaded, Python 3.9.6). |
| `LICENSE` | CC BY 4.0. |

## How to verify

From this directory, run:

```bash
python3 verify/verify_all.py
```

- **Dependencies:** Python 3.9+ standard library only (no SciPy, NumPy, or SAT solver required).
- **Hardware and runtime:** Apple M5 Max (`18` cores; single-threaded execution), Python 3.9.6, wall-clock time `2.57s`.
- **Expected exit code:** `0`.

## Expected output (`logs/verify.log`)

```text
Standalone Exact Verifier — Corank-3 Matroid Fibre Systems & Stanley's Conjecture
Python 3.9.6 (pure stdlib exact integer/Fraction arithmetic; zero SciPy/float trust)
------------------------------------------------------------------------------
[OK] Check 1 (Theorem 1) (0.03s): Theorem 1 verified: 10 Cone-Sum vs ground-set checks (incl. loops in M) + 40x4 4-point box checks.
[OK] Check 2 (Theorem 2) (0.00s): Theorem 2 verified: 30 weighted corank-2 permutations (exact h-vector, disjoint cones, c_t >= 2 threshold).
[OK] Check 3 (Theorem 4B, r >= 10) (0.17s): Theorem 4B (r >= 10) verified: 665 exact integer (r,L4) bounds (10<=r<=27) + 108 adversarial corner/edge stress cases + 234/234 PG(2,3)* + 100/100 AG(2,4)* witnesses.
[OK] Check 4 (Theorem 5B, s = 6) (0.30s): Theorem 5B verified: all 9 s=6 classes (OEIS A058731), 12/12 M(K_4) + 110/110 Case-2 dead tris, 29800/29800 weighted bases (w<=50, 0 fails).
[OK] Check 5 (Theorem 5C, s = 7) (0.14s): Theorem 5C verified (pure-stdlib Fraction replay): all 23 s=7 classes (OEIS A058731), 112/112 orbits covering 680/680 tris (live=7, Farkas-infeas=51, uncond=48, MinQ-tree=6) + 54/54 ground-set Oh witness checks.
[OK] Check 6 (Proposition 6, n <= 8 uniqueness) (1.63s): Proposition 6 verified (UNCONDITIONAL n<=8 uniqueness): F_7*(1^6,2) (36 SAT, 4 UNSAT, K_R*=U_{2,3}+U_{1,2}), F_7^-(1^6,2) (41/41 SAT), all 23 s=7 cosimple (680/680 ground-set Oh), unique UNSAT among all 23 s=7 w=(1^6,2), and all 68 s=8 cosimple classes (3308/3308 ground-set Oh).
[OK] Check 7 (Theorems 7 & 8, infinite weighted) (0.06s): Theorems 7 & 8 verified: 75 weighted U_{3,s}(w)* + 1240 disjoint-line (14 ground-set Oh) + 120 two-intersecting-line (8 ground-set Oh) checks (0 fails).
[OK] Check 8 (Tamper / Mutation Tests) (0.24s): Tamper suite verified: 5/5 deliberate corruptions (Farkas multiplier, F_7 Min-Q drop, twisted u4<u1, broken witness, omitted line drop) rejected by assertions.
------------------------------------------------------------------------------
ALL 8 EXACT VERIFICATION CHECKS + 5 TAMPER TESTS COMPLETED WITH 0 ASSERTION ERRORS (2.57s).
```

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
