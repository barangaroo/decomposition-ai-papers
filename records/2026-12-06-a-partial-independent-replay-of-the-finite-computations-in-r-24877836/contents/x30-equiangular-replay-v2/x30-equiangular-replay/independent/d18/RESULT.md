# Dimension 18 (arXiv:2611.34855v1, Section 2): what was re-verified

Version 2 of this file, 2026-11-29. Version 1 (2026-11-28, published in DOI 10.5281/zenodo.24629763) covered Prop. 2.3 and Sections 2.5–2.7 and nothing of Theorem 2.4. This version adds a **partial** replay of Theorem 2.4 (`thm24_tables.py`, `thm24_codes.py`, `thm24_sieve.py`, `thm24_sieve_verify.py`, `certs_thm24/`). The earlier steps are unchanged. The new scripts were audited by a separately briefed agent before this file was written (`REFEREE_NOTE.md`, addendum).

**Scope in one line:** the 57-line witness (Prop. 2.3) and the lattice stage (Sections 2.5–2.7) are recomputed live; **Theorem 2.4 (Sections 2.2–2.4) is recomputed only in part**, so this does not independently establish `N(18) <= 57`.

Theorem 2.4 by counts. The paper excludes 5,366 root types (ranks 1–18). Of these:

- **2,735 are excluded by our recomputation**: 19 of the 21 types of rank ≤ 5, 1,131 of the 1,137 types of rank 17, 1,585 of the 1,599 types of rank 18;
- **11** (rank 18, only `A1` and even-rank `D` factors) are excluded by our Type II code scan, **given** the paper's reduction of such types to codes, which is prose plus two cited theorems and is not checked;
- **7** are only reduced to the paper's terminal cases, whose bounds are prose and are not checked: `A5`, `D5`; `A3 A5^2 D4`, `A5 A7 D5`; `A9^2`, `A1 A3 A7^2`, `A1^3 A5^3`;
- **4** of rank 17 are not excluded by our tests: `A1^7 A5^2`, `A1^6 A3 D4^2`, `A1^4 A3 D4 D6`, `A1^3 A3^2 D4^2`;
- **2,609** (ranks 6–16) are not touched: the text names the tests used there without defining them.

Lemmas 2.5–2.7 and Proposition 2.8 are prose; only their tables and quoted numbers are recomputed.

## Run

```sh
python3 independent/d18/run_all.py                   # from the folder that contains independent/
python3 independent/d18/run_all.py --regen-thm24     # first regenerates certs_thm24/ with the float search
```

Needs Python 3.12 with `numpy`, `networkx`, `sympy` (the certificate verifier `thm24_sieve_verify.py` and `thm24_tables.py` use the standard library only). Nothing is read from `upstream/`; no saved verdict is read. Run log: `logs/d18_run.log`.

## What the runner computes

| Step | Script | Result |
|---|---|---|
| Prop. 2.3, the 57 lines | `lower57.py` | vectors built from the prose; 57 distinct, norms 5, pairings ±1, rank 18, positive semidefinite (exact `Fraction` LDLᵀ) |
| Numeric inequalities quoted in Prop. 2.8 | `audit_arith.py` | about 30 inequalities re-evaluated in exact rationals. This does not derive eq. (5) |
| Theorem 2.4, tables | `thm24_tables.py` | see "Theorem 2.4" below |
| Theorem 2.4, Section 2.4.5 integral branch | `thm24_codes.py` | see below |
| Theorem 2.4, root ranks 18 and 17 | `thm24_sieve_verify.py` on `certs_thm24/` | see below |
| Section 2.6.1, Table 2 | `niemeier.py` | 22 lattice models, each certified integral, even, determinant 1, `N2 = 24h`, correct norm-4 count; 1,364 choices of `w` in the 18 ordinary types; every choice count and bound equals Table 2; largest bound 112 < 116; `D4^6`: 218 choices need the mark, 2,646 marked refinements, at most 112 |
| Section 2.6.2, Table 3 | `stagec.py`, `orbits.py` | 26,627 marks survive the height pass; labels 1,951 / 3,774 / 8,640 / 20,988; classes under verified isometries 80 / 28 / 17 / 5 (paper lists 166 / 28 / 17 / 5 records and allows its list to be finer than the orbits); the surviving marks fall into 1 + 2 + 8 + 4 = 15 classes |
| Section 2.7, Table 4 | `stagec.py` | one representative per class: 472,704 plane tests, none passing; pairs tested per record equal Table 4 as multisets per host and rank; largest cell 36 axes |

## Theorem 2.4: what is and is not covered

The paper proves Theorem 2.4 by excluding every possible root system of the lattice `M` of Lemma 2.5: the pure types `A1^r` by Proposition 2.8 (prose), and all other types rank by rank in Section 2.4 (finite tests plus prose for a few terminal types). There are 1, 2, 3, 6, 9 root types of ranks 1–5, 1,794 of ranks 6–15, 815 of rank 16, 1,137 of rank 17 and 1,599 of rank 18: 5,366 in all (`thm24_tables.py` recounts each number of Table 1).

| Part of Sections 2.2–2.4 | What our scripts do | Status |
|---|---|---|
| Lemmas 2.5, 2.6, 2.7; eqs. (1)–(5) | not machine-checked. The contribution table after Lemma 2.7 is recomputed by listing every admissible set of sign words (largest sets 2, 4, 5 lines) | prose read; table recomputed |
| Proposition 2.8, pure types `A1^r` | the quoted inequalities (`audit_arith.py`) and the finite tables: triple capacities of Sections 2.3.1 and 2.3.2 (8,8,7,8,9,10,6,4,0 and 12,9,10,10,12,13,10,8,4,0), the table of Section 2.3.2 (nine rows at `m = 10`, one at `m = 11`), the part sizes and capacities of Section 2.3.3 (12, 13, 13, 12) | arithmetic and tables only; the argument is prose |
| Section 2.4.1, ranks 1–5 | both root-line inequalities for all 21 types: only `A5` and `D5` satisfy them, as the paper says; their bounds 39 and 35 are arithmetic from the paper's prose | recomputed; two terminal bounds are prose |
| Section 2.4.2, ranks 6–15 | type counts per rank (16, 24, …, 570; 1,794); closed-form bounds for `A6`–`A10`, `D6`, `D7` (36, 34, 34, 34, 33, 33, 31); the two rank-six energies (104, 88). **The sieve itself (1,794 → 1,097 → 1,078 → 74, 37, 10, 9, 7 → 3 types → 141 orbits → 421 assignments) is not re-implemented** | authors' replay only |
| Section 2.4.3, rank 16 | type count 815. **Nothing else** (the ten successive tests, the 21 anchor records, the 2,307 word occurrences and the support bounds are not re-implemented) | authors' replay only |
| Section 2.4.4, rank 17 | 1,131 of the 1,137 types are excluded: 57 with an `E8` factor by one inequality, the others by our own exact cuts (32,900 stored). Six types keep one square class each: the paper's two terminal types `A3 A5^2 D4` (class 6) and `A5 A7 D5` (class 3), with exactly the paper's rows `a, c, d'` and `B, E, G` left; and **four types that our tests do not exclude**: `A1^7 A5^2`, `A1^6 A3 D4^2`, `A1^4 A3 D4 D6`, `A1^3 A3^2 D4^2` (all in class 6) | 1,131 types recomputed; 4 types authors' replay only; 2 terminal types prose |
| Section 2.4.5, rank 18, sieve | 1,585 of the 1,599 types are excluded: 88 with an `E8` factor by one inequality, the others by our own exact cuts (2,408 stored). Fourteen remain: eleven with only `A1` and even-rank `D` factors, and `A9^2`, `A1 A3 A7^2`, `A1^3 A5^3`, exactly as the paper states | recomputed |
| Section 2.4.5, integral branch | the nine Type II codes of length 24 built and certified; **every** one of the 2,691,920 ordered pairs `(O, Z)` tested for each code, without symmetry: none survives in seven codes, 32 survive in `d6^4` and 11,520 in `d4^6` (the paper's two orbit sizes). Under the paper's coordinate permutations the classes are 66, 195, 129, 138, 34 (562) with per-test counts equal to the paper's table (53, 470, 30, 7, 2). Terminal cases: an upper bound of 54 lines in both, as a sum over components of the supports (`d4^6`: exact clique numbers 8 and 10 per component, for one surviving pair, the others being images under verified automorphisms; `d6^4`: the paper's counting argument with its five finite ingredients checked on the 192 sign vectors of each component, for all 32 surviving pairs; the referee computed the exact clique number 18 of a `d6^4` component independently) | recomputed, **conditional on the paper's reduction of the eleven integral types to codes (prose and two cited theorems)** |
| Section 2.4.5, `A9^2`, `A1 A3 A7^2`, `A1^3 A5^3` | — | prose |

### How the rank-17 and rank-18 certificates work

`thm24_sieve.py` searches (floating point) for cuts; `thm24_sieve_verify.py` (standard library, exact, trusts nothing stored) rebuilds every root type, discriminant group, label and compatibility relation from the table of Section 2.2.1 and checks every stored cut. The two files have no import in common but were written by the same agent and some small routines have the same form; the referee therefore checked the verifier's component table, compatibility tests and evenness test against brute-force programs of its own (36 components, 10,279 labels, 4,606 pairs, 36,520 evenness cases; no disagreement). A label is a discriminant class `a` with its residual (zero at rank 18; a signed height in a fixed rational square class at rank 17). The tests are the ones the text names:

- Lemma 2.6 on the whole group generated by one or by two labels (norm an integer, 0 or 1 mod 4 by parity, at least 5 unless zero);
- `delta(a) <= 3` for a label of positive height (Section 2.4.2);
- inequality (4) on block traces, with one label assumed to occur and every other line compatible with it (the cut `58 min_j (u^T C)_j > u^T b` of Section 2.2.3);
- at rank 17 also the saturation condition of Lemma 2.5 in the form of Section 2.4.4 (a candidate root must pair non-evenly with some line).

Labels shown impossible are removed, with their symmetry orbit, and the tests are repeated. At rank 18 the saturation test is switched off, as in the paper's description of that rank; with it one more type (`A1^4 D6 D8`) is excluded (the referee confirmed that the exact verifier accepts that certificate). The cut counts are counts of stored cuts; at rank 17 they include cuts on labels of zero height that the verdict does not need.

The paper's intermediate counts for rank 17 (1,059 pairs on 320 types after "initial tests", 13 pairs after "pair tests") are not reproduced: the text does not define those two stages, and our tests are applied together.

## Not covered

- **Root ranks 6–16: 1,794 + 815 = 2,609 root types**, and the four rank-17 types named above. The text names the tests used there (for rank 16: ten successive type counts 815, 404, 81, 50, 44, 43, 20, 18, 13, 10, 9; for ranks 6–15: "support and trace bounds, root-edge energies, sums over components, low-weight residual simplices and two independent residual anchors", then code tests and an enumeration of 448,842 subsets) but does not define them, so they cannot be re-implemented from the text. They rest on the authors' own replay (`logs/baseline_replay.log`).
- Every prose argument of Sections 2.2–2.4: Lemmas 2.5–2.7, Proposition 2.8, the terminal bounds for `A5`, `D5`, the two rank-17 types and the three rank-18 types, and the reduction of the integral types to Type II codes (integral coordinates, the Huffman–Pless extension, the Pless–Sloane classification). Read by AI agents, not machine-checked.
- Prop. 2.9 and Lemma 2.10 were read, not machine-checked. The Niemeier classification and the Lemmens–Seidel theorems are cited.
- The `k = 1` branch of the binary test (Section 2.7) is implemented but not exercised (every record has `d` = 20 or 21).
- The isometries of Section 2.6.2 are 11–12 random verified automorphisms per type, not a proven generating set.

`results_stageB.log` in the campaign folder is from the first, superseded run; `results/*.json` are rewritten by every run of the runner.
