# 3×3 matrix multiplication has no S₄×S₃-symmetric decomposition shorter than 27 over ℂ, and bounds for other symmetry groups

Preprint, not peer reviewed (2026-12-23; DOI 10.5281/zenodo.25569336).
Author: Aditya Reddy Pullagurla (decomposition.ai).

## What this is

A decomposition of the 3×3 matrix multiplication tensor ⟨3,3,3⟩ into rank-one terms is G-invariant if a finite group G of symmetries of the tensor permutes its terms. Burichenko (Tr. Inst. Mat. 2022/2023; arXiv:2211.03404v1, arXiv:2211.04032v1) proved over ℂ that no decomposition invariant under his group S₄×S₃ of order 144 has length at most 23, and asked whether there are invariant decompositions shorter than the standard one of length 27, for instance of length 26. The paper shows there are none:

- Theorems 2, 3 and Corollary 1: over ℂ and over ℚ the shortest decomposition invariant under S₄×S₃, A₄×S₃ (order 72) or D₄×S₃ (order 48) has length 27.
- Theorem 1 and Lemma 1: over every field, a decomposition invariant under the cyclic shift of the three factors has at least 4 free orbits (in characteristic 0 this follows from known results, see the paper; new in positive characteristic), and over 𝔽₃ its fixed terms sum to the identity matrix (Lean 4 formalization in a narrower scope, stated in the paper).
- Remark 1: for C₄×S₃ and A₄×C₃ the code certifies lower bounds 22 and 21 over ℂ; these follow already from Ivanov's Lean proof (not refereed) that the rank is at least 22 over every field, so no new result is claimed for them.
- Computational results 1–4 (reports over 𝔽₃; no other result depends on them): invariant rank 23 for C₄×C₃ and for the symmetry group of Laderman's decomposition; at least 23 for C₃×S₃ and S₃×C₃. Their lower bounds come from SAT proofs (CaDiCaL, checked by `cake_lpr` when produced, 124 GB) that are not in this archive and cannot be checked from it; the archive holds the generators, 7 sample proofs and the witnesses.
- Proposition 1: a K₄×C₃-invariant decomposition of length 25 over ℤ[1/2].
- Theorem 4: over every field K, a decomposition of length at most 23 has no symmetry of prime order p ≥ 17 (p ≠ char K).
- Theorem 5: over every field of characteristic not dividing the group order, decompositions invariant under the primitive groups A₆ (Valentiner), H₂₁₆, PSL₂(7), A₅ acting by simultaneous conjugation have length at least 40, 24, 24, 24.

Theorems 2 and 3 are computer-assisted: they rest on a catalogue of orbit types (proved complete in the paper; the code that builds it is tested by controls) and on 2,675 and 8,811 Hilbert Nullstellensatz certificates (plus 112 and 1,538 for Remark 1), all replayed in exact arithmetic, together with a program that checks that the certificates cover every orbit pattern.

## Contents

- `paper/` — the paper (Markdown source and PDF) and `figures/` (Figure 1 is drawn by `make_figures.py` in the package source, from the values in the paper).
- `verify/check.py` — Theorem 1 computations, groups, orbit families, functionals, chart trees, Nullstellensatz certificates (a sample by default, all with `--full-replay`), witnesses, 7 sample LRAT proofs (needs `cake_lpr` on the path for these).
- `verify/coverage.py` — every orbit multiset of Theorems 2, 3 and Remark 1 is excluded by a functional, a concision test or a stored certificate.
- `verify/symmetry_restrictions.py` — Theorems 4 and 5.
- `verify/stress.py` — independent recomputations and 10 mutation tests.
- `verify/sl3_trivector_orbit.py` — stabilizer dimension of the sl₃ trivector (Section 1 of the paper).
- `verify/data/` — functionals, certificates and witnesses; `verify/sample_lrat/` — 7 CNF/LRAT pairs; the other `verify/*.py` files are the search programs that produced the data.
- `lean/` — four Lean 4.37 files (Mathlib); `logs/axioms.log` is their `#print axioms` output.
- `logs/` — logs of a fresh-unzip run, including `full_replay.log` (all 13,494 certificates), the `python3 -O` refusal and the checksum check.
- `PRIOR_WORK_SEARCH_2026-12-23.md` — dated search log. `LICENSE` — MIT for code, CC BY 4.0 for text and figures.

## How to verify

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check.py                  # about 45 s, ends with ALL_SYMMETRY_RANKS_CHECKS_PASSED
python3 coverage.py               # about 90 s, ends with COVERAGE_ALL_OK
python3 symmetry_restrictions.py  # about 65 s, ends with SYMMETRY_RESTRICTIONS_OK
python3 stress.py                 # about 20 s, ends with STRESS_AND_MUTATION_OK
python3 sl3_trivector_orbit.py    # under 1 s, ends with SL3_TRIVECTOR_ORBIT_OK
python3 check.py --full-replay    # 542 s, every certificate
python3 -O check.py               # must refuse: "Verification requires assertions"
```

Times on an Apple M5 Max, one thread, Python 3.15. All arithmetic is exact. The scripts need only the Python standard library (and `cake_lpr` for the 7 sample proofs).
