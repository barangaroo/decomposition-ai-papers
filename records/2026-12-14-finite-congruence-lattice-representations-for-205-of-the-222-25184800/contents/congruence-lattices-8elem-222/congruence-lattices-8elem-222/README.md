# Finite Congruence Lattice Representations for 205 of the 222 Eight-Element Lattices and All 46 Connected Non-Classical Cases (computer-assisted)

- **Author:** Aditya Reddy Pullagurla (decomposition.ai, ORCID: 0009-0005-2870-4637)
- **Date:** 2026-12-14
- **Reserved DOI:** 10.5281/zenodo.25184800
- **Status:** Preprint, not peer reviewed
- **License:** Original text and logs CC BY 4.0; original verification code and witness data (`verify/`) MIT (see `LICENSE`)

## Contents

- `paper/main.tex`, `paper/main.pdf`: Preprint containing self-contained proofs of all constructive methods (Propositions 1-8, Corollary 1, Theorems 1-3), zero-overlap partition of all 222 eight-element lattices, exact 17-lattice (11 dual-class) open frontier, verification specification, scope and limits, and 16 verified references.
- `verify/verify.py`: Standalone Python 3.9+ standard-library verifier (exact integer and finite-field arithmetic, zero floating-point operations, refuses `python3 -O`, enforces strict well-foundedness on all factor/base/dual references). Enumerates all lattices of orders `n = 1..8` from scratch (`[1, 1, 1, 2, 5, 15, 53, 222]`, OEIS A006966), verifies concrete finite-algebra realizations of every transfer theorem, certifies all 25 lattices of order `<= 6`, independently re-verifies all 53 seven-element lattices (including exhaustive verification of `L_7 ~= [PGL_2(F_2), PGL_2(F_64)]` across all 1,261 `<H, sigma>`-orbits over all 43,680 unordered triples of `P^1(F_64)` and Freese's 16-element algebra for `L_9`), and certifies all 205 proved eight-element lattices (including explicit `PSL_2(F_343)` matrix verification of the dual parachute lattice `Lambda^op` = `id = 8`), and audits all 46/46 connected non-classical cases and all 17 open-frontier lattices.
- `verify/stress.py`: Standalone Python 3.9+ stress, independent-recomputation, boundary, and mutation-testing suite (17/17 live mutations against `verify.py` rejected, including circular/self-referential witness attacks; standalone zero-`verify`-import OEIS A006966 recount for `n = 3..6`; AST zero-float and hygiene check; `-O` refusal on both scripts).
- `verify/witnesses.json`: Compact exact witness archive (31,393 bytes) covering `n = 6, 7, 8`.
- `logs/`: Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`).
- `PRIOR_WORK_SWEEP_2026-12-14.md`: Dated prior-work search log across arXiv, OpenAlex, Zenodo, GitHub, and the web.
- `SHA256SUMS`: SHA-256 checksums covering every file in the archive.

## How to Verify

Unzip the archive into an empty directory and run (no third-party packages required):

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
python3 -B -I -O verify.py   # must exit non-zero and refuse -O
python3 -B -I -O stress.py   # must exit non-zero and refuse -O
```

## Expected Output and Runtime

Measured from a fresh unzip on Apple M5 Max (18-core, 128 GB RAM, macOS 27.2.1) (runtimes vary by hardware):

- `python3 -B -I verify.py`: 73.1 s (Python 3.12.13), 118.3 s (system Python 3.9.6).
- `python3 -B -I stress.py`: 10.8 s (Python 3.12.13), 22.7 s (system Python 3.9.6).
- `python3 -B -I -O verify.py` and `stress.py`: both exit with code 1 and print `RuntimeError: Verification requires assertions. Disable Python optimization.`

Expected terminal output of `python3 -B -I verify.py` (Python 3.12.13; timings in ms vary by machine):

```text
[1/6] Enumerated OEIS A006966 n=1..8: [1, 1, 1, 2, 5, 15, 53, 222]
[2/6] Verified concrete transfer constructions (product, Snow ordinal sums, Lampe-DeMeo K=1/K=2, Kurzweil-Netter A_5)
[3/6] Verified all lattices of size <= 6 (1+1+1+2+5+15 = 25/25)
[4/6] Verified all 53 / 53 seven-element lattices (including L_7 on 43,680 triples) in 12192 ms
[5/6] Verified 205 / 222 eight-element lattices in 55785 ms
[6/6] Audited structural counts: 46 / 46 connected non-classical closed; 17 open frontier (11 dual classes: 15 non-bounded + 2 with >=3 bounded chain components)
Breakdown of all 222 eight-element lattices:
  affine_plane_M6             :   1
  dickson_psl2_343            :   1
  direct_unary_algebra        :  27
  distributive                :  15
  group_interval              :   8
  kurzweil_netter_dual        :   9
  open_frontier               :  17
  overalgebra_filter_ideal    :   1
  snow_in_group_interval      :  39
  snow_parallel_sum_2_unary   :   5
  snow_subdirect              :   4
  unique_atom                 :  45
  unique_coatom               :  35
  width_le_2_unary            :  15
VERIFIED: n<=6 (25/25), n=7 (53/53), n=8 (205/222 proved; 46/46 connected; 17 open = 11 dual classes) in 73080 ms
```

Expected terminal output of `python3 -B -I stress.py` (Python 3.12.13):

```text
[1/5] AST zero-float and code-hygiene checks passed (verify.py, stress.py)
[2/5] Subprocess -O refusal checks passed (verify.py, stress.py)
[3/5] Independent recomputations passed (12 Bell-partition algebras, 6 direct subgroup intervals, standalone A006966 n=3..6)
[4/5] Boundary and excluded-hypothesis checks passed (non-bounded parallel sums, M_3->M_4 Snow failure, L_7 coatom doubling)
[5/5] All 17 / 17 live mutation tests rejected: M01_flip_unary_entry_id7, M02_drop_op_freese_L9, M03_wrong_target_unary, M04_non_bijection_perm, M05_drop_Kv_generator, M06_Ku_not_subset_Kv, M07_swap_snow_emb, M08_snow_as_direct_interval, M09_non_snow_sublattice_M3_in_M4, M10_nondist_to_birkhoff, M11_wrong_snow_product_factor, M12_bad_overalgebra_filter_ideal, M13_wrong_orientation_psl2_343, M14_corrupt_witnesses_json_pipeline, M15_circular_snow_product_L7, M16_circular_snow_subdirect_n8, M17_circular_overalgebra_base
STRESS VERIFIED: 17/17 mutations rejected, independent recomputations and -O/AST checks passed in 10720 ms
```

## Scope, Limits, and AI Disclosure

- The scripts verify all finite lattice enumerations, finite algebra congruence lattices, permutation-group subgroup intervals, Snow-separation embeddings, `L_7` orbit closure, `PSL_2(F_343)` matrix checks, filter-ideal coatom-doubling lattice hypotheses (and abstract inflated lattice models for `r = 2..5` blocks, without constructing the full finite overalgebra for `id = 71`), and concrete transfer instances; they do not formally check the general prose proofs in Section 3 (Propositions 1-8, Corollary 1, Theorem 3, and Dickson's subgroup classification for `PSL_2(F_q)`).
- The representability of the 17 open-frontier lattices (11 dual-equivalence classes) remains open.
- Text and code were produced with substantial help from AI systems; the author directed the work.
