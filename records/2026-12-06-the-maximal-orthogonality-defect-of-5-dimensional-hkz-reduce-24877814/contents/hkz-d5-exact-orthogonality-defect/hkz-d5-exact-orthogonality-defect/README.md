# The maximal orthogonality defect of 5-dimensional HKZ-reduced bases is 328125/32768 (computer-assisted)

Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia; ORCID 0009-0005-2870-4637), 5 December 2026. Preprint, not peer reviewed.

## What this is

A paper with a computer-assisted proof that

- D_5 = 328125/32768 = 3 * 5^6 * 7 / 2^15 = 10.013580322265625, where D_n is the supremum of the squared orthogonality defect prod ||b_i||^2 / det(L)^2 over n-dimensional HKZ-reduced bases; the maximising lattice is unique up to similarity. Previous bounds: 8 <= D_5 <= 78175/5184 (Porter, Dable-Heath and Ling, 2024).
- Consequences: D_6 <= 18484375/524288, D_7 <= 3345671875/18874368, D_8 <= 645714671875/603979776, and explicit HKZ-reduced bases giving D_6 >= 7551193/262144, D_7 >= 339803685/3670016, D_8 >= 84611117565/244056064.

The lower bound D_5 >= 328125/32768 is also proved in Lean 4. The upper bound rests on lemmas proved by hand in the paper and on a binary certificate that partitions the compact parameter region into 2,383,620 boxes.

## Contents

- `paper/hkz-d5-exact-orthogonality-defect.pdf`, `.md` (source; `pandoc hkz-d5-exact-orthogonality-defect.md -o hkz-d5-exact-orthogonality-defect.pdf --pdf-engine=tectonic`).
- `paper/technical_report.md`: the long version, with every proof written out (tails, Lemmas 1-4, the box rules, the certificate leaf rules, search history).
- `exact_d5_cpp/`: the prover `prove_d5_exact.cpp`, the certificate `cert_d5_exact/` (manifest, root tree and 152 shards, 15,586,392 bytes of binary data), its format specification `CERT_FORMAT.md`, and the prover's earlier run log.
- `exact_d5_verify/`: the independent certificate verifier `verify_cert_cleanroom.cpp` (C++20), the exact Python verifier `verify_rules_and_local_py.py`, and the notes `CLEANROOM_AUDIT.md` on how each leaf rule was checked.
- `exact_d5_theory/`: the local-maximality proofs `LOCAL_AND_ELIMINATION_PROOFS.md`, the box certifier `certify_wide_local_box.py` and the certified boxes `certified_boxes.json`.
- `theory/`: exact witness files (`witness_d5_exact.json`, `family_d6_d8_witnesses.json`, `family_a_n4_to_n12.json`, `controls_and_tampers.json`) and earlier, superseded verifiers kept for the record (`prove_5d_lemma44_local.py`, `prove_d5_upper_psi9plus.py`).
- `verify_py/verify_hkz.py`, `verify_cpp/verify_hkz.cpp`: two independent exact HKZ checkers for the witness files.
- `verify_ub_cpp/prove_d5_ub.cpp`: an earlier, weaker upper bound (D_5 < 209/20), superseded.
- `lean/`: Lean sources only (no build directories): `HKZ5/`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `scripts/AuditAxioms.lean`.
- `search/`: floating-point search code and its outputs. It found the candidates and is not part of any proof.
- `logs/`: output of every command below, run on 4 December 2026 in a fresh folder unzipped from this package. Local paths are replaced by `<fresh>` / `<home>`.

## How to verify

From the top folder of the unzipped package (C++20 compiler, Python 3 standard library):

    c++ -std=c++20 -O3 -pthread -o vc exact_d5_verify/verify_cert_cleanroom.cpp
    ./vc exact_d5_cpp/cert_d5_exact

Expected: exit code 0 and the lines `Target : 328125/32768`, `Encoded nodes : 4776505`, `Total leaves : 2383620`. The verifier reads the target from `manifest.txt`, so check that the printed target is 328125/32768. Runtime 9 s on an Apple M5 Max, 18 cores (25 s when built with `-fsanitize=address,undefined`).

    python3 exact_d5_verify/verify_rules_and_local_py.py
    python3 exact_d5_theory/certify_wide_local_box.py

Expected: exit code 0; the first ends with `ALL PURE-PYTHON EXACT FRACTION CHECKS PASSED`. Runtime 15 s and 0.5 s.

    c++ -std=c++20 -O3 -pthread -o prove exact_d5_cpp/prove_d5_exact.cpp
    ./prove --threads 18 --verify-cert exact_d5_cpp/cert_d5_exact
    ./prove --threads 18 --local-amp --prove 328125/32768

Expected: `Verdict: VERIFIED_PASS | ... nodes: 4776505 | leaves: 2383620 | bytes: 15586392` (3 s) and `Status: CERTIFIED | ... unresolved: 0` (12 s).

    python3 verify_py/verify_hkz.py --beat 625/64 theory/witness_d5_exact.json
    python3 verify_py/verify_hkz.py --suite theory/family_d6_d8_witnesses.json
    c++ -std=c++20 -O3 -o vh verify_cpp/verify_hkz.cpp && ./vh theory/witness_d5_exact.json

Expected: exit code 0, with `Delta(B) [exact] = 328125/32768` (Python) and `Exact reduced rational : 328125/32768` (C++). Under 1 s each. (`--suite theory/controls_and_tampers.json` and `theory/family_a_n4_to_n12.json` also exit 0: they contain inputs that must fail, and the checker asserts that they do.)

    cd lean && lake build && lake env lean --run scripts/AuditAxioms.lean HKZ5

Expected: the build succeeds, and `HKZ5.exists_hkz_basis_5d_literal -> axioms: [Classical.choice, Quot.sound, propext]`. Runtime 23 s + 32 s with Mathlib already built (Lean v4.34.1; the Mathlib revision is pinned in `lake-manifest.json`; fetching and building Mathlib the first time takes much longer).

Program output uses the numbering of the supporting notes: Theorems 1-4 of `exact_d5_theory/LOCAL_AND_ELIMINATION_PROOFS.md` are Proposition 3(a)-(d) of the paper, and Lemmas 3 and 4 of `paper/technical_report.md` are Lemmas 4 and 5 of the paper.

What is checked: every verdict line comes from an assertion that can fail, and altered inputs are rejected (see the paper, Section 7). The programs check the identities and finite inequalities the proofs reduce to; they do not check the prose proofs of the lemmas. The Python verifier replays a sample of 4,731 certificate boxes; the C++20 verifier and the prover replay all of them.

## Limits

Only the lower bound is formalised. The analytic lemmas behind the upper bound are proved in the paper and in `paper/technical_report.md`; they have not been checked by specialists. The proof uses D_2 = 4/3 and D_3 = 25/12 (Porter, Dable-Heath and Ling, 2024) and D_4 = 4375/1024 (Li, arXiv:2608.22943, a preprint) without re-proving them. Text and code were produced with substantial help from AI systems; the author directed the work.

Paper: CC BY 4.0. Code, certificate and Lean sources: MIT (see LICENSE).
