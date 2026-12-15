# An explicit near-cube radius for Hadwiger's covering problem (Lean 4 verified)

Aditya Reddy Pullagurla (decomposition.ai), 3 December 2026.

## What this proves

Let Q_n = [-1,1]^n and let K be a convex body in R^n (n >= 2) that is not a parallelotope.

- Theorem A: if (1 - 1/(8n)) Q_n ⊆ A(K) + b ⊆ Q_n for some invertible linear A and vector b, then K is illuminated by 2^n - 1 directions, and it is covered by 2^n - 1 smaller homothets with one common ratio. Hence c(K) <= 2^n - 1. On paper (not in Lean), this gives c(K) <= 2^n - 1 whenever d_BM(K, Q_n) < 1 + 1/(16n-1).
- Theorem B: the same conclusion holds if (1 - 1/(16n)) Q_n ⊆ A((K-K)/2) ⊆ Q_n.
- Theorem C (n = 3): the conclusion c(K) <= 7 holds with the ratio 19/20 in place of 1 - 1/24, and with 39/40 in the difference-body form.
- Corollary D (n = 3, internal Lean lemma): if (K-K)/2 is in John's position with mean half-width > 3/2 - 10^-12, then c(K) <= 7.

These give an explicit radius for the theorem of Livshyts and Tikhomirov (Discrete Comput. Geom. 2020, arXiv:1710.05070), whose radius delta(n) is not explicit. The construction follows theirs. Details, prior work and limits are in `paper/hadwiger-near-cube-explicit.pdf`.

## Contents

- `paper/`: the paper (`.md` source and `.pdf`). `PROOF_nd.md` and `PROOF_3d.md` contain the full step-by-step arguments.
- `lean_nd/`: Lean project for Theorems A and B. It depends only on Mathlib.
  - `NearCubeNdChallenge.lean`: the statements, written with Mathlib definitions only. This is the audited interface.
  - `NearCubeNdSolution.lean`: the proofs.
  - `Solution/Nd/*.lean`: the supporting lemmas.
- `lean_3d/`: Lean project for Theorem C and Corollary D.
  - `NearCubeChallenge.lean` and `NearCubeSolution.lean`: the audited interface and its proofs.
  - `Solution/NearCube/*.lean`: the new proofs.
  - `Solution/Lassak/*.lean`: from our earlier record, doi:10.5281/zenodo.24734429. Only `DualIllum.lean` is used here.
  - All other `Solution/*` modules, together with `Challenge.lean`, `ChallengeAudit.lean`, `config.json` and `README.md`, are the unchanged Lean formalization shipped with Aiger, Har-Peled and Žužić, arXiv:2611.32334.
- `lean_*/audit/Axioms.lean`: runs `#print axioms` for the audited theorems and the main internal lemmas.
- `lean_*/audit/CompareTypes.lean`: holds a copy of the challenge file with each theorem renamed `chk.<name>`, and checks in the Lean kernel that each solution theorem has exactly the type of its challenge statement.
- `verify/`: numerical sanity checks (NumPy and SciPy). They are not part of the proof.
- `logs/`: build, axiom, type-comparison and verifier logs from 3 December 2026. Local paths have been removed.

## How to verify

Tested with Lean v4.33.1 and Mathlib v4.33.1 on an Apple Silicon Mac. Install elan first. `lake exe cache get` downloads the prebuilt Mathlib.

    cd lean_nd
    lake exe cache get
    lake build NearCubeNdChallenge NearCubeNdSolution   # ~35 s after cache; "Build completed successfully (3099 jobs)"
    lake env lean audit/Axioms.lean                    # every line: [propext, Classical.choice, Quot.sound]
    lake env lean audit/CompareTypes.lean              # 4 lines: typesEqual=true isThm=true lp=[]

    cd ../lean_3d
    lake exe cache get
    lake build NearCubeChallenge NearCubeSolution      # ~130 s after cache; "Build completed successfully (8728 jobs)"
    lake env lean audit/Axioms.lean                    # every line: [propext, Classical.choice, Quot.sound]
    lake env lean audit/CompareTypes.lean              # 4 lines: typesEqual=true isThm=true lp=[]

    cd ..
    python3 verify/verify_nd_near_cube.py              # ~1 s, ends "ALL AUDITS PASSED!"
    python3 verify/verify_near_cube_7.py               # ~4 s, ends "ALL AUDITS PASSED."

The only `sorry` warnings come from the challenge files and from the `chk.` copies in `CompareTypes.lean`. They are expected, because those files contain statements only.

## Limits

- The radius is explicit, but we do not know whether it is optimal.
- For n = 2 the result is contained in Levi's theorem (1955).
- Specialists have not reviewed this work.
- The text and Lean code were produced with substantial help from AI systems; the author directed the work.

## License

Paper and text: CC BY 4.0. Code: MIT. The upstream files of arXiv:2611.32334 keep their authors' terms.
