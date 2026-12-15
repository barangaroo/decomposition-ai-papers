# Hadwiger's covering problem for centrally symmetric bodies in R^3: parallelepipeds need 8 smaller homothets, every other body needs at most 6 (Lean 4 verified), with an application to six smaller balls in three-dimensional normed spaces

Aditya Reddy Pullagurla (decomposition.ai), v5, 5 December 2026. DOI 10.5281/zenodo.24734429 (all versions). Preprint, not peer reviewed.

What changed since v4: a new section (Theorem 3, Proposition 4) on three-dimensional normed spaces. A centrally symmetric compact convex set of diameter D is covered by six closed balls of diameter smaller than D, unless it and the unit ball are homothetic parallelepipeds, which need eight. Corollary 5 (paper only) extends the count to bounded centrally symmetric sets via their closed convex hulls. The new Lean file `lean/CubeCover.lean` proves the six-ball cover of the cube with two opposite corners cut away, and the exact covering radius of the example that shows it is sharp. The proofs of Theorems 1 and 2 are unchanged from v4; in their Lean files only docstrings changed (they no longer name a conjecture), and the kernel statements are identical to v4 (checked with `audit/CompareTypes.lean` against the v4 `ChkStmt.lean`).

Package contents
- `paper/PROOF.md`, `paper/three_pairs_symmetric_3d.pdf`: the paper (Theorem 1: sharp 12-length 2-cut shadow theorem; Theorem 2: three opposite pairs; Theorem 3 and Proposition 4: six smaller balls in three-dimensional normed spaces).
- `lean/`: Lean 4 (v4.33.1) + Mathlib v4.33.1 project. `LassakChallenge.lean` states the four theorems of Theorem 2 using Mathlib definitions only; `LassakSolution.lean` proves them. `Solution/Lassak/*` is the proof of Theorems 1 and 2; the other `Solution/*` modules are the Lean formalization (John position, short shadow boundary) shipped with Aiger, Har-Peled, Žužić, arXiv:2611.32334. `CubeCover.lean` (new in v5) is self-contained (imports Mathlib only) and ends with `#print axioms` for its seven theorems. Lean file and theorem names use "lassak" as a project label only.
- `lean/audit/`: `Axioms.lean` (#print axioms), `ChkStmt.lean` + `CompareTypes.lean` (check that each solution theorem has exactly the kernel type of the challenge statement).
- `logs/`: build, axiom, type-comparison, mutation-test and numerical-audit logs from a fresh unzip, 6 December 2026 (Apple Silicon macOS).
- `verify/verify_theorem.py` + `data/x60_benchmark_suite.json`: numerical sanity audit of Theorems 1 and 2 (NumPy/SciPy, floating point). It is not part of the proof, does not test Theorem 3, Proposition 4 or Corollary 5, and exits with code 2 if the benchmark file is missing.

Verify
    cd lean && lake exe cache get && lake build LassakChallenge LassakSolution CubeCover
    lake env lean audit/Axioms.lean        # expect [propext, Classical.choice, Quot.sound] for all four
    lake env lean -o .lake/build/lib/lean/ChkStmt.olean audit/ChkStmt.lean
    lake env lean audit/CompareTypes.lean  # expect typesEqual=true for all four
    sh scripts/check_clean_proof_files.sh  # static scan of the proof files; expect CLEAN
    cd .. && python3 verify/verify_theorem.py   # 43 s (v4 run) to 265 s (v5 run, shared machine); see logs/
The CubeCover build prints the axioms of its seven theorems; each list is [propext, Classical.choice, Quot.sound]. See `logs/` for runtimes.

What the Lean files do not check: the reduction in Theorem 3 from an arbitrary three-dimensional norm to the two formal statements (the inclusion of a centrally symmetric set of diameter 2 in the unit ball, the linear change of coordinates, the choice of an omitted cube corner), the assembly of Part 1 from the formal Theorem 2, Part 3 (the eight-ball cover and the eight-set lower bound), the diameter, interior and six-vertex statements of Proposition 4, and Corollary 5 are proved in the paper only.

Limits: the results cover centrally symmetric sets only; c(K) <= 6 for general non-parallelepiped 3D bodies is not addressed. Specialists have not reviewed the note. Text and code were produced with substantial help from AI systems; the author directed the work. The formal proofs are checked by the Lean kernel.
