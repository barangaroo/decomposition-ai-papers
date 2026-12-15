# A reproduction and audit of Vorobyev's upper bounds 4.268 and 4.266785 for the random 3-SAT threshold

decomposition.ai lab · 2026-11-28

## Abstract

Vorobyev (arXiv:2610.10599, 6 Oct 2026) proves that random 3-SAT with n variables and ⌊4.268 n⌋ clauses is unsatisfiable with probability tending to one, with a Lean 4 proof; the paper states that language models produced much of the argument and code. His repository (release v2.0.1, 20 Oct 2026, no manuscript) proves the same at ⌊4.266785 n⌋. Before Vorobyev, the best rigorous upper bound was 4.4898 (Díaz–Kirousis–Mitsche–Pérez-Giménez, TCS 2009); the cavity prediction is 4.26675 ± 0.00015 (Mertens–Mézard–Zecchina 2006). We checked both versions. Both Lean developments build and use only the three standard axioms, and a second kernel (NanoDa) accepts the v2 final theorem with all its dependencies. We restated the probability model in our own Lean definitions and proved it equal to the author's: n variables, M independent clauses, each a uniformly random ordered triple of distinct variables with fair signs, repeats allowed, M = ⌊αn⌋. For each version, two separately written programs with directed rounding recompute the numerical inequality the Lean proof needs. A referee report on the v1 manuscript, written by an AI agent, found no mathematical error. All checks were made by AI agents of the decomposition.ai lab. For v2 we obtain −714809047867817/2⁸⁰ ≤ Ψ_v2 ≤ −714808969086315/2⁸⁰ ≈ −5.91276 × 10⁻¹⁰.

## What was checked

| # | Check | Outcome |
|---|---|---|
| 1 | Lean build of v1 (`lean/`, sources unchanged since tag v1.0.0) with `lake build SatUpper`, and of v2 (`bound-4266785/`, tag v2.0.1) with `lake build SatFinal` (not the author's `verify.py`); Lean 4.24.0, mathlib pinned by the repository | v1: 2,646 jobs, 6 min 38 s; v2: 2,872 jobs, 7 min 13 s (Apple M5 Max); no errors (logs: `verify/lean_replay/build_v1.log`, `build_v2.log`) |
| 2 | `#print axioms` from our own audit files (not the author's script) on `SatUpper.satisfiabilityProbability_4268_tendsto_zero` and `SatFinal.satisfiabilityProbability_tendsto_zero` | `propext`, `Classical.choice`, `Quot.sound` only (`verify/lean_replay/Audit_v1.out`, `Audit_v2.out`) |
| 3 | Second kernel: export by `lean4export` (exporter version 3.1.0, the branch for Lean 4.24.0) of the v2 final theorem with all dependencies (287 MB), checked by NanoDa 0.4.17 | 44,338 declarations, no errors, only the three axioms, 20 min 11 s (`verify/kernel2/nanoda.log`; versions and commits: `verify/kernel2/versions.txt`). con-ron stopped at `Nat.ble` ("declined: nonstandard structural Nat operation", `kernel2/conron.log`), so it gives no verdict |
| 4 | Statement fidelity (`verify/lean_fidelity/`) | Lean proves that the author's probability equals our own restatement (written without the author's definitions, and also under the opposite sign convention; `lean_fidelity/skeptic/SkepticV1.lean`, `SkepticV2.lean`): M-tuples, repeats allowed, of ordered triples of distinct variables with uniform signs; a clause is satisfied iff some literal is true; M = ⌊αn⌋ as the real floor. Lean proves the v2 probability function equal to the v1 one for all n, M (against the textually identical copy of v1's definition in the v2 tree; a byte-identical copy of v1 `Model.lean` was compiled separately). Sanity theorems: one clause on n = 3 is satisfiable; the 8 sign patterns on one triple are unsatisfiable and every 7 of them are satisfiable; probability = 1 at n = 3, M = 1, 2; 0 < P(3, 8) < 1. That uniform ordered triples give the same law as uniform unordered sets is argued on paper (6 orderings each), not in Lean |
| 5 | v1 certificate, verifier A: the paper's Section 6 recipe in exact rationals, written from the manuscript only | V + W = −1.11680053026541820 × 10⁻⁵ ≤ −10⁻⁵ (exact fraction in `verify/v1_fraction/result_v1.json`) |
| 6 | v1 certificate, verifier B: decimal interval arithmetic with directed rounding, Taylor exponential, 600-term log with tail bound | Ψ₁₂₈(4.268) ≤ −1.120254523842975930 × 10⁻⁵ (two-sided enclosure; the endpoints agree to all 31 printed digits, `verify/v1_decimal/run_p130_T128.txt`) |
| 7 | v2 certificate, verifier C: exact rational moments of the coin density, own exponential enclosures, own proved tail bound; the author's polynomial P checked exactly to satisfy P(0) = 0, P′ = 2R − (1−x)R² | Ψ_v2 ∈ [−714809047867817, −714808969086315]/2⁸⁰ (`verify/v2_fraction/run_main.txt`) |
| 8 | v2 certificate, verifier D: 600-digit decimal fixed-point intervals, own moment recurrence | with our own degree-192 minorant P_D: Ψ(P_D) ≤ −714808969048243/2⁸⁰. With the author's P: Ψ_v2 ∈ [−5.912761860607202, −5.912761208757244] × 10⁻¹⁰, which agrees with verifier C to 14 digits |
| 9 | Referee report on the v1 manuscript, every display and lemma (`verify/referee_math/REFEREE.md`) | no mathematical error; gaps in exposition only: the passage from the local inequality to the inequality for f, absolute convergence in Lemma 4.1, and monotonicity in the number of clauses, which the paper uses but does not state |

Checks 4–9 were each re-examined by a separate reviewer who tried to refute them; their notes are in the `skeptic/` subfolders, and none changes an outcome above. Check 2 was reproduced in `verify/lean_fidelity/skeptic/` (SkepticV1.log, SkepticV2.log). Checks 1 and 3 were run once and were not re-examined.

The author's Python certificate gives Ψ_v2 ≤ −711954580248631/2⁸⁰, and the Lean witness (the one the theorem rests on) gives −711954580246485/2⁸⁰. Both are valid but looser bounds: the author's correction tail after H = 512 is 1.7699 × 10⁻¹¹ against 1.7422 × 10⁻¹¹ in our computation.

Note for anyone quoting names from the v2 tree: it ships a modified copy of the v1 library in which `SatUpper.CandidateUpperBound` refers to density 4.267 and is proved only under hypotheses. The v2 theorem is `SatFinal.satisfiabilityProbability_tendsto_zero`.

## Context: why the bound stops near 4.2667

Summing the series, the certificate functional at T = ∞ is Ψ = E log(A + B − AB) − 2α E log(1 − R₁R₂R₃). Rewritten in cavity-bias messages, this is the zero-energy survey-propagation complexity (Mézard–Zecchina 2002, in the form of MMZ 2006, eqs. (3)–(5)) with the law of R as the law of the cavity bias (derivation in `verify/referee_cavity/EXPLAIN.md`; the identity is exact algebra, equality with the complexity holds at the fixed point). Under the 1RSB conjecture this method therefore cannot certify densities below the cavity threshold. 4.266785 lies 7/200000 above the cavity value 4.26675, which is 0.23 of its stated error bar of 0.00015 (MMZ give the bar as 2σ of the run-to-run spread, so this is 0.47σ). For the v2 density and the author's P, Ψ_v2 is positive at α = 4.266784993608 and negative at α = 4.266784993609 (rigorous enclosures; we did not prove the zero is unique). So 4.266785 is within 10⁻⁸ of the lowest density this pair (ρ, P) can certify.

## Related work

- Y. R. Pei (Zenodo, 10 Nov 2026) ports the method to k = 4–7 (certified 9.9325, 21.1175, 43.372, 87.786; no Lean) and recomputes the v1 certificate value with separately written code for the same functional. We found no other independent check of either version: 0 citations in OpenAlex and Semantic Scholar on 2026-11-28; no issues on the repository; no arXiv v2.
- With our own code we recomputed the certificate values of Pei's four main rows and matched his printed values (`verify/ksat_extension/skeptic/pei_k*.log`). We checked his arithmetic only, not his general-k reduction, which is not formally verified; our own k = 4–7 certificates (9.935, 21.13, 43.38, 87.875) are weaker than Pei's and are not claimed.

## What this does not show

- It does not show that the limiting threshold equals 4.2667 or any value; the bound is one-sided.
- The human-level argument for v2's continuous coin law and polynomial minorant was read through its Lean statements only; v2 has no manuscript to referee.
- The second-kernel check (NanoDa) covers v2 only; v1 was checked by the Lean kernel alone. con-ron gave no verdict.
- The verifiers and referees are AI agents of one lab, working from the same sources; they are independent of the author's code, not of each other's model family. No human specialist has read this note.
- Scope of the Lean theorems: they hold for exactly M = ⌊αn⌋ clauses in the model with repeats allowed. The transfer to the model without repeated clauses, and monotonicity to every M ≥ ⌊αn⌋, are standard and remarked in the v1 manuscript, but neither is formalized and we did not check them in Lean.
- Trust base of the Lean checks: `lake exe cache get` downloads compiled Mathlib, which the local build does not re-check. The author's files were compiled and kernel-checked on our machine. For v2, NanoDa re-checked the whole dependency closure, Mathlib included. For v1, the Mathlib part rests on the cache and the Lean kernel.
- The numerical verifiers recompute the inequality that the Lean kernel already decides. They are cross-checks, not premises. Verifier C uses the author's P and the author's moment closed form and tail constant 315/221 (each re-derived); verifier D finds its own P, using the author's construction P′ = 2R − (1−x)R².
- The Context section is heuristic. The identity with the SP functional is exact algebra, but the conclusion about the cavity threshold rests on the unproven 1RSB conjecture, and our own population dynamics cannot locate α to within 3.5 × 10⁻⁵.

## How to verify

Lean: `git clone https://github.com/yamelton/sat-upper-4268 && cd sat-upper-4268 && git checkout v2.0.1`. For v2: `cd bound-4266785/lean && lake exe cache get && lake build SatFinal && lake env lean <deposit>/verify/lean_replay/Audit_v2.lean`; for v1: `cd lean && lake exe cache get && lake build SatUpper && lake env lean <deposit>/verify/lean_replay/Audit_v1.lean`. Expected output: the statements in `Audit_v*.out` and the three axioms. Certificates (standard library only, a few seconds each): `python3 -I verify/v1_fraction/v1_certificate.py`; `SAT_REPO=<clone>/bound-4266785 python3 -I verify/v2_fraction/psi_v2.py`.

## References

- F. Vorobyev, An upper bound of 4.268 for the random 3-SAT satisfiability threshold, arXiv:2610.10599 (v1, 6 Oct 2026); software github.com/yamelton/sat-upper-4268, tags v1.0.0 (Zenodo 10.5281/zenodo.23120101) and v2.0.1.
- S. Mertens, M. Mézard, R. Zecchina, Threshold values of random K-SAT from the cavity method, Random Struct. Alg. 28 (2006) 340–373, doi:10.1002/rsa.20090, arXiv:cs/0309020.
- J. Díaz, L. Kirousis, D. Mitsche, X. Pérez-Giménez, On the satisfiability threshold of formulas with three literals per clause, Theor. Comput. Sci. 410 (2009) 2920–2934, doi:10.1016/j.tcs.2009.02.020.
- M. Mézard, R. Zecchina, Phys. Rev. E 66, 056126 (2002).
- Y. R. Pei, Upper bounds on the random k-SAT threshold for k = 4, 5, 6, 7 from exact interpolation certificates, Zenodo, 10.5281/zenodo.24122329 (version 10.5281/zenodo.24122330), 10 Nov 2026.
