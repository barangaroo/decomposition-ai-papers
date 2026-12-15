# Ancilla-free photonic pair sources cannot produce |AME(4,3)>, and complex weights do not raise the three-photon GHZ ceilings

Aditya Reddy Pullagurla (Independent Researcher), v2, 28 November 2026.
Paper: `paper/main.pdf` (source `paper/main.tex`).

## Re-run everything

    sh run_all.sh

Needs `python3` (standard library only), a C++17 compiler, and optionally `elan`/`lake` for the Lean part.
Logs of our own run from a fresh unzip of this archive are in `logs/`.

## What is here

| Path | What it checks |
|---|---|
| `x46a/verifier_v1.py` + `x46a/certificates/x46a_certificates.json` | Pair-source part (Theorems 4, 7, 9; Props 6, 8, 10; F_2 census). Pure Python, exact arithmetic, no floats; 7 gates + 10 tamper tests. |
| `v2/verifier_v2_x46a.cpp` | Independently written C++ check of the same claims (55 checks + tampers). |
| `x46b/verifier_v1.py` + `x46b/certs/k333_m1b_d7_rup.drat` | Three-photon part (Theorems 11-14): RUP replay for Model M1b at D=7, g_3(4)=6 search, M2 separator, Jacobian ranks. |
| `v2/verifier_v2_x46b.cpp` | Independent C++ check, including the unreduced g_3(4) search (4,235,092 nodes) and an independent RUP checker. |
| `lean/` | Lean 4 (v4.34.1, Mathlib pinned in `lake-manifest.json`). No `sorry`, no `native_decide`; axioms: propext, Classical.choice, Quot.sound. |

## Scope of the Lean proofs (read this)

- `ame43_no_pair_source_solution`, `ame43_slocc_orbit_no_solution`: the K_4 no-go over integral domains **with 2 != 0**. Characteristic 2 is covered by the written triangle-separator proof (Step 2 case check run by both verifiers), not by Lean.
- `hyper31_ame43_has_solution`: the {0,1} (3+1)-photon construction, over every commutative ring.
- `m1a_9vertex_reduces_to_rigid`: the Model M1a reduction to rigid hypergraphs.
- `m2_tripartite_polychromatic_no_solution`: g_3(m) <= m^2 for Model M2, over every field.
- `liLiu_g3_4_d6_kernel_verified`: only the known lower bound g_3(4) >= 6. The upper bound g_3(4) <= 6 rests on the two independent searches (and CaDiCaL), not on Lean.
- The M1b RUP proof certifies the CNF; the reduction from the algebraic system to that CNF is a written argument (paper, Theorem 12).

## AI assistance

Searches, verifiers, Lean formalizations and the paper draft were produced with substantial help from AI assistants, including Claude (Anthropic). The author directed the work, re-ran every verifier and the Lean build, and checked the arguments.

## License

CC BY 4.0 (see LICENSE).

## Changes in v2

Paper only; certificates, verifiers, Lean project and logs are unchanged from v1.

- Corrected the prior-work attribution: Krenn et al. (arXiv:2611.26300) prove the no-go for even N >= 4 and D >= N, not the general case. The remaining cases are credited to a later Lean proof (Formal Conjectures pull request #6627, open on 28 November 2026, not checked by us).
- Removed an unsupported "with ancillas" from the description of the PyTheus results.
- Added the sections "How to verify" and "What this paper does not show", and shortened the abstract.
- Wording: verbs that overstated a result now say what was done (for example "a computer-assisted search shows").
