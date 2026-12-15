# Exact covering data for three Frank–Kasper point sets, and certificates for the initial steps of the lattice covering problem in dimension 7

Paper, certificates and verifiers for the note of the same name (A. R. Pullagurla, 2026).

Conventions: Θ = κ_n μ^n · (point density), γ = μ/ρ = 2μ/λ₁ (μ covering radius, ρ packing radius).

## Results

**Dimension 3 (negative results).** Exact values for the point sets of A15, C15 and one
deformation of A15 (cubic lattice constant 1), compared with the body-centred cubic lattice:

| set | μ² | λ₁² | γ | Θ |
|---|---|---|---|---|
| BCC (A₃*) | 5/16 | 3/4 | 1.290994 | 1.463503 |
| A15 | 25/192 | 1/4 | 1.443376 | 1.574479 |
| A15 deformed, x = 6/25 | 472827/3610000 | 144/625 | 1.507948 | 1.588441 |
| C15 | 97/1536 | 1/8 | 1.421560 | 1.595404 |

All three are worse than BCC in both Θ and γ. For γ this is a special case of Böröczky's
theorem (1986). The deformed set has symmetry group Pm-3 and is not the Weaire–Phelan cell
centres (those are A15 itself). We searched for the A15 and C15 values on 2026-11-28
(arXiv:2609.30513, arXiv:math/0403272, web searches) and did not find them; the search was
not exhaustive and no priority is claimed.

**Dimensions 5 and 6.** Exact re-certification of three non-lattice periodic sets of Ahrend
and Dutour Sikirić (arXiv:2609.30513). The records are theirs.

**Dimension 7 (initial steps of Garber's method, arXiv:2611.28562, for the lattice L₇ᶜ).**
L₇ᶜ is the best known covering among lattices only; arXiv:2609.30513 has a non-lattice
periodic set in R⁷ with Θ ≈ 2.734541.

- Theorem 5: exact data of Q₇ᶜ (det = 2·11⁶, μ² = 15/2, Θ = 225√15 π³/9317 ≈ 2.900024) and a
  rational dual certificate (weights 1/960 and 1/2880 on 2520 simplices) showing that
  (2/15)·Q₇ᶜ is the unique maximiser of det Q subject to those simplices having circumradius
  ≤ 1. This is not a new statement: that L₇ᶜ is locally optimal is Theorem 11.11 of
  Schürmann and Vallentin (arXiv:math/0403272), and uniqueness in the closed secondary cone
  follows from their Proposition 9.2. Only the explicit rational weights are added here.
- Proposition 6: under the hypotheses of Garber's method there are 1,467,159 candidate edges
  and 214 possible types of pairs of adjacent unimodular Delaunay simplices.
- Proposition 7: exact certificates excluding 191 of the 214 types. 23 are not excluded by
  the pair test (3 of them occur for L₇ᶜ).
- Proposition 8: an explicit configuration of 650 simplices with six facet types that the
  determinant relaxation does not exclude. Each is a Delaunay simplex of the form Q_w given
  in the file. The covering radius of Q_w is not computed, so this says nothing about
  whether a thinner lattice covering exists.

## What this paper does not show

- It does not show that L₇ᶜ is the thinnest lattice covering of R⁷. Missing: simplices of
  normalized volume 2, the 20 additional facet types, and the final global step
  (Section 3.4 of the paper). Nothing is shown about non-lattice coverings of R⁷.
- Theorem 5 repeats Schürmann–Vallentin's Theorem 11.11 and Proposition 9.2.
- In dimension 3 only three point sets are treated; for γ the result is a special case of
  Böröczky's theorem.
- Propositions 6 and 7 concern unimodular simplices only and use our transfer of Garber's
  lemmas from dimension 6 to 7, which nobody else has reviewed. For 20 of the 23 remaining
  facet types the failure of the pair test is floating-point only.
- The C++ verifier is a port of the Python verifier, not an independent check. Theorem 5(c),
  Proposition 6 and Proposition 8(a),(e) rest on `verify/supplementary_checks.py` alone, a
  single implementation (it reproduces Garber's counts in dimension 6: 17822 edges,
  23 types). The note has not been refereed.

## Files

| Path | Contents |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | The paper |
| `data/x25_d3_*.json` | Delaunay orbit certificates for BCC, A15, deformed A15 (file name `WeairePhelan_x6_25`), C15 |
| `data/x25_d5_*.json`, `data/x25_d6_*.json` | The three Ahrend–Dutour Sikirić sets |
| `data/f4_L7c_Q7c_orbit_cert.json` | Delaunay orbit certificate of Q₇ᶜ and the dual certificate (2520 simplices) |
| `data/f4_7d_step2_facet_screen_certs.json` | The 214 facet types; dual certificates for 191 of them |
| `data/f4_7d_650simplex_6type_witness.json` | The 650-simplex configuration and the matrix Q_w |
| `verify/verifier_v1_py.py` | Verifier V1: Python, integers and `fractions` only |
| `verify/verifier_v2_cpp.cpp` | Verifier V2: a C++20 port of V1 with its own big-integer and rational types (not independent of V1) |
| `verify/supplementary_checks.py` | Checks S1–S6 (single implementation; imports V1's exact enumeration) |
| `verify/run_verify.sh` | One command that runs all three |
| `logs/run_verify.log` | Log of our run on this archive |

The certificate files contain only integers and fractions written as strings. Program
output and file names use working labels from the search ("Weaire-Phelan (Pm-3n, x=6/25)"
for the deformed A15 set, which has symmetry Pm-3 and is not Weaire–Phelan; "Garber Step-2";
"SC optimality" for the dual certificate of Theorem 5(b); "Clean-Room" in the banner of the
C++ port). The paper states what each check proves.

## How to verify

    ./verify/run_verify.sh

Needs `python3` (standard library only) and a C++20 compiler. Each of the two verifiers
prints ten `[PASS]` lines and rejects seven corrupted certificates; the supplementary script
prints six `[PASS]` lines. Expected last line:

    == ALL CHECKS PASSED ==

Runtime: 60 seconds (measured 2026-11-28) on an Apple M5 Max laptop (one core used).

## AI disclosure

The certificates were found by computer search, and the programs and the paper were produced
with substantial help from AI assistants, including Claude (Anthropic) and Gemini (Google).
The claims rest on the exact certificates and the written arguments.

## License

Code: MIT (see `LICENSE`). Paper and data: CC BY 4.0.
