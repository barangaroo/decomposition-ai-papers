# Referee report on `note/verification_note.md` (X-107, draft 2026-11-28)

Referee: adversarial referee subagent, 2026-11-28. Nothing under `lit/` was modified and no `lake` command was run.
I ran `verify/v2_fraction/psi_v2.py` once from a scratch directory (`python3 -I`); it reproduced `run_main.txt` exactly.

## Verdict

**Publishable after the listed edits.** The mathematics and almost every number check out against the files. The
problems are wording: one error of direction (item 1), several overclaims ("independent", "exact", "proved in Lean
that the model is standard", "each check was rerun"), numbers that have no source file in the campaign (item 7),
reproduction instructions that will not work outside this Mac (item 13), and gaps in "What this does not show".

## What I checked, and against what

| Claim in the note | Source checked | Result |
|---|---|---|
| Lean statements (v1 `1067*n/250`, v2 `SatKUpper.Model.satisfiabilityProbability 3 n (853357*n/200000)`) | `verify/lean_replay/Audit_v1.out`, `Audit_v2.out`; NanoDa pretty-print in `kernel2/nanoda.log` | match, read literally; ℕ division = floor (proved in `lean_fidelity`) |
| Three axioms only | `Audit_v1.out`, `Audit_v2.out`, `lean_fidelity/skeptic/SkepticV1.log` | match |
| NanoDa: 44,338 declarations, no errors, 20 min 11 s, three axioms | `kernel2/nanoda.log` (`Checked 44338 declarations with no errors`, `20:10.89 total`) | match |
| Export 287 MB | `export.ndjson` = 287,224,926 bytes | match |
| "lean4export 4.24.0" | export header: exporter `lean4export` **version 3.1.0**, Lean 4.24.0 | wording wrong (item 8) |
| NanoDa 0.4.17 | no file in the campaign records this version | unsourced (item 7) |
| con-ron "unsupported definition shape in this Lean version" | `kernel2/conron.log`: "declined: nonstandard structural Nat operation [at def Nat.ble, fold position 136]" | paraphrase adds "in this Lean version" (item 8) |
| v1: 2,646 jobs, 6 min 38 s; v2: 2,872 jobs, 7 min 13 s | no build log anywhere in the campaign or the lab tree | unsourced (item 7) |
| v1 tag | `git diff --stat v1.0.0 HEAD -- lean/` empty; HEAD = v2.0.1 = 0068195 | match |
| V+W = −1.11680053026541820e−5 | `v1_fraction/result_v1.json` `VW_dec` −0.0000111680053026541820338… | match (truncated toward 0, still a valid upper bound) |
| Ψ₁₂₈(4.268) ≤ −1.120254523842975930e−5 | `v1_decimal/run_p130_T128.txt` | match; but "width < 10⁻⁹⁰" is not printed anywhere (item 9) |
| Ψ_v2 ∈ [−714809047867817, −714808969086315]/2⁸⁰ | `v2_fraction/run_main.txt`, reproduced by me | match; −714808969086315/2⁸⁰ = −5.91276…e−10 |
| D: ≤ −714808969048243/2⁸⁰ "with our P; the author's P gives the same interval" | `v2_decimal/skeptic/poly_v4.out`, `author_poly_check.json` | own-P value matches; author's P gives [−5.912761860607202, −5.912761208757244]e−10, equal to 14 significant digits, not "the same interval" (item 10) |
| Author's value −711954580248631/2⁸⁰ | `bound-4266785/certificate/polynomial-certificate.json`, README l.64 | this is the **Python** value; the Lean witness is −711954580246485/2⁸⁰ (item 11) |
| Tails 1.7699e−11 vs 1.7422e−11 after H = 512 | `v2_decimal/skeptic/SKEPTIC.md` §4, `corr.out` | match |
| Zero of Ψ_v2 in [4.266784993608, 4.266784993609] | `v2_fraction/NOTES.md` §7, `skeptic/run_alpha_*` | bracket matches; **"largest" is wrong, it is the smallest** (item 1) |
| MMZ 4.26675 ± 0.00015, error bar = 2σ | MMZ arXiv cs/0309020 v2 text, eq. (43) (`referee_cavity/refs/MMZ.txt`) | match; DOI 10.1002/rsa.20090, RSA 28 (2006) 340–373 |
| 7/200000, 0.23 of error bar | exact arithmetic | match (7/30 = 0.233) |
| DKMP 4.4898, TCS 2009 | OpenAlex: DOI 10.1016/j.tcs.2009.02.020, "On the satisfiability threshold of formulas with three literals per clause"; 4.4898 in the abstract (lit agent, skeptic) | match |
| Vorobyev arXiv 6 Oct 2026, ⌊4.268n⌋, w.h.p., Lean 4 | `main.tex` abstract and Thm 1.1; literature skeptic (arXiv API) | match |
| Repo v2.0.1, 20 Oct 2026, no manuscript | repo README ("The manuscript revision will be published separately"); tag date 2026-10-20 | match |
| Pei: 10 Nov 2026, k = 4–7, 9.9325/21.1175/43.372/87.786, no Lean, recomputes v1 value | `literature/web/pei_2026_ksat.txt` (abstract, Table 2, l.733 "not formally verified"); Zenodo JSON publication_date 2026-11-10 | match. 24122329 is the concept DOI; version DOI 24122330 |
| "We independently recertified Pei's four rows" | `ksat_extension/skeptic/pei_k*.log` | arithmetic recomputed for the four main rows; Pei's general-k reduction was not checked (item 12) |
| "Each check was rerun by a separate reviewer" | skeptic folders exist for rows 4–9 only; none for `kernel2/`, `lean_replay/` or the builds | false for rows 1 and 3 (item 5) |
| Referee report gaps | `referee_math/REFEREE.md` lists G1–G6 | note omits G3 (monotonicity in m), which bears on scope (item 14) |

## Required edits (with exact replacement text)

**1. Context section: direction error.** Ψ_v2 decreases in α, so the certificate works *above* its zero. The zero is
the lowest density this (ρ, P) pair can certify, not the largest.
Replace
> For the v2 density and the author's P, the zero of Ψ_v2 lies in [4.266784993608, 4.266784993609], so 4.266785 is about the largest density this certificate supports.

with
> For the v2 density and the author's P, Ψ_v2 is positive at α = 4.266784993608 and negative at α = 4.266784993609 (rigorous enclosures; we did not prove the zero is unique). So 4.266785 is within 10⁻⁸ of the lowest density this pair (ρ, P) can certify.

**2. Title: "Independent" overclaims.** The verifiers are AI agents of one lab, verifier C uses the author's P and
closed forms, and v2 has no manuscript.
Replace the title with
> A reproduction and audit of Vorobyev's upper bounds 4.268 and 4.266785 for the random 3-SAT threshold

**3. Abstract, sentence beginning "We checked both versions".** Three overclaims: "proved in Lean that the formal model is
standard random 3-SAT" (Lean can only prove equality with our own restatement; ordered-vs-unordered triples was argued on
paper), "independently written exact verifiers" (B and D are decimal interval arithmetic, and the verifiers are not
independent of each other's model family), and "a line-by-line referee report finds no error" (v1 only, by an AI agent).
Replace from "We checked both versions:" to the end of the abstract with
> We checked both versions. Both Lean developments build and use only the three standard axioms, and a second kernel (NanoDa) accepts the v2 final theorem with all its dependencies. We restated the probability model in our own Lean definitions and proved it equal to the author's: n variables, M independent clauses, each a uniformly random ordered triple of distinct variables with fair signs, repeats allowed, M = ⌊αn⌋. For each version, two separately written programs with directed rounding recompute the numerical inequality the Lean proof needs. A referee report on the v1 manuscript, written by an AI agent, found no mathematical error. All checks were made by AI agents of the decomposition.ai lab. For v2 we obtain −714809047867817/2⁸⁰ ≤ Ψ_v2 ≤ −714808969086315/2⁸⁰ ≈ −5.91276 × 10⁻¹⁰.

**4. Abstract, DKMP sentence.** Vorobyev's 4.268 is itself unrefereed, so "previous published" is ambiguous.
Replace
> The previous published rigorous upper bound is 4.4898 (Díaz–Kirousis–Mitsche–Pérez-Giménez 2009);

with
> Before Vorobyev, the best rigorous upper bound was 4.4898 (Díaz–Kirousis–Mitsche–Pérez-Giménez, TCS 2009);

**5. "Each check was rerun by a separate reviewer".** False: no skeptic exists for checks 1 and 3, and check 2 was
reproduced only inside `lean_fidelity/skeptic`.
Replace the paragraph with
> Checks 4–9 were each re-examined by a separate reviewer who tried to refute them; their notes are in the `skeptic/` subfolders, and none changes an outcome above. Check 2 was reproduced in `verify/lean_fidelity/skeptic/` (SkepticV1.log, SkepticV2.log). Checks 1 and 3 were run once and were not re-examined.

**6. Row 4 (statement fidelity): scope of "Lean proves".** Make clear what is proved in Lean and what is argued on paper.
Replace the Outcome cell of row 4 with
> Lean proves that the author's probability equals our own restatement (written without the author's definitions, and also under the opposite sign convention; `lean_fidelity/skeptic/SkepticV1.lean`, `SkepticV2.lean`): M-tuples, repeats allowed, of ordered triples of distinct variables with uniform signs; a clause is satisfied iff some literal is true; M = ⌊αn⌋ as the real floor. Lean proves the v2 probability function equal to the v1 one for all n, M (against the textually identical copy of v1's definition in the v2 tree; a byte-identical copy of v1 `Model.lean` was compiled separately). Sanity theorems: one clause on n = 3 is satisfiable; the 8 sign patterns on one triple are unsatisfiable and every 7 of them are satisfiable; probability = 1 at n = 3, M = 1, 2; 0 < P(3, 8) < 1. That uniform ordered triples give the same law as uniform unordered sets is argued on paper (6 orderings each), not in Lean.

**7. Rows 1 and 3: unsourced numbers.** No file in the campaign records the job counts, build times or the NanoDa
version. Add the logs, or drop the numbers. If logs are added as `verify/lean_replay/build_v1.log`,
`build_v2.log` and `verify/kernel2/versions.txt` (tool versions and commit hashes), keep the numbers and append to row 1:
> (logs: `verify/lean_replay/build_v1.log`, `build_v2.log`)

and to row 3:
> (versions and commits: `verify/kernel2/versions.txt`)

If not, replace the row 1 Outcome cell with
> both build with no errors (Lean 4.24.0)

and in row 3 replace "NanoDa 0.4.17" with "NanoDa".

**8. Row 3: exporter version and con-ron wording.** Replace the Check cell of row 3 with
> Second kernel: export by `lean4export` (exporter version 3.1.0, the branch for Lean 4.24.0) of the v2 final theorem with all dependencies (287 MB), checked by NanoDa

and replace the sentence beginning "con-ron declined" with
> con-ron stopped at `Nat.ble` ("declined: nonstandard structural Nat operation", `kernel2/conron.log`), so it gives no verdict.

**9. Row 6: "width < 10⁻⁹⁰" is not in any output.** `run_p130_T128.txt` prints the two endpoints, which agree to all 31
printed digits, and a maximum μ_k width of 8.5 × 10⁻⁹².
Replace "(two-sided enclosure, width < 10⁻⁹⁰)" with
> (two-sided enclosure; the endpoints agree to all 31 printed digits, `verify/v1_decimal/run_p130_T128.txt`)

**10. Row 8: "Ψ_v2 … with our P" names a different quantity.** Ψ depends on P; with verifier D's own minorant it is
Ψ(P_D), not Ψ_v2. And the author's P gives an interval equal to C's to 14 digits, not "the same interval".
Replace the Outcome cell of row 8 with
> with our own degree-192 minorant P_D: Ψ(P_D) ≤ −714808969048243/2⁸⁰. With the author's P: Ψ_v2 ∈ [−5.912761860607202, −5.912761208757244] × 10⁻¹⁰, which agrees with verifier C to 14 significant digits

**11. Author's v2 value: there are two.** Replace
> The author's own value for v2 is −711954580248631/2⁸⁰. It is a valid but looser bound:

with
> The author's Python certificate gives Ψ_v2 ≤ −711954580248631/2⁸⁰, and the Lean witness (the one the theorem rests on) gives −711954580246485/2⁸⁰. Both are valid but looser bounds:

**12. Related work: "recertified" overstates.** Replace
> We independently recertified Pei's four rows (`verify/ksat_extension/skeptic/`);

with
> With our own code we recomputed the certificate values of Pei's four main rows and matched his printed values (`verify/ksat_extension/skeptic/pei_k*.log`). We checked his arithmetic only, not his general-k reduction, which is not formally verified;

and replace "recomputes the v1 certificate value" with
> recomputes the v1 certificate value with separately written code for the same functional

**13. "How to verify" will not work outside this machine, and it leaks a local path.** `verify/v2_fraction/psi_v2.py`
(line 17) and `load_poly.py` (line 13) hard-code `<home>/...`. `v1_certificate.py` writes its JSON into the current
directory. `lit/repo` is a lab-internal clone. Before upload: make those paths relative to the script
(`os.path.dirname(__file__)`, repo path taken from an argument), and say what the deposit contains. Then replace the
section body with
> Lean: `git clone https://github.com/yamelton/sat-upper-4268 && cd sat-upper-4268 && git checkout v2.0.1`. For v2: `cd bound-4266785/lean && lake exe cache get && lake build SatFinal && lake env lean <deposit>/verify/lean_replay/Audit_v2.lean`; for v1: `cd lean && lake exe cache get && lake build SatUpper && lake env lean <deposit>/verify/lean_replay/Audit_v1.lean`. Expected output: the statements in `Audit_v*.out` and the three axioms. Certificates (standard library only, a few seconds each): `cd verify/v1_fraction && python3 -I v1_certificate.py`; `cd verify/v2_fraction && python3 -I psi_v2.py <path to bound-4266785>`.

**14. "What this does not show": add four items.** Append
> - Scope of the Lean theorems: they hold for exactly M = ⌊αn⌋ clauses in the model with repeats allowed. The transfer to the model without repeated clauses, and monotonicity to every M ≥ ⌊αn⌋, are standard and remarked in the v1 manuscript, but neither is formalized and we did not check them in Lean.
> - Trust base of the Lean checks: `lake exe cache get` downloads compiled Mathlib, which the local build does not re-check. The author's files were compiled and kernel-checked on our machine. For v2, NanoDa re-checked the whole dependency closure, Mathlib included. For v1, the Mathlib part rests on the cache and the Lean kernel.
> - The numerical verifiers recompute the inequality that the Lean kernel already decides. They are cross-checks, not premises. Verifier C uses the author's P and the author's moment closed form and tail constant 315/221 (each re-derived); verifier D finds its own P, using the author's construction P′ = 2R − (1−x)R².
> - The Context section is heuristic. The identity with the SP functional is exact algebra, but the conclusion about the cavity threshold rests on the unproven 1RSB conjecture, and our own population dynamics cannot resolve α to 3.5 × 10⁻⁵.

**15. Context: error-bar parenthesis, and attribution.** "(two standard deviations)" reads as though 0.23 were two
standard deviations. Also, the complexity formula was checked in MMZ's notation (eqs. (3)–(5)), and Mézard–Zecchina is not
in the reference list.
Replace
> which is 0.23 of its stated error bar of 0.00015 (two standard deviations).

with
> which is 0.23 of its stated error bar of 0.00015 (MMZ give the bar as 2σ of the run-to-run spread, so this is 0.47σ).

Replace "the zero-energy survey-propagation complexity of Mézard–Zecchina" with
> the zero-energy survey-propagation complexity (Mézard–Zecchina 2002, in the form of MMZ 2006, eqs. (3)–(5))

and add to References:
> M. Mézard, R. Zecchina, Phys. Rev. E 66, 056126 (2002).

**16. References: complete the entries.** Replace the References paragraph with
> F. Vorobyev, An upper bound of 4.268 for the random 3-SAT satisfiability threshold, arXiv:2610.10599 (v1, 6 Oct 2026); software github.com/yamelton/sat-upper-4268, tags v1.0.0 (Zenodo 10.5281/zenodo.23120101) and v2.0.1. S. Mertens, M. Mézard, R. Zecchina, Threshold values of random K-SAT from the cavity method, Random Struct. Alg. 28 (2006) 340–373, doi:10.1002/rsa.20090, arXiv:cs/0309020. J. Díaz, L. Kirousis, D. Mitsche, X. Pérez-Giménez, On the satisfiability threshold of formulas with three literals per clause, Theor. Comput. Sci. 410 (2009) 2920–2934, doi:10.1016/j.tcs.2009.02.020. M. Mézard, R. Zecchina, Phys. Rev. E 66, 056126 (2002). Y. R. Pei, Upper bounds on the random k-SAT threshold for k = 4, 5, 6, 7 from exact interpolation certificates, Zenodo, 10.5281/zenodo.24122329 (version 10.5281/zenodo.24122330), 10 Nov 2026.

## Recommended (not required)

- Abstract, first sentence: v1 main.tex (§ "LLM contribution") states that language models drove the argument, the code and
  the text, and that no independent human verification of every step is claimed. One clause such as "(the paper states that
  language models produced much of the argument and code)" would describe the work accurately without misattributing it.
- Row 1: say how v2 was built (`lake build SatFinal`, not the author's `lean/verify.py`).
- Mention that the v2 tree ships a modified `SatUpper` in which `CandidateUpperBound` refers to 4.267 and is proved only
  conditionally (`lean_fidelity/FIDELITY.md` loose end 2). Anyone quoting that name from the v2 tree gets a different density.
- Referee row 9: also list G3 (monotonicity in m is not stated in the paper), since it matters for scope (item 14).
