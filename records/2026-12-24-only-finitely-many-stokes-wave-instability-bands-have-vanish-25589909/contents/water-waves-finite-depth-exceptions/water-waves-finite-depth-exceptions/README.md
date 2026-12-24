# Only finitely many Stokes-wave instability bands have vanishing leading-order size at each finite depth: unconditional for algebraic e²ʰ, otherwise assuming Schanuel's conjecture

Aditya Reddy Pullagurla (decomposition.ai), 24 December 2026. DOI 10.5281/zenodo.25589909. Preprint, not peer reviewed. Conditional record: some statements assume unrefereed preprints, named below.

## What this archive contains

Small-amplitude finite-depth Stokes waves (pure gravity, no vorticity, flat bottom) are unstable to longitudinal perturbations near infinitely many eigenvalue collisions indexed by p ≥ 2. Berti, Corsi, Maspero and Ventura (arXiv:2405.05854) showed that the p-th unstable isola has horizontal semiaxis |β₁⁽ᵖ⁾(h)|εᵖ + O(εᵖ⁺²) for a nonzero analytic function β₁⁽ᵖ⁾ of the depth h. A depth where β₁⁽ᵖ⁾(h) = 0 is called degenerate for the order p: there the p-th instability band (isola) has vanishing leading-order size. The paper proves:

- **Theorem A (unconditional).** If e²ʰ is algebraic, only finitely many orders p are degenerate at depth h.
- **Theorem B (conditional).** At every depth h > 0 only finitely many orders are degenerate, assuming Schanuel's statement for three real numbers.
- **Proposition C (conditional).** At an algebraic depth h no order is degenerate, assuming Schanuel's statement for two real numbers.
- **Corollaries D and E.** At every depth covered by Theorem A or B all sufficiently high isolas exist for small amplitude; conditionally also on arXiv:2612.24996v1 (Rodrigues, Sun and Yang), the exceptional set of wavenumbers in their Theorem 1.3 is empty.

Conditional inputs: Schanuel's conjecture is claimed to be proved in OpenAI, "Schanuel's conjecture", Theorem 1.1 (preprint dated 9 December 2026, added to github.com/openai/math on 12 December 2026), which is not refereed; Corollary E also uses arXiv:2612.24996v1, not refereed. Section 3 of the paper states the inputs exactly. Finiteness of degenerate depths for each fixed order is not claimed here (see Z. He's preprint, cited in the paper).

| Path | Content |
|---|---|
| `paper/` | Markdown source, LaTeX file and PDF of the paper. Figure 1 is TikZ code inside the LaTeX file. |
| `verify/check_paths.py` | Exact rational checks: the signed path sum equals the matrix contraction (Lemma 1), and the branch coefficients of Proposition 2. |
| `verify/check_branch.py` | High-precision recomputation of the limit (4.4) on the auxiliary branch, and of the bounds (4.5) and (5.2) for e²ʰ = 2, 3. |
| `verify/check_identities.py` | SymPy checks of the polynomial identities used in Sections 4–6. |
| `verify/check_intervals.py`, `verify/check_determinant.py` | Two independent enclosures of β₁⁽ᵖ⁾(h) at the 13 depths of Table 2 (integer interval arithmetic; Arb ball arithmetic with recomputed Stokes coefficients). |
| `verify/stress.py` | Refusal of `python -O`, base cases, seven mutated formulas, 26 damaged Table 2 entries and two perturbed cited coefficients that must be rejected. |
| `logs/` | Replay logs from a fresh unzip. |
| `SEARCH_LOG_2026-12-24.md` | Dated search for earlier work. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 with SymPy (which includes mpmath) and python-flint. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_paths.py
python3 check_branch.py
python3 check_identities.py
python3 check_intervals.py
python3 check_determinant.py
python3 stress.py
```

On the development machine these take about 0.4, 1, 0.4, 1.2, 0.1 and 11 seconds. Their last lines, printed only after all assertions hold, are

```
13116 distinct signed path cases and 124 branch coefficients passed
18 branch limits (p=2..7, three depths) and 90 collision-root gaps checked
exact symbolic identities passed (both signs, branch, reciprocal term, controls)
13 direct interval sign and magnitude checks passed
13 independent determinant enclosures match the direct interval coefficients.
stress: all false inputs rejected
```

## What is not checked by code

All theorems are proved in the paper; the programs check finitely many instances of the formulas and identities that the proofs use. They do not check the proofs, the cited theorems of Berti, Corsi, Maspero and Ventura, or the two unrefereed inputs.
