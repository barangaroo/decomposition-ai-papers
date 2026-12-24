# A Barnes–Wall-type norm for odd-prime qudits from Wall's 1962 lattices, with exact values and a controlled-Clifford gate lower bound

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI: 10.5281/zenodo.25570648. Preprint, not peer reviewed.

## What this archive contains

For an odd prime p, G. E. Wall (Nagoya Math. J. 21, 1962, §4) defined a ℤ[ζ_p]-lattice and proved (p. 210) that it is spanned by the Gauss-normalised n-qudit stabilizer vectors; he described it by (1−ζ)-adic digits ((4.1.4)–(4.1.5)) and proved that its minimal vectors, for the trace form, are these vectors up to sign (Theorem 4.3.1). For p = 3, J. Prajapati (GitHub repository, commit 72798a4c7c, 16 August 2026) identified this lattice with the span of qutrit stabilizer states. These results are used with credit and are not claimed here.

Following Kalra and Sinha's Barnes–Wall norm for qubits (Quantum 10, 2179, 2026), the paper defines 𝒩^(p)(φ), the least trace norm of a lattice vector proportional to φ, and proves:

- 𝒩^(p) ≥ 1 with equality exactly on stabilizer states, and Clifford invariance (Proposition 4);
- 𝒩^(p)(φ₁ ⊗ φ₂) ≤ ((p−1)/2) 𝒩^(p)(φ₁) 𝒩^(p)(φ₂), without the factor for p = 3 or when φ₁ has a Galois-balanced minimiser (Proposition 4); for p = 5, v = 2|0⟩ + (ζ+ζ⁻¹)|1⟩ has 𝒩(v) = 11/2 and 𝒩(v ⊗ v) = 63/2 > 121/4 (Proposition 9);
- for a one-qudit stabilizer-basis measurement, Σ_b 𝒩^(p)(φ_b) ≤ p 𝒩^(p)(φ) (Theorem 5); on |S⟩ ⊗ |S⟩, |S⟩ = (|1⟩−|2⟩)/√2, both possible outcomes raise 𝒩^(3) from 4/3 to 2 (Proposition 8);
- a controlled-Clifford gate multiplies 𝒩^(p) by at most p, and 𝒩^(p)(|CCZ_p⟩^{⊗m}) = p^m for every odd prime p and m ≥ 1; so Clifford circuits with controlled-Clifford gates, clean ancillas and one-qudit stabilizer-basis measurements whose outcomes are, on every run, deterministic or of full support need at least m controlled-Clifford gates to prepare |CCZ_p⟩^{⊗m}, and m suffice (Theorem 6). For circuits whose only non-Clifford gates are CCZ_p, an odd-prime version of the stabilizer nullity of Beverland et al. would plausibly give the same count; the bound for controlled-Clifford gates C(U) with arbitrary Clifford U, and ⌈n log₃ 2⌉ for |N⟩^{⊗n}, are what is added;
- 𝒩^(3)(|N⟩^{⊗n}) = 2^n for the Norrell state of Veitch et al. and 𝒩^(3)(|S⟩^{⊗n}) = 2^n / 3^{⌊n/2⌋} (Theorem 7);
- 𝒩^(p)_{δ+δ₀} ≤ ((p+1)/12)(1 + 1/δ₀)² χ^(p)_δ, by rounding in the lattice A*_{p−1} (Lemma 10, Theorem 11).

Not claimed: Wall's results, Prajapati's identification, and the extent-versus-rank bounds the lattice gives (for p ≥ 5 these are weaker than bounds in the unrefereed records of Ma–Liu, doi:10.5281/zenodo.25472746, and Zhong, doi:10.5281/zenodo.25335759). We found no earlier statement of the results above (search of 23 December 2026, log in this archive; not a claim of priority).

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF; `paper/figures/make_fig1.py` draws Figure 1 (`fig1.tex`) from the closed forms. |
| `verify/check_lattice.gp` | PARI/gp: builds the lattice from Clifford gates in Hermite normal form; checks minimum and kissing numbers in small cases, the qutrit values for n ≤ 3, 𝒩^(3)(\|CCZ_3⟩) = 3, and the p = 5 example by lattice membership and `qfminim`. |
| `verify/check_values.py` | Python, exact arithmetic in ℤ[x]/(x^p − 1) and fractions: Gauss sums, Σζ^{xyz} = p(2p−1), the identities and upper-bound vectors, the degree conditions behind the lower bounds, the p = 5 unit orbit and norm bounds, the A*_{p−1} rounding, the measurement example. |
| `verify/stress.py` | Independent of both: rebuilds the lattices for (p,n) = (3,1), (3,2), (5,1), (5,2) from an explicit list of all stabilizer states by Gaussian elimination mod p and recomputes the memberships; boundary cases; 7 mutations that must fail. |
| `logs/` | Replay logs from a fresh unzip. |
| `PRIOR_WORK_SWEEP_2026-12-23.md` | Dated search for earlier work: queries, failed channels, relevant hits. |
| `SHA256SUMS`, `LICENSE` | Checksums; licences (CC BY 4.0 for text, MIT for code). |

## How to verify

Needs Python 3 (standard library only) and PARI/gp. Do not pass `-O` to Python.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 check_values.py
gp -q check_lattice.gp
python3 stress.py
```

On an Apple M5 Max laptop (one core; Python 3.15, PARI/gp 2.19.1), the three take about 0.4 s, 25 s and 3 s. Their last lines, printed only after all assertions hold, are

```
CHECK_VALUES_OK: all exact assertions held (C1-C11)
CHECK_LATTICE_OK: all lattice assertions held (L1-L3)
STRESS_OK: independent recomputation, boundary cases and 7 rejected mutations
```

## What is not checked by code

The theorems are proved on paper; the programs compute finite cases and do not check the proofs. Wall's theorem is cited, and the programs confirm it only in the small cases listed. The proofs were read by AI referees, not by specialists. Nothing is formalised in a proof assistant.
