# Improved upper bounds on Euclidean chromatic numbers and forbidden-interval colorings in dimensions 9, 10 and 12 (computer-assisted)

Author: Aditya Reddy Pullagurla (decomposition.ai) · Date: 2026-12-16 · Preprint, not peer reviewed.

## What this archive contains

Exact rational certificates and two independently written zero-float exact verifiers establishing four upper bounds on Euclidean chromatic numbers and forbidden-interval colorings:

- $\chi(\mathbb{R}^{12}) \le 367,416 = 56 \cdot 3^8$ (improving on $400,221$, $-32,805$ colors),
- $\chi(\mathbb{R}^9, [1, 2]) \le 327,680 = 5 \cdot 16^4$ (improving on $393,216$, $-65,536$ colors),
- $\chi(\mathbb{R}^{10}, [1, 3/2]) \le 331,776 = 16 \cdot 12^4$ (improving on $371,293$, $-39,517$ colors),
- $\chi(\mathbb{R}^{10}, [1, 2]) \le 1,638,400 = 25 \cdot 16^4$ (improving on $2,818,048$, $-1,179,648$ colors).

The deep-hole displacement covering-radius method (Lemma C and the strip Lemma D in `chromatic/chi14/SPEC14.md`) and the 10-dimensional Delaunay-tiling covering-radius workflow follow Ryan Ding (`10.5281/zenodo.25033718`, releases `v1.2.0`/`v1.3.0`, December 2026). All previous bounds in dimensions 9, 10, and 12 listed above are from Pullagurla (`10.5281/zenodo.24533701`, November 2026).

## Layout

- `paper/chi-rn-updates-2026-12.pdf` and `paper/chi-rn-updates-2026-12.md`: paper and source.
- `paper/figures/make_fig1.py` and `paper/figures/fig1.tex`: reproducible TikZ source for Figure 1.
- `certs/`: five exact rational JSON certificates (`cert_e8_delaunay.json`, `cert_d9_ell2_k327680.json`, `cert_d12_k367416.json`, `cert_d10_ell1p5_k331776.json`, `cert_d10_ell2_k1638400.json`).
- `verify/check.py`: Verifier 1 (Python 3 standard library only, zero floating-point arithmetic, refuses `python3 -O`).
- `verify/verify_indep.c`: Verifier 2 (C99, `__int128` exact arithmetic, zero floating-point arithmetic, ignores stored triangulations and independently recomputes forward and reverse placing triangulations).
- `verify/stress.py`: independent recomputation, boundary checks, `python3 -O` refusal, and 26 mutation tests rejected across both verifiers.
- `logs/`: verification logs from a fresh unzip of the archive.
- `PRIOR_WORK_SWEEP_2026-12-16.md`: dated prior-work check.
- `SHA256SUMS`: SHA-256 checksums for every file in the archive.

## How to verify

From the archive root:

```bash
shasum -a 256 -c SHA256SUMS

# Verifier 1 (Python 3 standard library only, zero floats; approx. 30 s on Apple Silicon (arm64), single thread)
cd verify && python3 -I check.py

# Verifier 2 (independent C99 exact verifier; approx. 2 s on Apple Silicon (arm64), single thread)
d=$(mktemp -d) && cc -O3 -std=c99 -Wall -Wextra -Werror verify_indep.c -o "$d/verify_indep" && "$d/verify_indep" ../certs && rm -rf "$d"

# Stress and mutation suite (approx. 55 s on Apple Silicon (arm64), single thread)
python3 -I stress.py

# Confirm python -O is refused (must exit nonzero)
python3 -O check.py
```

Expected final output lines:

- `check.py`: `ALL 4 BOUNDS AND E8 LEMMA B VERIFIED IN EXACT RATIONAL ARITHMETIC`
- `verify_indep.c`: `C-INDEP: ALL 4 BOUNDS AND E8 LEMMA B VERIFIED INDEPENDENTLY`
- `stress.py`: `stress checks done: independent recomputation, boundary checks, -O refusal, and 26 mutations rejected`
