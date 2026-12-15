# An upper bound $K_G(4) \le 1.538396970814$ for the order-four real Grothendieck constant via $H_4$-symmetric polytopes (computer-assisted)

Preprint, not peer reviewed.
Author: Aditya Reddy Pullagurla (`decomposition.ai`)
Date: 2026-12-06. DOI (reserved): 10.5281/zenodo.24889147

## Contents

- `paper/geo4-kg4-h4.pdf`, `paper/paper.md` — the manuscript (Markdown source and PDF).
- `certs/` — certificate files. `cert_H4_m3240_v0.6590_LP.npz`, `..._LP_bsp.json` and `..._LP_cert.txt` certify $K_G(4) \le 1.538396970814$; the `m2520` and `m1920` triples certify $1.540494952999$ and $1.549229497804$. `cert_H4_m720.npz`, `cert_V120_m60.npz`, `cert_V600_m300.npz` are uncertified solver outputs (Table 2 of the paper).
- `lean/GrothendieckKG4.lean` — ten structural lemmas, Lean 4.36.0, no external dependencies.
- `verifiers/` — three independently written numerical verifiers (C99 `__int128`; python-flint Arb at 200 bits; mpmath at 55 digits with exact fractions) and `run_all_verifications.sh`, which also runs 17 mutation tests that must each be rejected.
- `src/` — solver and certificate-export sources that produced the certificates. They are not part of the verification and are not rerun by it. The solver uses Apple Accelerate through a locally built library that is not included.
- `logs/` — output of a fresh run of `run_all_verifications.sh` on the unzipped archive.
- `REFEREE.md` — three independent referee rounds. `SELF_CHECK.md` — revision log and checks.

## How to verify

Requirements: Lean 4.36.0 (`lean` on `PATH` or `~/.elan/bin`), a C compiler (`cc`), and Python 3 with `numpy`, `mpmath`, `python-flint` 0.9.0. Set `KG4_PYTHON` to the interpreter if `python3` lacks these, and `KG4_LEAN` if `lean` is elsewhere.

```bash
bash verifiers/run_all_verifications.sh certs/cert_H4_m3240_v0.6590_LP.npz
```

Expected: Lean reports no errors and prints the axioms `[propext, Classical.choice, Quot.sound]` for ten theorems; the C99 verifier certifies $K_G(4) \le 1.538396971248$; the Arb verifier certifies $K_G(4) \le 1.538396970814$; the mpmath verifier certifies $K_G(4) \le 1.5383969708136$; all 17 mutations exit nonzero; the script exits 0. Runtimes are in `paper/paper.md`, Section 4, and `logs/`.

The verifiers recompute the group $H_4$, the 6,480 vertices, the BSP cone cover, the orbit collapse and the final bound from the stored seeds, split hyperplanes and strategies. They do not check the prose steps listed in Section 5 of the paper (chamber folding, Cauchy–Schwarz on $S^3$, orbit averaging, and Lemma 1 of Designolle et al., arXiv:2302.04721v4), which are not formalized.

## Licence

CC BY 4.0 (`LICENSE`). Third-party software used for verification: Lean 4 (Apache-2.0), python-flint/FLINT (LGPL-3.0), mpmath and NumPy (BSD-3).

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
