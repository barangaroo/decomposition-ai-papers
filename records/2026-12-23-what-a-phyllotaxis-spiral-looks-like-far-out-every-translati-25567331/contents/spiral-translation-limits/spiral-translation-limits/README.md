# What a phyllotaxis spiral looks like far out: every translation limit of $n^s e^{2\pi i n\alpha}$, and the digits needed to realize lattices (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-23. DOI: 10.5281/zenodo.25567331. Preprint, not peer reviewed.

## What this archive contains

For $s>0$ and real $\alpha$ let $X_s(\alpha)=\{n^s e^{2\pi i n\alpha}: n\ge1\}$. A translation limit is a Chabauty–Fell limit of translates $X_s(\alpha)-z_j$ with $|z_j|\to\infty$. The preprint proves:

- **Theorem 1** ($s=1/2$, $\alpha$ irrational). The translation limits are the translates of rotations of $\sqrt\pi\Lambda$, $\Lambda$ in an explicit set $\Omega(\alpha)$ of unimodular lattices read off the continued fraction of $\alpha$, together with every affine line and the empty set exactly when $\alpha$ is not badly approximable. No union of parallel lines with positive finite spacing occurs. For badly approximable $\alpha$ the lattice list is Tevet's (arXiv:2506.22863, Theorem 2), in other coordinates.
- **Proposition 2.** The limits for rational $\alpha$ and every $s$ (at $s=1/2$ stated by Tevet).
- **Theorem 3 and Corollary 4** ($s\ne1/2$). All limits: planes, stacks of lines, lines, progressions, points, the empty set; the stack spacings and progression steps that occur are decided by $\liminf_q q^\tau\Vert q\alpha\Vert$.
- **Lemma 5, Theorems 6–7, Proposition 8, Corollary 9** (digit ceilings at $s=1/2$). For every integer $D\ge3$, one turn $\alpha$ with all continued-fraction digits at most $D$ has every lattice of area $\pi$ with shortest vector at least $\sqrt\pi\,\delta$ among its translation limits if and only if $\delta^4\ge4/(D^2+4D-1)$. For $D\ge4$ the accessible region is exact lattice by lattice. The case $D=3$ uses two finite interval covers checked by computer.

The proofs are written out in the paper. They were read by AI referees and have not been peer reviewed.

| Path | Content |
|---|---|
| `paper/` | LaTeX source and PDF. `paper/figures/make_figs.py` draws Figure 1 as TikZ coordinates (`fig1.tex`, `fig1_values.txt`). |
| `verify/formulas.py` | Exact checks of the closed-form inequalities and identities cited by the proofs. |
| `verify/stress.py` | Independent recomputation, boundary cases, 8 mutation tests and the `python3 -O` refusal. |
| `verify/three/` | The two finite interval covers for $D=3$: searches `core.cpp`, `bulk.cpp`; independent readers `verify_core.cpp`, `verify_bulk.py`; corruption tests `stress.py`; driver `run.sh`. |
| `logs/` | Fresh-unzip replay logs with local paths removed. |
| `PRIOR_WORK_SWEEP_2026-12-23.md` | Dated prior-work search log. |
| `SHA256SUMS`, `LICENSE` | Checksums; MIT licence for code, CC BY 4.0 for text. |

## How to verify

Requirements: Python 3.9 or later (standard library only; `python-flint` is used by `verify_bulk.py` if installed, otherwise `fractions`), a C++17 compiler with signed 128-bit integers (`clang++` or `g++`, set `CXX`), and assertions enabled (do not pass `-O`). The interval covers use 16 threads.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I formulas.py
python3 -B stress.py
bash three/run.sh
```

Expected output of `formulas.py`:

```text
[1] shifted-product lemma and accessible-region inequalities exact for 4 <= D <= 200 (gap ratio < 1, < 0.95 at D=4; w > 1/2; overlaps; necessity constants); M_D increasing, l_D decreasing
[2] one-turn threshold: least-ceiling formula equals direct search for 400 rational values of delta^4; 4/(D^2+4D-1) = 1/5 at D=3
[3] small ceilings: D=1 products 5/4-j^2; D=2 identities, t(g(x)) = rho t(x), t(c)-2 rho t(M) = (235 sqrt3 - 407)/26 > 0; D=3 example 41/8 strictly between the two cylinder bounds
[4] product test: Gram and determinant identities exact on 2000 random rational inputs
[5] continued fractions (d): q||q alpha|| >= 1/(4(D+1)) for q <= 3000, D = 2..5, 12 turns (exact rationals)
ALL FORMULA CHECKS SUCCEEDED
```

Expected output of `stress.py`:

```text
[1] necessity of (2) recomputed by exact lattice reduction at 1080 times (30 random turns x 12 times for D = 3, 4, 5); smallest slack D=3: 0.1534, D=4: 0.3643, D=5: 0.2084
[2] splice of the product test: 60 random targets with D=4 reproduced, largest shape error 8.9e-16 (< 1e-09)
[3] linear model for s != 1/2 (floating point): brute force over |k| <= 200000 equals the convergent formula in 18 cases; closed-form minimum confirmed in 200 cases
[4] boundaries: shifted-product lemma fails at D=3; 41/8 excluded at depth 2; D=4 threshold lattice on the boundary; 25 random D=4 targets survive a depth-3 cylinder search
[5] mutations: 8/8 rejected: M1 threshold 4/(D^2+4D-1) replaced by 5/(D^2+4D-1); M2 example height 41/8 replaced by 51/10; M3 sign constant 235 sqrt3 replaced by 234 sqrt3; M4 sign of h' flipped in the product test; M5 continued-fraction constant 1/(4(D+1)) replaced by 1/(D+1); M6 gap ratio bound 0.95 replaced by 0.94 at D=4; M7 splice digit k replaced by k+1 (shape error 3.22); M8 small-ceiling gap (D=2) with endpoints exchanged
[6] python -O refused by formulas.py and stress.py
ALL STRESS CHECKS SUCCEEDED
```

Expected output of `three/run.sh` (after compilation; the backend line names the `python-flint` type instead if that package is installed):

```text
checked 129 parts, 566863 leaves, 1446092 word pairs
verify_bulk rational backend: fractions.Fraction
checked 128 parts, 2027 leaves, 51247 word pairs
core_rejections=7 bulk_rejections=7 opt_refusals=2 boundary_checks=exact
```

Runtimes on Apple M5 Max (18 CPU cores, arm64), Python 3.15.3, Apple clang 21: `formulas.py` 0.2 s, `stress.py` 1.4 s, `three/run.sh` about 6 s.

## What the scripts check and what they do not

- `formulas.py` checks, in exact arithmetic, the inequalities and identities the proofs cite: the gap and overlap inequalities of the shifted-product lemma for $4\le D\le200$, the least-ceiling formula against a direct search, the constants of the small-ceiling proposition and of the $41/8$ example, the Gram identities of the product test, and the continued-fraction bound $q\Vert q\alpha\Vert\ge1/(4(D+1))$ on samples.
- `stress.py` recomputes the necessity of the accessible region by exact lattice reduction of $\Lambda(t)$ for random bounded-digit turns, checks the splice construction against the reduced shape of $\Lambda(t)$, checks the linear model for $s\ne1/2$ in floating point, checks boundary cases, and rejects 8 deliberate corruptions.
- `three/run.sh` compiles and runs the searches, which output only lists of word pairs and subdivision markers, then checks the lists with readers that do not use the search code (outward-rounded fixed point in C++, exact rationals in Python), then feeds the readers 14 corrupted proofs, each of which must be rejected.

The scripts do not check the proofs on paper. Figure 1 is a floating-point illustration and is not part of any proof.

## Licence

Text and figures: CC BY 4.0. Code in `verify/` and `paper/figures/`: MIT (see `LICENSE`).
