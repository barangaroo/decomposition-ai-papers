# Two-Error Ordinary Tensor Rank of $D_h(n)$ and $\langle 2,2,2\rangle$, Composite-Denominator Simultaneous Cuts, Dedekind $\mathcal{O}_K$ Steinitz Obstructions, and Ring-MPC / Modulo-ADC Thresholds (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25181257. Preprint, not peer reviewed.

## What this archive contains

This archive accompanies the preprint proving four groups of results in the two-error approximation model $Y = Z + G + E$ ($2^b Z$ integral, $G \in 2^q \mathbb{Z}$, $\|E\|_F \le \epsilon \|Y\|_F$):

1. **Two-error ordinary tensor rank (Theorems 1a--1b):** Exact rank-$1$ thresholds for $D_h(2)$ ($h \ge 3$, $0 < \epsilon \le 1/4$) separating monomial factor vectors ($\rho_{\mathrm{mon}}^* = 1/h$) from general real/rational rank-$1$ tensors ($\rho^* = 1/2$, approached via a Chebyshev--Pell recurrence over $\mathbb{Q}(\sqrt{2^{2t-2}+1})$ and Kronecker approximation), finite-precision error lower bound $\epsilon\sqrt{2}(1 + 2\epsilon\sqrt{2}) \ge 2^{q-b}$ for $h = 3$, exact rank $n$ vs. $\le \lceil n/2 \rceil$ for $D_h(n)$, and the staircase for $\langle 2,2,2\rangle$ ($R_\otimes = 1$ at $\rho = 1/8$, $R_\otimes = 2$ at $\rho = 1/4$, $3 \le R_\otimes \le 4$ at $\rho = 1/2$, $4 \le R_\otimes \le 6 < 7$ at $\rho = 3/4$).
2. **Composite-denominator simultaneous cuts (Lemma 2.1, Theorems 2a--2b):** Closed-form block-circulant sufficiency of $p \mid R_{\mathcal{F}}$ for all $p = 2^e r$ (prime $r \ge 2$) in $\{0, \pm 1\}$ matrices via recursive totally unimodular Grassmann duality, and for all $p = 2^e 3^f$ ($f \ge 1$) and $p = 2^e \cdot 3 \cdot 5$ in integer matrices via the polynomial band class $\mathcal{R}_r(N)$, covering every composite $p \le 20$ plus $p \in \{27, 28\}$ and replacing the six computer-checked matrices of [P26a, Theorem 5] at $p \in \{9, 10\}$.
3. **Dedekind domains and coprime multi-prime bounds (Theorems 3a--3d):** Multi-prime determinant lower bound over any number field $K$, semilocal PID + CRT lifting showing $\mathrm{Cl}(\mathcal{O}_K)$ does not raise the asymptotic $K$-rank for proportional ideals $\mathfrak{A}^{b_0}, \mathfrak{A}^{q_0}$, the exact saturation Steinitz product identity $\operatorname{st}(M_Z)\operatorname{st}(N_Z) = [\mathfrak{p}]^{br}[\mathfrak{A}(Z)] \in \mathrm{Cl}(\mathcal{O}_K)$ (primitive $+1$ generator excess and free-module $\mathbb{Z}[\sqrt{-5}]$ witness with forced content $\overline{\mathfrak{p}_3}$), exact small-precision separation $R_{\mathbb{Q}(i)} = 1 < 2 = R_{\mathbb{Q}(\sqrt{-5})}$ at $n = 2, b = q = 1$, and coprime multi-prime upper bounds over $\mathbb{Z}$.
4. **Ring-MPC and quantized modulo-ADC thresholds (Theorems 4a--4b):** Fractional-ratio fixed-point Beaver-triple compression over $\mathbb{Z}/2^m\mathbb{Z}$ with zero extra online rounds, entry-magnitude lower bound $\|B\|_\infty > 2^m - 2^{b+1}$ and $\|U\|_\infty \|V\|_\infty \ge (2^m - 2^{b+1})/r$ on rank-deficient integer factorizations, and digitally quantized modulo-ADC anti-aliasing bounds and single-fold rank-collapse witnesses ($\|Z\|_\infty = \|G\|_\infty = 2^q = \lambda$).

| Path | Content |
|---|---|
| `paper/` | Preprint source (`two-error-ordinary-tensor-rank.md`) and compiled PDF (`two-error-ordinary-tensor-rank.pdf`). |
| `verify/verify.py` | Main exact integer/rational verifier (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): checks monomial and Chebyshev--Pell witnesses for Theorem 1a, $D_3(n)$ and $\langle 2,2,2\rangle$ staircase for Theorem 1b, 171 TU $C_1(X)$ pairs and 66 $\{0,\pm 1\}$ witnesses (448 PTs) for Theorem 2a, 60 integral witnesses (504 PTs) for Theorem 2b, 24 $\mathbb{Z}[\sqrt{-5}]$ DVR+CRT witnesses, 4 free+$\overline{\mathfrak{p}_3}$ witnesses with Bézout/HNF checks, $\mathbb{Q}(i)$ vs. $\mathbb{Z}[\sqrt{-5}]$ separation, and 5 coprime witnesses for Theorem 3, and 4 Ring-MPC mod-$2^m$ simulations plus 7 single-fold modulo-ADC witnesses for Theorem 4. |
| `verify/stress.py` | Stress and mutation suite (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): exhaustive symmetric $D_3(2)$ searches at $(b,q) = (3,2)$ and $(3,3)$, Gram-matrix flattening ranks of $\langle 2,2,2\rangle$, 32 Theorem 2 PTs cross-checked by Gram and $\mathbb{F}_{1000003}$, 15,485 exhaustive square minors of $V(k,r)$ ($2 \le r \le 8$) in $\{0,\pm 1\}$, $\mathbb{Z}[\sqrt{-5}]$ norm gap, 17/17 live non-tautological mutations calling `verify.py` checkers, and `-O` refusal on both scripts. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `python39_isolated.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (external online queries run on 2026-12-14; not offline-reproducible). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (code in `verify/`) and CC BY 4.0 (original text and logs). |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only.

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected output from `verify.py`:

```text
Theorem 1A: monomial optimal witnesses verified for h=2..8 (h=3 q=4 err^2=513/131072)
  Chebyshev-Pell h=3 (t=5): b=677, q=667, rho=667/1344, j=-223, eps^2 < 1/219342
  Chebyshev-Pell h=4 (t=5): b=349, q=329, rho=329/678, j=-109, eps^2 < 1/127941
  Chebyshev-Pell h=5 (t=5): b=687, q=657, rho=657/1344, j=-221, eps^2 < 1/70846
  Chebyshev-Pell h=6 (t=5): b=359, q=319, rho=319/678, j=-107, eps^2 < 1/47140
  Chebyshev-Pell h=7 (t=5): b=697, q=647, rho=647/1344, j=-219, eps^2 < 1/31881
  Chebyshev-Pell h=8 (t=5): b=369, q=309, rho=309/678, j=-105, eps^2 < 1/23628
  Small h=3 (t=3): b=41, q=35, rho=35/76 > 1/3
Theorem 1B: D_3(n) pairs verified for n=2..5; <2,2,2> staircase verified at t=4,5
  <2,2,2> t=5: r=1 err^2=8077211433545238529/9444732965739290427392
  <2,2,2> t=5: r=2 (exact) err^2=3147777/4294967296
  <2,2,2> t=5: r=4 err^2=1/2048, r=6 (<7) err^2=3/4096
Theorem 2A: 171 TU C_1(X) pairs (2<=r<=19); 66 composite {0,+-1} witnesses (448 partial transposes)
Theorem 2B: 60 composite integral witnesses (504 partial transposes); max |B_upper|={9: 2, 18: 2, 27: 9, 36: 2, 15: 3, 30: 3, 54: 1, 81: 12}
Theorem 3: 24 Z[sqrt(-5)] DVR+CRT witnesses; 4 free+p3bar witnesses (t=5 err^2=27/4096)
  b=q=1 separation: Z[i] err^2=1/4 vs Z[sqrt(-5)] min |z|^2=3/2; 5 coprime multi-prime witnesses
Theorem 4: 4 Ring-MPC mod-2^m simulations (n=8,m=64 -> r=5/8, err^2=8590065669/2251799813685248); 7 single-fold modulo-ADC witnesses (||Z||_inf = ||G||_inf = 2^q)
ALL VERIFICATION CHECKS SUCCEEDED (<t> s)
```

Expected output from `stress.py`:

```text
Recomputations: D_3(2) b=3,q=2 exhaustive min cost=40 at (c,alpha)=(9, 11); b=q=3 min cost=64
  <2,2,2> Gram flattening ranks verified; 32 Theorem 2 PTs cross-checked by Gram & F_1000003
  15485 exhaustive square minors of tu_cyclic_V (2<=r<=8) in {0,+-1}; Z[sqrt(-5)] norm gap verified
Mutations: 17/17 live non-tautological mutations rejected
Refusal under -O: confirmed for both verify.py and stress.py
ALL STRESS AND MUTATION CHECKS SUCCEEDED (<t> s)
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 0.79 s (Python 3.12.13) / 2.03 s (Python 3.9.6); `stress.py` 0.08 s (Python 3.12.13) / 0.15 s (Python 3.9.6).

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer and rational arithmetic (`int`, `fractions.Fraction`) with zero floating-point operations. Every summary line prints only after all assertions succeed, both scripts run under `python3 -B -I` (tested on Python 3.12.13 and macOS Python 3.9.6) and refuse `-O`, and all 17 live mutations in `stress.py` pass corrupted inputs directly into `verify.py` checkers and assert rejection. The programs check constructive witnesses, algebraic identities, ideal HNF/Bézout certificates, and finite exhaustive cases; they do not formally check the general lower-bound or asymptotic proofs on paper (Theorems 1a--4b and Lemma 2.1), nor [OAI, Theorem 2.1].

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
