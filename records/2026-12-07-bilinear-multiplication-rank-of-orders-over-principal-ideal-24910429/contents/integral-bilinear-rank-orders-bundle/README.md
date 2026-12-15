# Bilinear Multiplication Rank of Orders over Principal Ideal Domains

**Author:** Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia; ORCID https://orcid.org/0009-0005-2870-4637)  
**Date:** December 5, 2026  
**Status:** Preprint, not peer reviewed (`paper/paper.md`, `paper/paper.pdf`)

## Summary of Main Results

This package contains the unified preprint and standalone zero-floating-point verification suite establishing six main results and two exhaustive $2$-adic lifting censuses for the bilinear multiplication rank $R_D(\mathcal{O})$ of finite-rank commutative rings over PIDs (chiefly $\mathbb{Z}$, $\mathbb{Z}_p$, and $\mathbb{Z}/N\mathbb{Z}$):

1. **Connected-Component Lower Bound over PIDs (Theorem 1).** For every finite-rank commutative ring $\mathcal{O}$ over a PID $D$ with $\mathcal{O}\otimes_D \operatorname{Frac}(D)$ étale (all reduced finite-rank rings over $\mathbb{Z}$ or $\mathbb{Z}_p$), $R_D(\mathcal{O}) \ge 2n - c(\mathcal{O})$, where $c(\mathcal{O})$ is the number of connected components of $\operatorname{Spec}(\mathcal{O})$. Includes a self-contained proof of the Product-Tensor Splitting Theorem of Lovitz and Petrov (2023), a direct arbitrary-characteristic rank-$(n+1)$ splitting theorem covering inseparable extensions, and a Minkowski minimal local rank bound $\max_{v \le \infty} R_{\mathbb{Z}_v} \ge n + 1$ for reduced $\mathcal{O} \not\cong \mathbb{Z}^n$.
2. **Complete Classification of All Rank-$3$ Commutative Rings (Theorem 2).** Determines $R_{\mathbb{Z}_p}$, $R_{\mathbb{Z}/N\mathbb{Z}}$, and $R_{\mathbb{Z}} \in \{3, 4, 5, 6\}$ for every rank-$3$ Delone--Faddeev ring $R(a,b,c,d)$ (monogenic or non-monogenic, reduced or non-reduced), proving universal mod-$4$ stabilization over $\mathbb{Z}_2$ and an exact rank-$3$ local-to-global dichotomy.
3. **Linear Local-to-Global (Hasse) Defects (Theorem 3).** Proves $\Delta_{\mathbb{Q}}(K) \le \lfloor n/2 \rfloor - 1$ for every degree-$n$ number field, attained by multiquadratic maximal orders $\mathcal{O}_{K_m}$ ($n = 2^m$, $\Delta_{\mathbb{Z}} \ge \Delta_{\mathbb{Q}} = \frac{n}{2} - 1$), and proves exact $\Delta_{\mathbb{Z}}(\mathcal{O}_n(p_1,\dots,p_{n-1})) = n - 2$ (sharp among rank-$(2n-1)$ reduced orders) alongside exact $R_{\mathbb{Z}}(E_k) = 3k$.
4. **Universal Minimum Order Rank and Linear Suborder Rank Drop (Theorem 4).** Proves $R_{\mathbb{Z}}^{\min}(K) = R_{\mathbb{Q}}(K) = 2n - 1$ for every degree-$n$ number field ($n \ge 2$) and $2n - s$ for every étale $\mathbb{Q}$-algebra via explicit polynomial Stirling--Newton suborders $\mathcal{O}_{P,m}$; proves linear $\Omega(n)$ suborder rank drop $R_{\mathbb{Z}}(\mathcal{O}_{K_n}) - R_{\mathbb{Z}}(\mathcal{O}_{P_n,1}) \ge n - \lceil\log_2 n\rceil - 1$ via a self-contained Griesmer bound; and establishes degree-$3$ and degree-$4$ scalar suborder bounds ($R_{\mathbb{Z}}(\mathbb{Z} + 6R) = 5$, $R_{\mathbb{Z}}(\mathbb{Z} + 60m\,\mathbb{Z}[t]/(P)) \le 7$, exact $R_{\mathbb{Z}}(\mathbb{Z} + 30\mathbb{Z}[\zeta_8]) = 7$, $R_{\mathbb{Z}_2}(\mathbb{Z}_2 + 2\mathbb{Z}_2[\zeta_8]) = 7$, and a symmetric index-$16$ rank-$7$ $\mathbb{Z}_2$-suborder of $\mathbb{Z}_{16}$).
5. **Ideal Factorization Rigidity via Minimal-Algorithm Moduli (Theorem 5).** Gives a self-contained matrix proof of the classical Winograd (1979) and de Groote (1983) characterization of minimal rank-$(2n-1)$ algorithms for separable field extensions ($n \ge 3$, Proposition 3.10) and proves prime-ideal valuation rigidity for $\mathcal{O}_K$-integral rank-$5$ schemes in degree $3$ (Theorem 5).
6. **Degree $4$--$8$ Lifting, Quartic Classification, and $2$-Eisenstein Bounds (Theorem 6 and Computational Results 7--8).** Classifies all monic quartics over $\mathbb{Z}_2$ and $\mathbb{Z}/2^e\mathbb{Z}$ (proving universal mod-$4$ stabilization) and all pure quartics $y^4 - m$ over $\mathbb{Z}_p$ and $\mathbb{Z}/N\mathbb{Z}$; proves infinite integral rank-$8$ quartic families (including exact $R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^4-4)) = 8$ and $R_{\mathbb{Z}}(\mathbb{Z}[\sqrt[4]{13}]) = 8$); proves an Asymmetric $(y, y^2)$-Shift Eisenstein Theorem yielding $R_{\mathbb{Z}}(\mathbb{Z}[y]/(P)) \le 12$ for all unimodular $2$-Eisenstein quintics (including $y^5 - 2$), with equality conditional on the completeness of the census `verify/data/orbits_658_hlift.txt` from an earlier preprint (checked here by hash only), $R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^6 - 2)) \le 16$ and $R_{\mathbb{Z}}(\mathbb{Z}[y]/(y^7 - 2)) \le 20$ (below the bounds $17, 22$ these rings inherit from Montgomery's 2005 division-free full-product formulae), $R_{\mathbb{Z}}(\mathbb{Z}[x]/(x^8 + 1)) \le 26$ (below the bound $27$ inherited from $3$-level Karatsuba over $\mathbb{Z}$; Fan and Hasan 2007 reach $26$ for degree-$8$ products only over $\mathbb{F}_2[x]$), and $R_{\mathbb{Z}_2}(\mathbb{Z}_2[x]/(x^8 + 1)) \le 24$ (also over $\mathbb{Z}/2^e\mathbb{Z}$ and $\mathbb{Z}[1/13]$, below both $27$ and the binary $26$); and reports exhaustive mod-$4$/$8$/$16$ C++17 censuses in degrees $4$ and $5$ with zero mod-$8$ rank jumps.

## How to Verify

All verification scripts use exact integer, rational, symbolic (`sympy`), or finite-modulus bitboard arithmetic with zero floating-point operations. Every check is enforced by explicit assertions, and every module includes negative mutation (tamper) tests.

### Prerequisites

- Python `3.10+` with `sympy >= 1.12` (see `verify/requirements.txt`; `python-sat >= 1.8` is optional for the finite-field SAT stress test in `verify/pillar1_connected_and_hasse.py`).
- A C++17 compiler (`clang++`, `g++`, or `c++`) with `pthread` support for `--full` or `--cpp-only`.

### Commands

Run from this package directory:

```bash
# Fast exact Python suite (all 5 pillar modules covering Theorems 1--6 + tamper tests)
# Recorded runtime: 17.16s wall in the original run; about 6s in the fresh run (Apple M5 Max)
python3 verify/run_all.py

# Full exact suite (Python + SHA-256 data checks + all 6 C++17 exhaustive verifiers)
# Recorded runtime: 434.53s wall in the original run; 183.3s in a fresh run from the unpacked archive (logs/replay_full.log; 118.9s in an earlier fresh run), Apple M5 Max
python3 verify/run_all.py --full

# Optional targeted modes
python3 verify/check_truncated_cubic.py  # independent check of Table 1 row 6b (p = 2, 3), stdlib only, ~15s
python3 verify/run_all.py --cpp-only
python3 verify/run_all.py --pillar 1   # choices: 1, 2, 4, 5, 6
```

Fresh-run environment (`logs/`): Apple M5 Max, macOS (`arm64`), Python 3.12.13, SymPy 1.14.0 (PySAT not installed, so the optional SAT check is skipped), Apple clang. The original runs used the same machine with PySAT 1.9.dev24.

## Package Layout

```text
.
├── LICENSE                          # MIT (code) and CC BY 4.0 (paper)
├── README.md                        # This file
├── paper/
│   ├── paper.md                     # Full manuscript source
│   └── paper.pdf                    # Compiled preprint PDF
├── verify/
│   ├── run_all.py                   # Master exact verification runner
│   ├── check_truncated_cubic.py     # Independent stdlib check of Table 1 row 6b (p = 2, 3)
│   ├── requirements.txt             # Python dependencies
│   ├── pillar1_connected_and_hasse.py
│   ├── pillar2_cubic_rings.py
│   ├── pillar4_min_order_rank.py
│   ├── pillar5_moduli.py
│   ├── pillar6_deg4_higher.py
│   ├── cpp/
│   │   ├── deg3_df_mod4_mod8.cpp
│   │   ├── deg4_analyze.cpp
│   │   ├── deg4_mod8_structure.cpp
│   │   ├── deg4_probe_mod16.cpp
│   │   ├── deg5_all_mod8.cpp
│   │   └── deg5_y5m4_mod16.cpp
│   └── data/
│       ├── DATA_PROVENANCE.md       # Provenance & SHA-256 checksums
│       ├── y4_K8.txt                # Regenerated byte-for-byte by deg4_analyze.cpp
│       └── orbits_658_hlift.txt     # External census input (Pullagurla 2026a v2)
└── logs/
    ├── replay_full.log              # fresh run of verify/run_all.py --full
    └── replay_truncated_cubic.log   # fresh run of verify/check_truncated_cubic.py
```

## External Data Dependency

All lower bounds in degrees $\le 4$ are proved and verified self-contained within this package (`deg4_analyze.cpp` regenerates `verify/data/y4_K8.txt` from scratch and asserts byte-for-byte SHA-256 identity). The degree-$5$ lower bounds ($R_{\mathbb{F}_2}(\mathbb{F}_2[y]/(y^5)) = 11$ and $R_{\mathbb{Z}/4\mathbb{Z}} \ge 12$ for $2$-Eisenstein quintics) rely on the completeness of `verify/data/orbits_658_hlift.txt` from A. R. Pullagurla, Zenodo v2 (2026), https://doi.org/10.5281/zenodo.24561144 (concept DOI https://doi.org/10.5281/zenodo.24529724); see `verify/data/DATA_PROVENANCE.md`.

## AI Disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.

## Licences

- Verification code in `verify/`: MIT License (see `LICENSE`).
- Preprint text and PDF in `paper/`: Creative Commons Attribution 4.0 International (CC BY 4.0).
