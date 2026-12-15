# Catalytic Stabilizer-to-Code Spectral Reductions and Gaussian Cut Formulas Beyond Abelian Codes: Stabilizer States, Modular Group-Algebra Families, and Non-Abelian Subgroup-Code Families (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25179605. Preprint, not peer reviewed.

## What this archive contains

Extending Theorem A.1 of OpenAI (*Arithmetic tensor geometry*, December 11, 2026, `openai/math` commit `0a7d702ba7`) beyond finite abelian subgroup codes, this preprint establishes four groups of results. All algebraic equivalences, Kempf--Ness obstructions, Hecke/Clifford isomorphisms, local permutation abelianizations, Ingleton compliance, and non-normal obstructions are self-contained unconditional algebra; all Euclidean spectral price formulas ($H$ and $F_x$) are conditional on the unrefereed preprints OpenAI (November 24, 2026) and Sections 3--4 and Appendices A--B of OpenAI (December 11, 2026), with zero dependence on the December 11 arithmetic, transcendence, or monodromy sections:

1. **All finite-dimensional quantum stabilizer states (Theorems 1 and 2a):** For arbitrary local dimensions $d_j \ge 2$ ($j \in J$) and every complex stabilizer state $|\psi\rangle$ with Lagrangian subgroup $\mathcal{S}$, the catalytic local unitary equivalence $(|\psi\rangle \otimes |\psi^*\rangle)^{\otimes 2} \cong_{\mathrm{LU}} (|\psi\rangle \otimes |\psi^*\rangle) \otimes T_{\mathcal{S}}$ (tightening to $|\psi\rangle \otimes |\psi^*\rangle \cong_{\mathrm{LU}} (\prod_j d_j)^{-1/2} T_{\mathcal{S}}$ for odd $d_j$, a local unitary form of Bell sampling), combined with 2-copy conjugation (odd $d_j$), 1-copy Pauli conjugation (qubits $d_j = 2$), and 4-copy Hamilton quaternion conjugation (all $d_j \ge 2$), yields $\varphi(|\psi\rangle) = \sqrt{\varphi(T_{\mathcal{S}})}$ for every Strassen spectral point $\varphi$ unconditionally and, assuming OpenAI (November 24 and December 11, 2026), the exact Gaussian cut formula $H(|\psi\rangle; x) = I_{\mathrm{cut}}(|\psi\rangle; x)$ for every ordinary Euclidean spectral system $H$.
2. **Three-tier qubit catalysis separation (Lemma 2b and Theorem 2c):** Bipartite graph states (e.g., $|C_4\rangle_2$) are 1-copy LC-CSS (folklore); $|\mathrm{AME}(6,2)\rangle = |W_5\rangle_2$ fails 1-copy LC-CSS (max split $4 < 6$ across 729 tuples) yet reduces directly at 2 copies via local diagonal Cliffords on all 64 codewords; and $|C_5\rangle_2 = |\mathrm{AME}(5,2)\rangle$ fails 2-copy LC-CSS (max split $9 < 10$ across 759,375 tuples) and is not $\mathrm{GL}_{2^k}(\mathbb{C})^5$-equivalent to any concise subgroup code tensor $T_C$ or any $1$-uniform nonnegative tensor for any $k \ge 1$ (proved via $I_{\boldsymbol{\sigma}}(|C_5\rangle_2) = 0$ vs. $I_{\boldsymbol{\sigma}}(T_{\mathcal{S}}/\sqrt{32}) = 2^{-14} > 0$ and Kempf--Ness).
3. **Group-algebra tensors and sharp separations (Theorems 3a--3c):** Assuming OpenAI (November 24 and December 11, 2026), universal Latin-square lower bound $H(T_L; x) \ge \Delta(x)\log_2 m$ (hence $H(T_{F[G]}; x) \ge \Delta(x)\log_2 |G|$ for every finite group $G$ and field $F$); exact equality across Maschke semisimple groups, all finite abelian groups, all $S_n$ in every characteristic (via $\mathcal{H}_{1+t}(S_n)$), $\mathbb{F}_2[D_4]$ (via $\mathcal{H}_{1+t, 1+t^2}(D_4)$), split semidirect products $N \rtimes A$ ($\operatorname{char}(F) \nmid |N|$), and their direct products; unconditional restriction $T_{B_2(F)} \le E_{23}(2) \oplus E_{13}(2)$ giving a strict radical drop ($F_x \le 2^{11/7} < 3$ at $(1, 1, 3/2)$ assuming OpenAI Nov 24); and flat impossibility showing no Strassen support functional $\zeta^\theta$ or quantum functional $F_\theta$ ($\theta \in \Delta_2^\circ$) restricts from any whole Euclidean spectral flat (assuming OpenAI Dec 11, Theorem B.1).
4. **Non-abelian subgroup codes and non-normal obstructions (Theorems 4a--4e):** Unconditional cut-rank formula $r_{T_C}(S) = |\pi_S C|\,|\pi_{J \setminus S} C|/|C|$ and (assuming OpenAI Nov 24 / Dec 11) universal lower bound $H(T_C; x) \ge I_{\mathrm{cut}}(T_C; x)$; exact equality (assuming OpenAI Nov 24 / Dec 11) for all arity-$3$ subgroup codes (Goursat--central-product local permutation isomorphism), all $p$-derived codes of arbitrary arity in characteristic $p$ (simultaneous upper-triangularization), all simple-power codes (via Goursat--Ribet), and all coprime-metabelian codes (Schur--Zassenhaus local abelianization); $4$-party Ingleton compliance (known from Mao--Hassibi) and pairwise wire peeling; and non-normal coset obstructions at $|J| = 3$ ($S_3$, Strassen border rank $\ge 4 > 3$) and $|J| = 4$ ($S_4$, formula $6$ vs. exact rank $12$ over $\mathbb{Q}, \mathbb{F}_3$ and $8$ over $\mathbb{F}_2$).

| Path | Content |
|---|---|
| `paper/` | Preprint Markdown source (`gaussian-cut-stabilizers-groups.md`) and compiled PDF (`gaussian-cut-stabilizers-groups.pdf`). |
| `verify/verify.py` | Main exact zero-float verifier (pure Python 3.9+ stdlib, `-B -I` compatible, refuses `-O`): checks 100% of $\mathcal{S}$ and $V \setminus \mathcal{S}$ (zero sampling) across exact cyclotomic $\mathbb{Z}[\zeta_d]$ stabilizer reductions (`AME(4,3)`, $|C_5\rangle_3$ 59,049 entries, $|C_3\rangle_5$ 15,625 entries, non-free $d=9$, mixed $(3,9)$, $\chi \ne 1$ shifts on $d=3$, non-graph $d=5$, and $d=9$, odd $d \le$ 45), catalytic LU ($d=2,4,6$, mixed $(2,4)$), Hamilton $Q$ ($2 \le D \le$ 60) and $d=4$ state check, $|C_5\rangle_2$ 759,375-tuple search and $I_{\boldsymbol{\sigma}} = (0, 0, 64)$, $|\mathrm{AME}(6,2)\rangle$ 729-tuple search and 64/64 2-copy reduction, $\mathcal{H}_{1+t}(S_3)$ $\mathbb{Z}[t]$-det (deg 8), $\mathcal{H}_{1+t, 1+t^2}(D_4)$ $\mathbb{F}_2[t]$-det (deg 21), $\mathbb{F}_2[S_3]$ and $\mathbb{F}_3[A_4]$ Clifford blocks, $B_2(F)$ and $W_3$ separations, 6 arity-$3$ Goursat local bijections, 4-party $p$-derived triangularization and Ingleton, Schur--Zassenhaus ($S_3^4, A_4^4$), and non-normal $S_3, S_4$ obstructions. |
| `verify/stress.py` | Independent stress, boundary, and mutation suite (pure Python 3.9+ stdlib, zero floats, `-B -I` compatible, refuses `-O`): 4 independent recomputations (stabilizer projector rebuild $81/81, 32/32$; $\mathbb{F}_2$ alternating rank $14/20$ and parity rank $34/40$; $\mathbb{Q}$ and $\mathbb{F}_{32}$ Hecke evaluations; exhaustive Ingleton across 3,876 + 210 normal $4$-tuples), 5 boundary/excluded cases (no mod-$4$ two-square solution, $\mathbb{F}_4[Q_8] \not\cong \mathbb{F}_4[D_4]$ across 1,024 lifts, $S_3$ non-subgroup, $B_2$ collinear $8 < 9$, $|C_4\rangle_2$ Tier-1 split), 15 live mutations against `verify.py` (including wrong Step 1 Pauli shift M15), and `-O` refusal checks. |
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
[OK] Theorem 1 (odd-d Weyl-Bell & 2-copy conjugation): AME(4,3), |C_5>_3 (59,049 entries), |C_3>_5 (15,625 entries), non-free d=9, mixed (3,9), chi!=1 & non-graph d=5 shifts (100% of S), all odd d <= 45.
[OK] Theorem 2 (universal catalytic Weyl-Bell & qubit dichotomy): catalytic LU verified (d=2,4,6,mixed), Hamilton Q verified (2<=D<=60), |C_5>_2 2-copy LC max=9/10 across 759375 tuples (unique dim 5), I_sigma=(0, 0, 64), AME(6,2) 1-copy max=4/6 & 2-copy LC-CSS 64/64.
[OK] Theorem 3 (group algebras & separations): H_{1+t}(S_3) Z[t]-det deg 8 (lead -1), H_{1+t,1+t^2}(D_4) F_2[t]-det deg 21, F_2[S_3] & F_3[A_4] Clifford blocks, B_2 strict drop (2048 < 2187), W_3 support separation (27 < 32).
[OK] Theorem 4 (non-abelian subgroup codes & non-normal obstructions): |J|=3 Goursat ((1, 6, 1, 1, 1), (2, 1, 1, 1, 3), (1, 1, 1, 4, 4), (1, 1, 1, 4, 4), (9, 1, 1, 1, 9), (3, 1, 1, 1, 4)), |J|=4 p-derived triangularization & Ingleton (32, 32, 18), Schur-Zassenhaus abelianization (36, 192), non-normal S_4 cut-rank break (formula=6, Q=12, F_2=8, F_3=12).
All exact zero-float verification checks succeeded.
```

Expected output from `stress.py`:

```text
[OK] Stress 1 (independent stabilizer projector rebuild): AME(4,3) 81/81, |C_5>_2 32/32.
[OK] Stress 2 (independent F_2 linear algebra for I_sigma): alternating rank 14/20 with q(k)=1 witness; T_S parity rank 34/40 -> 2^6 = 64.
[OK] Stress 3 (independent Hecke determinant evaluations): S_3 matched at 5 Q-points (deg 8); D_4 matched over F_32 (val=10 != 0).
[OK] Stress 4 (exhaustive Ingleton on normal lattices): D_4 x C_2 (19 normals, 3876 4-tuples), S_3 x S_3 (10 normals, 210 4-tuples).
[OK] Stress 5 (boundary & excluded cases): mod-4 sols=0, F_4[Q_8] zero-sq lifts=0, S_3 mult non-subgroup, B_2 collinear (8, 9), |C_4>_2 Tier-1 split (4, 4).
[OK] Stress 6 (15/15 live non-tautological mutations all caught): M1_ame43_phase_flip: caught AssertionError; M2_odd_invalid_ab: caught AssertionError; M3_catalytic_d4_phase_flip: caught AssertionError; M4_hamilton_bad_quad: caught AssertionError; ...
[OK] Stress 7 (-O refusal): both verify.py and stress.py exit non-zero under -O.
All independent stress, boundary, and mutation checks succeeded.
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`; runtimes vary by hardware): `verify.py` 8.22 s (Python 3.12.13) / 12.79 s (Python 3.9.6); `stress.py` 7.71 s (Python 3.12.13) / 10.74 s (Python 3.9.6).

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer, rational (`Fraction`), cyclotomic $\mathbb{Z}[\zeta_d]$, finite-field $\mathbb{F}_p$, and polynomial ($\mathbb{Z}[t]$, $\mathbb{F}_2[t]$) arithmetic with zero floating-point operations. Every `[OK]` line prints only after all assertions pass, both scripts run cleanly under `python3 -B -I` (tested on Python 3.12.13 and macOS Python 3.9.6) and refuse `python3 -O`, and all 15 live mutations in `stress.py` are asserted to fail. The scripts certify every concrete algebraic witness, polynomial determinant, exhaustive finite search, and counterexample in Theorems 1--4e; they do not formally check the general infinite-family paper proofs or the imported theorems of OpenAI (November 24 and December 11, 2026).

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
