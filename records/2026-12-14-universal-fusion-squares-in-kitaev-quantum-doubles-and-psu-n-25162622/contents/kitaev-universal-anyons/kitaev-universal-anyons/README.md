# Universal Fusion Squares in Kitaev Quantum Doubles and $\mathrm{PSU}(N)_k$ Modular Tensor Categories: Obstructions, Alternating and Sporadic Constructions, and Christoffel Uniqueness (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25162622. Preprint, not peer reviewed.

## What this archive contains

We study **universal simple objects** (simple objects $X \in \operatorname{Irr}(\mathcal{C})$ with universal fusion square $X \otimes X \supseteq \operatorname{Irr}(\mathcal{C})$, i.e., simultaneous fusion covering number $2$ in rank $\ge 2$) across fusion categories over $\mathbb{C}$, Kitaev quantum doubles $\mathcal{D}^\omega(G)$, and $\mathrm{PSU}(N)_k = (\mathrm{SU}(N)_k)_{\mathrm{ad}}$ modular tensor categories for $\gcd(N, k) = 1$. (This is a fusion-ring covering property, distinct from braiding universality in topological quantum computation.)

Specifically, the paper establishes:

- **Theorem 1 (Obstructions and twisted-double sharpness):** Building on Gelaki--Nikshych and Natale, any universal simple object in a fusion category is self-dual and forces $U(\mathcal{C}) = \{1\}$; in a non-degenerate braided (in particular modular) fusion category it forces $\operatorname{Inv}(\mathcal{C}) = \{\mathbf{1}\}$ (sharp via $\operatorname{Rep}(S_3)$ and $\mathrm{PSU}(2)_4$). In $\mathcal{D}(G)$, this forces $G = [G, G]$ and $Z(G) = 1$ (insufficient by $2^4 : A_5$). In twisted doubles $\mathcal{D}^\omega(G)$, combining the exact sequence of Mason and Ng with the slant-product homomorphism $z \mapsto [i_z\omega]$ gives $\operatorname{Inv}(\mathcal{D}^\omega(G)) = \{\mathbf{1}\}$ iff $G = [G, G]$ and $z \mapsto [i_z\omega]$ is injective on $Z(G)$; we construct $G = \mathrm{SL}_2(5) \circ \mathrm{SL}_2(5) \hookrightarrow \mathrm{SO}(4)$ ($|G| = 7{,}200$, $Z(G) \cong C_2$) with the pulled-back $\mathrm{SO}(4)$ Euler class $\omega = e|_G$ attaining $\operatorname{Inv}(\mathcal{D}^\omega(G)) = \{\mathbf{1}\}$ despite $Z(G) \neq 1$ (sharpness of the invertible-object obstruction alone, without establishing universality in $\mathcal{D}^\omega(G)$).
- **Theorem 2 (All alternating doubles $\mathcal{D}(A_n)$, $n \ge 5$):** For every $n \ge 5$, all $n - 2$ simple objects on the class of cycle type $(n-2, 1, 1)$ ($n$ odd) or $(n-2, 2)$ ($n$ even) are universal in $\mathcal{D}(A_n)$ (proved via Lemmas 10--12, using Swanson's cyclic-branching theorem for $n > 14$ and exact Murnaghan--Nakayama checks for $5 \le n \le 14$, plus 13 explicit base witnesses and edge-insertion induction).
- **Theorems 3--4 (Unitary obstructions):** For every prime power $q \ge 3$ with $3 \nmid (q + 1)$, $\mathcal{D}(\mathrm{PSU}_3(q))$ has zero universal simple objects (Theorem 3). For every odd $m \ge 3$ with $\gcd(m, q + 1) = 1$, a Wall--Macdonald generating-function identity rules out all pure-flux, $1$-dimensional-charge, and arbitrary-dimension semisimple universal simple objects in $\mathcal{D}(\mathrm{PSU}_m(q))$ (Theorem 4).
- **Computational result 5 (Unitary sharpness boundaries & 27 sporadic/Tits doubles):** Exact matrix-group and Dixon $\mathcal{B}_\infty$ verification confirms $\mathrm{PSU}_3(3)$ ($0$ univ), $\mathrm{PSU}_3(4)$ ($0$ univ), $\mathrm{PSU}_3(5)$ ($\ge 4$ univ), and $\mathrm{PSU}_4(2)$ ($5$ univ), and exact $\mathcal{B}_\infty$ cyclotomic certification from seven verbatim GAP `CTblLib` v1.3.11 tables (cross-checked in `stress.py` on all $k = 1$ multiplicities and all $1{,}391$ non-identity structure constants) certifies universal self-centralizing cyclic classes in $\mathcal{D}(G)$ for all $26$ sporadic simple groups and the Tits group ${}^2F_4(2)'$ ($27/27$; proved via Lemma 13).
- **Theorems 6--7, Computational result 8, and Conjecture 9 ($\mathrm{PSU}(N)_k$ Christoffel uniqueness and partial existence):** For all coprime $(N, k)$, $\mathrm{PSU}(N)_k$ admits at most one universal simple object, the unique $N$-ality-zero shift $\lambda^*(N, k)$ of the balanced Christoffel weight, with exact multiplicity $1$ on all corner weights for $k \ge 2$ (Theorem 6); $\lambda^*(N, k)$ is universal for all $\min(N, k) \in \{1, 2, 3\}$ (Theorem 7, using Ostrik--Sun level-rank duality for $k \in \{2, 3\}$) and across all 38 tested coprime pairs ($2 \le N \le 8$, including 16 pairs with $\min(N, k) \ge 4$ up to rank 728; Computational result 8). General existence for $\min(N, k) \ge 4$ remains Conjecture 9.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `verify/verify.py` | Main zero-float exact verifier (Python 3 standard library only, canonical $\mathcal{B}_\infty$ cyclotomic arithmetic): checks Theorem 1 finite constructions ($2^4 : A_5$, exact $7{,}200$-element $G = \mathrm{SL}_2(5) \circ \mathrm{SL}_2(5) \subset \mathrm{SO}(4)$ over $\mathbb{Q}(\sqrt{5})$, $w_4(V_4|_A)$, $7$ explicit $3$-cocycles of $\mathbb{F}_2$-rank $7$, $\Phi_{z,u,v}|_W = +1$, $\Phi_{z,u,v}(\omega_{\mathrm{III}}) = -1$, slant coboundary, $\mathrm{PSU}(2)_4$ products $2 \otimes_4 2$, $4 \otimes_4 4$, $4 \otimes_4 2$), Theorem 2 (13 base witnesses + 1,361 cycle types for $5 \le n \le 20$, Murnaghan--Nakayama $k = 1$ for $5 \le n \le 14$, full pure-flux Witherspoon squares for $([g_5], \mathbf{1})$ in $\mathcal{D}(A_5)$ and $([g_6], \mathbf{1})$ in $\mathcal{D}(A_6)$), Theorems 3--4 & Result 5(1) (exact matrix groups & Dixon $\mathcal{B}_\infty$ tables for $\mathrm{PSU}_3(3), \mathrm{PSU}_3(4), \mathrm{PSU}_3(5), \mathrm{PSU}_4(2)$, Wall--Macdonald GF through $m = 12$, $C_3$ Weil sums), Result 5(2) (SHA-256 + exact $\mathcal{B}_\infty$ certification of all 27 sporadic/Tits doubles), and Theorems 6--7 & Result 8 (38 coprime $\mathrm{PSU}(N)_k$ Kac--Walton checks, corner mult $1$, $N = 3$ closed form). |
| `verify/stress.py` | Independent cross-check & stress suite (Python 3 standard library only): `-O` refusal on both scripts, independent $\mathcal{B}_\infty$ Kac--Peterson $S$-matrix + Verlinde checks on every self-dual weight across 12 $\mathrm{PSU}(N)_k$ MTCs (including $(4, 5)$ and $(5, 4)$ with $\min(N, k) = 4$), independent $22 \times 22$ Lusztig/DPR $(S, T)$-matrices & Verlinde check on $\mathcal{D}(A_5)$, Route-B $\mathbb{Z}[x]/(\Phi_n(x))$ cross-check of all $k = 1$ multiplicities and all $1{,}391$ non-identity structure constants across all 27 sporadic/Tits groups (sharing raw `.tbl` extraction, tokenization, power-map parsing, and number-theoretic helpers), 8 excluded/boundary cases, and 12/12 adversarial mutations asserting specific rejection reasons. |
| `data/ctbllib/` | Seven verbatim, unmodified `.tbl` files from GAP `CTblLib` v1.3.11 (2025-05-25, `GPL-3.0-or-later`), together with `GPL`, `PackageInfo.g`, and `PROVENANCE.md`. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (automated multi-database search plus live online API supplements externally checked on 2026-12-14). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original code), CC BY 4.0 (original text/logs), and `GPL-3.0-or-later` notice for `data/ctbllib/`. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only (tested under both `/usr/bin/python3 -B -I` 3.9.6 and Python 3.12.13 `-B -I`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
python3 -B -I stress.py
```

Expected key output lines:

```text
Theorem 1 verified: 2^4:A_5 (0 Thompson), G=SL_2(5) o SL_2(5) in SO(4) (|G|=7200, perfect, Z=C_2, A=C_2^3, w_4, 7 cocycles/rank 7, Phi|_W=+1, Phi(omega_III)=-1), slant coboundary, PSU(2)_4 boundary
Theorem 2 verified: D(A_n) 13 base + 1361 cycle types (n=5..20), MN k=1 (496 S_n irreps, n=5..14), full D(A_5) [rank 22] & D(A_6) [rank 44]
Theorems 3-4 & Result 5(1) verified: PSU_3(3) [0 univ, all 167 C_G Weil mults=0 across 14 classes], PSU_3(4) [0 univ], PSU_4(2) [5 univ], PSU_3(5) [>=4 univ], Wall-Macdonald GF (m<=12), C_3 Weil sums (q=2,3,4)
Computational result 5(2) verified: 27/27 sporadic and Tits 2F4(2)' quantum doubles certified (SHA-256 + exact B_inf)
Theorems 6-7 & Result 8 verified: 38 coprime PSU(N)_k pairs (2<=N<=8, 16 with min(N,k)>=4 up to rank 728) have unique Christoffel universal simple object + corner mult 1 + PSU(3)_k closed form
all verification checks completed with 0 failures (exact integer/cyclotomic arithmetic, zero floats).
Stress 1 verified: python -O refusal on verify.py and stress.py
Stress 2 verified: independent exact B_inf Verlinde S-matrix cross-check across 12 PSU(N)_k MTCs (including (4,5) and (5,4) with min(N,k)=4)
Stress 3 verified: independent 22x22 D(A_5) Lusztig/DPR (S,T) [SS*=3600I, S^2=3600C, (ST)^3=60S^2, all 3 simples on 3A universal, Verlinde==Witherspoon]
Stress 4 verified: Route B Z[x]/(Phi_n(x)) cross-checked all k=1 mults + all 1391 non-identity classes across all 27/27 sporadic and Tits groups (shared CTblLib parser)
Stress 5 verified: all 8 boundary and excluded cases (A_3, A_4, S_5, SL_2(5), SU(N)_k, PSU(3)_3, A_8 7-cycle, GU_4 vs GU_5)
Stress 6 verified: all 12/12 adversarial mutation tests rejected for their intended reasons
all stress checks completed with 0 failures (cross-checks and 12/12 mutations rejected).
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (single-threaded): `verify.py` under 25 s under Python 3.12.13 and under 55 s under `/usr/bin/python3` 3.9.6 (logged in `logs/verify.log`); `stress.py` under 2 s under Python 3.12.13 and under 3 s under `/usr/bin/python3` 3.9.6 (logged in `logs/stress.log`).

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer, rational, finite-field, permutation, or cyclotomic arithmetic (zero floating-point operations in any mathematical computation). Both scripts run cleanly under `python3 -B -I` and refuse execution under `python3 -O`, and 12/12 adversarial mutations in `stress.py` are asserted to fail with their specific expected assertion messages. The programs do not formally verify the paper proofs of Theorems 1--4, 6--7, or Lemmas 10--13 for infinite $n, q, m, N, k$; they do not reconstruct the sporadic character tables from group generators; and they do not prove Conjecture 9 beyond the 16 tested pairs with $\min(N, k) \ge 4$.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
