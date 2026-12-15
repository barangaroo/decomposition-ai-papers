# Universal Tensor Squares over $\mathbb{R}$ and $\mathbb{Q}$ for Non-Abelian Finite Simple Groups (Unconditional Outside $A_n$), and Sharp Rational Realizability ($\mathbb{Q}(\chi) = \mathbb{Q}$, $m_{\mathbb{Q}}(\chi) = 1$) Outside Exceptional $\mathrm{PSU}_m(q)$ (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25162603. Preprint, not peer reviewed.

## What this archive contains

Over $\mathbb{C}$, combining Heide, Saxl, Tiep, and Zalesski (Proc. LMS 106 (2013), doi:10.1112/plms/pds062, arXiv:1209.1768v1, Theorem 1.2, Remark 1.3(1)--(3), and Lemma 5.3) with the unrefereed alternating-group preprint Pullagurla (doi:10.5281/zenodo.25149199, Theorem 1 and Corollary 2; importing OpenAI's unrefereed Lean-verified cyclic staircase support theorem for $n \ge 46$) leaves a single infinite family of exceptions to tensor-square universality among non-abelian finite simple groups: $G \cong \mathrm{PSU}_m(q)$ with $m \ge 3$ and $\gcd(m, 2(q+1)) = 1$ (including $G_2(2)' \cong \mathrm{PSU}_3(3)$).

This preprint proves two main theorems (unconditionally for every finite simple group of Lie type, all 26 sporadic simple groups, and the Tits group ${}^2F_4(2)'$, and conditionally on Pullagurla, doi:10.5281/zenodo.25149199, Theorem 1 for the alternating groups $A_n$, $n \ge 5$):

1. **Theorem 1 (Universal tensor squares over $\mathbb{R}$ and $\mathbb{Q}$; unconditional outside $A_n$):** Let $G$ be a non-abelian finite simple group. Unconditionally for every finite simple group of Lie type, all 26 sporadic simple groups, and ${}^2F_4(2)'$ (and conditionally on Pullagurla, doi:10.5281/zenodo.25149199, Theorem 1 for $A_n$, $n \ge 5$), $G$ possesses an irreducible $\mathbb{R}G$-module $V_{\mathbb{R}}$ whose tensor square $V_{\mathbb{R}} \otimes_{\mathbb{R}} V_{\mathbb{R}}$ contains every irreducible $\mathbb{R}G$-module as a direct summand, and an irreducible $\mathbb{Q}G$-module $V_{\mathbb{Q}}$ whose tensor square $V_{\mathbb{Q}} \otimes_{\mathbb{Q}} V_{\mathbb{Q}}$ contains every irreducible $\mathbb{Q}G$-module as a direct summand.
2. **Theorem 2 (Sharp rational realizability of absolutely irreducible universal modules; unconditional outside $A_n$):** Let $G$ be a non-abelian finite simple group under the same unconditional/conditional scope. Then $G$ possesses an absolutely irreducible $\mathbb{Q}G$-module $V$ (i.e., affording $\chi \in \operatorname{Irr}_{\mathbb{C}}(G)$ with $\mathbb{Q}(\chi) = \mathbb{Q}$ and $m_{\mathbb{Q}}(\chi) = 1$) whose tensor square $V \otimes_{\mathbb{Q}} V$ contains every irreducible $\mathbb{Q}G$-module as a direct summand if and only if $G \not\cong \mathrm{PSU}_m(q)$ with $m \ge 3$ and $\gcd(m, 2(q+1)) = 1$.

In addition, **Proposition 3** proves exact unconditional Singer-torus multiplicity identities for every exceptional $\mathrm{PSU}_m(q)$ ($m \ge 3$ odd, $\gcd(m, q+1) = 1$, $(m, q) \neq (3, 2)$): any regular cuspidal Singer-torus character $\tau_{\mathrm{Sing}}$ satisfies $\tau_{\mathrm{Sing}} \neq \overline{\tau_{\mathrm{Sing}}}$, $\langle \tau_{\mathrm{Sing}}^2, \phi_{\min} \rangle_G = 1$, and $\langle \tau_{\mathrm{Sing}}\overline{\tau_{\mathrm{Sing}}}, \omega_{m,q}^k \rangle_G = \langle \tau_{\mathrm{Sing}}^2, \omega_{m,q}^k \rangle_G = 1$ for all $1 \le k \le q$.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `verify/verify.py` | Main exact cyclotomic verifier (Python 3 standard library only, zero floating-point operations in any mathematical computation): unconditional SHA-256 verification of all 11 `.tbl` files; exact $\mathrm{SL}_2(4) \cong A_5$ character-table identities ($3_a \cdot 3_b = 4 + 5$, all 7 exact induced-character decompositions from $A_4$ and $S_3$, and $\Phi_t$, independent of `CTblLib`); exact group order, centralizer divisibility, class-size sum, row-1 triviality, degree-square sum, simplicity kernels, full row and column orthogonality (120,229 pairs each), and Frobenius--Schur indicators where used across all 38 `CTblLib` v1.3.11 tables (7 exceptional $\mathrm{PSU}_m(q)$, 4 non-exceptional unitary Steinberg controls checking rational universal Steinberg squares, all 26 sporadic simple groups, and ${}^2F_4(2)'$); exact $m_{\mathbb{Q}} = 1$ certificates (elementary odd-degree / odd-multiplicity and secondary witnesses: 18 strictly smaller degree via Lemma 6, ${}^2F_4(2)'$ $\chi_{18}$ via Lemma 6, and 8 repeating odd-degree witnesses, without claiming global degree minimality) for all 27 sporadic/Tits groups; Harish--Chandra and Singer witnesses plus exhaustive complex-obstruction checks on all 7 exceptional unitary tables; independent Route B cross-check in $\mathbb{Z}[x]/(\Phi_n(x))$ and `fractions.Fraction` (all 2,213 diagonal norms, all 4,297 checked witness, Galois-orbit-sum, and helper multiplicities, and 43 cyclotomic polynomials $\Phi_n(\zeta_n) = 0$; separate Weil-pairing checks use Route A alone); and exact match against `verify/witnesses.json`. |
| `verify/stress.py` | Independent recomputation, boundary, and adversarial mutation suite (compatible with `python3 -I` and refusing `python3 -O`): from-scratch matrix construction of $\mathrm{SU}_3(3)$ (6,048 matrices over $\mathbb{F}_9$, independent of `CTblLib`); from-scratch matrix verification of $\mathrm{GL}_2(4)$ (180 matrices), $\mathrm{SL}_2(4)$ (60 matrices), $A_2$ (16 Hermitian matrices), all 15,360 dual-action triples $M \mapsto g_0 M g_0^*$, all 7 exact Lemma 8(2) decompositions from the matrix stabilizers $A_4, S_3 \le \mathrm{SL}_2(4)$, $w_0$, $\Phi_t$, $\mathrm{GU}_3(2)$ (648 matrices, $k = 1$ base case for $\omega_{3,2}^0$ and $\chi_{W_1}$), and the explicit $k = 1$ equivariant central-product isomorphism $\Phi : E_1 * E_1 \xrightarrow{\sim} E_\alpha$ ($8$ matrices of $E_1$, $256$ matrices of $U_2$) plus exact matrix representations $\rho_1$ ($72$ elements) and $\rho_\alpha$ ($288$ elements); Singer-torus and Case 2 finite-field checks (including composite $k \in \{9, 15\}$); negative boundary checks (real and bad-residue Harish--Chandra characters, exhaustive scan of every non-real character of Harish--Chandra degree across all 7 exceptional tables matching Proposition 7's bad-residue exclusion for $q \ge 3$ with zero failures for $q = 2$, parameter-$d$ identification up to generator choice across all 62 Harish--Chandra characters of $\mathrm{PSU}_3(3)$, $\mathrm{PSU}_3(4)$, $\mathrm{PSU}_3(7)$, and $\mathrm{PSU}_3(9)$ (one $\gcd(d, q^2 - 1)$-class, matching Galois-orbit size, and exact reality status per row: 6 real rows—all satisfying $(q + 1) \mid 2d$—and 56 non-real rows, with row-by-row agreement between the $(q + 1) \mid 2d$ residue flag and failure membership across all 56 non-real rows), and even multiplicities of $J_3$ $\chi_9$ in all 14 rational-valued Galois-orbit-sum squares of $J_3$); exhaustive Route-A check of all 64 Singer-torus cuspidal characters and all 776 exact Singer/non-unipotent Weil pairings across all 7 exceptional tables (including $\tau_{\mathrm{Sing}}\overline{\tau_{\mathrm{Sing}}} \supseteq \mathrm{St}^2$); and 13 adversarial mutation tests asserted to fail as expected (`AssertionError` for M1--M12; non-zero exit with terminal `RuntimeError` line on `stderr` for M13) with expected message substrings. |
| `verify/witnesses.json` | Machine-readable exact witness certificate table verified against `verify/verify.py`. |
| `data/ctbllib/` | Eleven verbatim, unmodified `.tbl` files from GAP `CTblLib` v1.3.11 (2025-05-25, `GPL-3.0-or-later`), together with `GPL`, `PackageInfo.g`, and `PROVENANCE.md`. |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local machine paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work search log (automated multi-database search plus live online API and web supplements externally checked on 2026-12-14). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original code), CC BY 4.0 (original text/JSON/logs), and `GPL-3.0-or-later` notice for `data/ctbllib/`. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only (no third-party packages). Both scripts pass under `python3 -B -I` (tested on Python 3.9.6 and Python 3.12.13).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
```

Expected key output lines:

```text
[5/5] all verification checks completed: 38 groups, 120229 row/col orth pairs, 2213 Route-B norms, 4297 Route-B mults, 43 cyclotomic conductors, 0 failures
all stress checks completed: 64 Singer chars, 776 Singer-Weil pairings, 13 mutations rejected, 0 failures
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (host architecture `arm64` and timings archived in `logs/`): `verify.py` about 10 to 20 s, `stress.py` about 3 to 9 s.

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer, rational, or cyclotomic arithmetic (zero floating-point operations in any mathematical computation). Every summary line is printed only after assertions on the verified mathematical conditions and exact deterministic summary counts succeed; both scripts run cleanly under `python3 -B -I` and refuse execution under `python3 -O`; and 13 adversarial mutations are asserted to fail as expected (`AssertionError` for M1--M12; non-zero exit with terminal `RuntimeError` line on `stderr` for M13) with expected message substrings. The programs certify the 26 sporadic simple groups and ${}^2F_4(2)'$ for Theorem 2 (from verbatim `CTblLib` v1.3.11 tables), check the finite $\mathrm{SL}_2(4) \cong A_5$, $\mathrm{GU}_3(2)$, and $k = 1$ $E_1 * E_1 \xrightarrow{\sim} E_\alpha$ matrix ingredients of Lemma 8 and Proposition 9 (independently of `CTblLib`), verify the Harish--Chandra and Singer witnesses on all 7 exceptional and Steinberg witnesses on 4 control $\mathrm{PSU}_m(q)$ tables in `CTblLib` v1.3.11, and reconstruct $\mathrm{SU}_3(3)$ independently from scratch. They do not formally check the algebraic paper proofs of Theorem 1, Theorem 2 (Lie-type and alternating families), Proposition 3, Lemmas 5--6, or Propositions 7 and 9 in a proof assistant, they do not reconstruct the 26 sporadic, ${}^2F_4(2)'$, or larger unitary character tables from group generators, and they do not assert global degree minimality of the secondary Table 2 witnesses among all $m_{\mathbb{Q}} = 1$ characters.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
