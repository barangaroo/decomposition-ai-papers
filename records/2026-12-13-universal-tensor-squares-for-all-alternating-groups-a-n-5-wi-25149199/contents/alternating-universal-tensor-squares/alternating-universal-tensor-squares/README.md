# Universal Tensor Squares for All Alternating Groups $A_n$ ($n \ge 5$), with a Re-Verification of the Sporadic Simple Groups

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-13. doi:10.5281/zenodo.25149199. Preprint, not peer reviewed.

## What this archive contains

The paper proves that for every integer $n \ge 5$, there exists an explicit non-self-conjugate partition $\mu_n \vdash n$ such that the restricted character $\chi_n = \operatorname{Res}_{A_n}^{S_n}(\chi^{\mu_n})$ is an irreducible complex character of $A_n$ whose tensor square $\chi_n^2$ contains every irreducible complex character of $A_n$ as a constituent (Theorem 1). We also provide an independent, exact cyclotomic re-verification, from verbatim GAP `CTblLib` v1.3.11 character tables, of Eamonn O'Brien's computation (recorded in Heide, Saxl, Tiep, and Zalesski, 2013, Remark 1.3(3)) that all 26 sporadic simple groups possess universal irreducible characters, together with the Tits group ${}^2F_4(2)'$ (Remark 1.3(1)), exhibiting rational-valued orthogonal witnesses in all 27 groups (Computational result 3). Combining Theorem 1 with this re-verification and the Steinberg-square classification for simple groups of Lie type by Heide, Saxl, Tiep, and Zalesski (doi:10.1112/plms/pds062, arXiv:1209.1768v1, Theorem 1.2, Remark 1.3(1)--(2), and Lemma 5.3) gives the full description for non-abelian finite simple groups: a non-abelian finite simple group $G$ possesses a universal tensor square if and only if $G$ is not isomorphic to $\mathrm{PSU}_n(q)$ with $n \ge 3$ and $\gcd(n, 2(q+1)) = 1$ (Corollary 2).

The proof of Theorem 1 for $n \ge 46$ is on paper (modulo the finite checks in Propositions 19 and 20 and the sole non-classical external theorem imported in the proof of Theorem 1, the cyclic staircase support theorem `OAI.Saxl.cyclic_saxl_conjecture` of OpenAI's September 24, 2026 preprint, audited locally under Lean `v4.34.1` in `lean_audit/`). The finite degrees $5 \le n \le 45$ (41 degrees, 540,623 partitions) and overlap degrees $46 \le n \le 55$ (10 degrees, 2,444,230 partitions) are certified by exact modulo-$p$ Murnaghan--Nakayama arithmetic.

| Path | Content |
|---|---|
| `paper/` | The paper: Markdown source and compiled PDF. |
| `verify/verify.py` | Main exact-arithmetic verifier: compiles `an_witness_search.cpp`, checks finite witnesses $n = 5..45$ and overlap $n = 46..55$, checks Balance ($M = 9..60$, $r \ge 1$, 1,768 triples), asymptotic polynomials ($M \ge 22$), intermediate 256-state dichotomy ($11 \le M \le 21$, 170 triples, 43,520 states, plus 24 $r = 0$ checks for $10 \le M \le 21$), and boundary closure $n = 46..66$ (84 survivors across the 6 residual degrees). |
| `verify/an_witness_search.cpp` | Standalone C++17 exact modulo-$p$ Murnaghan--Nakayama border-strip DP certifier (standard library only, `-Wall -Wextra -Werror`). |
| `verify/stress.py` | Independent recomputation and stress suite (compatible with `python3 -I`): ASan+UBSan cross-check against Python Murnaghan--Nakayama (672 residue pairs for one witness per degree, $n = 5..15$), exact class-dependent quadratic-field $\mathbb{Q}(\sqrt{D})$ split-class $A_n$ tables (985 nonsplit-input multiplicities, $n = 5..10$), direct unseparated tensor contractions ($M \le 5$), exact $M = 9..11$ Lemma-10/Prop-13 initial-segment geometries (33 calls covering 17 distinct $(M, r)$ geometries, 27 $r \ge 1$ interior calls across 14 distinct geometries) and Pauli path fixtures (10 fixtures covering 6 distinct path placements), direct oriented Band ($M = 9$, $n = 46..51$, plus extra-range $M = 6..8$) and oriented Balance ($M = 9$, $r \in \{1, 2\}$, $n = 48..51$) checks against mod-$P_1$/$P_2$ Kronecker dumps (18 double-zero targets across all 10 dumps, 8 in Balance degrees), Pieri shift checks and boundary failures, $A_3$/$A_4$/$S_9$/self-conjugate boundary cases, 22 adversarial mutations, and `-O` refusal checks. |
| `verify/verify_sporadics.py` | Dual-route exact cyclotomic re-verification of all 26 sporadic simple groups and ${}^2F_4(2)'$ via two independent exact cyclotomic arithmetic implementations sharing raw table block extraction (global $\mathbb{Z}$-basis $\mathcal{B}_\infty$ and $\mathbb{Z}[x]/(\Phi_n(x))$ + rational Galois expectation), unconditional SHA-256 checks on the 7 `.tbl` files, full row/column orthogonality (67,576 pairs each), simplicity checks, and 9 adversarial mutations. |
| `verify/sporadic_witnesses.json` | Machine-readable witness table produced by `verify_sporadics.py`. |
| `data/ctbllib/` | Seven verbatim, unmodified `.tbl` files from GAP `CTblLib` v1.3.11 (2025-05-25, `GPL-3.0-or-later`), together with `GPL`, `PackageInfo.g`, and `PROVENANCE.md`. |
| `lean_audit/` | Audit driver (`check_saxl.lean`), `#print axioms` output (`axioms.log`), full 38-module `leanchecker` replay log (`leanchecker_saxl_all38.log`), and definition-by-definition Lean-to-paper map (`README.md`) for the external upstream theorem `OAI.Saxl.cyclic_saxl_conjecture` (`openai/math`, commit `0a7d702ba`). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `stress.log`, `sporadics.log`, `optimized_refused.log`, `checksums.log`) with local machine paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-13.md` | Dated prior-work search log (automated multi-database search output plus live online API supplements externally checked on 2026-12-13). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (original code), CC BY 4.0 (original text), and `GPL-3.0-or-later` notice for `data/ctbllib/`. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not pass `-O`), standard library only, and a C++17 compiler (`clang++`, `g++`, or `c++`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 verify.py
python3 stress.py
python3 verify_sporadics.py
```

Expected key output lines:

```text
finite witnesses verified: n=5..45 (41 degrees, 540623 partitions) and overlap n=46..55 (10 degrees, 2444230 partitions), all certified mod P1
intermediate capacity verified: 170 (M,r,eps) triples for 11<=M<=21 (165 canonical, 43520 boolean states, 0 failures; 24 r=0 cases for 10<=M<=21)
boundary closure verified: n=46..66 (21 degrees; 4 r=0, 11 256-state; n=47: 0 surviving; n=66: 0 surviving; n in {52,53,54,55,65}: 84/84 covered by exact Young prefix bounds)
balance and asymptotic checks verified: M=9..60 balance (1768 triples, 0 failures), M>=22 (7 exact inequalities), full degree partition n=5..500
all verification checks completed with 0 failures
all stress checks completed: 22 mutations rejected, 0 failures
VERIFIED_ALL_26_SPORADICS_AND_TITS_EXACT_CYCLOTOMIC (27 groups, 67576 orth pairs, 1476 Route-B mults, 9 mutations rejected)
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (see `logs/`): `verify.py` under 7 s, `stress.py` under 12 s, `verify_sporadics.py` under 5 s.

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer, rational, or cyclotomic arithmetic (zero floating-point operations in any mathematical computation). Every verification summary line is printed only after assertions on the verified mathematical conditions and exact deterministic summary counts pass, all three Python scripts run cleanly under `python3 -I` and refuse execution under `python3 -O`, and 31 adversarial mutations (22 in `stress.py` and 9 in `verify_sporadics.py`) are asserted to fail for their intended reasons. The programs verify the finite degrees $n = 5..45$ (and overlap $46..55$), the intermediate 256-state capacity dichotomy ($11 \le M \le 21$, plus 24 $r = 0$ checks spanning $10 \le M \le 21$), the boundary closure ($n = 46..66$), the sporadic and Tits character tables from `CTblLib` v1.3.11, direct unseparated contractions ($M \le 5$), $M = 9..11$ initial-segment placement, row/column block-length ($L = L^t$) agreement ($33$ calls covering $17$ distinct $(M, r)$ geometries, $27$ $r \ge 1$ interior checks across $14$ distinct geometries), and Pauli path products ($10$ fixtures covering $6$ distinct path placements), and direct oriented Band ($M = 9$, $n = 46..51$, plus extra-range $M = 6..8$) and oriented Balance ($M = 9$, $r \in \{1, 2\}$, $n = 48..51$: $14{,}748$ $H_4 \le K$ hits and $508{,}028$ full Young-prefix $P_A(k)$ hits; $18$ double-zero targets across all $10$ dumps, $8$ in Balance degrees) criteria against mod-$P_1$/$P_2$ Kronecker dumps. They do not formally check the algebraic paper proofs (Lemmas 5--16 and Propositions 13, 15, 17, 18), do not run full unseparated $\bigl(\prod_i |R_i \cap F|!\bigr)^2$ block-factorial contractions at $M \ge 9$, and do not reconstruct the sporadic character tables from group generators. No Lean 4 formalization of our $A_n$ theorems is included; `lean_audit/` records our independent Lean `v4.34.1` build, `leanchecker` audit, and definition-by-definition match for the sole non-classical external theorem imported in the proof of Theorem 1 (`OAI.Saxl.cyclic_saxl_conjecture`).

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
