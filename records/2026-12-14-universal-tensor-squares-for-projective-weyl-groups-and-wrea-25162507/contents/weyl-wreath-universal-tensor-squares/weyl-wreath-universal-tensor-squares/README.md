# Universal Tensor Squares for Projective Weyl Groups and Wreath Quotients: Exact Classifications for $PB_{2m}$, $PB_{2m}^+$, $PD_{4k}$, and Infinite Families of $C_r \wr S_{rm} \to (C_r \wr S_{rm})/Z$ (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai), 2026-12-14. doi:10.5281/zenodo.25162507. Preprint, not peer reviewed.

## What this archive contains

This preprint classifies universal tensor squares of single irreducible complex characters across several infinite families of projective Weyl groups and projective wreath products:

- **Theorem 1 ($PB_{2m}$ and $B_{2m} \to PB_{2m}$, all $m \ge 1$; sufficiency for general $m \notin \{2, 4, 9\}$ conditional on unrefereed Theorem 13):** $PB_{2m}$ admits a universal irreducible character if and only if $4 \mid 2m$ and $2m \ge 12$; $B_{2m}$ admits $\chi$ with $\chi^2 \supseteq \operatorname{Irr}(PB_{2m})$ if and only if $2m \notin \{4, 8\}$ (including $B_{18}$ via $\chi^{((5, 1^4), (5, 1^4))}$).
- **Theorem 2 ($PB_{2m}^+$ and $B_{2m}^+ \to PB_{2m}^+$, all $m \ge 1$; alternating-group witness inequalities for $m \in \{2, 4, 5, \dots, 15\}$ and four finite $B_{2m}^+$ cases verified in `verify/verify.py`, sufficiency for $m \ge 16$ conditional on unrefereed Theorem 14):** $PB_{2m}^+$ admits a universal irreducible character if and only if $4 \mid 2m$ and $2m \ge 4$ (zero exceptions among multiples of $4$); $B_{2m}^+$ covers $\operatorname{Irr}(PB_{2m}^+)$ if and only if $2m \ge 4$ and $2m \neq 6$.
- **Theorem 3 ($D_{2m} \to PD_{2m}$, all $PD_{4k}$, and $PD_6$; alternating-group witness inequalities for $m \in \{2, 4, 5, \dots, 15\}$ verified in `verify/verify.py`, sufficiency for $m \ge 16$ conditional on unrefereed Theorem 14):** $D_{2m}$ covers $\operatorname{Irr}(PD_{2m})$ if and only if $2m \ge 4$; every $PD_{4k}$ ($k \ge 1$) admits an explicit central-trivial universal character; and $PD_6$ admits no central-trivial universal character.
- **Theorem 4 (Centerless $D_{2m+1} \cong PB_{2m+1}$):** Unconditional all-degree arithmetic obstruction forcing the principal diagonal hook lengths of $\alpha \subsetneq \beta$ to partition $m$ into distinct odd integers $\ge 3$, ruling out $D_3, D_5, D_9, D_{13}$.
- **Theorem 5 ($C_r \wr S_n \to (C_r \wr S_n)/Z$ and $G(r, p, n)/Z$):** Exact necessary conditions at $n = rm$ (central-trivial quotient universality holds only if $r$ is odd or $m$ is even, and fails at $m = 2$ for all $r$); global $2r$-cycle parity obstruction killing $m = 4$ for every odd $r \ge 3$ (with failure of $B_8 \to PB_8$ proved separately in Theorem 1); all-$r$ infinite upstairs coverage $C_r \wr S_{rm} \to (C_r \wr S_{rm})/Z$ for $m \in \{1, 3, 5, 6\}$ (central-trivial for every $r \ge 2$ at $m = 6$, and for every odd $r \ge 3$ at $m \in \{1, 3, 5\}$) via the Erdős--Ginzburg--Ziv and Marshall Hall Jr. theorems (with direct block analysis for $m \in \{1, 3, 5\}$ and a $2 \times 2$ cone-contraction transfer-matrix proof for $m = 6$); diagonal-box obstruction for $(C_3 \wr S_n)/Z$ ($3 \nmid n$) ruling out $n \in \{4, 5, 7, 8, 13, 14, 19, 20\}$ (and $n \in \{6, 12\}$ via Parts 1--2); and quotient-level (central-trivial) transfer to $G(r, p, n)/Z(G(r, p, n)) \cong (C_r \wr S_n)/Z$ whenever $p \mid r$ and $\gcd(p, n) = 1$.
- **Theorem 6:** Abstract finite-group and concrete $C_3 \wr S_{12}$ counterexamples demonstrating that individual-block universality does not force coupled Mackey positivity.
- **Computational results 7--9:** Exact arbitrary-precision and C++17 dual-prime verification of $PD_{4k+2}$ through $PD_{26}$ (46,060 target pairs), centerless $D_{2m+1}$ through $D_{27}$ (120,420 target pairs, closing the last odd degree whose sole valid candidates have pure-hook $\alpha$), $(C_4 \wr S_{16})/Z$ across all 45 canonical $\operatorname{Dih}_4$-orbit sectors (17,280 targets in representative sectors, covering all 245 central-trivial sectors / 91,017 total targets), and $(C_3 \wr S_n)/Z$ for $2 \le n \le 12$ (including 1,114 full-table vs coupled-Mackey multiplicities for $n = 2..4$ and exhaustive failure of all 21 real $\operatorname{sgn}$-invariant candidates across $n \in \{4, 5, 6, 7, 8, 12\}$ without pruning).

| Path | Content |
|---|---|
| `paper/` | Preprint manuscript: Markdown source and compiled PDF. |
| `verify/verify.py` | Main exact-arithmetic Python verifier (`int`, `Fraction`, $\mathbb{Z}[\zeta_3]$, stdlib only, zero floats, `-B -I` compatible, refuses `-O`). |
| `verify/mackey_cpp.cpp` | Standalone C++17 dual-prime exact coupled-Mackey verifier (uses the 128-bit integer extension `__int128_t` on supported 64-bit targets; source only, no compiled binary; `-Wall -Wextra -Werror`, refuses `-DNDEBUG`). |
| `verify/stress.py` | Independent recomputation (from-scratch $B_2$--$B_{10}$ tables, 373,732 entries, without calling `verify.py` during construction; plus cross-checks importing `verify.py` against `mackey_cpp.cpp` and full-table vs coupled-Mackey / LR checks across 229 $B_n$ pairs, 1,114 $C_3 \wr S_n$ pairs, and 159 nonempty LR shapes ($2 \le 2j \le 12$)), AST/source zero-float audit, boundary/exclusion suite, and 16 adversarial mutation tests (14 data/witness + 2 direct verifier-code mutations; stdlib only, `-B -I` compatible, refuses `-O`). |
| `logs/` | Fresh-unzip replay logs (`verify.log`, `mackey_cpp.log`, `stress.log`, `optimized_refused.log`, `checksums.log`) with local paths stripped. |
| `PRIOR_WORK_SWEEP_2026-12-14.md` | Dated prior-work sweep log (live online API supplements externally checked on 2026-12-14). |
| `SHA256SUMS`, `LICENSE` | SHA-256 manifest of all archive files; MIT (code) and CC BY 4.0 (text/logs). |

## How to verify

Requirements: Python 3.9+ (tested on Python 3.9.6) with assertions enabled (do not pass `-O`), standard library only, and a C++17 compiler supporting the 128-bit integer extension `__int128_t` on 64-bit targets (`clang++` or `g++`).

```bash
shasum -a 256 -c SHA256SUMS
cd verify
python3 -B -I verify.py
clang++ -O3 -std=c++17 -Wall -Wextra -Werror mackey_cpp.cpp -o /tmp/mackey_cpp && /tmp/mackey_cpp && rm -f /tmp/mackey_cpp
python3 -B -I stress.py
```

Expected key output lines (matching `logs/` with timing tokens normalized to `<t>`):

```text
S_1..S_10 exact character-table orthogonality and non-self-conjugate A_m witnesses (m = 2, 4..15) verified.
Symmetric LR splitting lemma verified on all 1538 partitions of 2j <= 20.
Full exact B_n, PB_n, D_n, PD_n character tables (n = 2..10, incl. split chars) verified.
Theorem 1 finite cases verified: PB_12 (663 pairs), PB_16 (3180 pairs), B_18->PB_18 (6586 pairs; S_9 (5,1^4) misses only (3,3,3) and (3,3,3) misses (8,1)); B_8 miss ((6,1,1),()) and parity mult 2 confirmed.
Theorem 2 finite cases verified: PB_4^+, PB_8^+, B_10^+->PB_10^+, PB_12^+ certified; B_6^+ failure confirmed via 20-coset induction.
PD_{4k+2} exact coupled Mackey verified: PD_10 (141 pairs), PD_14 (741 pairs), PD_18 (3293 pairs), PD_22 (12926 pairs).
Odd D_{2m+1} verified: D_13 exclusion confirmed; D_7 (55 pairs), D_11 (376 pairs), D_15 (1978 pairs), D_17 (4235 pairs), D_19 (8745 pairs), D_21 (17501 pairs), D_23 (34075 pairs).
Wreath checks verified: C_3 wr S_2..4 (Z[zeta_3]), C_3 wr S_9..12 (incl. S_12 6-cycle miss), C_4 wr S_16 (45 canonical Dih_4-orbit sectors, 17280 representative-sector / 91017 total targets, 0 misses), m=3,5,6 character ingredients, and m=6 cone bounds.
Theorem 6 verified: abstract coupled-Mackey counterexample (Tr(A_1 B_eps) = 0).
All verification checks completed with 0 failures (exact arithmetic, 0 floats) in <t>.
PD_26: pairs=46060 zero_both=0 zero_p1_only=0 chk1=54574199 chk2=880748892
D_27: pairs=120420 zero_both=0 zero_p1_only=0 chk1=195041765 chk2=629028503
All C++17 dual-prime coupled-Mackey checks completed with 0 failures in <t>.
Independent from-scratch B_n tables (n = 2..10, 373732 entries) match verify.py and reproduce Theorem 1 finite cases (even n = 2..10).
Full Z[zeta_3] C_3 wr S_n table vs coupled Mackey exact multiplicity equality verified on 1114 pairs (n=2..4).
All stress checks completed: 16 mutations rejected, 0 failures in <t>.
```

Recorded fresh-unzip runtimes on Apple M5 Max (18 CPU cores, arm64) (exact per-run timings archived in `logs/`): `verify.py` under 45 s, `mackey_cpp.cpp` under 45 s, `stress.py` under 90 s.

## What the programs do and do not check

All mathematical computations in `verify/` use exact integer, rational, $\mathbb{Z}[\zeta_3]$, or dual-prime modular arithmetic (zero floating-point operations, enforced by AST and source audits in `stress.py`; `mackey_cpp.cpp` uses the 128-bit integer extension `__int128_t` on supported 64-bit targets). Every per-case and summary line is printed only after its assertions pass; both Python scripts run cleanly under `python3 -B -I` (archived fresh-unzip runs recorded under Python 3.9.6 in `logs/`) and refuse `python3 -O`; `mackey_cpp.cpp` compiles cleanly under `-Wall -Wextra -Werror` and refuses `-DNDEBUG`; and 16/16 adversarial mutations (14 data/witness, with M3--M6 asserting targeted failure messages, plus 2 direct source-code mutations of `verify.py` and `mackey_cpp.cpp`) fail their assertions. In `stress.py`, the $B_2$--$B_{10}$ character-table check (373,732 entries; full row/column orthogonality for $n = 2..8$, degree-square sum and diagonal row norms for $n = 9, 10$) builds all tables completely independently of `verify.py` before comparing entry-by-entry; the remaining cross-checks import `verify.py` to verify internal consistency between full-table and coupled-Mackey / LR routines and external agreement with the standalone C++17 binary. The programs verify the finite computational boundary cases (note that $PB_2^+$ and $D_2$ are proved on paper), non-self-conjugate alternating-group witness inequalities for $m \in \{2, 4, 5, \dots, 15\}$ (plus four finite $B_{2m}^+$ cases directly), cross-checks, Computational results 7--9, and the finite $S_3$--$S_6$ character values (for $m \in \{3, 5, 6\}$) and $m = 6$ rational cone inequalities used in Theorem 5(3). They do not formally verify the infinite-family paper proofs (Proposition 10, Lemmas 11--12, Lemma 15, Theorems 1--6) or replay the external symmetric-group (`OAI.UniversalTensorSquares.universal_tensor_square`) and $m \ge 16$ alternating-group (doi:10.5281/zenodo.25149199; `chlee-0/hstz-alternating-groups`) theorems imported as black-box inputs.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
