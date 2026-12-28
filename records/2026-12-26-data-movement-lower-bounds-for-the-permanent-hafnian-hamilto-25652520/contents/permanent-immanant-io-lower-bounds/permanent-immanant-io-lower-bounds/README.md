# Data-Movement Lower Bounds for the Permanent, Hafnian, Hamiltonian Cycle Polynomials and Immanants, Conditional on Unrefereed openai/math Results and an Earlier Preprint

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

**Status.** The I/O lower bounds are conditional. Theorems 2a and 2b assume Lemmas 1–5 of the earlier preprint doi:10.5281/zenodo.25643113 (with a variant of its Lemma 6 proved here as Lemma 2.3), which rest on the unrefereed spectral-price development of `openai/math` (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`) giving the matrix multiplication exponent $9/4$. The only upstream statement that framework uses, `TripodExtract.sharp_tripod`, is checked in Lean (file `lean/TripodExtract.lean`, standard axioms only; its only hypothesis is that $p$ is prime). Theorems 3a, 3b and Corollary 3.2 assume circuit lower bounds stated in two unrefereed `openai/math` manuscripts (*Circuit lower bounds for Hamiltonian cycle and the permanent*; *Paths, trees and grids separate Valiant's hierarchy*), which are not formalized. Theorem 1, Corollary 1.1, Lemma 2.1 and Lemma 3.1 are unconditional. Corollary 1.1(1) is due to T. Y. Lee (arXiv:2601.01379v2); identity (1) of Theorem 1 is stated in O. Tout (2019), and expansion (2) should be a special case of the product computed by J. Katriel (1989), which we have not read; Theorem 1 is a short reproof. All proofs are on paper and were checked by AI referees, not peer reviewed.

**Results.** In the red–blue pebble game (fast memory $M$ words, $P$ processors, $W_{\mathrm{tot}}$ word transfers), for every formal rational algorithm:

1. **Lemma 2.1** (unconditional): six affine substitutions over $\mathbb{Z}$ whose multidegree-$(1,1,1)$ parts are $\operatorname{tr}(ABC)$ (permanent, determinant, hafnian, directed and undirected Hamiltonian cycle polynomials) or $\chi_\lambda(\mu)\operatorname{tr}(ABC)$ for immanants on $\mu = (3,1^{N-3}), (5,1^{N-5}), (3,3,1^{N-6})$.
2. **Theorem 1, Corollary 1.1** (unconditional): $C_3^2-(3N-20)C_3-5C_5-2C_{(3,3)}=\tfrac23\binom N2(N-8)e+4C_2^2$ in $Z(\mathbb{Z}[S_N])$, $N \ge 6$; so for $N \ge 9$ no irreducible character vanishes on all three cycle types (Lee 2026), and at $N = 8$ only $\chi_{(4,2,1,1)}$ does.
3. **Theorem 2a** (assuming Lemmas 1–5 of the earlier preprint doi:10.5281/zenodo.25643113 [P26]): $W_{\mathrm{tot}} \ge 0.2854\,(n_1n_2n_3)^{3/4}/M^{1/8} - 16PM$, $n_i = \lfloor (N+i-1)/3 \rfloor$, for $\mathrm{Per}_N$, $\mathrm{Haf}_{2N}$, $\mathrm{HC}_N$ over every field; the same shape for $\mathrm{UHC}_N$ and every immanant ($N \ge 9$; characteristic not dividing a gcd of three character values). **Theorem 2b**: $W_{\max} > \tfrac12 (n_1n_2n_3)^{2/3}/P^{8/9} - D_{\mathrm{gen}}$ with unbounded local memory. The bounds of Theorem 2a exceed the trivial input-reading bound only for $N$ above about $3.0\cdot 10^{6}\sqrt M$ to $3.6\cdot 10^{9}\sqrt M$, depending on the polynomial; their interest is the exponent $9/4 > 2$ for every algorithm.
4. **Lemma 3.1** (unconditional): a red–blue pebble algorithm with $W_{\mathrm{tot}}$ transfers yields a circuit of size at most $(2M+1)(W_{\mathrm{tot}}+P)\binom{M+d}{d}$ for the degree-$d$ part of any single-variable projection, in every characteristic.
5. **Theorems 3a, 3b, Corollary 3.2** (assuming the circuit lower bounds): superpolynomial I/O lower bounds for $\mathrm{HC}_N$ (and $\mathrm{Per}_N$, $\mathrm{Haf}_{2N}$ outside characteristic 2) for $M \le N^{c'/\sqrt{\log\log N}}$, $N^C$ for $M \le N^{\alpha(C,\chi)}$, and for square-grid state sums; non-explicit constants.

| Path | Content |
|---|---|
| `paper/` | The paper (`permanent-immanant-io-lower-bounds.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_figures.py`, which draws Figure 1 from the definitions. |
| `verify/micro_test.py` | First verifier (standard library): class-sum identity, projections, constants, a two-processor trace, the compiler of Lemma 3.1 over $\mathbb{F}_2$, $\mathbb{F}_3$, $\mathbb{F}_5$, $\mathbb{Q}$; 8 false variants; `--base` small cases. |
| `verify/verifier_exact.py` | Second verifier (SymPy, written separately): group-algebra multiplication, content sums, symbolic projections, Sturm bounds on $H_{\max}$, constants, border counterexample; 10 false variants. |
| `verify/verify_cleanroom.py` | Third verifier (standard library, written separately): Murnaghan–Nakayama, dynamic-programming projections, Fraction Sturm sequences, exponent arithmetic; 9 false variants. |
| `verify/stress.py` | Stress file: class sums by factorization counts, identity on all characters for $N \le 30$, equivalence with Lee's relation, brute-force projections, interval bisection for $H_{\max}$, inequalities, 10 false variants, `-O` refusal of all scripts. |
| `verify/upstream_audit.py` | SHA-256 of the Lean file; with `OPENAI_MATH_DIR` set, the 20 cited upstream labels at their lines. |
| `lean/` | `TripodExtract.lean` (SHA-256 `61604ceb67e6e5ae433f618612d0aaae32df84a6636c4f2d7ece1517b35a03aa`), `axioms.log`, `README.md` with the replay inside the pinned `openai/math` project. |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log, the checksum log, the Lean axioms log and the full upstream audit (`upstream_audit_full.log`, run with a local clone of `openai/math`). |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work search and of the reading of the relevant works. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`) and SymPy (`pip install sympy`) for `verifier_exact.py`. The logs were produced with `/usr/bin/python3` (Python 3.9.6, SymPy 1.14.0) on Apple Silicon macOS.

```bash
cd verify
python3 micro_test.py && python3 micro_test.py --base
python3 verifier_exact.py
python3 verify_cleanroom.py
python3 stress.py
python3 upstream_audit.py
```

Expected key lines:

```
FIRST VERIFIER: ALL CHECKS ASSERTED (identity (3) by multiplication N=6..8 and on characters N=6..20, six projections, two-processor trace, Lemma 3.1 compiler over F2/F3/F5/Q; 8/8 false variants rejected)
SECOND VERIFIER: ALL CHECKS ASSERTED (identity (3) by multiplication N=6..8 and on characters N=3..18, six projections symbolically, 216/100 < H_max < 217/100, border counterexample; 10/10 false variants rejected)
THIRD VERIFIER: ALL CHECKS ASSERTED (identity (3) by multiplication N=6..8, characters N=3..20, gcd witness (9, (6, 3), (6, -2, 0), 2), six projections by DP, Sturm bounds, Theorem 3a(3) exponents; 9/9 false variants rejected)
BASE CASES ASSERTED: Per_N == Haf_{2N} bipartite identity (N=2,3,4), S_3 characters, and base combinatorics verified.
class sums by factorization counts: N=6..12; characters: identity (3) on 28610 partitions (N=6..30); H_max < 217/100 certified on 84 subintervals
stress checks done: 203908 checks passed, 10/10 false variants rejected, 5/5 -O refusals verified
lean/TripodExtract.lean: SHA-256 61604ceb67e6e5ae..., sharp_tripod at line 151 (only hypothesis [Fact p.Prime])
SKIPPED: set OPENAI_MATH_DIR to a clone of openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 to check 20 upstream anchors
```

Runtime: under 30 seconds per script and under 2 minutes in total on Apple Silicon (single thread; observed 0.2 to 5 s per script and about 8 s in total, varying with machine load; exact times are the `real` lines of the logs in `logs/`).

## What the programs and the Lean file do and do not check

- **Python:** every summary line follows assertions; every script refuses `python3 -O`; 37 deliberately false variants are rejected. The scripts check the finite identities, small instances of the projections and the compiler, the constants and the inequalities used in the proofs. They do not check the asymptotic arguments or the upstream manuscripts.
- **Lean:** only the upstream input `sharp_tripod` of the earlier preprint is checked. No statement of this paper is formalized.

Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text under CC BY 4.0, `lean/TripodExtract.lean` under Apache 2.0; see `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
