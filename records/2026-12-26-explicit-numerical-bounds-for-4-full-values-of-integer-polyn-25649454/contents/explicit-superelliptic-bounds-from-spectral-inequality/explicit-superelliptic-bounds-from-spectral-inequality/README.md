# Explicit numerical bounds for 4-full values of integer polynomials, assuming OpenAI's Lean-checked spectral inequality

*Height bounds for $dY = f(x)$ when every prime exponent of $Y$ is at least 4 (or 6), and for coprime $x^2 + D = Y$, with explicit constants and no exponential tower (computer-assisted)*

Aditya Reddy Pullagurla (decomposition.ai), 26 December 2026. Preprint, not peer reviewed.

## What this archive contains

**Status.** Every bound depends on one theorem of OpenAI's unrefereed `openai/math` release (commit `25d68c071b4859f800ddbe07a3d51f37830104d2`): the cyclic spectral inequality `OAI.NumberTheory.Beal.Cyclic.Global Shape.Local`. Only this upstream input is machine-checked: `lean/GlobalAxioms.lean` builds it as `global_of_spectral @Spectral.inequality localBridge` (as in the release's `lean/OAI/NumberTheory/Beal/Main.lean:36`) and `#print axioms` reports `propext`, `Classical.choice`, `Quot.sound` only. The lemmas and theorems of the paper are proved on paper and were checked by AI referees, not by peer review.

**What is new.** Bounds of this shape (polynomial in the height of $f$, in $|d|$ and in the discriminant; uniform in the exponent; logarithmic in $m$) already follow, with constants that are not made effective, from Theorem B of OpenAI's December 2026 preprint *The abc conjecture* (for wider ranges), and from Goel's moving-polynomial inequality (hexagon:2612.02916v2, §6.2), conditional on the same preprints; OpenAI's Theorem A is explicit but has the threshold $\operatorname{tow}_6(10^{15}N)$. The Lean statements of Alpöge, Anonymous and Claude (December 2026; Sutherland's verification report, https://math.mit.edu/~drew/alpoge-anon-claude/) include an abc inequality with constant $T_3(12n + 90)$, a triple exponential tower (`statements/AbcInequalityRationals.lean`), and an explicit bound without a tower for $s^N = f(t)$ (`Arithmetic.CurveHeights.Superelliptic` in `statements/EffectiveMordellSharp.lean`): $f$ squarefree of degree $\deg f \in \{aN, aN - 1\}$ with $a(N - 1) \ge 3$ over a number field $K$ of degree $d$ (genus at least two), $h(t) \le (15(\deg f + 1)d)^{2\cdot 10^8 d}(1 + h_U(f) + \log|\operatorname{disc} K|) + (15(\deg f + 1)d)^{4\cdot 10^{15} d}$. That bound covers rational points over number fields, but only perfect powers; writing $s^N = (s^{N/e})^e$ it bounds, uniformly in $N$, every $N$ with a divisor $e$ satisfying the same condition (for $\deg f \ge 5$ every even $N$; for $\deg f = 5$ every $N$ divisible by $2$, $3$ or $5$), but not prime $N > \deg f + 1$, not any $N$ when $\deg f = 2$ (no admissible divisor), and not $N$ indivisible by $4$ when $\deg f = 3$. What this paper adds is explicit constants of moderate size (additive constants between about $85$ and $1600$ in the bounds for $\log|Y|$ when $k \le 10$) in bounds for integer points that are uniform in the exponent ($r_0 \ge 4$, sharper for $r_0 \ge 6$; every $m \ge 4$ in $d y^m = f(x)$, including those the Lean bound does not reach, such as prime $m > k + 1$) and that cover $r_0$-full values $Y$ that are not perfect powers. The dependence on the height of $f$ is logarithmic, as in Theorem B and the Lean bound. We found no earlier such constants (search of 26 December 2026, `PRIOR_WORK_SWEEP_2026-12-26.md`); this is not a claim of priority.

Notation: $f \in \mathbb{Z}[x]$ squarefree of degree $k \ge 2$ with leading coefficient $a_0$; $\tilde{d} = a_0^{k-1}d$; $\Delta_F = a_0^{(k-1)(k-2)}\operatorname{disc}(f)$; $Y$ is $r_0$-full if every prime dividing $Y$ divides it at least $r_0$ times.

1. **Theorem 1** ($r_0 \ge 4$): for $4$-full $Y$ with $dY = f(x)$, either $\log|Y| \le k\log(1001\,D_{\mathrm{root}}) - \log|\tilde{d}|$ or $\log|Y| \le C_1(k) + 10.769132\log|\tilde{d}| + 16.153698\log\operatorname{rad}_{<4}(\tilde{d}) + (23.538264 + 21.538264\,k)\log|\Delta_F|$, with $C_1(2) = 180.76581$, $C_1(3) = 325.81983$, $C_1(4) = 483.26620$.
2. **Theorem 2** ($r_0 \ge 6$): coefficients $2.7914812$, $6.9787030$, $7.5829624 + 8.3744436\,k$, with $C_2(2) = 109.89283$.
3. **Corollaries 1a, 2a:** the same bounds for $d y^m = f(x)$ with $m \ge m_0$ for any cover parameter $q$ that meets the hypotheses at $r_0 = m_0$, and an explicit bound on $m$; numerical constants for $m_0 \in \{4, 5, 6, 7, 10\}$ (square cover) and $m_0 \in \{6, 7, 8, 10, 13\}$ (hexagonal cover); the rows $m_0 = 4$ and $m_0 = 6$ hold for every $m \ge 4$, resp. $m \ge 6$.
4. **Theorem 3** (coprime $x^2 + D = Y$, $D > 0$, no $\log D$ term): $\log Y \le 233.68583 + 37.691962\log\operatorname{rad}_{\mathrm{odd}}(D)$ for $4$-full $Y$; $\log Y \le 89.229836 + 14.382399\log\operatorname{rad}_{\mathrm{odd}}(D)$ (or $105.03052 + 14.382399\log\operatorname{rad}_{>3}(D)$) for $8$-full $Y$; $\log Y \le 84.744918 + 13.681961\log\operatorname{rad}_{\mathrm{odd}}(D)$ for $13$-full $Y$. For $D < 0$, $\max(\log|D|, \dots)$ versions.
5. **Corollary 3b:** quadratics with no coprimality condition.
6. **Proposition 4** (calibration only; the result is due to Lombardo, arXiv:2609.23899v2): for $x^2 - 2 = y^p$ the bounds give $p \le 36.525168$ (square cover) and $p \le 35.811371$ (hexagonal cover) for $y \ge 7$, and the primes $5 \le p \le 31$ are eliminated by continued fractions, exact `isqrt` checks and PARI/GP.

| Path | Content |
|---|---|
| `paper/` | The paper (`explicit-superelliptic-bounds-from-spectral-inequality.md` and `.pdf`), the Pandoc filter used to build it, and `figures/make_figures.py`, which draws Figure 1 from `verify/q4_optimization_data.json`. |
| `verify/optimize_q4.py` | Interval optimizer: certifies every constant in outward-rounded 50-digit `mpmath.iv` arithmetic and writes `q4_optimization_data.json` (SHA-256 `76e00f041f77af855c460878e5bad2890b4a629c91d6dae042512ec9ef263d9a`). |
| `verify/eliminate_finite.py` | Finite elimination for Proposition 4 (`isqrt`, continued fractions, PARI/GP); writes `finite_elimination_data.json` (SHA-256 `c6c3aab8f3c4f533e3a93f3662619abcccc80eb0cbdb2d5137d177ce884e7c18`). |
| `verify/verifier_exact.py` | Independent 60/80-digit replay of all 524 bounds, Lemma 6, integer solutions, Proposition 4; 9 false variants. |
| `verify/verify_cleanroom.py` | Separately written 70/90-digit verifier; edge-case solutions; headline constants checked in the paper and this README; 7 false variants. |
| `verify/micro_test.py` | Quick check of the headline margins and constants (its Proposition 4 cutoff is a looser crude bound). |
| `verify/stress.py` | Stress file: recomputation of every constant from the paper's closed forms in 100-digit arithmetic, wider deficit ranges, brute-force solutions, 10 false variants, `-O` refusal of all scripts. |
| `verify/*.json` | The two data files. |
| `lean/` | `GlobalAxioms.lean`, `axioms.log`, and `README.md` with the replay inside the pinned `openai/math` project. |
| `logs/` | Fresh-unzip replay logs, the `-O` refusal log, the checksum log, the upstream text audit (`upstream_audit.log`, run with local clones of the two pinned repositories), the Lean axioms log. |
| `PRIOR_WORK_SWEEP_2026-12-26.md` | Summary of the dated prior-work search and of the reading of the relevant works. |
| `SHA256SUMS`, `LICENSE` | Checksums of all other files; licences. |

## How to verify

Requirements: Python 3.9 or later with assertions enabled (do not use `-O`) and `mpmath` (`pip install mpmath`); PARI/GP (`gp` on the `PATH`) for `eliminate_finite.py` and `verify_cleanroom.py`. The replay logs were produced with `/usr/bin/python3` (Python 3.9.6, `mpmath` 1.3.0) and PARI/GP 2.19.1 on Apple Silicon macOS.

```bash
cd verify
python3 optimize_q4.py && shasum -a 256 q4_optimization_data.json
python3 eliminate_finite.py && shasum -a 256 finite_elimination_data.json
python3 verifier_exact.py
python3 verify_cleanroom.py
python3 micro_test.py && python3 micro_test.py --base
python3 stress.py
```

Expected key lines:

```
76e00f041f77af855c460878e5bad2890b4a629c91d6dae042512ec9ef263d9a  q4_optimization_data.json
c6c3aab8f3c4f533e3a93f3662619abcccc80eb0cbdb2d5137d177ce884e7c18  finite_elimination_data.json
VERIFIER SUMMARY: ALL 7 STAGES VERIFIED (9/9 lethal mutations killed)
CLEANROOM VERIFIER SUMMARY: ALL 6 STAGES VERIFIED (7/7 mutations killed)
CANDIDATE OK: Q4(r0=4) margin>=0.0232145, H6(r0=6) margin>=0.05970546, Thm3-H6(r0=8) <= 89.2298 + 14.3824 log rad_odd(D), Prop4 crude cutoff (archimedean slack 0.0005; looser than the certified 36.525168) p <= 36.5279 < 37
BASE CONTROLS OK: Lean FiberNumbers + m=1,2,3 negative controls + 8 real k=2,3,4 solutions verified.
recomputed: Theorems 1-3 and Proposition 4 constants agree with the data file (printed bounds outward, within 1e-6)
stress checks done: 1501 checks passed, 10 mutations rejected, 6/6 -O refusals verified
```

Runtime: under 10 seconds per replay line and under 30 seconds in total on Apple Silicon (Python 3.9.6, single thread; observed 0.1 to 1.1 s per line and about 3 s in total, varying with machine load; exact times are the `real` lines of the replay logs in `logs/`).

To also audit the cited upstream files, set `OPENAI_MATH_DIR` to a clone of `openai/math` at `25d68c071b4859f800ddbe07a3d51f37830104d2` (and, for `verify_cleanroom.py`, `FORMAL_CONJECTURES_DIR` to a clone of `google-deepmind/formal-conjectures` at `b1ab51f67039b7e5a8a2836ebc23b9bb90705369`); without them those stages print `SKIPPED` with the expected anchors. The Lean replay is described in `lean/README.md`.

## What the programs and the Lean file do and do not check

- **Python:** every success line follows assertions; every script refuses `python3 -O`; 26 deliberately false variants are rejected. The scripts check every numerical inequality, constant, finite case and concrete solution used by the proofs, not the prose proofs themselves.
- **Lean:** only the upstream statement `Global Shape.Local` is checked (standard axioms only). That the paper instantiates it correctly is argued in prose (Lemmas 4–7).

Machine paths in `logs/` are replaced by `<...>`.

## Licences

Code under MIT, text under CC BY 4.0; see `LICENSE`.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
