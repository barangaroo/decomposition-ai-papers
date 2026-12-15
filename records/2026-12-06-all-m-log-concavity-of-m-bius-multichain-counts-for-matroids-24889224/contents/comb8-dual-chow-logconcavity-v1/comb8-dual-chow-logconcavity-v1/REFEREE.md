# Independent referee reports (Rounds 1 to 3)

The three reports below were written by separate referee agents given the files and not the author's conclusions. They refer to the manuscript by its working file name PROOF.md, which is now paper/paper.md, and to line numbers of that working draft. Internal working paths have been removed. Final verdict (Round 3): PUBLISHABLE.

---

# Independent Referee Report — `dual-chow-logconcavity`

**Verdict: PUBLISHABLE WITH CHANGES**

The core results (Weak-Bruhat flow duality, all-$m$ log-concavity of $M_M(m)$ for $r\le 8$, sharp $r=9$ convex-hull barrier, non-paving coalescence/truncation) are sound and certificate-backed. Release is blocked by wrong Theorem 4 numbers, proof errors, wrong citations, an uncredited classical identity, and three `verify_cpp.cpp` escapes.

## Issues (`file:line`)

1. **Wrong Theorem 4 numbers (`PROOF.md:21, 154–155`):** Line 154 claims the $r=9$ asymptotic chord reaches $\approx 0.8157$; the true minimum is `0.879123` ($\lambda^*=141060/9853256$; `0.885826` at Lean's $9/512$). Lines 21, 155 report `0.98935, 0.89222, 0.81771, 0.92660`; exact values for $(9,7,1/62),(10,4,1/70),(11,3,1/82),(12,2,1/129)$ are `0.989322, 0.892033, 0.818552, 0.926694`.
2. **Proof errors/gaps (`PROOF.md:87, 165, 242, 244, 267`):**
   - `PROOF.md:242`: $f(0),f(1)>0$, negative linear term, and $\Delta>0$ require $\lambda^*<1$ ($f'(1)=2a_2(a_2-a_1)-(b_2-b_1)>0$) to yield $\min_{(0,1)}f<0$.
   - `PROOF.md:244`: false bound $R(r+1)/R(r)<2\cdot\frac{r+2}{r+1}\cdot\frac{2^{r+1}}{2^r-r-1}<2.25$ (middle $\approx 4.49$ at $r=9$; stray factor $2$). Add continuity from $q\to\infty$ to finite prime powers for $r\ge 13$.
   - `PROOF.md:267`: cites `2611.40956v1` Prop. 2.4 for $\iff$, though Prop. 2.4 proves only $\Rightarrow$; add the converse via monotonicity of $x/(1+x)^2$ on $(-1,0),(-\infty,-1)$.
   - `PROOF.md:87`: require $c>0$ and positive integers $A,B,E$ (not "rational"). `PROOF.md:165`: state $H\subsetneq E$ and BCEL Lemma 3.7(a)–(b).
3. **Wrong citations (`PROOF.md:34, 40, 42, 192, 208, 252, 346–350`):**
   - `2610.17135v1`: `thm:zeta-intro` is **Theorem A** (not 1.1); `eq. (2259)` is `.tex` line 2259, actually **eq. (7)**; title is *Chow polynomials and chain polynomials of matroids are not log-concave* (`v2` 2026-11-30).
   - `2611.40956v1`: `thm:gamma-interlacing` is **Theorem 4.7** (not 5.7); `eqs. (591)–(606)` are `.tex` lines, actually **eqs. (3.7)–(3.8)**.
   - `math/0405535v2`: replace `lines 648–651` (`PROOF.md:208`) with "proof of Prop. 4.4".
   - Stanley EC1 (`PROOF.md:32, 340`) is omitted from §7; Refs. 2, 4 list uncited items (`Thm 4.1, Prop 5.5, Rem 7.4`; `Thm 1.1`).
4. **Classical identity (`PROOF.md:44`):** Theorem 1(2) follows directly from Stanley EC1 §3.12 ($Z(P,-m)=\mu^m(\hat{0},\hat{1})$), Rota's sign theorem, and standard $h$-vector expansion.
5. **C++ verifier escapes (`verify_cpp.cpp:53, 305–332`):** Three new mutations passed `verify_cpp` (`SINGLE_FLOW_PASS`) while failing `verify_py.py`: trailing tokens `999 888`, 32-bit wraparound `u+2^32`, `i128` overflow `f+2^128`. (Actual 38 certs are safe: max flow 32 bits = `2,253,621,876`, all verified by `verify_py.py`.)
6. **Lean & format (`lean/DualChowLogConcavity.lean:3, 226–243`, `PROOF.md:4`):** `rank3_m2_sharp_8_over_5` hardcodes `w_r3_m2` and `U 0 -> U 1` on `Nat` rather than formalizing $S_3$/Weak-Bruhat. Strip the internal working tag from code headers; add author, affiliation, AI disclosure (`WRITING_STANDARD.md §11`).

## Required Changes

1. Replace the five Theorem 4 ratios (`PROOF.md:21, 154–155`) from exact verifier output.
2. Fix proof gaps (`PROOF.md:242, 244, 267`) and hypotheses (`PROOF.md:87, 165`).
3. Fix theorem/equation numbers, title, §7 bibliography (`PROOF.md:34, 40, 42, 192, 208, 252, 346–350`), and cite Faustini–Nepal (`arXiv:2611.37780v1`).
4. Credit Theorem 1(2) to Stanley EC1 §3.12 and narrow `PROOF.md:44`.
5. Guard `verify_cpp.cpp` against trailing tokens, narrowing wraparound, and `i128` overflow; extend `test_tamper.py` and rerun.
6. Clarify `rank3_m2_sharp_8_over_5` scope, strip the internal working tag, add preprint metadata/AI disclosure.

## Prior-Art Search (2026-12-06)

Checked arXiv, web, OpenAlex (search rate-limited; Nyman–Swartz [W2074307346](https://openalex.org/W2074307346), 20 citers), Zenodo (API timed out; web had no hits). Audited sources of [2605.28474v1](https://arxiv.org/abs/2605.28474v1), [2610.17135v1](https://arxiv.org/abs/2610.17135v1)/[v2](https://arxiv.org/abs/2610.17135v2), [2611.40956v1](https://arxiv.org/abs/2611.40956v1), [math/0405535v2](https://arxiv.org/abs/math/0405535v2), [2611.37780v1](https://arxiv.org/abs/2611.37780v1) (Faustini–Nepal: amplification for $F,Z$, deletion for $G^*$; not $H^*/F^*$ or $M_M(m)$). Beyond classical Theorem 1(2), no prior proof of Theorems 1(3)–5 was found.

## Replays & Checks

- `<scratch>/run_all.sh`: exit `0`, `real 5.41s` (`verify_py.py` 5/5, `verify_cpp` 4/4, `test_tamper.py` 8/8, Lean 4.36.0 6/6 standard/no axioms; all 38 Table 1 rows match `manifest.txt`, 657,638 edges).
- Independent checks passed: Theorem 1(3) on $U_{2,3}^{\oplus 2}$; Theorem 5(2) on overlapping non-paving coalescence ($H_1\cap H_2=L_1$).
- New mutations (6): `verify_py.py` rejected 6/6; `verify_cpp` rejected 3/6 (escaped on trailing tokens, `u+2^32`, `f+2^128`).
- `claim_check.py`: `0 BANNED, 8 REVIEW`. `cite_check.py`: `0 NOT FOUND, 5 UNCHECKED` (Python SSL error; all 4 arXiv IDs + DOI verified via `curl`).


---

# Independent Referee Report (Round 2) — `dual-chow-logconcavity`

**Verdict: PUBLISHABLE WITH CHANGES**

All six Round-1 items were addressed substantially: the five Theorem 4 ratios and exact fractions (`35265/2463314`, `21168085/24078649`, `23222761/26215936`, `0.989322`, `0.892033`, `0.818552`, `0.926694`) are exact; the $\lambda^*<1$, $R(r+1)/R(r)<9/4$, $q\to\infty$ continuity, and rank-4 converse proofs are sound; all Round-1 citation errors and classical Stanley credit are fixed; Lean scope and preprint metadata/AI disclosure are added; and all three Round-1 C++ escapes are now caught (`11/11` in `test_tamper.py`).

However, this focused Round-2 audit found two new errors introduced in the revision plus one residual `--single-flow` overflow escape in `verify_cpp.cpp`:

## Remaining Issues (`file:line`)

1. **New algebra error (`PROOF.md:246–247`):** States $3\binom{r+2}{2}-\binom{r+3}{2}=(r+2)(r-1)$ and $\frac{L(r+1)}{L(r)}=3+\frac{(r+2)(r-1)}{3^r-\binom{r+2}{2}}$. The exact identity is $3\binom{r+2}{2}-\binom{r+3}{2}=\mathbf{r(r+2)}$ (at $r=2$: $18-10=8\ne 4$). The inequality $>3$ still holds for $r\ge 2$.
2. **Misstated Faustini–Nepal scope (`PROOF.md:42`):** Attributes "direct-sum amplification results for ordinary augmented/chain polynomials" to `arXiv:2611.37780v1`. Actually `2611.37780v1` (§4, `thm:F-not-log-concave` and following remark) treats the **right augmented Chow polynomial $F_M$** and the **$Z$-polynomial** (not chain polynomials, which were BCEL).
3. **`verify_cpp.cpp` `--single-flow` `wd[d]` overflow (`verify_cpp.cpp:85, 301, 325`):** Because line 301 allows `m128 <= 1000000` with `PARAM_LIM = 2^55`, `A * binom128(m+d, r)` overflows `__int128_t` unchecked. The mathematically impossible 0-edge certificate `5 1000000 30625719278 30625719278 30625719278 0` (true $w_d < 0$ for all $d$) returns `SINGLE_FLOW_PASS` in `verify_cpp` while `verify_py.py` rejects it. (The 38 manifest certs are unaffected: $r\le 8, m\le 13 \implies A\binom{21}{8} < 2^{73}$.)
4. **Minor (non-blocking):** `lean/DualChowLogConcavity.lean` and `namespace DualChowLogConcavity` (`PROOF.md:318, 337`, `run_all.sh:23, 25`) retained an internal working tag (since renamed); `SELF_CHECK.md:17` cites `270–274` instead of `273–278`.

## Required Changes

1. Replace `(r+2)(r-1)` with `r(r+2)` at `PROOF.md:246–247`.
2. Fix `PROOF.md:42` to credit Faustini–Nepal (`arXiv:2611.37780v1`) for $F_M$, $Z_M$, and $G^*_M$ (not chain polynomials).
3. Bound `m128` (e.g. `<= 100`) or use overflow-checked multiplication in `binom128`/`wd[d]` in `verify_cpp.cpp`, add the `5 1000000 ...` test to `test_tamper.py`, and rerun.

## Round-2 Replays (`<scratch>/`)

- `bash run_all.sh`: exit `0`, `real 4.10s` (`verify_py.py` 5/5, `verify_cpp` 4/4, `test_tamper.py` 11/11, Lean 4.36.0 6/6 standard/no axioms).
- Stress tests: all 3 Round-1 escapes (`999 888`, `u+2^32`, `f+2^128`) plus `2^120`, `2^120+1`, `-5`, `v=-1`, `u+2^64`, 4-token edge rejected by both verifiers; `5 1000000 30625719278 ... 0` rejected by Python, accepted by C++.
- `claim_check.py`: `0 BANNED, 8 REVIEW` (all 8 justified in `SELF_CHECK.md`). `cite_check.py`: `0 NOT FOUND, 6 UNCHECKED` (local Python SSL cert error; all 5 arXiv IDs + DOI already verified via `curl`).


---

# Independent Referee Report (Round 3 — Final) — `dual-chow-logconcavity`

**Verdict: PUBLISHABLE**

All three Round-2 required changes are verified in a fresh scratch copy (`<scratch>/`), and no blocking mathematical, citation, or verifier issues remain:

1. **Theorem 4(1) algebra (`PROOF.md:246–247`):** Fixed to the exact identity $3\binom{r+2}{2}-\binom{r+3}{2}=r(r+2)>0$ and $\frac{L(r+1)}{L(r)}=3+\frac{r(r+2)}{3^r-\binom{r+2}{2}}>3$ ($\forall r\ge 2$).
2. **Faustini–Nepal citation (`PROOF.md:42`):** Accurately credits `arXiv:2611.37780v1` (§4) for $F_M$, $Z_M$, and deletion formulas for $G^*_M$ (removing the erroneous chain-polynomial claim).
3. **C++17 overflow hardening (`verify_cpp.cpp:81–102, 316, 339–344`):** `checked_mul_i128` and `checked_add_i128` guard `binom128` and `wd[d]` (capped at $2^{125}$), and `m128 <= 100` bounds $|A\binom{m+1+d}{r}|<2^{94}\ll 2^{125}$. Direct replay of `5 1000000 30625719278 30625719278 30625719278 0` returns `rc=1` in both `verify_py.py` and `verify_cpp`, and is now Mutation 12 in `test_tamper.py`.
4. **`SELF_CHECK.md`:** Updated line range (`273–278`), Rounds 1–2 dispositions, and all 8 `claim_check.py` `REVIEW` justifications are accurate.

## Round-3 Replays (`<scratch>/`)

- `bash run_all.sh`: exit `0`, `real 5.60s` (`verify_py.py` 5/5, `verify_cpp` 4/4 with `-Wall -Wextra -Werror`, `test_tamper.py` **12/12** rejected by both verifiers, Lean 4.36.0 6/6 standard/no axioms).
- `claim_check.py`: `0 BANNED, 8 REVIEW`. `cite_check.py`: `0 NOT FOUND, 6 UNCHECKED` (macOS Python SSL store; all 5 arXiv IDs + DOI verified via `curl` and full LaTeX sources in Round 1).

*Non-blocking packaging note:* Optionally rename `lean/DualChowLogConcavity.lean` / `namespace DualChowLogConcavity` when assembling the public Zenodo zip.
