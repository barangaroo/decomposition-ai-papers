# Independent Mathematical Referee Reports

Manuscript: `paper.md` (*Polynomial Prime Thresholds for Generalized Alon–Jaeger–Tarsi Matrix Choosability via Elimination of $N_k$-Type Sets*)  
Date: 2026-12-06  
Final Verdict: **PUBLISHABLE**

---

## Round 1 Referee Report (2026-12-06T06:20:11Z)

**Verdict:** PUBLISHABLE WITH CHANGES (not publishable as written).

The core results—Theorem 1 ($N_k(p)$ elimination via uniform shifts and $k$-th difference roots), Theorem 2(a)–(b) (statements), Theorem 3(a)/(c), and Theorem 4(b)–(c)—are mathematically valid and appear new. However, the manuscript has three mathematical defects, missed prior art strictly beating Theorem 3(b), citation inaccuracies against Nagy–Pach, and verifier-prose mismatches.

### Issues (`file:line`)
1. **Fatal proof gap (`paper.md:224-228`, Thm 3(b)):** Forms the *undirected* graph with edges $\{i,r(i)\}, \{i,\ell(i)\}$ and claims $2v_i=v_{r(i)}+v_{\ell(i)}$ propagates across an undirected component $H$ to force $v$ constant. False: on 7 vertices (two 3-cycles $\{1,2,3\}, \{4,5,6\}$ plus $7\to\{1,4\}$), $H=[7]$ is undirected-connected yet $v=(2,2,2,0,0,0,1)\in\ker_{\mathbb{Q}}(C_H)$, so $\operatorname{rank}_{\mathbb{Q}}(C_H)=5=m'-2\neq m'-1$. Fix: take a *sink strongly connected component* of the directed graph $i\to\{r(i),\ell(i)\}$.
2. **Missed prior art & missing hypothesis (`paper.md:18, 74-75`, Thm 3(b)):** $S_1$-type sets are already studied as *balanced sets* in $\mathbb{F}_p$, where $S_k(p)\ge S_1(p)\ge 1+\lfloor\log_2 p\rfloor$ is known—strictly stronger than Thm 3(b)'s $1+2\log p/\log 6\approx 1+0.774\log_2 p$. Also `paper.md:18, 74` write $p\ge 3$ without $p\ge 2k+1$.
3. **False inequality (`paper.md:214-215`, Thm 2(b)):** For $b=\lfloor\log_2(k+1)\rfloor+4$, claims $k\le 2^{b-4}$; false for $k=5,6,9,\dots$ ($k=5\Rightarrow b=6, 2^{b-4}=4<5$). The true bound $k<2^{b-3}$ still proves the theorem via $\log_2 p_0(k)<2b+4+2\log_2 b\le 3b+4\le 3.8b<\sqrt{1000/36}\,b$ (using $\log_2 b\le b/2$ for $b\ge 5$).
4. **Invalid parenthetical implication (`paper.md:84`, Thm 4(a)):** "(hence to $(p-1,p-1)$-choosability or the Alon–Jaeger–Tarsi conjecture)" reverses implication: failure of AJT implies (P'4), not conversely (without Nagy–Pach's open Conjecture 2), so a minimal-dimension AJT counterexample need not be minimal for (P'4). Only $n\ge p-1$ transfers to AJT/choosability counterexamples.
5. **Nagy–Pach citation errors (`paper.md:34, 98, 285` vs `ajt/paper.tex`):** `paper.md:34` cites §3.1 instead of **§4.1** (`ajt/paper.tex:293-317`); `paper.md:285` attributes "$S_1(79)=9$" to Appendix, which only states $S_1(p)<\sqrt{p-1}\iff 61<p\neq 79$ (`ajt/paper.tex:1743`, i.e., $S_1(79)\ge 9$) and omits checking $p-1=m^2$ primes $\{5,17,37\}$ (independently verified $S_1(37)>6$); `paper.md:98` leaks `\label{properties}`. Minor gaps: `paper.md:102` (justify $p\ge 2k_i+1$), `paper.md:154` ($r\ge 2$ right-collar requests require right margin $0\le i\le k$), `paper.md:179` (explicit bound replacing `<< p`), `paper.md:196` ($1+1/8.5>10/9$; use $9/8$ or split at $9$).
6. **Verifier mismatches (`verify_cpp.cpp:4`, `verify_python.py:13, 253`, `paper.md:20, 274`):** `verify_cpp.cpp` has no Theorem 4 checks ($d_{\min}$, parity, MacWilliams); `verify_python.py` lacks the $\mathbb{F}_5$ parity test claimed in its docstring and asserts only `v%2==0` (not `len==8` and `v==2`, though all 8 multiplicities are 2).

### Prior-Art Findings
- **Balanced sets ($=S_1$-type):** Browkin–Diviš–Schinzel (*Monatsh. Math.* 82, 1976), Bilu–Lev–Ruzsa (*Discrete Comput. Geom.* 19, 1998), Nedev–Quas (*Int. J. Number Theory*, 2008), Nedev (*Math. Comp.* 78, 2009, https://doi.org/10.1090/S0025-5718-09-02237-6; *Theoret. Comput. Sci.* 460, 2012) establish $S_1(p)=(1+o(1))\log_2 p$ and lower bound $\ge 1+\lfloor\log_2 p\rfloor$, beating Thm 3(b).
- **AJT / choosability:** Nagy–Pach (https://arxiv.org/abs/2107.03956, v1 only; JEMS DOI `10.4171/JEMS/1640`) and follow-up (https://arxiv.org/abs/2604.26320). No Zenodo record or prior proof eliminating $N_k(p)$ or giving a polynomial Theorem B threshold was found (caveat: full JEMS PDF and `2604.26320` body not read).

### Required Changes
1. Drop Thm 3(b) as a new bound; cite Nedev / Browkin–Diviš–Schinzel / Bilu–Lev–Ruzsa for $S_k(p)\ge S_1(p)\ge 1+\lfloor\log_2 p\rfloor$ (if kept as a self-contained remark, fix via sink strongly connected component and require $p\ge 2k+1$).
2. Fix `paper.md:214-215` with $k<2^{b-3}$ and $\log_2 b\le b/2$.
3. Fix `paper.md:84` so $d_{\min}(K^\perp)\ge p$ is stated for minimal (P'4) counterexamples and $n\ge p-1$ for AJT/choosability.
4. Correct Nagy–Pach citations (§4.1, Appendix $S_1(79)\ge 9$, $\{5,17,37\}$, remove `\label{properties}`) and tighten `paper.md:102, 154, 179, 196`.
5. Sync `verify_python.py`, `verify_cpp.cpp`, and `paper.md:20, 274` (add missing Thm 4 checks to C++, $\mathbb{F}_5$ parity and `v==2` assertions to Python, or narrow prose).

### Replays Run
- `python3 verify_python.py`: exit 0 (`0.05s`); 10 $S_k$ sets exact (`173..5231`); Thm 2a max `ub^2/p=0.888269`; Thm 2b max `S1*Sk/p=0.596501`; group-ring, tetracode ($d_{\min}=3$, even counts), MacWilliams (`41/32`), mutation tests passed.
- `clang++ -O3 -std=c++17 -Wall -Wextra verify_cpp.cpp -o /tmp/verify_cpp_ref && /tmp/verify_cpp_ref`: 0 warnings, exit 0 (`0.00s`); identical 10 cardinalities; Thm 2a (`k=1..40`) `0.889706`; Thm 2b (`k=1..5000`) `0.596501`; group-ring & mutation tests passed.

---

## Round 2 Referee Report (2026-12-06T06:28:04Z)

**Verdict:** PUBLISHABLE WITH CHANGES (one newly introduced false inequality in `paper.md:204` must be fixed before release).

### Verification of Round 1 Fixes
All 5 Round 1 items were addressed cleanly:
1. Old Theorem 3(b) removed; Nedev (2009, DOI: `10.1090/S0025-5718-09-02237-6`) cited in Section 1 and References with unread-source disclosure (`paper.md:38, 287, 305`).
2. Theorem 2(b) endpoint proof (`paper.md:223-225`) verified line by line: $k < 2^{b-3}$, $\log_2 b \le b/2$ for $b \ge 5$, and $\log_2 p_0(k) < 3b+4 \le 3.8b < \sqrt{1000/36}\,b$ are all exact.
3. Theorem 4(a) (`paper.md:82-84, 237`) now correctly restricts $d_{\min}(K^\perp) \ge p$ to minimal-dimension `(P4)` counterexamples and deduces $n \ge p - 1$ for AJT / $(p-1,p-1)$-choosability counterexamples.
4. Nagy–Pach citations (`§4.1`, Appendix $S_1(79) \ge 9$, $\{5,17,37\}$, `\label{properties}` removed) and proof tightenings (`paper.md:100, 154-170, 183-185, 205-207`) verified exact (including $A_*/p \le B^{-(2L^2-3L-1)/2} \le B^{-4} \le 1/4096$ for $L \ge 3, B \ge 8$, and $2(9/8)^3 = 2.8477 < 2.85$, $2.85^4 < 66$).
5. Both verifiers now independently implement all Theorem 4 checks and square-plus-one checks and pass cleanly.

### Remaining Issue (`file:line`)
1. **Newly introduced false inequality (`paper.md:204`, Proof of Theorem 2(a), item 3):**
   Writes *"Since $p \ge 340{,}000$ and $k \le (p / 340{,}000)^{1/9}$..."*.
   This is **false for every $k \ge 2$** at $p = 85{,}000\, k^7 (k+1)^2$, because $(k+1)^2 < 4k^2$ for $k \ge 2$ (e.g., at $k = 2$, $p = 97{,}920{,}000$ gives $(p / 340{,}000)^{1/9} = 288^{1/9} \approx 1.876 < 2$).
   - **Required fix:** Replace `$k \le (p / 340{,}000)^{1/9}$` with `$k < (p / 85{,}000)^{1/9}$` (since $p \ge 85{,}000\, k^7 (k+1)^2 > 85{,}000\, k^9$), which still gives $0.5\sqrt{p} + 5k < p$ for all $p \ge 340{,}000$.
2. **Minor optional polish (`verify_python.py:324-326`, `verify_cpp.cpp:417-419`, `paper.md:274`):**
   `exists_s1_of_size` checks only $s \in \{2, 4, 6\}$ (which rules out $\sqrt{p-1} \le S_1(p) < \sqrt{p}$ given Nagy–Pach's $S_1(p) \ge \sqrt{p-1}$, matching `paper.md:285`). Checking all $s \le \sqrt{p-1}$ (i.e., also $s=3$ at $p=17$ and $s=3,4,5$ at $p=37$) would make the standalone claim `$S_1(17)>4, S_1(37)>6$` in `paper.md:274` completely self-contained.

### Replays & Checks Run
- `python3 verify/verify_python.py`: exit 0 (`0.05s`); all 10 $S_k$ sets (`173..5231`), Thm 2(a) `0.888269 < 1`, Thm 2(b) `0.596501 < 1`, group-ring, Thm 4 (tetracode $d_{\min}=3$, 8 counts `== 2`, $\mathbb{F}_3/\mathbb{F}_5$ parity, MacWilliams `41/32`), square-plus-one, and mutation tests passed.
- `clang++ -O3 -std=c++17 -Wall -Wextra verify/verify_cpp.cpp -o /tmp/verify_cpp_r2 && /tmp/verify_cpp_r2`: 0 warnings, exit 0 (`0.01s`); all checks matched `verify_python.py` (`ub^2/p = 0.889706`, `S1*Sk/p = 0.596501`, Thm 4 `41/32`, square-plus-one).
- `claim_check.py paper.md`: `0 BANNED`, 13 `REVIEW` (all verified against `ajt/paper.tex` or disclosed).

### Required Change
1. Fix `paper.md:204`: change `$k \le (p / 340{,}000)^{1/9}$` to `$k < (p / 85{,}000)^{1/9}$`. (Once applied, the manuscript is **PUBLISHABLE**.)

---

## Round 3 Final Referee Sign-off (2026-12-06T06:29:16Z)

**Verdict:** **PUBLISHABLE**

### Verification Summary
1. **`paper.md:204`:** Confirmed updated to `$k < (p / 85{,}000)^{1/9}$ (from $p \ge 85{,}000\, k^7 (k + 1)^2 > 85{,}000\, k^9$)`, making $k x_1 + x_1 + k + 2 < 2A_* + 2k + 3 < 0.5\sqrt{p} + 5k < p$ airtight for all $k \ge 1$ and $p \ge 85{,}000\, k^7 (k+1)^2$.
2. **Self-contained square-plus-one checks:** Confirmed both `verify_python.py:324-326` and `verify_cpp.cpp:417-421` exhaustively check all sizes $1 \le s \le m$ for $(p, m) \in \{(5,2), (17,4), (37,6)\}$.
3. **Fresh replays:**
   - `python3 verify/verify_python.py`: exit 0 (`0.05s`), all assertions passed.
   - `clang++ -O3 -std=c++17 -Wall -Wextra verify/verify_cpp.cpp -o /tmp/verify_cpp_r3 && /tmp/verify_cpp_r3`: 0 warnings, exit 0 (`0.01s`), all assertions passed and match `verify_python.py` and `paper.md` Section 4.
   - `claim_check.py paper.md`: `0 BANNED`, 13 `REVIEW` (all verified against `ajt/paper.tex` or disclosed in Scope/References).

No remaining mathematical, citation, or verification blockers. The manuscript is **PUBLISHABLE** as a public preprint.
