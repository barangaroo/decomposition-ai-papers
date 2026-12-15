<!-- [package note] Copy of the audit report; absolute paths replaced. In this package the literature part of this audit is logs/audit_f4_5_literature.md. -->
# Independent computational audit: $R_{\mathbb{F}_4}(D)\ge 11$ for every 5-dimensional division algebra $D/\mathbb{F}_4$

Audit date: 2026-11-26. Swarm material audited (read-only): the swarm folder (shipped here as `verify/f4_5/swarm/` and `data/f4_5/swarm/`) (REPORT.md, Steps 1–5).

## Verdict: **PROVED (independently reproduced)**

This audit used its own code (`pairs.c`, `classify.c`, written by an earlier auditor, not by the swarm; I reviewed both line by line and recompiled them). It did not use the swarm's orbit lists, class matrices or search code.

- **Classification check:** an independent enumeration of every systematic $[I_5\mid P]$ generating a $[10,5,\ge5]_4$ code gave a count that equals, to the last digit, the mass formula over the four claimed classes. So there are exactly 4 classes.
- **Case enumeration:** the case set was rebuilt from scratch: all $10!$ permutations, the MI filter, and cosets modulo $\mathrm{Aut}(M_b)$. It matches the swarm's counts exactly: 561,272 ordered MI cosets, and every per-pair MI-coset and monomial-orbit figure in REPORT.md Step 4.
- **Exhaustive search:** **55,715 cases** were searched, with **0 solutions**. This is a coarser reduction than the swarm's 28,318: it uses no Frobenius reduction, only the left $\mathrm{Aut}(M_a)$ action and, when $a=b$, the transpose. It is the same search code that finds all 1,752 rank-10 solutions over $\mathbb{F}_3$ (positive control).

The theorem's computational core is confirmed. Together with the published upper bound $\mu_4^{\rm sym}(5)\le 11$, this gives $R_{\mathbb{F}_4}(\mathbb{F}_{4^5})=11$.

## 1. Logic review of REPORT.md Steps 1–5

| Step | Content | Assessment |
|---|---|---|
| 1 | Rank $\le10$ gives three injective evaluation maps. Each $C_i$ is $[10,5,\ge5]_4$ (a disjoint-support argument), and the codes are pairwise mutually intersecting. For a fixed $\ell$, the bilinear form has matrix $G_1\,\mathrm{diag}(w)\,G_2^T$, so $C_3\setminus 0\subseteq I(G_1,G_2)$. | Correct. Only the direction "rank-10 division algebra ⇒ 5-dim subspace of $I\cup 0$" is needed, and it is immediate. Rank $<10$ padded with zero terms would force a zero coordinate, which $d^\perp=5$ rules out, so nothing is lost. |
| 2 | Griesmer gives $d=5$. Shortening plus Griesmer gives $d^\perp\ge5$, so the code is NMDS. | Correct: $g_4(6-w,5)=11-w>10-w$ for $w=1..4$. |
| 3 | Exactly 4 monomial classes, with $\lvert\mathrm{PAut}\rvert=4,5,5,8$ and $\lvert S_5\rvert=30,30,31,32$. | Independently confirmed (§3). |
| 4.1 | Gauge: permute the rank-1 terms and absorb $D_1,D_2$ into $C_3$, which becomes $\mathrm{diag}(d_1d_2)C_3$, still an arbitrary 5-dim subspace of the transformed $I$. $C_2=\sigma(M_b)$ is determined up to the right coset $\sigma A_{\rm mon}(M_b)$. | Correct. The remark "$\lvert\mathrm{ProjDiagAut}\rvert=1$ ⇒ bijection" matters only for counting, not for soundness. |
| 4.2 | Left action of $A(M_a)$, plus Frobenius conjugation of the whole triple. | Sound: both preserve the division property and the rank. My run does **not** use Frobenius, so the swarm's twisted-action bookkeeping ($f_b$) does not affect my result. |
| 4.3 | Transpose ($D\to D^{\rm opp}$): restrict to $a\le b$, and $\sigma\sim\sigma^{-1}$ when $a=b$. | Correct. $(M_b,\sigma M_a)$ is carried by $\sigma^{-1}$ after swapping. |
| 4.4 | MI prefilter: $S_5(M_a)\cap\sigma(S_5(M_b))^c=\emptyset$. | Necessary and sufficient for mutual intersection, because two disjoint supports of weight $\ge5$ in length 10 must be complementary weight-5 supports. |
| 5a | C++ RREF pivots $\{0..5\}\setminus\{q\}$ with $q\in\{4,5\}$. | Correct. The 5th pivot being column 5 when $q=4$ is not spelled out in REPORT.md. It holds because any 6 columns of a code with $d=5$ have rank 5: rank 4 would force a nonzero codeword vanishing on 6 coordinates. Minor presentation gap only. |
| 5b | Single-pivot-set: the support $P_0$ of a weight-5 codeword of $C_1$ is an information set of $C_3$. | Correct. A nonzero $w\in C_3$ vanishing on $P_0$ would kill a row of $G_1\mathrm{diag}(w)G_2^T$. My search uses the same lemma, with $P_0$ = the first weight-5 support of my own $M_a$. |

**Gaps found:** none that affect validity. There are cosmetic issues only: the pivot-5 remark in 5a, and the claim that "$\lvert\mathrm{ProjDiagAut}\rvert=1$" is needed when it is only used for counting. The literature audit (`../literature/VERDICT.md`) separately flags the "Open Problem 9.2 answered negatively" wording, which has the direction backwards.

## 2. Independent pair enumeration and exhaustive search

**Code.** `pairs.c`, compiled as `run2/pairs4` and `run2/pairs3` with `cc -O2 -DQ=4|3`; the q=4 binary is byte-identical to the earlier `pairs4`. The class representatives and automorphism groups come from the auditor's own `aut_q4.txt`, which was produced by `classify4 aut` on matrices from its own enumeration. Its invariants match the swarm's $M_0..M_3$ (`run2/swarm_reps.txt` and `run2/my_reps.txt` give identical weight distributions, $\lvert S_5\rvert$, degree sequences and intersection histograms).

**Pipeline**, for each $a\le b$:
1. Loop over all $10!$ permutations $\sigma$ and apply the MI test.
2. Take the exact coset key $\min_{\tau\in A_b}\mathrm{pack}(\sigma\tau)$.
3. Union-find the cosets under the left $A_a$ action, and under $\sigma\mapsto\sigma^{-1}$ when $a=b$.
4. For each orbit representative, build the full table of $\det(G_1\,\mathrm{diag}(w)\,G_2^T)$ over all $4^{10}$ vectors $w$, using Cauchy–Binet followed by a multilinear evaluation transform. The table was self-tested against direct $5\times5$ Gaussian determinants: 2,000 random $w$ for each of the first 3 orbits of every one of the 60 jobs, with 0 failures.
5. Run a backtracking search for $T$ such that $C_3=\mathrm{row}[I\mid T]$ on $(P_0,F_0)$ has every nonzero codeword in $I$.

I checked that the search is complete. Each new nonzero combination is tested with leading coefficient 1, and that suffices because $I$ is closed under scalars ($\det$ scales by $c^5$). Domains are filtered against all combinations of the rows already assigned.

**Results** (`run2/summary.txt`, `run2/run_q4_*_p*.log`; 60 jobs, 3 cores, 18,445 CPU-s, 07:30–09:13):

| pair | MI σ | MI cosets (a,b) mine / swarm | mon orbits mine / swarm | MI cosets (b,a) mine / swarm | cases searched | solutions |
|---|---|---|---|---|---|---|
| (0,0) | 199,472 | 49,868 / 49,868 | 12,480 / 12,480 | — | 6,495 | 0 |
| (0,1) | 193,280 | 38,656 / 38,656 | 9,664 / 9,664 | 48,320 / 48,320 | 9,664 | 0 |
| (0,2) | 183,760 | 36,752 / 36,752 | 9,188 / 9,188 | 45,940 / 45,940 | 9,188 | 0 |
| (0,3) | 173,248 | 21,656 / 21,656 | 5,424 / 5,424 | 43,312 / 43,312 | 5,424 | 0 |
| (1,1) | 191,640 | 38,328 / 38,328 | 7,680 / 7,680 | — | 4,051 | 0 |
| (1,2) | 180,980 | 36,196 / 36,196 | 7,252 / 7,252 | 36,196 / 36,196 | 7,252 | 0 |
| (1,3) | 174,880 | 21,860 / 21,860 | 4,372 / 4,372 | 34,976 / 34,976 | 4,372 | 0 |
| (2,2) | 173,650 | 34,730 / 34,730 | 6,962 / 6,962 | — | 3,681 | 0 |
| (2,3) | 170,960 | 21,370 / 21,370 | 4,274 / 4,274 | 34,192 / 34,192 | 4,274 | 0 |
| (3,3) | 151,360 | 18,920 / 18,920 | 2,378 / 2,378 | — | 1,314 | 0 |
| **total** | | ordered MI cosets **561,272 / 561,272** | | | **55,715** | **0** |

The (b,a) coset counts are computed as MI σ divided by $\lvert A_a\rvert$, using the bijection $\sigma\leftrightarrow\sigma^{-1}$.

Over all searched cases, $\min/\max\,\lvert I_{\rm proj}\rvert$ = 244,844 / 259,248. This matches the swarm's reported min and max. The sums are not comparable because the two runs use different orbit sets.

**Coverage.** All MI cases are covered, modulo only the left $A(M_a)$ action and the transpose. Both are elementary symmetries checked in §1. The search never relies on the swarm's Frobenius reduction or its orbit files. 55,715 is about 2 × 28,318, which is consistent with Frobenius roughly halving the orbit count.

**Positive controls**, all with the same search code:
- **$\mathbb{F}_3$ ($q=3$):** rerun with the recompiled binary (`run2/run_q3_control.log`). It finds 1,752 rank-10 solutions, and the solution file is byte-identical to the earlier one. `../verify_f3.log` independently checks every solution as a division algebra (`spread_bad=0`). This agrees with Dumas–Lia–Sheekey: rank-10 semifields exist over $\mathbb{F}_3$. Caveat: at $q=3$ the coset key is a 64-bit hash (keymode 1). That is irrelevant for $q=4$, where the key is exact (keymode 0).
- **Planted test ($q=4$):** a planted subspace in random invertibility tables is found 20/20 times, and every reported solution is valid (`../plant_tests.log`).

## 3. Classification of $[10,5,\ge5]_4$ codes: independent count

`classify4 count` enumerates every $5\times5$ matrix $P$ (canonical column scaling, weighted by $3^{\#\text{nonzero cols}}$) such that $[I_5\mid P]$ has $d\ge5$. All 18 parts are complete (`../count_q4_part*.log`; I re-summed them myself).

- **Enumeration:** 200,154,240 matrices up to column scaling, **48,637,480,320** systematic generator matrices.
- **Mass formula:** $\sum_i \frac{10!\cdot3^9}{\lvert\mathrm{PAut}_i\rvert}\cdot\frac{252-\lvert S_5(M_i)\rvert}{252}$ with $\lvert\mathrm{PAut}\rvert=(4,5,5,8)$ and $\lvert S_5\rvert=(30,30,31,32)$. This gives $15{,}730{,}653{,}600+12{,}584{,}522{,}880+12{,}527{,}835{,}840+7{,}794{,}468{,}000=$ **48,637,480,320**, an exact match. A 5-set is an information set exactly when its complement is not a weight-5 support.

The automorphism groups come from `classify4 aut` (`../aut_q4.txt`), giving $\lvert\mathrm{MAut}\rvert=12,15,15,24$ (permutation parts 4, 5, 5, 8). The four classes have pairwise different invariants. So the four classes are complete and pairwise inequivalent. This also implies the swarm's normalized count, $\sum 43200\lvert S_5\rvert/\lvert\mathrm{PAut}\rvert=1{,}023{,}840$, and the total of 55,354,894,560 codes.

## Files

Paths below are relative to the audit folder. In this package: sources in `verify/f4_5/audit/`, inputs in `data/f4_5/audit/`, logs in `logs/f4_5/audit/` (binaries and solution files not shipped):
- `pairs.c`, `classify.c`: the audit code.
- `run2/`:
  - recompiled binaries
  - `aut_q4.txt` / `aut_q3.txt`: class representatives
  - `jobs.txt`, `runall.sh`: the run setup
  - `run_q4_*_p*.log`: 60 job logs
  - `sol_q4_*.txt`: all empty
  - `summarize.py`, `summary.txt`: the comparison
  - `run_q3_control.log`: the $\mathbb{F}_3$ control
  - `swarm_reps.txt`, `my_reps.txt`: the representative matrices
- `runs/`: the earlier, incomplete q=4 attempt, superseded by `run2/`.
