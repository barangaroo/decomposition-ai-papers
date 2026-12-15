# Target D audit: R_{F4}(D) >= 16 for every 7-dim division algebra D over F_4

> Bundle note: copy of the auditor's VERDICT.md with absolute paths removed. In this bundle the swarm verifiers are in `verify/f4_7/swarm/`, the auditor's code in `verify/f4_7/audit/` (`mine/` -> `audit/round1/`, `step4/` -> `audit/step4/`), and their inputs in `data/f4_7/`.

**Verdict: PLAUSIBLE, strongly so. Every step I could check independently is correct. NEW: yes, as far as I can find.**

One gap keeps this from PROVED: I did not finish my own independent S_15 search for the 2-mode mutually-intersecting (MI) permutations (Step 4). For that step I relied on their two implementations (C++ and Python, using different algorithms), which agree with each other, plus my rerun of their C++ code and a membership check of the 8,172 MI permutations. Everything else, including the decisive scaling sieve, I reproduced with my own code.

Audited material (read-only): the swarm folder `target_d_f4_7/`.
Audit directory: the audit folder `target_d/`
- `their_cpp/`, `their_py/`: copies of their verifiers. Hard-coded output paths are redirected here and thread counts are capped at 3.
- `mine/`: my independent code (`enum_normalized.c`, `classes_check.py`, `mi_search.c` (unfinished), `expand_X.py`, `threemode.py`, `sieve.c`, `posctl_gen.py`).
- `logs/`: all rerun outputs and my outputs.

## Step-by-step

### 1. Reduction to three [15,7,>=7]_4 codes: correct
- If a decomposition has fewer than 15 terms, pad it with zero terms. Each Φ_i is injective because L_x and R_y are bijective and ℓ∘L_x ≠ 0. The argument "a weight ≤ 6 codeword plus a codeword vanishing on its support gives a zero divisor" works for every pair of modes, because the 7×7×7 tensor is nondegenerate in every pair of modes. This gives d ≥ 7 and pairwise MI.
- A zero (padding) coordinate would give a [14,7,7]_4 code, which is excluded below.
- Condition (1), u⊙v ∉ C3^⊥, is exactly "no x,y ≠ 0 with xy = 0". It is equivalent to det(G1 diag(w) G2^T) ≠ 0 for all w ∈ C3\{0}.

### 2. Nonexistence of [14,7,7]_4 and of [10,3,7]_4: correct and already known
- codetables.de (q=4, n=14, k=7) gives **d = 6 exactly**. Its upper bound cites "shortening to Ub(10,3)=6" from Greenough–Hill, Discrete Math. 125 (1994). So [14,7,7]_4 does not exist, n_4(7,7) = 15, and the prior lower bound of 15 stands.
- Their self-contained (10,3)-arc proof is valid:
  - Every point of the arc lies on 2+2+2+2+1 secants, so it lies on exactly 4 three-secants.
  - Counting gives 3·t3 = 40, which is impossible.
  - The multiplicity ≥ 2 case is correctly excluded (15 − 4m ≤ 7 < 10).
- The induction to [k+7,k,7], the conclusion d = 7 exactly, and the dual-distance argument d⊥ = 6 (w ≤ 5 is excluded by Griesmer and Lemma 2) are all correct.
- The unique [9,2,7]_4 shortened code (multiplicities 2,2,2,2,1 on PG(1,4)) is correct.

### 3. Classification into exactly 4 classes: independently confirmed
- `mine/enum_normalized.c`, written from scratch, enumerates every normalized 5-tuple (v0..v4) in the weight-6-dual / K0 normal form with d ≥ 7:
  - 5,691 single-row candidates;
  - **150,336 unordered sets = 18,040,320 ordered normalized matrices**;
  - A7 = 336: 4,976,640; A7 = 405: 13,063,680.
  - These match their totals exactly.
- `mine/classes_check.py`, also my own, computes the following for the four claimed representatives M0..M3 directly from G:
  - d = 7, d⊥ = 6, |S6(dual)| = 84/105/105/105;
  - |PAut_mon| = 7/30/4/60 and |PAut_semi| = 14/60/8/120;
  - diagonal automorphism nullity 1.
- The mass formula 720·576·|S6d|/|PAut_mon| gives 4,976,640 + 1,451,520 + 10,886,400 + 725,760 = **18,040,320**, which equals my independent enumeration.
- The four representatives are pairwise inequivalent: M0 has a different weight distribution, and M1/M2/M3 have different |PAut| orders.
- Conclusion: there are no other classes. I checked the factor 576 = |Stab_{GL(2,4)}(point)| · 2^4 = 36·16 by hand.

### 4. 2-mode MI search over S_15: reproduced, not independently re-derived
- **bad6 lemma** (σ(T) ⊂ A with A ∈ S7 makes the pair non-MI): valid. Seven columns containing a dual-codeword support have rank ≤ 6, so some codeword vanishes on A.
- The criterion "disjoint supports are possible only for weights (7,7), (7,8), (8,7)" is correct, since 7 + 9 > 15.
- I reran their C++ enumerator with 3 threads. It reproduced, bit for bit:
  - (M0,M0) = 252 and (M1,M1) = 7,920;
  - all other 8 unordered pairs = 0;
  - 5 double-coset orbits.
- I also reran their no-bad6 audit: (M3,M3) = 0 and (M1,M1) = 7,920.
- I also reran their Python step2, which uses a different algorithm (double-coset dual-MRV), with 3 workers. It finished in 291 s and reproduced 8,172 MI permutations and 5 orbits, with every pair agreeing (`logs/rerun_py_step2.txt`).
- I expanded their 5 representatives with my own automorphism groups. That gives |X0| = 252 and |X1| = 7,920, and all of them pass my independent rank-based MI check ("columns σ^{-1}(A) have rank 7 for every A ∈ S7 ∪ S8").
- **Not done:** my own rank-pruned full-S_15 search (`mine/mi_search.c`) has no symmetry breaking and was too slow for the time box, so I stopped it. This is the one place where completeness rests on their code alone. Two implementations agree, so the risk is low but not zero.

### 5. 3-mode reduction and the decisive sieve: independently confirmed
- **How diagonal scalings enter.** Rescaling the rank-1 terms (u_r, v_r, w_r) → (a_r u_r, b_r v_r, (a_r b_r)^{-1} w_r) moves all diagonal freedom of modes 1 and 2 into mode 3. So C1 = M_c and C2 = σ2(F^{f2} M_c) can be fixed exactly, and C3 = D3·σ3(F^{f3} M_c) with D3 ∈ (F4*)^15/scalars, giving 3^14 choices. This is legitimate and complete.
  - Monomial automorphisms of C1, applied to all modes, move their diagonal parts into D3.
  - Semilinear automorphisms are handled by a global Frobenius, which maps the algebra to its conjugate (also a division algebra), and by enumerating all four (f2, f3).
- **Weight-6 dual Schur collision lemma: valid necessary condition.** Suppose supp(u⊙v) = T is a weight-6 dual support of C̃3. Since d⊥ = 6, the dual words supported in T form a 1-dimensional space spanned by h_T, which has full support on T. Then u⊙v ∈ (D3 C̃3)^⊥ ⟺ D3⊙u⊙v ∈ C̃3^⊥ ⟺ D3|_T ∝ h_T/(u⊙v)|_T. Any such D3 gives a zero divisor, so every kill is sound.
- **My own 3-mode computation** (`mine/threemode.py`), using my automorphism groups:
  - valid (σ2, σ3) pairs: 1,176 for M0 and 216,000 for M1 (matches theirs);
  - orbits under (g,h,k) ∈ PAut_semi^3: 3 + 5 = **8** (matches);
  - × 4 Frobenius choices = **32 triples**.
- **My own sieve** (`mine/sieve.c`):
  - **all 32 representative triples: 0 survivors** of 3^14 = 4,782,969 scalings each.
  - Gauge-invariance check: 20 random non-representative valid pairs per class × 4 Frobenius = 160 more triples, **also 0 survivors each** (192/192 in total).
  - Every triple uses only weight-6 dual collisions, about 18k distinct constraints per triple.
- **Positive control** (`mine/posctl_gen.py`). I built a genuine rank-5 algorithm for F_{4^3}/F_4 (evaluation at the 5 points of P^1(F_4); checked on 200 random products) and disguised C3 with a random diagonal.
  - The sieve keeps the true D3 for seeds 1, 2 and 3.
  - The sieve leaves 20/81 survivors, and the exact determinant check without the sieve also gives exactly 20/81. So the sieve made no false kills.
- I reran their C++ `verify_trilinear` and `audit_target_d_proof` and their Python step3/step4. All reproduce: 0/153,055,008 survivors, and the positive controls pass.

### 6. Literature
- **Prior range [15,17].**
  - The lower bound 15 is Brockett–Dobkin's A_q(n,n) bound plus n_4(7,7) = 15 (codetables.de, Greenough–Hill 1994). Dumas–Lia–Sheekey, arXiv:2602.09577, state this bound as their Theorem 5.
  - The upper bound 17: Cotardo–Zullo, arXiv:2605.12295, Table 1, lists μ_4^sym(7) as "14–17" (their lower bound uses only Kruskal-type arguments, so 15 was already implicit).
  - I could not read the PDF tables of Ballet et al. (arXiv:1906.07456) or Ballet–Bonnecaze–Pacifico (arXiv:2007.16082) in this session. The reference-lookup tool timed out and the PDF text was not extractable. The upper bound of 17 is corroborated only through Cotardo–Zullo.
- **Prior exhaustive searches.** Dumas–Lia–Sheekey 2026 covers only F_2 and F_3 (up to F_{2^8} and F_{3^6}); it has nothing over F_4. A web search found no exact or lower-bound computation for F_{4^7}. I did not re-verify the BDEZ 2012 and Covanov 2017 scopes in this session; they are reported as F_2/F_3 and F_2 only.
- **Novelty:** the bound ≥ 16 (new range [16,17]) and the classification of [15,7,7]_4 codes into 4 classes both appear to be new. I can't completely rule out a classification in the coding-theory literature (for example Bouyukliev's databases), so the "first classification" claim should be softened.

## Caveats and minor issues
1. Step 4 completeness rests on their software (two agreeing implementations). My independent search was not completed.
2. Positive Control #1 is labelled "F_{4^3}, rank 6". In fact μ_4(3) = 5 = 2n−1, since n ≤ q/2+1. Their control is a valid length-6 decomposition but not a rank-6 optimum, so the wording should change. Control #2 (F_{4^4}, rank 8) is a legitimate tight case.
3. Their report says "4 threads, 42 s". With 3 threads, enumeration took about 190 s on this shared machine. The results are the same.
4. The "6-line zero-computer proof" for [10,3,7]_4 is correct, but its conclusion is classical (Greenough–Hill). Credit it as known.
