# Audit verdict: Target A. Every 6-dim division algebra over F_5 has rank >= 13, so R_{F5}(F_{5^6}) = 13

**Auditor:** independent skeptical audit, 2026-11-26. Time box about 60 min, at most 3 cores.
**Material audited (read-only):** `finite-field-lb-campaign/target_a_f5_6/` plus the campaign-level REPORT.md and literature_notes.md.
**My own code and logs:** this folder. Everything was written from scratch. From the campaign I used only the 31 generator matrices G in `classes.json`, as input data.

## Verdict

| Claim | Verdict |
|---|---|
| Symmetric rank: R^sym_{F5}(D) >= 13 for every 6-dim (commutative) division algebra; R^sym_{F5}(F_{5^6}) = 13 | **PROVED** (classification independently reproduced by a mass-formula check against my own enumeration). **NEW** |
| General rank: R_{F5}(D) >= 13 for all 6-dim division algebras; R_{F5}(F_{5^6}) = 13 | **PLAUSIBLE, high confidence.** The logic is sound. The decisive exhaustion was reproduced exactly on one full cell's enumeration count and sampled elsewhere. It was not re-run in full. **NEW** (as far as literature search can tell) |

## 1. Logical steps

1. **Codes are [12,6,>=6]_5 and pairwise mutually intersecting (MI).** Correct.
   - Phi_1, Phi_2 and Phi_3 are injective.
   - Take a codeword u in C1 of weight <= 5. Restrict C2 to supp(u); since 5 < 6 = dim C2, some nonzero v in C2 vanishes there, which gives a zero divisor. The other mode pairs follow from S_3 symmetry: all three contractions of a division-algebra tensor are nonsingular.
   - Padding a rank-< 12 algorithm with zero terms would create a zero coordinate. That contradicts d(C^perp) = 6, so rank <= 11 is excluded outright, which is consistent with Griesmer.
   - The criterion (1) <=> (2), det(G1 diag(w) G2^T) != 0 for all nonzero w in C3, is proved correctly.
2. **NMDS (d = d^perp = 6) is automatic.** Correct.
   - Griesmer gives g_5(6,7) = 13 > 12.
   - Shortening argument: g_5(7-w, 6) = 13 - w > 12 - w for w = 1..5.
   - I also confirmed d = d^perp = 6 directly for all 31 representatives.
3. **Normalization.** Correct.
   - No two weight-6 supports meet in 5 points (pigeonhole over 4 nonzero ratios).
   - So {s0} ∪ (T \ {t0}) is an information set.
   - The column of t0 in P has no zeros (d^perp = 6).
   - Normalizing row 0 and column 0 of P to ones leaves exactly one free scalar (4 choices).
   - Orbit-stabilizer gives |N(C)| = 6!·6!·4·|S6(C)| / |PAut_mon(C)|. I re-derived this formula.
4. **Classification into 31 classes.**
   - All invariants were recomputed independently in `analyze_classes.py` / `analyze_classes.log`:
     - all 31 representatives are [12,6,6] with d^perp = 6;
     - weight enumerators (9 distinct);
     - |S6|;
     - |S6 ∩ S6^c|, ranging over [6, 110], with none equal to 0;
     - |Aut(S6)| by my own backtracking, and |PAut_mon| by testing which permutations extend to monomial maps. Both match their table for all 31 classes.
   - The 3 pairs sharing all cheap invariants (M11, M12, M13) have no S6-hypergraph isomorphism at all, so they are inequivalent.
   - From my |S6| and |PAut| values: Σ 2,073,600·|S6|/|PAut| = 882,213,120, and Σ 12!·4^11/|PAut| = 8,842,988,696,371,200. These match their totals.
   - **Completeness (mass check):** my own normalized-matrix enumerator `count_normalized.c` uses no row-1 orbit reduction and tests every codeword. Results:
     - The full no-symmetry enumeration was too slow; I stopped it after more than 25 CPU-min.
     - I re-ran it with row 1 fixed, using `count_rowfixed.c`. Row 1 falls into **10 orbits of the 1,620 valid rows**, which I computed myself in `row1_orbits.txt`.
     - Solution counts per representative: 35536, 23504, 23504, 23504, 35536, 13828, 23504, 23504, 13828, 23504. These equal theirs.
     - Orbit invariance was spot-checked on 20 random non-representative rows (`orbit_invariance_sample.txt`), all equal.
     - Σ orbit_size × sols × 4! = **882,213,120**. This exactly equals the mass from my own |S6| and |PAut| values, so **no [12,6,6]_5 class is missing**.
5. **Symmetry reductions.**
   - **Diagonal absorption.** G1 D1 diag(w) D2 G2^T = G1 diag(D1 D2 w) G2^T, so it is valid. A common permutation plus per-term scalings (λ, μ, (λμ)^-1) preserves the tensor.
   - **No Frobenius.** F_5 is prime, so monomial equivalence equals semilinear equivalence.
   - **S_3 mode permutations.** The nonsingularity condition is S_3-symmetric. Ordering the classes by (|PAut| decreasing, id increasing) is a total order.
   - **The four cases u<v<w, u<v=w, u=v<w, u=v=w.**
     - The mode-2↔3 swap justifies orb(τ) >= orb(σ).
     - The mode-1↔2 swap followed by σ^-1 justifies σ ↔ σ^-1.
     - I found no unjustified pruning.
   - **Coset generator (Verifier B, lex-min pruning).** Pruning on the transitive closure of "first moved base point" relations is a valid necessary condition for the lex-min coset representative.
   - I did not line-audit the remaining ~3,000 lines of C++.
6. **Weight-7 "Hyperplane Avoidance" lemma.** Valid.
   - It is Cauchy–Binet over the 7 six-subsets of a weight-7 support, with the nonzero product ∏(d_i w_i) factored out.
   - It is used only as a *necessary* condition, and survivors are then checked against all 3,906 projective codewords. That is sound pruning.
   - Weight-6 words are d-independent and equivalent to the MI condition.
   - My solver does **not** use the lemma. It uses direct 6×6 determinants. An optional Cauchy–Binet fast path was cross-checked node-for-node against the direct path, with 0 mismatches.

## 2–3. Independent computations (my code)

| Check | Result |
|---|---|
| Class invariants and mass formula (`analyze_classes.py`, 5 min) | All 31/31 match. Masses sum to 882,213,120 and 8,842,988,696,371,200. Classes are pairwise inequivalent. |
| Normalized-matrix count (`count_rowfixed.c`, `count_rowfixed.log`, `orbit_invariance_sample.txt`) | 882,213,120, which equals the mass sum, so the classification is complete |
| Positive controls (`make_poscontrol.py` + `solve_file.c`, `poscontrol.log`): genuine CRT/Karatsuba algorithms for F_{5^n}, randomly permuted and rescaled, so the solver must rediscover the hidden diagonal | Solutions found for n=2 (R=6), n=3 (R=6), n=4 (R=9), n=5 (R=12) and **n=6 (R=15, 44 scalings)**. Perturbed negative controls give 0. The method can find solutions. |
| Exact MI-coset count, M_19 vs M_19 (`mi_cell.c`, plain DFS over S_12) | **201,026**, which equals their `mi_ge_u` for u=30 |
| Exact triple count of the u=v=w=30 cell (M_19^3, trivial PAut) (`cell_pairs.c`) | 2,128,727 + 2,126,789 = **4,255,516**, which equals their s3_triples for u=30 exactly |
| My solver on a 1/400 systematic subsample of that cell (`cell_solve.c`) | 10,639 triples solved: **0** division algebras, about 13.5k DFS nodes per triple (`cell19_solve_p*.log`) |
| Random MI triples over random class triples, with no symmetry reduction (`triples.c`, seeds 11 and 5) | 215 triples solved, **0** division algebras, 0 MI violations. 15 generation timeouts. |

I re-ran none of their binaries. Their full run is about 41 to 67 min on 18 threads, which exceeds this audit's budget.

**Coverage of the decisive step.**
- The enumeration count was reproduced exactly for 1 of 31 u-rows: 4.26M of 532M triples, the trivial-PAut cell.
- The solver result was reproduced on about 10.6k triples from that cell plus 215 random triples. That is roughly 2×10^-5 of the space.
- The orbit-reduced enumeration for the high-symmetry classes (u = 0..29) was not independently recounted.

## 4. Literature

Status: **NEW** as far as I can tell.
- **Lower bound 12.** Winograd/de Groote, as in Thm 2.2 of Ballet et al., arXiv:1906.07456.
- **Upper bound 13.** It follows by applying Randriambololona, arXiv:1107.0336 Prop. 4.3(b): a t = −4 elliptic curve over F_5 with 10 rational points plus one degree-2 place gives 10 + 3 = 13 (also for μ^sym).
  - The paper never states "μ_5(6) ≤ 13". Its Example 4.5 concerns μ_5(4,2). The citation should say "by Prop. 4.3(b)", not "Ex. 4.5".
- **No table covers (q, n) = (5, 6).** Surveys tabulate q ∈ {2,3,4} only: 1906.07456 Tables 1–2, 2007.16082, and Cotardo–Zullo 2605.12295 Table 1.
- **No exhaustive-search paper covers F_5.** BDEZ 2012 and Covanov 1705.07728 cover char 2/3. Dumas–Lia–Sheekey 2602.09577 explicitly covers char 2 and 3.
- **[12,6,6]_5 classification.** Marcugini–Milani–Pambianco (ACCT 2000) classified some NMDS codes over GF(5). The "31 classes" figure could not be confirmed from the source (paywalled). Abatangelo–Larato 2008 report 6 elliptic [12,6] NMDS codes, which is consistent with being a subset of 31.

## 5. Overstated framing (should be fixed)

- **"Answering Open Problem 9.2 of Ballet et al. negatively at (5,6)" is wrong.**
  - OP 9.2 asks whether μ_q(n) = 2n forces q/2+1 < n <= (q+1+ε(q))/2.
  - μ_5(6) = 13 means the hypothesis fails at (5,6). It is *consistent* with the converse and answers nothing negatively.
  - At most it says "(5,6) is not a counterexample". A rank-12 algorithm would have been the counterexample.
- **The citation for the upper bound** should be Prop. 4.3(b) applied by the authors, not "Ex. 4.5" (see section 4).
- **"Independent" verifiers A, B and the Python verifier** were all written by the same agent swarm from the same design, with shared inputs (classes.json, the orbit scheme). They are implementation-diverse, not independent in the audit sense.
- **The [12,6,6]_5 classification (31 classes, 9 weight enumerators)** is probably a re-derivation. The prior ACCT 2000 classification exists, and its count could not be checked. It should not be advertised as new without seeing that paper.
- **The symmetric-rank corollary applies to commutative D**, where symmetric rank is defined. The claim "for every 6-dim division algebra" should say this.
- Minor: rhetoric such as "zero shared code" and "digit-for-digit" overstates what is independence of *method*.
