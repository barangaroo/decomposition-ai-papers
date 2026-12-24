# Search for earlier publications of R(C4,K_{1,101}) = 112 (23 Dec 2026)

Two independent searches (direct statements; implied by print) and a third reader who tried to refute "no source found".

**Result: no source found.** It is not a proof of priority. Fair wording: "new value by a known method; we found no earlier source".

**Must be credited:** Z. Waddle (github.com/zach7036/ramsey-c4-stars-102-103, 7 Aug 2026) published the same method, an integer program that deletes vertices from ER_11, with 21 and 20 deletions for n = 102 and 103. Ours is the next case, 22 deletions. The upper bound is Parsons 1975.

## Third reader

I could not refute the novelty. No source I opened states R(C4,K_{1,101}) = 112, the lower bound 112, or a C4-free graph on 111 vertices with minimum degree >= 10. None of the printed or claimed values implies it. This is a search result up to 23 Dec 2026, not a proof of priority. Below, f(n) = R(C4,K_{1,n}).

THE CLAIM ITSELF
- I ran check.py on the witness: 111 vertices, 579 edges, minimum degree 10, at most 1 common neighbour per pair, PASS.
- The upper half is Parsons' f(l^2+1) <= l^2+l+2 at l=10. The README's direct proof also holds on my reading.

IMPLICATIONS RECHECKED
1. Zhang-Chen-Cheng, Finite Fields Appl. 2017, was the main gap because both searches had it second-hand. I found a public clause-by-clause transcription made from the publisher's page images.
   - Theorem 6 would give exactly f(101)=112 at q=11, t=1, but it says "even prime power". Its proof uses the fact that, for even q, the q low-degree vertices form one neighbourhood.
   - Theorem 7 (odd q) needs even t <= 2*ceil(q/4) = 6 at q=11, so it gives only n=108, 106, 104. n=101 would need t=9.
   - A search summary gave the odd range as "t=2,4,...,2q-4". The transcription contradicts this. Even that range has only even t, so it would still miss t=9.
2. f(q^2-t) families: n=101 needs t=20 at q=11, far outside the range. My loop over prime powers below 40 found no instance inside any printed range.
3. Chen's f(n-1) >= f(n)-2: f(102)=113 gives only f(101) >= 111, f(103)=114 gives 110, and f(104)=115 gives 109.
4. Boza Theorem 6 with a=101 reaches 112 only at b=11, which needs f(112) >= 124. I found that nowhere.
5. Book numbers, a route neither search checked: the relation g(n) <= f(f(n)), with g(n)=R(C4,B_n), would need g(n) >= 112 for some n with f(n) <= 101, so about n=90. The reverse relation at n=100 only returns g(90) >= f(100), and Li et al.'s exact values at q=11 have n >= 98. No help.
6. Wheels and trees: R(C4,W_n)=f(n) for n>=6 in the survey's indexing, and a tree of maximum degree 101 on 102 to 111 vertices has the same Ramsey number. So the claim also has wheel and tree forms. I found no source for those either.
7. Published neighbour graphs: I rebuilt Waddle's 112- and 113-vertex graphs. No single vertex and no pair can be deleted from either while keeping minimum degree 10. The lnv-louis 112-vertex graph is 10-regular, so it loses degree 10 at once.
8. JuliBD's public deletion scripts include q=11. I reimplemented two of the recipes. The hybrid one stops at 113 vertices with degree 10. The partial-line one gives only degree 9 at 111 vertices.

HOW CLOSE PRIOR ART IS
- The method is public. Waddle's repository has the same integer program on ER(11) with 21 and 20 deletions; its script accepts only those two values. The claim is the next case, 22.
- JuliBD's degree-10 search covers orders 100, 104, 105, 108, 110 and 112, and skips 111.
- The value is the expected one: Zhang-Chen-Cheng asked whether f(n) is always n+ceil(sqrt n) or one more.
- Fair wording: "new value by a known method, not found in print".

CORRECTIONS TO THE EARLIER SEARCHES
- `gh search code` returned nothing in this session even for a control phrase that is in a public repository, so its zero results mean nothing. I repeated the searches through the GitHub search API, which returned results on broad queries. The queries for K_{1,101} with C_4 and for 111 vertices with C4-free or C_4 gave 0. The control "K_{1,102}" with C_4 also gave 0 although Waddle's repository exists, so GitHub's index is incomplete and this is weak evidence.
- README fix: the Zhang-Chen-Cheng 2017 entry under "Not read" can now cite the public transcription. The original is still unread by me.

## Sources

- **Zhang, Chen, Cheng, Some values of Ramsey numbers for C4 versus stars, Finite Fields Appl. 45 (2017), Theorem 6, as transcribed from the publisher's page images in the plasma-ai/erdos library** (paper online 2016-12-23; transcription updated 2026-10-08), https://github.com/plasma-ai/erdos/blob/HEAD/library/ramsey_theory/zhang_2017_some_values_ramsey_numbers_c_4_versus_stars/theorem_6.md
  - Quote: Let $q\ge4$ be an even prime power and $t=1,0,-2$. Then R(C_4,K_{1,(q-1)^2+t})=(q-1)^2+q+t.
  - Bearing: Strongest near miss. q=11, t=1 would read 101 -> 112, but 11 is odd. The transcription's proof pointer says the deletion uses 'for even $q$ its $q$ vertices of degree $q-1$ are $N((1,1))$', so the proof as described does not carry over to q=11. Display layout of the formula flattened.
- **Same paper, Theorem 7, same transcription** (paper online 2016-12-23; transcription updated 2026-10-07), https://github.com/plasma-ai/erdos/blob/HEAD/library/ramsey_theory/zhang_2017_some_values_ramsey_numbers_c_4_versus_stars/theorem_7.md
  - Quote: Let $q\ge5$ be an odd prime power, $t=2,4,\ldots,2\lceil\frac q4\rceil$. Then R\bigl(C_4,K_{1,q(q-1)-t}\bigr)=q^2-t.
  - Bearing: At q=11 this gives only f(108)=119, f(106)=117, f(104)=115. The claim fits the formula only at t=9, which is odd and above the limit 6. Settles the garbled range '2q-4' that a search summary showed.
- **Same paper, question on printed p. 76, same transcription** (2017), https://github.com/plasma-ai/erdos/blob/HEAD/library/ramsey_theory/zhang_2017_some_values_ramsey_numbers_c_4_versus_stars/question_p76.md
  - Quote: Our question is whether $R(C_4,K_{1,n})=n+\lfloor\sqrt{n-1}\rfloor+1$ or $n+\lfloor\sqrt{n-1}\rfloor+2$ for all $n\ge2$.
  - Bearing: A yes would give f(101) >= 112 and, with Parsons, equality. The transcription says the paper poses the question and does not answer it. So the value is expected, not known.
- **Chen, Zhang, Zhang, Star-quadrilateral Ramsey Number and Beyond, Adv. Math. (China) 54(2), Theorem 2.1 (quoting Parsons)** (2025), https://doi.org/10.11845/sxjz.2024006a
  - Quote: R(C4, K1,n) ≤ n + ⌈√n⌉ + 1 for all n ≥ 2, and if n = ℓ^2 + 1 and ℓ ≥ 1, then R(C4, K1,n) ≤ n + ⌈√n⌉.
  - Bearing: Upper half of the claim: l=10 gives 112. The survey's matching lower bound (Theorem 2.2) needs a prime power, and 10 is not one. Read from a local text copy; formula layout normalised.
- **Z. Waddle, zach7036/ramsey-c4-stars-102-103, STUDY.md section 6.2** (2026-08-07), https://github.com/zach7036/ramsey-c4-stars-102-103/blob/main/STUDY.md
  - Quote: with `r=21` for a 112-vertex graph and `r=20` for a 113-vertex graph.
  - Bearing: Closest prior art for the method: the same deletion program on ER(11), one step short of the claim's 22 deletions. No statement about n=101. Rebuilt here: neither graph allows deleting one vertex or a pair while keeping minimum degree 10.
- **Z. Waddle, same repository, STUDY.md** (2026-08-07), https://github.com/zach7036/ramsey-c4-stars-102-103/blob/main/STUDY.md
  - Quote: Chen's adjacent-value inequality therefore gives the lower bounds `f(103)>=113` and `f(102)>=111`.
  - Bearing: The same inequality applied to the claimed f(102)=113 gives only f(101) >= 111, one short of the claim.
- **JuliBD/erdos-552-rc4-s98, sweep_d10.py (commit 7110bd6)** (2026-12-21), https://github.com/JuliBD/erdos-552-rc4-s98/blob/main/sweep_d10.py
  - Quote: Search for degree-10 cyclic lifts at selected orders from 100 to 112.
  - Bearing: A public search for exactly this kind of graph. Its job list covers N=112, 110, 108, 105, 104, 100, not 111. The repository's graph files at degree 10 are for N=108 and N=112 only.
- **JuliBD/erdos-552-rc4-s98, OPEN_DIRECTIONS.md (commit 7110bd6)** (2026-12-21), https://github.com/JuliBD/erdos-552-rc4-s98/blob/main/OPEN_DIRECTIONS.md
  - Quote: $n = 100$: $109 \le f(100) \le 111$ (a 110-vertex graph with $\delta \ge 10$ settles $f(100) = 111$).
  - Bearing: Lists n=99, 100 and 102 as nearby targets and says nothing about 101. Its f(98)=109 gives only f(101) >= 109 by monotonicity.
- **lnv-louis/math, programs/erdos552/values/STAR_VALUES.md (commit be40ef4)** (2026-12-22), https://github.com/lnv-louis/math/blob/main/programs/erdos552/values/STAR_VALUES.md
  - Quote: **n = 102:** [witness112.edges](witness112.edges) is a 10-regular C4-free graph on 112 vertices, so f(102) ≥ 113.
  - Bearing: I read the edge file: 112 vertices, 560 edges, all degrees 10. Deleting any vertex drops its neighbours to degree 9, so it gives no 111-vertex graph.
- **L. Boza, arXiv:2409.12770v2, Theorem 6** (v2 June 2026), https://arxiv.org/abs/2409.12770v2
  - Quote: Theorem 6 f (a) ≥ a + b or f (a + b) ≤ a + 2b.
  - Bearing: Reaches 112 at a=101 only with b=11, which needs f(112) >= 124; found nowhere. A number search of the v2 text found no statement about n=101; the hits near that size are table values f(n), not n.
- **Radziszowski, Small Ramsey Numbers, DS1 revision 18, section 3.3.2(d)** (2026-04-24), https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1
  - Quote: The values of f (n) are known for all n ≤ 38, see Table IVa and Section 3.3.1.
  - Bearing: Table IVa stops at n=41. Sections 3.3.1 and 3.3.2 give only the prime-power formulas and references for larger n; nothing on n=101.
- **Radziszowski, DS1 revision 18, section 4.5(b)** (2026-04-24), https://www.combinatorics.org/ojs/index.php/eljc/article/view/DS1
  - Quote: R (C 4, Tn ) = max{4, n + 1, R (C 4, K 1, ∆ )} for n -vertex trees Tn with maximum degree ∆
  - Bearing: The claim is equivalent to a tree statement: any tree of maximum degree 101 on 102 to 111 vertices has the same Ramsey number. Searches should cover this form too. No tree source with this value was found.
- **On Quadrilateral-Book Ramsey Numbers, Zenodo 22086492 (abstract)** (2026-08-24), https://zenodo.org/records/22086492
  - Quote: we obtain g(n)≤f(f(n)). We establish the complementary relation g(2n−f(n)+1)≥f(n)
  - Bearing: New route checked here. It would imply the claim only if g(n) >= 112 were known for some n with f(n) <= 101. The abstract says its numerical bounds stop at n <= 72, so it does not.
- **elder-plinius/V3R1T4S, c4-versus-star-ramsey-open-values.md** (open as of 2026-10-30), https://github.com/elder-plinius/V3R1T4S/blob/HEAD/known-unknowns/record-tables/c4-versus-star-ramsey-open-values.md
  - Quote: so the open n <= 82 are 39, 42, 44, 46, 51-54, 56, 69, 71 and 72.
  - Bearing: A public target list for this problem that neither earlier search named. It stops at n=82 and says nothing about n=101.
- **aiXiv problem page for Erdos 552** (accessed 2026-12-23), https://aixiv.online/problems/erdos-552
  - Quote: Erdős Problem 552: R(C₄,K₁,ₙ) ≤ n+d for n=(d−1)²+2
  - Bearing: 13 entries, newest 3 Dec 2026; none concerns n=101 or q=11. For d=11 this family is n=102, not 101, and the entry requires d >= 14. Read through a page summariser, so the title is as it reported it.

## Not read

- Zhang-Chen-Cheng 2017, both papers, in the original: ScienceDirect, Semantic Scholar and PolyU pages returned 403. The Finite Fields paper was read only through the plasma-ai transcription; the Discrete Math. paper only through the 2025 survey
- Parsons 1975 and 1976, Chen 1997, Burr et al. 1989, Wu et al. 2015: originals not opened in this pass
- erdosproblems.com forum thread 552: returned 403. The main pages for 552 and 85 were not re-fetched; I rely on the two earlier searches there
- GitHub search coverage: `gh search code` returned nothing even on a control query, and the API index missed the known Waddle repository for "K_{1,102}", so unindexed repositories may exist
- GitHub contents API was refused (403) for repositories not attached to this session, including plasma-ai/erdos and elder-plinius/V3R1T4S. Their public files, and those of about a dozen other repositories, were read over public raw links instead. The commit date of the elder-plinius file could not be checked
- tharunekam/math-work: only checked that its HEAD is unchanged (9a25e0b); the theorem quoted by the first search was not reopened here
- derekblair/math-proofs, AlexxRussell, kei825, BhavJain07, rjwalters, techno-optimist, ghywel: selected files searched by number only, not read in full; rjwalters/lean-genius issue 43623 not opened
- Kawane (Zenodo 24944411/24994501), Jain (24956156), Walters (23519149), Yi Yu records: only record descriptions read in this pass, not the PDFs or archives
- hexagonmath.org 2611.00091v1 and Zenodo 22086492: text searched for relevant numbers and theorem statements only
- erdosproblemaday.com, erdosproblems.ai, aiXiv and sinapsi pages: read through a page summariser, not as raw text
- No solver was run. The 123-vertex, minimum-degree-11 case and deletions from the 120-vertex affine graph remain unchecked, as in the second search. The README's statement that SAT found the witness in seconds was not re-tested
- Symmetric configuration tables (for example Davydov et al.) for 111_10: not opened. A configuration alone would not imply the claim; it would also need a polarity with no absolute points
- Private repositories, unindexed material and anything posted after 23 Dec 2026
