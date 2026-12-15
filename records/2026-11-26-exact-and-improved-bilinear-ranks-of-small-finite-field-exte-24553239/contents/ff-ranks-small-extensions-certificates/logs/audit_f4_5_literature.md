# Literature audit: is $\mu_4(5) = R_{\mathbb{F}_4}(\mathbb{F}_{4^5}) = 11$ new?

Audit date: 2026-11-25. Claim audited (from `f4-5-rank-lower-bound/REPORT.md` and `literature_notes.md`): "the bilinear (tensor) rank of multiplication in $\mathbb{F}_{4^5}$ over $\mathbb{F}_4$ was open in $[10,11]$; we prove it is 11", and "every 5-dimensional division algebra/semifield over $\mathbb{F}_4$ has rank $\ge 11$".

## Verdict

**The value looks new.** No source I checked settles $\mu_4(5)$ or $\mu^{\mathrm{sym}}_4(5)$, and none proves rank $\ge 11$ for 5-dimensional semifields over $\mathbb{F}_4$. The best published interval is $[10,11]$. None of the exhaustive-search papers covers any base field other than $\mathbb{F}_2$ or $\mathbb{F}_3$, and no general lower bound reaches 11 at $(q,n)=(4,5)$.

Two framing problems need fixing:

1. The project's evidence that the value is open leans on the Cotardo–Zullo 2026 table, and that table is out of date (details in §2).
2. "Answers Open Problem 9.2 negatively at (4,5)" has the direction backwards (details in §5).

## 1. Exhaustive-search papers: which $(q,n)$ each one settles

| Paper | Base fields searched | Field-extension results | Covers $q=4$? |
|---|---|---|---|
| Barbulescu–Detrey–Estibals–Zimmermann, "Finding Optimal Formulae for Bilinear Maps", WAIFI 2012, LNCS 7369, doi:10.1007/978-3-642-31662-3_12 (long version: HAL hal-00640165v2 / IACR ePrint 2012/110) | $\mathbb{F}_2$, $\mathbb{F}_3$ only | Table 3 ("small extensions of F2 and F3"). Exact values: $\mu_2(2)=3$, $\mu_2(3)=6$, $\mu_2(4)=9$, $\mu_3(2)=3$, $\mu_3(3)=6$, and $\mu_3(4)=9$ (no solution at $k=8$; a symmetric solution at 9). Lower or upper bounds only: $\mathbb{F}_{2^5}$ (no solution at $k=9$; symmetric 13), $\mathbb{F}_{2^6}$ (symmetric 15), $\mathbb{F}_{2^7}$ (symmetric search up to 15), $\mathbb{F}_{3^5}$ (121 symmetric formulae with 11 products, which improved the previous 12), $\mathbb{F}_{3^6}$ (symmetric search up to 12). Tables 1, 2 and 4 cover polynomial, short and circulant products over $\mathbb{F}_2$ and $\mathbb{F}_3$. | **No** |
| Covanov, "Improved method for finding optimal formulae for bilinear maps in a finite field", arXiv:**1705.07728** (v3, 7 Dec 2018); TCS 790 (2019) 41–65, doi:10.1016/j.tcs.2019.04.029 | $\mathbb{F}_2$ only (Tables 2–7 say "over K = F2") | No field extensions. It treats short products ($\ell=4,5$), circulant products mod $X^5-1$, and the matrix products (3,2,3) and (2,3,2). | **No** |
| Montgomery, "Five, six, and seven-term Karatsuba-like formulae", IEEE TC 54(3) (2005) 362–369 | $\mathbb{F}_2$ | 5-, 6- and 7-term polynomial products | No |
| Oseledets, "Optimal Karatsuba-like formulae for certain bilinear forms in GF(2)", LAA 429(8–9) (2008) 2052–2066 | $\mathbb{F}_2$ | Polynomial-type forms | No |
| Chudnovsky–Chudnovsky (1988) | none (interpolation method) | Upper bounds only; no exhaustive search | No |
| Dumas–Lia–Sheekey, arXiv:2602.09577 (ISSAC 2026 version doi:10.1145/3815436.3815471, retitled "...Tensor Rank and the Additive Complexity of Semifields") | $\mathbb{F}_2$, $\mathbb{F}_3$ | Table 1 ("known tensor ranks") lists $\mathbb{F}_{2^4}$, $\mathbb{F}_{3^4}$, $\mathbb{F}_{2^5}=13$, $\mathbb{F}_{3^5}=11$ (its Thm 6), $\mathbb{F}_{2^6}=15$, $\mathbb{F}_{3^6}\in[12,15]$ and $\mathbb{F}_{2^7}\in[18,22]$. It has no $\mathbb{F}_4$ entry. The ISSAC abstract (from OpenAlex) also names only characteristics 2 and 3 over prime fields. | No |
| Wang, arXiv:2603.07280 (v1–v11, last version 29 Aug 2026) | $\mathbb{F}_2$, $\mathbb{F}_3$ | Matrix and polynomial families only. It lists multiplication in $\mathbb{F}_{q^n}$ as "a natural next family", so it has not done it. | No |
| Chen–Kauers, flip graphs for polynomial multiplication, arXiv:2502.06264 | $\mathbb{F}_2$ (GF(4) appears only inside a CRT factorisation) | Polynomial products | No |
| Lavrauw–Sheekey, arXiv:2102.01997; LAA 643 (2022) 99–124 | $\mathbb{F}_2$, $\mathbb{F}_3$ | Semifields of order 16 and 81 | No |

**Conclusion for §1:** no exhaustive-search paper treats $q=4$ at all, so none settles $(4,5)$.

General lower bounds also stop at 10 for $(4,5)$:

- de Groote / Winograd (survey Thm 2.2): $\mu_4(5)\ge 2n=10$.
- Brockett–Dobkin / Griesmer: $n_4(5,5)=10$.
- Alexeev–Forbes–Tsimerman (arXiv:1102.0072, App. D, Lemma D.1 and Cor. D.2) apply to any nonsingular tensor, which includes semifields. Their bound is $\max_k \big(n-k+\tfrac{q^k-1}{q^k-q^{k-1}}n\big)$. At $q=4$, $n=5$ the best choice is $k=2$, giving $9.25$, so rank $\ge 10$. I computed this value myself.
- Kaminski–Bshouty, JACM 36 (1989): the exact formula $3n+1-\lfloor q/2\rfloor$ applies to polynomial multiplication, not to $\mathbb{F}_{q^n}$. Their bound for $\mathbb{F}_{q^n}$ is asymptotic only.

## 2. Cotardo–Zullo Table 1 and the survey (checked against the primary text)

**Cotardo–Zullo, arXiv:2605.12295v1 (12 May 2026), p. 7, Table 1, "Known values and intervals for μ_q^sym(m)".**
- The $q=4$ row reads `3 | 5 | 8 | 10 – 11 | 12 – 14 | 14 – 17 | 16 – 20 | 18 – 23 | 20 – 27` for $m=2..10$. So $m=5$ is indeed "10–11", as the project's notes say.
- Section 4 treats only $m\in\{2,3,4\}$.
- **Caveat:** the authors say the table combines "Kruskal's bound with Theorems 2.2 and 2.4, Remark 2.3, [2, Table 1]" with "[2, Table 2]", where [2] is the survey. It does not cite BDEZ, Covanov or Dumas–Lia–Sheekey, and it is stale for values already settled:
  - $q=3,m=4$ is shown as "8–9", but BDEZ 2012 gives $\mu_3(4)=\mu_3^{sym}(4)=9$.
  - $q=2,m=5$ is shown as "10–13", but Dumas–Lia–Sheekey Table 1 gives $\mathbb{F}_{2^5}$ rank 13.
  - $q=3,m=5$ is shown as "10–11", but Dumas–Lia–Sheekey Thm 6 gives rank 11 (Feb 2026).

  So this table on its own does not show that $(4,5)$ is open. The $(4,5)$ entry still holds up, because none of the computational literature covers $q=4$ (§1).

**Survey: Ballet et al., arXiv:1906.07456v2 (8 Sep 2020).**
- Table 1 (p. 37), "Exact bilinear complexities", lists only $(2,4)=9$ and $(2,6)=15$.
- Table 2 (p. 39), "Best known bounds on complexities for small fields", has the $\mu^{sym}_4$ row `3 6 8 11 14 17 20 23 27 30 33 37 39 45 45 53 51` for $n=2..18$. So $\mu_4^{sym}(5)\le 11$. The row is taken from Cenk–Özbudak 2010, Table 1.
- Open problems 9.2 (p. 37), short quote: "suppose that µq(n) = 2n, are the inequalities (39) true?" Here (39) is $\tfrac12 q+1<n\le\tfrac12(q+1+\epsilon(q))$.
- The survey also overlooks BDEZ's $\mu_3(4)=9$.

**Ballet–Bonnecaze–Pacifico, arXiv:2007.16082v2:** Table 3 (p. 19) has the $q=4$ row `3 5+ 8 11 14 ...`, so the value 11 at $n=5$ is confirmed. Table 4 shows no derivative-evaluation improvement for $q=4$.

The project's description of the notation trap, $\mu^{sym}_4(1,5)\le10$ being about $\mathbb{F}_4[t]/(t^5)$, matches the survey. I did not re-derive it.

## 3. 2020–2026 work on tensor rank of semifields, MRD codes and rank-metric codes over $\mathbb{F}_4$ of order $4^5$

None of the following gives a rank for any 5-dimensional semifield over $\mathbb{F}_4$:

- Lavrauw–Sheekey 2022: orders 16 and 81.
- Dumas–Lia–Sheekey 2026: $\mathbb{F}_2$ and $\mathbb{F}_3$.
- Bonini–Byrne–Cotardo, arXiv:2605.21784: constructions of small-tensor-rank codes.
- Cotardo–Zullo 2026: $m\le4$.
- Gilchrist–Lia–Paul–Sheekey, arXiv:2605.23681: rank-two semifields of order 256.
- Lia–Sheekey, "The cyclic model for threefold tensors over a finite field", JCTA 2026, doi:10.1016/j.jcta.2026.106235: geometry of tensors, no tensor-rank values.
- Nagy–Zhou, arXiv:2609.32651: new semifields of order $q^5$ for $q\equiv1 \pmod 3$, including $q=4$. Its abstract does not mention tensor rank.
- Byrne–Neri–Ravagnani–Sheekey 2019: a framework, not this case.

The web and OpenAlex searches (terms: "tensor rank semifields", F_{4^5}, GF(1024), μ4(5)) turned up nothing that settles $(4,5)$.

## 4. Citation and metadata check (reference-lookup tool, OpenAlex, arXiv)

All of the following were **verified**, with authors, titles and IDs matching: 1906.07456, 2007.16082, 2605.12295, 2602.09577, 2609.32651, 2102.01997, 1705.07728, 1107.0336, 1601.00126, 2410.12383, 2605.21784, 2606.18371, 2502.13531, 2610.03272, Cenk–Özbudak (J. Complexity 26(2):172–186, doi:10.1016/j.jco.2009.11.002), BDEZ (doi:10.1007/978-3-642-31662-3_12), Montgomery 2005, and Oseledets 2008.

Errors and nits:

1. **Wrong arXiv ID in the audit brief:** Covanov is **arXiv:1705.07728**. 1705.07726 is an unrelated spin-torque oscillator paper (Chęciński et al.). The project's own notes already use the correct ID, 1705.07728v3.
2. **Survey journal pages:** the notes give "Uspekhi Mat. Nauk / Russian Math. Surveys 76(1):31–94". Pages 31–94 are the Russian edition, Uspekhi 76:1(457). The English edition is **Russian Math. Surveys 76(1) (2021) 29–89**, doi:10.1070/RM9928. Cite them separately.
3. **Covanov title:** the TCS version says "formulas" and the arXiv version says "formulae". This is cosmetic.
4. **Cenk–Özbudak date:** online in 2009, in the 2010 volume. "2010" is fine.
5. **Missing citations the paper should add:** BDEZ 2012 and Covanov 2019, the standard exact-search references. Cite them to show that $q=4$ was never searched, and credit BDEZ for $\mu_3(4)=9$ and $\mu^{sym}_3(5)\le 11$.

   The report's line that Covanov "does not treat $\mathbb{F}_{4^5}$" is correct, but it understates the point: Covanov treats no field extensions at all.
6. **Cotardo–Zullo Table 1:** cite it as "the most recent published table", not as proof that the value was open, because its $q=2$ and $q=3$ entries are out of date (§2).

## 5. Is "answers Open Problem 9.2 negatively at (4,5)" accurate?

**No, the direction is wrong.**

Open Problem 9.2 asks whether $\mu_q(n)=2n$ forces (39). At $q=4$, (39) means $3<n\le4.5$, and $n=5$ lies outside it. A *negative* answer at $(4,5)$ would need $\mu_4(5)=10$.

Proving $\mu_4(5)=11$ shows that $(4,5)$ is **not** a counterexample. It agrees with the converse at its smallest $q=4$ test case and does not settle the general question.

Suggested wording: "settles the first open quaternary instance of Open Problem 9.2: $\mu_4(5)=11\neq 2n$, consistent with the converse of Theorem 9.1."

Side observation, from my own reasoning and not checked against a source that states it: as the survey literally states it, the converse already appears to fail at $(q,n)=(2,3)$. There $\mu_2(3)=6=2n$ (BDEZ Table 3, $\mathbb{F}_{2^3}$, $k=6$), but (39) for $q=2$ reads $2<n\le 2$, which no $n$ satisfies. If that holds, the paper should not say that $(4,5)$ answers the open problem in either direction. It should only say that the $(4,5)$ instance is resolved.

Also note: $\mu_4(5)=11$ together with $\mu_4^{sym}(5)\le 11$ gives $\mu_4^{sym}(5)=11$, so Cotardo–Zullo's interval closes as well.

## Sources consulted

arXiv PDFs or HTML for 1906.07456v2, 2007.16082v2, 2605.12295v1, 2602.09577v1, 1705.07728v3, 2603.07280 (abstract page plus v11 text), 2502.06264, 1102.0072. HAL hal-00640165v2 (BDEZ full text). OpenAlex records for the ISSAC 2026 and JCTA 2026 papers and for Kaminski–Bshouty JACM 1989.
