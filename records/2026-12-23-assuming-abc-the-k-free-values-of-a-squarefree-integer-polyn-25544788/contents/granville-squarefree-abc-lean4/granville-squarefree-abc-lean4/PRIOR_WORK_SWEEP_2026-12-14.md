# Prior-Work Search Log: `granville-squarefree-abc-lean4`

**Date:** 2026-12-14  
**Scope searched:** Lean 4 formalizations of exact asymptotic density of squarefree and $k$-free ($k \ge 2$) polynomial values $\lim_{N \to \infty} \frac{1}{N}\#\{1 \le n \le N : f(n)\text{ is }k\text{-free}\} = \prod_p (1 - \rho_f(p^k)/p^k)$ and the exact infinitude equivalence for arbitrary squarefree univariate polynomials $f \in \mathbb{Z}[X]$ conditional on the classical integer $abc$ conjecture (following Andrew Granville, *IMRN* 1998, no. 19, 991--1009, doi:10.1155/S1073792898000592, and Granville's method for $k \ge 2$).

---

## Summary (2026-12-14)

No prior Lean 4 formalization of the conditional exact Euler-product density theorem or exact infinitude equivalence for squarefree and $k$-free values of arbitrary squarefree univariate polynomials $f \in \mathbb{Z}[X]$ was found across arXiv, Semantic Scholar citers of Granville (1998), DataCite/Zenodo, GitHub (including `google-deepmind/formal-conjectures` open and closed pull requests and Belyi-in-Lean repositories), `openai/math` (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`), and web searches on 2026-12-14; this is not a claim of priority.

Related Lean 4 works found, audited, and explicitly distinguished in the paper:

1. **OpenAI (`github.com/openai/math`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`):**
   - `lean/ComparatorChallenges/PowerFreeValues.lean` (`OAI.QuarticPowerFree.allDegrees`, solution module `OAI.NumberTheory.PowerFree.Main`, preprint dated September 24, 2026, documented in `lean/docs/020.md`): proves unconditional positive-density $k$-free values for **irreducible** $f \in \mathbb{Z}[X]$ of degree $d \ge 4$ at the specific exponent **$k = d - 2$** (squarefree $k = 2$ only for quartics $d = 4$, cubefree $k = 3$ for quintics $d = 5$, etc.). Does not cover squarefree ($k = 2$) values for degree $d \ge 5$, general $k \ge 2$ independent of $d$, or reducible squarefree polynomials.
   - `lean/ComparatorChallenges/ClassicalABC.lean` (`OAI.NumberTheory.ABC.abc`, solution module `OAI.NumberTheory.ABC.Main`, preprint *The abc conjecture* dated December 11, 2026, released December 12, 2026, documented in `lean/docs/383.md`): states and formalizes the classical integer $abc$ conjecture (not human peer reviewed). Note that *The abc conjecture* (`preprints/The-abc-conjecture-December-11-2026/build/main.tex`, Theorem 2, label `thm:binary`, lines 188--197, "Moving binary forms") states a height-versus-truncated-counting inequality for squarefree binary forms $F$ of degree $r \ge 3$ over number fields, which appears to cover our intermediate radical lower bound (Theorem 2) relative to OpenAI's $abc$ proof (not verified in Lean against our Theorem 2); accordingly, our paper presents Theorem 2 as a self-contained re-formalization of a known intermediate step.
2. **Sigurd Høystad (`github.com/saasom/effective-granville-ridout-roth` and `github.com/saasom/effective-granville-non-squarefree`, December 2026):**
   - Formalizes effective Granville--Langevin radical lower bounds $(r - 2 - \varepsilon)H < N + C$, exact $\liminf$, and Ridout/Roth inequalities for binary forms. Applied to the homogenized binary form $y F(x, y)$, this binary-form bound appears to imply our intermediate Theorem 2 (`granville_radical_lower_bound`), which our paper discloses explicitly. Høystad's repositories do not formalize the polynomial squarefree/$k$-free value density theorem, Hensel local root count $\rho_f(p^k)$, Euler product convergence, or exact infinitude equivalence.
3. **`github.com/lana-agents/belyi` (repository created July 2026):**
   - Verified directly via GitHub REST API (`git/trees/main?recursive=1` listing and README inspected; on 2026-12-23 the README title "Belyi's theorem in Lean 4" and the creation date 2026-07-20 were rechecked for the bibliography entry). Formalizes the full scheme-theoretic Belyi's theorem (`Belyi.belyi_iff`, smooth projective geometrically connected curves over $\mathbb{C}$ definable over $\overline{\mathbb{Q}}$ iff admitting a finite morphism to $\mathbb{P}^1$ unramified outside $\{0, 1, \infty\}$) on top of Mathlib and `lana-agents/oka` (Riemann existence theorem). **Correction (2026-12-23):** the 2026-12-14 entry called this repository distinct from our polynomial Belyi lemma, which is wrong. Its `Belyi/Polynomial/ReductionCombined.lean` (line 39 at commit `8f87414de69a`; the file dates from 2026-07-22) proves `exists_aeval_mem_and_critVal_mem_zeroOne`: for every finite set $S$ in a field $K$ algebraic over $\mathbb{Q}$, a nonconstant $g \in \mathbb{Q}[X]$ with $g(S) \subseteq \{0,1\}$ and all critical values in $K$ in $\{0,1\}$. For $K = \overline{\mathbb{Q}}$ this is the existence part of our Theorem 1 (`exists_belyi_poly`); `Belyi/Polynomial/ReductionZeroOne.lean` line 206 (`exists_eval_mem_and_critVal_mem`) is the rational-to-$\{0,1\}$ step. The repository's polynomial files do not contain the radical decomposition (`belyi_radical_decomp`), and the repository does not formalize Granville's density theorem.
4. **Mark Vladimir Prizmic (`doi:10.5281/zenodo.24985078`, `doi:10.5281/zenodo.25135074`, and `github.com/markprizmic1-source/*`, December 8--14, 2026):**
   - Formalizes consequences of $abc$ and ERH for Fermat--Catalan, Pillai, weak Hall, Brocard, non-Wieferich primes, Artin's primitive root conjecture, and Erdős Problems #137, #367, #373, #935, and #977 (in the Zenodo records) plus #364, #366, #393, and #824 (in GitHub repositories). Does not formalize Granville's polynomial squarefree/$k$-free value density theorem.
5. **`google-deepmind/formal-conjectures` PR #9921 (`StevenHrovat/formal-conjectures`, open on 2026-12-14):**
   - Verified directly via GitHub API commits endpoint: initial commit `85c5dc9` (December 9, 2026) added `FormalConjectures/Wikipedia/ABCConsequences.lean` containing a `sorry`-stubbed weaker positive-density corollary `abc_implies_squarefree_values` for $f(n)/B'$ (credited to Granville 1998, Theorem 1); commit `f3819d1` (December 11, 2026) deleted `ABCConsequences.lean`, leaving only `ErdosProblems/398.lean` (Brocard) and `Wikipedia/FermatCatalanConjecture.lean`, with no Lean proof of Granville's theorem.
6. **Mayank Pandey (`arXiv:2608.06682`, 2026) and Axiom Math digit walks (not cited in paper):**
   - Formalize squarefree integer counts in short intervals (for $f(n) = n$) and squarefree digit walks in Lean 4; distinct from general polynomial values $f(n)$ conditional on $abc$ (noted in sweep only, not cited in the manuscript).

---

## Channels and Queries Executed (2026-12-14)

### 1. arXiv Searches (2026-12-14)
- Automated `export.arxiv.org` API queries initially returned 0 hits for `"Granville squarefree polynomial abc Lean 4"`, `"ABC allows us to count squarefrees Lean"`, and `"squarefree values of polynomials density abc"`; a later API re-query hit HTTP 429 / read timeout.
- Supplemented via `site:arxiv.org` web searches on 2026-12-14:
  - `site:arxiv.org "Belyi" ("Lean 4" OR "Lean4" OR "Mathlib")` -> 0 hits.
  - `site:arxiv.org "Granville" "squarefree" ("Lean" OR "formalization" OR "formalized")` -> Pandey (`arXiv:2608.06682`, not cited in paper) and Axiom Math squarefree digit walks (not cited in paper); 0 Lean formalizations of Granville's polynomial squarefree/$k$-free density theorem.

### 2. Citers of Granville (1998) — OpenAlex and Semantic Scholar (2026-12-14)
- **OpenAlex:** Single-work lookup for `https://doi.org/10.1155/S1073792898000592` succeeded (`W50404213`, `cited_by_count = 82`), while filter/search endpoints (`cites:W50404213`) returned HTTP 429 (rate-limited).
- **Semantic Scholar Graph API (HTTP 200, paginated to completion):** Queried `DOI:10.1155/S1073792898000592/citations` across all pages (`offset = 0`: 100 works, `offset = 100`: 62 works, `next = None`; **162 total citing works**, including 32 from 2023--2026 on page 1 and 0 additional 2023--2026 works on page 2, up to `arXiv:2612.15853`). Audited all 162 titles for `lean`, `formal`, `mathlib`, `coq`, `isabelle`, and `rocq`: **0 formalization hits**.

### 3. Direct DataCite / Zenodo API Checks (2026-12-14)
- Inspected `10.5281/zenodo.24985078` (Prizmic, 2026-12-08) and `10.5281/zenodo.25135074` (Prizmic, 2026-12-12/13): confirmed exact theorem list contains no Granville (1998) polynomial squarefree/$k$-free density theorem.
- Searched DataCite (`client-id=cern.zenodo`, sorted by `-created`):
  - `"Granville squarefree"` -> 3 hits (none Lean 4 formalizations of Granville 1998).
  - `"squarefree polynomial Lean"` -> 57 hits (none Granville 1998).
  - `"squarefree density abc"` -> 13 hits (none general Granville 1998 from $abc$).
  - `"Granville 1998 Lean"` -> 2 hits (Erdős #52 and #137).
  - `"abc conjecture Lean 2026"` -> 137 hits (none Granville 1998).

### 4. Direct GitHub REST API and Code-Level Web Searches (2026-12-14)
- **GitHub code-search API note:** Unauthenticated `api.github.com/search/code?q=Belyi+extension:lean` returns HTTP 401 (Unauthorized), and the local `gh` CLI token was expired/untrusted by macOS x509. Code-level coverage was therefore obtained by combining GitHub REST API repository/tree/PR queries (HTTP 200 via Python 3.12 / OpenSSL 3.5.6) with web-indexed `site:github.com` code searches:
  - `api.github.com/search/repositories`:
    - `Belyi language:Lean` -> 1 hit: `lana-agents/belyi` (inspected README and the full `git/trees/main?recursive=1` listing).
    - `belyi polynomial Lean` -> 0 hits.
    - `granville squarefree Lean` -> 1 hit: `saasom/effective-granville-non-squarefree` (2026-12-13, binary forms).
  - Web-indexed GitHub code searches (`site:github.com "belyi" "lean" "theorem"`, `site:github.com "Belyi" ".lean" "Polynomial"`, `site:github.com "granville" "squarefree" "lean"`):
    - Identified `lana-agents/belyi`, `TauCetiProject/TauCetiRoadmap` (`BelyiMaps` inverse Galois / dessins d'enfants roadmap), and `FormalConjectures/ErdosProblems/{11,1095}.lean` (distinct Erdős problems on squarefree integers and binomial coefficients). Found 0 Lean formalizations of Granville's polynomial squarefree/$k$-free density theorem.
  - Earlier repo sweeps also inspected `saasom/effective-granville-ridout-roth`, all 15 recent repos of `saasom`, and all 15 recent repos of `markprizmic1-source`.
- `google-deepmind/formal-conjectures` PR #9921 audited directly via `api.github.com/repos/google-deepmind/formal-conjectures/pulls/9921/commits` and per-commit diffs (`85c5dc9` and `f3819d1`): confirmed `abc_implies_squarefree_values` was a `sorry`-stubbed positive-density corollary in `ABCConsequences.lean` added Dec 9 and deleted Dec 11.

### 5. Direct Inspection of `openai/math` (commit `0a7d702ba75db81ba09de7600adeefcd637588c1`)
- Inspected `lean/ComparatorChallenges/ClassicalABC.lean`, `lean/ComparatorChallenges/PowerFreeValues.lean`, `lean/docs/020.md`, `lean/docs/383.md`, and `preprints/The-abc-conjecture-December-11-2026/build/main.tex` (Theorem 2, label `thm:binary`, lines 188--197, and lines 342--352).

- **Missed on 2026-12-14, added 2026-12-23:** `lean/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean` (line 268, theorem `exists_belyi`, at this commit): for every finite set $S$ of algebraic numbers there are $R, E \in \mathbb{Q}[X]$ with $\deg R > 0$, $\deg E = \deg R + 1$, $R(R-1) = R'E$, $R(R-1) \mid E^{2\deg R}$ and $E$ vanishing on $S$. This is the content of our Theorem 1 (their $R$ = our Belyi polynomial $P$, their $E$ = our radical $R$); our Theorem 1 is therefore a re-formalization, credited in the paper, README and description.

### 6. Web and Bibliographic Verification (2026-12-14)
- Confirmed DOIs and publication metadata via CrossRef / DataCite for all 10 cited references: Belyi (1979/1980, `10.1070/IM1980v014n02ABEH001096`), Erdős (1953, `10.1112/jlms/s1-28.4.416`), Hooley (1967, `10.1112/S002557930000797X`), Elkies (1991, `10.1155/S1073792891000144`), Langevin (1993, `10.3406/cras.1993.57389`), Granville (1998, `10.1155/S1073792898000592`), Poonen (2003, `10.1215/S0012-7094-03-11826-8`), Browning (2011, `10.1007/s00013-011-0224-7`), and Prizmic (2026, `10.5281/zenodo.24985078`, `10.5281/zenodo.25135074`).

---

## Repeated search (2026-12-23)

- **Channels:** arXiv, OpenAlex (with Semantic Scholar and Crossref fallbacks), TheoremSearch, Zenodo, GitHub repositories, forks, pull requests and issues (including `google-deepmind/formal-conjectures`), and a local index of 230 public Lean repositories. Queries: "Granville squarefree values polynomials abc Lean", "squarefree values of polynomials abc conjecture formalization", "k-free values polynomial density abc", "polynomial Belyi lemma Lean", "Belyi polynomial Lean 4", "ABC allows us to count squarefrees"; citers and later works of Granville (1998); Lean name `abc_implies_squarefree_values`.
- **Channel failures:** zbMATH Open was unreachable for every query (time-outs; a manual request to its REST API returned "500 Proxy Error ... Error during SSL Handshake with remote server"). OpenAlex returned HTTP 429 for one query, and its citation listing for Granville (1998) fell back to Crossref and returned unrelated records; the 162 Semantic Scholar citers of 2026-12-14 stand for that channel.
- **Granville (1998) read at source:** author's copy `https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf` (scan of the IMRN 1998 no. 19 pages 991–1009). Theorem 1: for $f \in \mathbb{Z}[x]$ without repeated roots, with $B$ the largest integer dividing all $f(n)$ and $B'$ the smallest divisor of $B$ with $B/B'$ squarefree, under abc there are $\sim c_f N$ positive $n \le N$ with $f(n)/B'$ squarefree, $c_f > 0$ an explicit Euler product. Theorem 5: the radical lower bound for binary forms, "first noted by Elkies [3, (26)] and Langevin [17]"; Corollary 1: its one-variable form, our Theorem 2. Section 1 states Erdős's result for $\deg f \le 3$, $B = 1$, and Hooley's asymptotic for $\deg f = 3$. Our $k = 2$ result is Theorem 1 in the case $B' = 1$ (equivalently `LocallyAdmissible f 2`), where Granville's $c_f$ equals our $c_{f,2}$.
- **New relevant hits, read:**
  - `openai/math` `lean/OAI/NumberTheory/Vojta/Unbounded/BelyiPolynomial.lean` line 268 (`exists_belyi`, commit `0a7d702ba75d`) — see item 1 above; also present as a Lean Pool copy (`LeanPool/ABCConjecture/.../BelyiPolynomial.lean`).
  - `TauCetiProject/TauCeti` `TauCeti/Algebra/Polynomial/Belyi.lean` line 323 (`exists_polynomial_aeval_mem_criticalValues_subset`, line 323 at the pin `c7c4564a2d2b`; the file was added 2026-10-24 in PR #20541, commit `65d4c32f4f`, and this theorem 2026-10-27 in PR #21577, commit `5c34a3e6d1`, both checked via the GitHub commits API on 2026-12-23; the 2026-12-12 date first recorded here was the root of a shallow local clone): every finite set of algebraic numbers is sent into $\{0,1\}$ by a nonconstant $q \in \mathbb{Q}[X]$ whose critical values lie in $\{0,1\}$; the existence part of our Theorem 1. No radical decomposition or density theorem.
  - `lana-agents/belyi` polynomial reduction — see the correction in item 3 above.
  - `michielkosters/lean` (2026-12-23): Lean formalizations of consequences of `openai/math`, including an effective Granville–Langevin bound for binary forms (`TensorConsequences/EffectiveGranvilleLangevin.lean`); related to our Theorem 2, which the paper already presents as a known step. No squarefree-value density theorem (README searched for squarefree, Granville, power-free, k-free).
  - `saasom/effective-abc-via-granville`, `saasom/erdos-367-part-i` (and Palomar archive copies): further Høystad binary-form radical-bound repositories; no polynomial density theorem.
  - `alpha-squared-labs/Lean-Square-Free` / `jc1220/Lean-Square-Free` (2026-12-11): unconditional squarefree values of quintic polynomials; not conditional on abc and not the general density theorem.
  - TheoremSearch: statements of Granville's Theorem 1 quoted in later papers (arXiv:1208.5353 Theorem 5.2, arXiv:2510.00295 Theorem 1.6); no formalization.
  - formal-conjectures issue #10691 (flagged by the tool): lists `openai/math` proofs of 15 statements (Beal, abc, ERH, ...); its text does not mention squarefree values, Granville or Belyi.
- **Verdict (2026-12-23):** no Lean formalization of the conditional squarefree or $k$-free polynomial value density theorem or the infinitude equivalence was found. The polynomial Belyi lemma (our Theorem 1) is already formalized in `openai/math`, `TauCetiProject/TauCeti` (existence part) and `lana-agents/belyi` (existence part); the paper credits all three. Raw tool log kept outside the archive.
