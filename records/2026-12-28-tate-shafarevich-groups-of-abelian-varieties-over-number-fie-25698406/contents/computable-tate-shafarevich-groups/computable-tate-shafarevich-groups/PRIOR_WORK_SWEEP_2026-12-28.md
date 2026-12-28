# Literature search, 28 December 2026

Question: is there an earlier computable bound $B(A/K)$ on the primes $\ell$ with $\mathrm{Ш}(A/K)[\ell]\ne0$, or an
earlier algorithm computing $\mathrm{Ш}(A/K)$, for every abelian variety $A$ over every number field $K$?

**Channels.** arXiv, OpenAlex (with Semantic Scholar and Crossref fallback), works citing Hexagon preprints
2612.04924 and 2612.09529 and later works of their author, zbMATH Open, TheoremSearch (theorem statements),
Zenodo, DataCite (figshare, ResearchGate and other repositories), the Hexagon preprint server, the Palomar registry,
GitHub (repositories, code, issues and pull requests, including public trackers of AI-produced mathematics) and a
collection of public Lean and proof repositories, including the OpenAI, Google DeepMind and Anthropic repositories.
One automated sweep returned 604 hits and no channel reported an error. The citation channels for the two Hexagon
preprints fell back from OpenAlex to Semantic Scholar and Crossref keyword search, so citation coverage is incomplete.
An earlier sweep on the same day with four related queries returned 361 hits, also without channel errors.

**Queries.** "computing Tate Shafarevich groups of abelian varieties over number fields"; "effective bound on primes
dividing the Tate-Shafarevich group"; "algorithm Tate-Shafarevich group abelian variety arbitrary rank"; "largest prime
divisor Sha abelian variety effective"; "Tate-Shafarevich group computable Selmer descent terminating"; and, in the
earlier sweep, "effective bound largest prime Tate Shafarevich", "Turing equivalence complete Tate Shafarevich group
decidability", "effective analytic continuation strong Birch Swinnerton Dyer abelian varieties".

**Read by hand.**

- M. K. Pham, Hexagon 2612.04924v1 (20 December 2026): Lemma 2.2, Theorem 1.5(a), Proposition 1.7, §§4.1–4.2. Given
  finiteness, computes each primary part and reduces the group to a bound on its prime divisors.
- M. K. Pham, Hexagon 2612.09529v1 (27 December 2026): Theorem 1.5 (pp. 8–9) and §6.2. Parts (a), (b) give terminating
  algorithms for elliptic curves over ℚ and further classes under the hypotheses stated there; part (c) states that for
  all abelian varieties over number fields computing Ш is Turing-equivalent to computing a bound on its largest prime.
- OpenAI, *Finiteness of Tate–Shafarevich groups of abelian varieties over number fields* (19 December 2026, corrected
  25 December 2026) and *The Riemann hypothesis for elliptic curves over ℚ and their symmetric powers* (19 December
  2026), github.com/openai/math at commit 0364b3e: used as inputs. The finiteness proof is an existence argument; we
  found in it no effective bound on the primes (the word "algorithm" occurs once, at line 21149, saying that an
  existence argument needs no algorithm). No newer commit was available on 28 December 2026.
- OpenAI, *Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture* (25 December 2026), same commit:
  the proposition at line 15646 computes Ш for the Jacobian twists of one tower, through potential modularity.
- A. Surroca Ortiz, arXiv:0801.1054v2: Hypothesis 1.1, Proposition 1.2 and Theorem 1.4 (pp. 3–4); a bound on #Ш times
  the regulator under a functional equation, a growth hypothesis and, for Theorem 1.4, a Szpiro-type conjecture.
- omoriray, *Certified Sha Computation at Arbitrary Rank*, GitHub, commit ca94424, paper/main.tex lines 982–1046: a
  conditional extension theorem using certified enclosures of the terms of the BSD formula, or a completed L-function.
- D. Goel, Hexagon 2612.09125v1: Tate–Shafarevich groups over function fields of varieties over finitely generated
  fields; a different setting. D. Goel, Hexagon 2612.05102v2 (positive characteristic) and Hexagon 2612.01092v1
  (effective bounds for varieties and isogenies): different objects or base fields.

**Other hits, judged from titles and abstracts.** Works on visibility of Ш, growth of Ш in towers and in cyclic or
$\mathbb Z_p$-extensions, elements of given order in quadratic twist families, Ш of families of semi-abelian varieties,
Sato–Tate groups, and many Hexagon preprints of December 2026 on special families of elliptic curves concern other
questions. Many OpenAlex and Crossref keyword hits were unrelated to arithmetic geometry.

**Finding.** No earlier computable bound on the primes dividing Ш(A/K) for general abelian varieties over number fields
was found. This is not a claim of priority.
