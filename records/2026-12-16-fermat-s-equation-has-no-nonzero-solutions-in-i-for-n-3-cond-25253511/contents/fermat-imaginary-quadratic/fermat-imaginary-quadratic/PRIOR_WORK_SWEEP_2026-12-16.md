# Prior-work search, 16 December 2026

Target: Fermat's equation $x^n + y^n = z^n$ over $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt{-7})$, $\mathbb{Q}(\zeta_3)$; generalized Fermat (Beal-type) and Catalan equations with unit coefficients over these rings.

## Channels and queries

1. An automated sweep of arXiv, OpenAlex (search, works citing arXiv:1710.10163 and arXiv:1609.04458, and later works of their first authors) and Zenodo (DataCite) with the queries "Fermat's Last Theorem over Q(i)", "Fermat equation Gaussian integers", "Fermat equation imaginary quadratic fields", "asymptotic Fermat imaginary quadratic", "effective asymptotic Fermat totally real fields", "Catalan equation imaginary quadratic field" and "generalized Fermat equation Gaussian integers". OpenAlex returned HTTP 429 (rate limit) and the arXiv channel returned no hits for every query, so we treat both as failed and searched by hand (items 2–4).
2. arXiv API by hand: `all:"Fermat" AND all:"imaginary quadratic"` (newest first), `abs:Fermat AND abs:Gaussian AND abs:integers`, and the titles of the hits below.
3. Crossref title search: "Fermat equation over imaginary quadratic fields" and "Fermat's Last Theorem Gaussian integers".
4. Works citing Ţurcaş 2018 (doi:10.1007/s40993-018-0117-y, 21 citers) and Ţurcaş 2020 (doi:10.1016/j.jnt.2019.08.011, 16 citers): a separate OpenAlex citation query made later on 16 December 2026, after the rate limit of item 1 had cleared for that endpoint. It returned 20 of the 21 and 14 of the 16 citing works, which we inspected by title and abstract where relevant.
5. Zenodo (DataCite) for the same queries, as in item 1. Hits were unrelated or were unrefereed general-theory records with no result on these equations.
6. GitHub: pull requests of `google-deepmind/formal-conjectures` matching "Fermat" and "Gaussian", open and closed. No entry on Fermat's equation over $\mathbb{Q}(i)$.
7. Every preprint of the `openai/math` repository at commit d8a83e95f2784780115951f4e26343f0de305676, which `git ls-remote` reported as the latest on 16 December 2026, searched for "Fermat".

## Relevant hits (read at the level stated)

- Ţurcaş, *On Fermat's equation over some quadratic imaginary number fields*, Res. Number Theory 4 (2018), arXiv:1710.10163v2. Section 1 read. Theorem 1.1 and Corollary 1.2 give Fermat over $\mathbb{Q}(i)$ for all $n \ge 3$ assuming Serre's modularity conjecture. Section 1 records the unconditional cases: $n = 3$ (Mordell–Weil group $\mathbb{Z}/3$ over $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-7})$, rank 1 over $\mathbb{Q}(\sqrt{-2})$); $n = 4$ (Aigner 1952); $p = 5, 7, 11$ (Gross–Rohrlich 1978, Theorem 5.1); $p = 13$ (Tzermias); $p = 17$ over $\mathbb{Q}(i)$ and $\mathbb{Q}(\sqrt{-2})$ (Hao–Parry 1984, Theorem 4).
- Caraiani–Newton, arXiv:2301.10509v4 (revised 20 October 2026). Abstract and introduction read: modularity of every elliptic curve over $\mathbb{Q}(\sqrt{-d})$, $d = 1, 2, 3, 5$. The introduction states that the Fermat application needs information about mod $p$ representations beyond modularity.
- Sahoo, *Generalized Fermat equation over number fields*, arXiv:2608.28117v2. Abstract read: criteria for $Ax^p + By^p = Cz^p$ with large $p$; over general number fields it assumes residual modularity and Eichler–Shimura.
- Cakti, *Solving Fermat-type equations over quadratic fields*, arXiv:2509.14280v2 (Int. J. Number Theory 2026). Abstract read: its results over imaginary quadratic fields assume Serre's modularity conjecture and Eichler–Shimura.
- OpenAI, *Vojta's conjecture and strong Bombieri–Lang* (11 December 2026). Abstract, Theorem A and the tower appendix read. It claims an effective truncated Vojta inequality over number fields with a computable constant, which would bound the exponent of a Fermat solution over $\mathbb{Q}(i)$ by a computable but unspecified constant. Its explicit bound for integer triples is $\mathrm{tow}_6(10^{15}N)$. It does not settle any particular exponent.
- OpenAI, *The abc conjecture* (11 December 2026). README read: an explicit bound over $\mathbb{Q}$, derived from the preprint above. No statement over $\mathbb{Q}(i)$.
- The other `openai/math` preprints mention Fermat only in their bibliographies.

## Conclusion

We found no earlier proof, conditional or not, of Fermat's equation over $\mathbb{Q}(i)$ for all $n \ge 3$ other than Ţurcaş's proof conditional on Serre's modularity conjecture. We found nothing on the unit-coefficient Beal and Catalan equations of Theorems 2 and 3 over these rings. This is not a claim of priority.
