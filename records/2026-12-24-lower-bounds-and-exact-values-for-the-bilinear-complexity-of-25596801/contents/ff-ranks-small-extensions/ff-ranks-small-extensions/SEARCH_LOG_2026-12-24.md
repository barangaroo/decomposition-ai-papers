# Prior-work search log, 24 December 2026 (version 2)

Purpose: check that the statements of version 2 are not already published or claimed, in particular
the two statements added in this version (the explicit symmetric length-13 algorithm for F_{5^6}
and the lower bound 22 for the product of two binary polynomials with 8 coefficients), and look for
any work on the seven fields after the first search of 5 December 2026.

## Channels and queries

Automated sweep (arXiv API, OpenAlex with Semantic Scholar and Crossref fallbacks, TheoremSearch,
zbMATH Open, Zenodo, GitHub repositories, forks and code), queries:

- "bilinear complexity multiplication finite field lower bound"
- "tensor rank of multiplication in F_{2^8}"
- "bilinear complexity of binary polynomial multiplication 8 coefficients"
- "semifield tensor rank lower bound"
- "symmetric bilinear complexity F_{5^6} elliptic curve"
- "division algebra bilinear rank finite field"
- works citing, and later works of the first author of: arXiv:2603.07280 (Wang), arXiv:2602.09577
  (Dumas, Lia, Sheekey), doi:10.1007/978-3-642-31662-3_12 (Barbulescu, Detrey, Estibals, Zimmermann).

Hand searches:

- arXiv API, sorted by date: `all:"bilinear complexity" AND all:"finite field"`;
  `abs:"bilinear complexity" AND abs:polynomial`; `abs:"tensor rank" AND abs:semifield`;
  `abs:"polynomial multiplication" AND abs:"lower bound" AND abs:"bilinear"`;
  `abs:"symmetric bilinear complexity"`; `abs:"tensor rank" AND abs:"multiplication" AND abs:"finite field"`;
  `abs:"division algebra" AND abs:"tensor rank"`; all papers of the author of arXiv:2603.07280.
- Zenodo, by relevance and by date: "bilinear complexity"; title:(bilinear AND complexity);
  "tensor rank" finite field multiplication; "polynomial multiplication" bilinear rank; semifield rank;
  "multiplication in finite fields"; "GF(4^6)"; "GF(4^5)"; "F_{4^6}"; "finite field" multiplication
  "bilinear rank"; "multiplication complexity" "finite field"; "division algebra" rank finite field;
  "AES field" multiplication rank; "semifield" "tensor rank"; "mu_4(6)"; title:(finite AND field AND multiplication).
- GitHub repositories: "bilinear complexity"; "semifield tensor rank"; "finite field multiplication tensor rank";
  "GF(4^6) bilinear"; "bilinear rank GF(2^8)"; "multiplication complexity finite field exact";
  "tensor rank finite field extension"; "mu4 lean"; "GF(5^6)"; "AES field bilinear";
  "Chudnovsky multiplication algorithm".
- GitHub code: "bilinear complexity" "finite field"; "tensor rank" semifield;
  "polynomial multiplication" "bilinear rank" F2; "mu_5(6)".
- Web search: lower bound 22 for 8-coefficient binary polynomial multiplication; bilinear complexity
  of GF(4^6) and GF(4^5).

## Relevant hits and verdicts

- Dyst-0, GitHub repository `Dyst-0/mu4-lean-proofs` (created 7 November 2026): announces
  mu_4(5) = 11 and mu_4(6) = 14 for field extensions, with a Lean 4 proof that uses `native_decide`
  for three finite searches (README read; no code run). The README credits the Kaggle discussion below. **Verdict:** the value mu_4(5) = 11 was announced before
  version 1 of this record (26 November 2026); the value 14 for F_{4^6} is larger than the bound 13 of
  part (4). Both are credited in Section 1.2 of the paper. Part (1) remains a statement about every
  5-dimensional division algebra over F_4, part (4) about every 6-dimensional one.
- Kaggle discussion 756476 ("Two exact finite-field multiplication complexities", competition
  "Google Quantum AI - Verifiable Quantum Circuit Compilation"), read through Kaggle's page data:
  opening post by xolotlmictlan (6 November 2026, 13:55 UTC) with computer-assisted proofs of
  mu_4(5) = mu_4^sym(5) = 11 and mu_4^sym(6) = 14; reply by pjmathematician (6 November 2026, 16:01
  UTC) announcing the asymmetric mu_4(6) = 14 with a proof sketch; reply by Dyst-0 (7 November 2026)
  announcing the Lean 4 proofs. **Verdict:** credited in Section 1.2 together with the repository below.
- Scientist42, Zenodo doi:10.5281/zenodo.24774918 (record of 3 December 2026, manuscript dated
  1 December 2026; PDF read): Theorem 4.3 states rk_F3(F_729) >= 14 and the bound 15 for cyclic and
  negacyclic convolution of length 7 over F_3; Theorem 3.2 states R_F3(P_6) = 15; Theorem 3.6 states
  R_F2(P_7) >= 20; Table 1 lists P_8 over F_2 as [21, 26]. **Verdict:** later than and independent of
  our deposit doi:10.5281/zenodo.24561056 (26 November 2026) for the field case of part (3) and the
  bound of Corollary 1.2; credited. Its P_8 interval leaves Corollary 1.3 above the best bound. This
  record was missed by the first version of this search and found by the independent referee.
- Wang, arXiv:2603.07280v11 (29 August 2026), Table 1: product of two binary polynomials with 8
  coefficients, lower bound 21 (new there), upper bound 26; with 7 coefficients 19 and 22; ternary
  6 coefficients 14. No v12 exists. The author's GitHub repository README (updated 30 October 2026)
  lists the same bounds. **Verdict:** 22 for 8 coefficients is above the best published bound.
- Wang, arXiv:2609.06725 (3 x 3 matrices over F_2): not about field extensions or polynomial products.
- Pokhriyal, arXiv:2612.34217 (21 December 2026): truncated binary products, upper bounds only. Not related.
- Zenodo 25573642 (23 December 2026), 25576199 and 25576491 (24 December 2026, sealed archives):
  truncated polynomial rings, group algebras and matrix rings; no field-extension or full-product
  lower bound is described. Not related.
- Zenodo 25169876 (14 December 2026): Frobenius-orbit-constrained symmetric formulas in degree n
  dividing q - 1; does not cover q = 5, n = 6 without the orbit constraint. Not related.
- Covanov 2019 (arXiv:1705.07728): short and circulant products, 3 x 2 by 2 x 3 matrices; no full
  8-coefficient product, no field extension of degree at least 5.
- Dumas, Lia, Sheekey (arXiv:2602.09577), Cotardo, Zullo (arXiv:2605.12295), Ballet et al. survey
  (arXiv:1906.07456), Ballet, Bonnecaze, Pacifico (arXiv:2007.16082), Randriambololona
  (arXiv:1107.0336): already cited in the paper; nothing newer that changes Table 1.
- Our own earlier Zenodo records (doi:10.5281/zenodo.24528655, 24553239, 24561056): the sources of
  this consolidated version, cited in the paper.

No other hit states a lower bound above those of Table 1 for the seven fields, a lower bound above
21 for the 8-coefficient binary product, or an explicit symmetric length-13 algorithm for F_{5^6}.

## Channels that failed or could not be read

- Later works of the first author of the Barbulescu et al. paper (OpenAlex): HTTP 429 (rate limit).
  Replaced by arXiv author searches (Barbulescu with bilinear, multiplication or tensor rank: no
  hits; Zimmermann with bilinear: no hits; Covanov: six papers, none on field extensions or full
  polynomial products after 2017).
- The arXiv channel of the automated sweep returned no hits for the free-text phrases; the hand
  arXiv searches above replace it.
- Citers of arXiv:2602.09577 through the Crossref fallback returned unrelated records only.
- The Kaggle discussion page needs JavaScript; its posts were read through Kaggle's page data. Other
  Kaggle discussions were not searched.
- GitHub code search was rate-limited for part of the session; the queries listed above completed.
