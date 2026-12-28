# Literature search, 28–29 December 2026

Question: is there an earlier proof of parts (2) or (3) of Conjecture 4.1 of Goswami, Jha, Kim and Osburn
(Math. Z. 304 (2023), Paper No. 57; arXiv:2204.02628v2, p. 15), that is, strict positivity of all coefficients of
X_m^(ℓ)(1−q), X_m^(ℓ)(1/(1+q)), X_m^(ℓ)((1−q)/(1+q)) for Hikami's family and of G_k(1/(1+q)), G_k((1−q)/(1+q))
for the Ahlgren–Kim–Lovejoy family, in full or for parameter ranges beyond those proved by Goswami, Jha, Kim and Osburn?

**Channels (28 December 2026).** arXiv, OpenAlex (with Semantic Scholar and Crossref fallback), works citing
doi:10.1007/s00209-023-03307-5 and arXiv:2612.41011, zbMATH Open, TheoremSearch (theorem statements), Zenodo, DataCite
(figshare, ResearchGate and other repositories), the Hexagon preprint server, GitHub (repositories, code, issues and pull
requests) and a collection of about 230 public Lean and proof repositories. Queries: "Goswami Jha Kim Osburn",
"expansions of Habiro elements", "generalized Fishburn", "Ahlgren Kim Lovejoy strange". The automated sweep returned
447 hits with no channel errors; every plausible hit was read.

**Repeat checks (29 December 2026).** Zenodo (newest first) for "Goswami Osburn positivity", "Hikami Fishburn positivity",
"generalized Fishburn positivity", "Ahlgren Kim Lovejoy positivity", "Habiro positivity substitution"; arXiv (newest first)
for Fishburn with positivity, Hikami with Fishburn, "strange identity" with positivity, and abstracts naming Goswami, Jha,
Kim; GitHub repositories and issues for the same phrases and for "Chicharro Gordo"; open and closed pull requests and code
of google-deepmind/formal-conjectures for "Fishburn". No relevant new hit.

**Findings.**

- Goswami, Jha, Kim and Osburn (2023) prove positivity of G_k(1−q) for all k (Corollary 3.6), of F_t(1−q) for t ≤ 500
  (Remark 3.2), of X_m^(ℓ)(1−q) for m ≤ 500 and along slopes with N_{m,ℓ} = 0 (Remarks 3.4–3.5), and eventual
  positivity in high degree for the other two substitutions (Section 4). They pose Conjecture 4.1.
- Chicharro Gordo, *Strange identities for torus knots*, arXiv:2612.41011v1 (24 December 2026), Theorem 2.4: positivity
  under all three substitutions for every positive torus knot. This proves part (1) and, combined with Hikami's expansion at q = 1 (our comparison), the
  slice ℓ = 0 of part (2); the paper states that it proves part (1) and does not treat Hikami's family for ℓ ≥ 1 or the
  Ahlgren–Kim–Lovejoy family. Our Lemma 1 is an adaptation of its Lemma 5.1.
- No other work found proves or reduces parts (2) or (3).

This is a record of what was searched, not a claim of priority.
