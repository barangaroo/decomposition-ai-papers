# Prior-work search, 22–23 December 2026

Question searched: is there an earlier upper bound on the two-cut crossing rank P_K(N) of the N × N swap tensor, or on the complex Hurwitz rank SOS_C(N, N), of the form N^√2 (ln N)^γ with γ ≤ √2 − 1/2 (or any γ below (3√2 − 1)/2), or an earlier multi-wire balanced fusion with exponent (3 + √2)/2 (√D − 1)?

## Automated sweep (23 December 2026)

Queries: "swap crossing rank N^sqrt2 upper bound", "free fermion crossing decomposition swap", "energy shell crossing sum of squares Hurwitz", "Neveu-Schwarz crossing multi-color"; citing works and later works of the source record doi:10.5281/zenodo.24976756.

Channels: arXiv, OpenAlex (with Crossref fallback), zbMATH Open, TheoremSearch, Zenodo, GitHub repositories and Lean repositories, and a local collection of pinned public repositories.

Failed channels: all four arXiv queries (HTTP 429, rate limit) and one zbMATH Open query (HTTP 502). A manual retry of the arXiv API on 23 December also returned HTTP 429. The arXiv side was therefore covered only by web searches and by the reference lists of the works below. OpenAlex citer lookups for the Zenodo source record returned unrelated records (no citers found).

Relevant hits: E. Green's Zenodo records on Naslund's crossing problem (doi:10.5281/zenodo.24524131, 24515800, 24583539, 24539035, 24733069, 24847772, 24984928, 24988778). Verdict: lower bounds and small-dimension results; no asymptotic upper bound with a logarithmic factor. All other hits were unrelated (graph crossing numbers, tensor rank of other tensors, physics).

## Manual searches (22–23 December 2026)

- Zenodo API, concept record 24976756 (C. Bulgaru, verification archive of "Rank costs of the tensor swap and its secant loci"), versions 1.0.0–6.0.0 (8–21 December 2026): descriptions read. Version 5.0.0 states D_K(N) ≪ N^√2 (log N)^(√2+1/2) for the geometric-mean cost. Version 6.0.0 adds a classification of (β, C, B) regimes with a "target" exponent √2/2 when β = C = B = 0, stated in the preprint as open. Verdict: no bound on P_K or D_K with exponent ≤ √2 − 1/2.
- Hexagon preprint 2612.00814 (Bulgaru), version 4 (current on 23 December 2026), abstract and LaTeX source read: Theorem 1.1 (cost bounds), Theorem 19.3 (multi-color fermion upper bound for D_K, exponent √2 + 1/2), Theorem 19.10 (regime classification; the exponent √2/2 for D_K is conditional on a construction that "remains open"). Verdict: not anticipating the bound on P_K; the method is credited in detail: Step 1 of the proof of Theorem 19.3 contains the residue identity re-proved as Lemma 1, and Step 2 the Dedekind-eta expansion, the local limit estimate, a ratio estimate with error O(d^(−1/2) t^(3/2)) and the even-shell sum bound up to an absolute constant, re-proved as Lemma 3 (new there only: the parity sum (3.6) with constant 1 + o(1) and the ratio error O(t²/d)).
- Hexagon preprint 2611.01470v1 (X. Peng), Corollary 2: P_F(n) = n^(√2+o(1)) over every field, using OpenAI's Corollary 6.2 (unrefereed). Shows the exponent √2 is sharp for P_K (conditional); only the logarithmic factor is at stake. Cited.
- P. Hrubeš, A. Wigderson, A. Yehudayoff, J. Amer. Math. Soc. 24(3) (2011), 871–898, doi:10.1090/S0894-0347-2011-00694-2. Biquadratic sum-of-squares lower bounds and non-commutative circuits (as summarized by Rossman–Zhu, arXiv:2512.01227v1). Cited for context.
- Lemmata entries 2611.00018 (S. Pokutta, exact-energy crossings and balanced fusion) and 2611.00001 (K. Khoruzhii, crossing decomposition): pages read. The GitHub history of the Lemmata repository (ZIB-IOL/lemmata) shows no change to either entry after 27 November 2026. Verdict: single species only, exponent (3√2 − 1)/2; method credited.
- Hexagon works search (titles and abstracts: swap, crossing, fermion, species, Naslund, Khoruzhii, Pokutta, Bulgaru, sum of squares). Relevant: 2612.05942 (C.-L. Hsu, 22 December 2026, multispecies fermions, coefficient size; rank bound log2 R ≤ √2 n + 101√n, i.e. a factor 2^(O(√log N)) above N^√2); 2611.01066 (S. Sra, conditional exponent ‖β‖₂ for multiquadratic sums of squares, upper bound with a factor N^(o(1))); 2612.06436 (entanglement distillation, unrelated). Verdict: not anticipating; Hsu is cited.
- Zenodo record 25422934 (Y. R. Pei, "The cost of cancellation in tensor crossings", 18 December 2026): description read; width under a cancellation budget. Verdict: different question.
- OpenAI, "Euclidean geometry in the asymptotic spectrum of tensors" (24 November 2026), LaTeX source read: Theorem 4.1 gives flattening ranks 2^(n√(S±δ)+o(n)); Corollary 6.2 gives sharpness of the common exponent. Verdict: no logarithmic factor.
- Anthropic, Hexagon 2610.00577, Appendix B ("Pieces with ρ = 1/√2"): two-cut pieces from operators on a polynomial ring. Verdict: origin of the two-cut construction; credited.
- arXiv abstract 2611.38525 (H. Zhou, asymptotic spectral geometry) and 2612.00999 (K. Sheshadri): abstracts read; no polylogarithmic crossing bound.
- GitHub: google-deepmind/formal-conjectures issue 8510 (Naslund's crossing problem, open) and its comments; repository EvanHGreen23/naslund-crossing-problem; searches of repositories and issues for "swap crossing rank", "energy shell crossing", "crossing decomposition fermion", "Hurwitz sum of squares swap". Verdict: no upper bound of this form.
- Web search (two queries on the N^√2 polylogarithmic swap bound and on partial-transpose rank with fermion constructions): only unrelated hits and Rossman–Zhu (ITCS 2026).

## Conclusion

We found no earlier bound on P_K(N) or SOS_C(N, N) with exponent of ln N below (3√2 − 1)/2, and no earlier multi-color energy-shell construction. This is not a claim of priority. The arXiv channel was available only through web search.
