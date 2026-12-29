# Literature search, 29–30 December 2026

Question: is there an earlier proof, for a keyed pseudorandom function built from public permutation(s) that the
adversary can query in both directions, of an advantage bound without terms of the form q_π·q_c²/N² and q_c³/N²
(so that q_c may reach order N when q_π is small), in particular for one permutation with input keys and an output key?

**Channels.** arXiv; OpenAlex and Semantic Scholar, including the works citing Chen–Lambooij–Mennink, CRYPTO 2019
(doi:10.1007/978-3-030-26948-7_10) and Mennink, ToSC 2025 (doi:10.46586/tosc.v2025.i3.230-260); Crossref; zbMATH
Open; Zenodo; DataCite; GitHub; the Cryptology ePrint Archive through its mirror at opencryptology.org. Queries: "public
permutation PRF beyond birthday inverse queries", "sum of Even-Mansour tight security primitive queries", "keyed sum of
permutations single public permutation output key", "PRF from one public random permutation two keys security bound",
"sum of permutations public permutation p^2 q bound". The automated sweep returned 713 hits with no channel errors.

**Read at full text, with the bound they state.**

- Chen, Lambooij, Mennink, CRYPTO 2019 (ePrint 2019/554): SoEM22, Theorem 1, 4q(p+q)²/2^{2n} + 3qp²/2^{2n};
  attack at q = p = 2^{2n/3} (Proposition 4).
- Sibleyras, Todo, CT-RSA 2023 (ePrint 2023/1083): KSoP, Theorem 1, contains 4q(p+q)²/2^{2n}.
- Dutta, Nandi, Talnikar, ToSC 2021 (ePrint 2021/679): pEDM (one permutation), Theorem 1, contains pq² and q³ terms.
- Mennink, ToSC 2025: Table 1 (comparison of SoEM, KSoP, pEDM, sirP, sirK, sirX): bounds of the form
  (p²q + pq² + q³)/2^{2n}.
- Chen, ASIACRYPT 2022 (ePrint 2022/1244); Nan, Zhang, Hu, Entropy 2021; Guo, Shen, Wang, Gu, DCC 2019;
  Cogliati, Jha, Naccache, Nandi, Saha, ASIACRYPT 2025 (ePrint 2024/1163, sums of r Even–Mansour ciphers);
  Bhattacharjee, Bhaumik, Dutta, List (ePrint 2023/978); further public-permutation MACs and AE schemes: all keyed
  bounds contain q³ or pq² terms (in the notation of each source).
- Guo, Guo, Li, Nan (ePrint 2026/286), Theorem 1: generic distinguisher for t-call constructions when
  Q_f·Q_p^t ≳ N^t (up to factors), under Q_f ≤ Q_p.
- Bhaumik (ePrint 2026/2940) and Wang, Tan (ePrint 2026/3436): keyless indifferentiability of masked differences
  of permutation outputs (and, in Bhaumik, pseudorandomness for a secret permutation); not the keyed model with
  primitive queries.

**Not accessible.** Zhang, Hu, Wang, Luo, Wu, "Minimizing beyond-birthday-bound secure permutation-based pseudorandom
function", Discrete Mathematics 349 (2026) 114903: closed access, no preprint found, no abstract in Crossref or
OpenAlex; the publisher page refused access. Its contents are unknown to us.

**Finding.** No work read proves a bound of the claimed form. This is a record of what was searched, not a claim of
priority.
