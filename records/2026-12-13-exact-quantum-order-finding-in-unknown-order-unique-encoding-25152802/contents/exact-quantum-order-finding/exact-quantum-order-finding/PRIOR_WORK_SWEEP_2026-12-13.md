# Prior-Work Search Log: Exact Quantum Order Finding over a Fixed Finite Gate Set

- **Date:** 2026-12-13
- **Target:** Exact (probability-1) polynomial-time quantum order finding for an element $a$ of unknown order $r \le 2^n$ ($n \ge 1$) in an arbitrary (abelian or non-abelian) finite unique-encoding black-box group $G$ over the fixed finite gate set $\mathcal{G} = \{\mathrm{NOT}, \mathrm{CNOT}, \mathrm{Toffoli}, H, S\}$ (plus inverses and singly controlled versions) and an uncontrolled XOR multiplication oracle $O_{\mathrm{mul}}$, together with the clean unitary $V_{\mathrm{ord}}$, exact abelian exponent $\exp(G)$, and Sylow $p$-subgroup generating sets.
- **Outcome:** No prior proof of Theorem 1 or $V_{\mathrm{ord}}$ found as of 2026-12-13 across all channels checked below; this is not a claim of priority. A close adjacent work by Myeongjin Kang (2026-10-13) covers known-order prime-field $\mathbb{F}_p^\times$ discrete logarithms over $\mathcal{G}$ and sets an explicit scope boundary for DLP extensions.

---

## 1. Channels Searched and Tooling Notes

- **Queries executed (object-level and label-level):**
  - `"exact quantum order finding" "fixed finite gate set"`
  - `"exact quantum discrete logarithm" "fixed finite gate set"`
  - `"exact quantum factoring" "fixed finite gate set"`
  - `"exact quantum abelian group decomposition"`
  - `"flagged polygonal transform"`
  - `"exact quantum order finding" "unknown order"`
  - Author/citer follow-ups for OpenAI (`exact quantum factoring`), M. Imran (`2205.04240`), M. Mosca & C. Zalka (`quant-ph/0301093`), G. Brassard & P. Høyer (`quant-ph/9704027`), and K. Cheung & M. Mosca (`cs/0101004`).
- **Channels checked on 2026-12-13:**
  1. **arXiv API** (`https://export.arxiv.org/api/query`) and arXiv web sweep (including Sept--Dec 2026 preprints).
  2. **Zenodo REST API** (`https://zenodo.org/api/records`) and **DataCite REST API** (`https://api.datacite.org/dois/...`).
  3. **GitHub Search API** (`https://api.github.com/search/repositories`) and public AI-math / formalization repositories (`openai/math`, `oai-math-revised`, `Foundation-0/math0`, `argus-mathematics`, `formal-conjectures`, `ground0`).
  4. **Web and registries:** Aqora (`aqora.io`), Hexagon (`hexagonmath.org`), Palomar Registry (`palomar-registry.org`), academic web search.
  5. **Direct source inspection:** Upstream OpenAI preprint and Lean 4 tree (`openai/math` commit `0a7d702ba75db81ba09de7600adeefcd637588c1`: `OAI/Computability/QuantumFactoring/` and `preprints/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026/build/main.tex`), plus direct download and inspection of Myeongjin Kang's `main.tex` (doi:10.5281/zenodo.23350041).
- **Tooling note:** Automated OpenAlex REST API requests returned HTTP 429 rate-limiting and local macOS Python TLS encountered certificate errors. Every failed channel was compensated by direct `curl` queries to the arXiv API, Zenodo REST API, DataCite API, GitHub Search API, and manual web search on 2026-12-13. Live online API checks performed on 2026-12-13 are not offline-reproducible from this archive.

---

## 2. Verified Primary References and Scope Comparison

Every arXiv identifier and DOI below was checked against primary registries (arXiv API / DataCite API / Crossref API / doi.org) on 2026-12-13.

| Reference | Identifier | Date | Model & What It Proves | Relation to Theorem 1 & Corollary 2 |
|---|---|---|---|---|
| **L. Babai, E. Szemerédi**, *On the complexity of matrix group problems I* | doi:10.1109/SFCS.1984.715919 | 1984 | Introduces the black-box group model | Classical black-box group framework; not quantum. |
| **A. Yu. Kitaev**, *Quantum measurements and the Abelian Stabilizer Problem* | arXiv:quant-ph/9511026v1 | 1995-11-20 | Bounded-error (`BQP`) phase estimation and abelian stabilizer / order finding over arbitrary-precision gates | Bounded-error only; neither exact probability $1$ nor fixed finite gate set. |
| **P. W. Shor**, *Polynomial-time algorithms for prime factorization and discrete logarithms on a quantum computer* | doi:10.1137/S0097539795293172, arXiv:quant-ph/9508027v2 | 1997 | Bounded-error (`BQP`) order finding, factoring, and discrete logarithms | Bounded-error only; uses arbitrarily fine phase rotations. |
| **G. Brassard, P. Høyer**, *An exact quantum polynomial-time algorithm for Simon's problem* | arXiv:quant-ph/9704027v1 | 1997-04-14 | Exact (probability-1) quantum algorithm for Simon's problem over $\mathbb{Z}_2^n$ | Covers hidden subgroup in $\mathbb{Z}_2^n$ only, not arbitrary-order finite groups. |
| **K. K. H. Cheung, M. Mosca**, *Decomposing finite abelian groups* | arXiv:cs/0101004v1 | 2001-01-05 | Bounded-error (`BQP`) quantum decomposition of finite abelian groups via approximate QFTs | Bounded-error only; note `quant-ph/0101004` is an unrelated paper (Georgeot--Shepelyansky). |
| **G. Brassard, P. Høyer, M. Mosca, A. Tapp**, *Quantum amplitude amplification and estimation* | doi:10.1090/conm/305/05215, arXiv:quant-ph/0005055v1 | 2002 | Exact amplitude amplification via known initial probability or probability-dependent phases | Supplies the 1-step reflection at $p = 1/4$; requires exact equalization to $1/4$ over $\mathcal{G}$. |
| **M. Mosca, C. Zalka**, *Exact quantum Fourier transforms and discrete logarithm algorithms* | doi:10.1142/S0219749904000109, arXiv:quant-ph/0301093v1 | 2003-01-17 (pub. 2004) | Exact QFT and exact discrete logarithms using input-dependent computed continuous rotations; also discusses exact factoring with runtime-computed gate parameters | Requires input-dependent continuous rotations (not a fixed finite gate set) and assumes known group order $q$ for DLP. |
| **H. Nishimura, M. Ozawa**, *Perfect computational equivalence between quantum Turing machines and finitely generated uniform quantum circuit families* | doi:10.1007/s11128-008-0091-8, arXiv:quant-ph/0511117v3 | 2009 | Exact computation by finitely generated uniform circuit families | Clarifies why approximate universality does not yield exact probability-1 circuits over a fixed finite gate set. |
| **M. Imran, G. Ivanyos**, *An exact quantum hidden subgroup algorithm and applications to solvable groups* | arXiv:2202.04047v3 | 2022-02-08 (v3 2022-05-02) | Exact polynomial-time quantum HSP algorithm in $\mathbb{Z}_{m^k}^n$ using QFT mod $m$ (Cleve--Coppersmith for smooth $m$; Mosca--Zalka for general $m$), with applications to structure of abelian and solvable groups whose order has the same prime factors as $m$ | Relevant to Corollary 2, but requires a supplied integer $m$ sharing all prime factors of $|G|$ and exact QFTs with runtime-computed/modulus-dependent rotations (not a fixed finite qubit gate set). |
| **M. Imran**, *An exact quantum order finding algorithm and its applications* | arXiv:2205.04240v4 | 2022-05-06 | Exact quantum order finding combining Mosca--Zalka's exact QFT with amplitude amplification | Requires both a supplied polynomial-bit multiple $m$ of the unknown order $r$ and computed-angle rotations (not a fixed finite gate set). |
| **Z. Dong, X. Fan, T. Zhong, D. Qiu**, *Revisiting finite Abelian hidden subgroup problem and its distributed exact quantum algorithm* | arXiv:2512.22959v1 | 2025-12-28 | Exact quantum algorithm for the finite Abelian HSP via amplitude amplification for any finite Abelian group, plus a distributed CRT-based exact algorithm using qudits and extensions to certain non-Abelian groups | In the finite Abelian HSP, the ambient finite abelian group structure (order/factors and group-dependent QFT/amplitude-amplification operations or qudits) is supplied as input rather than finding unknown element orders in a black-box group over a fixed finite qubit gate set $\mathcal{G}$. |
| **OpenAI**, *Exact quantum factoring over a fixed finite gate set* | `openai/math` commit `0a7d702ba` (2026-12-12); Valency doi:10.83295/w2wa-tavg (commit `adc7f124`) | Manuscript 2026-09-25; Valency 2026-10-06; audited commit 2026-12-12 | Exact probability-1 integer prime factorization (`MainTheorem`, Theorem 1.1) over fixed finite gate set $\mathcal{G}$ (Lean 4 verified, 0 `sorry`, 0 custom axioms) | Proves integer factoring via $(\mathbb{Z}/m\mathbb{Z})^\times$ trials inside a Pratt-like tree; only abstract residue-mass and validity lemmas (`OrderTrialLaw.lean:17-68`, `OrderSamplerMass.lean:18-52`) are polymorphic over `{G : Type*} [Group G]`, while circuit-level sampler theorems are $(\mathbb{Z}/m\mathbb{Z})^\times$-specialized and no unknown-order arbitrary-group order finder or $V_{\mathrm{ord}}$ is constructed. |
| **M. Kang**, *Exact discrete logarithms from a flagged polygonal transform* | Concept doi:10.5281/zenodo.23350040; v1 doi:10.5281/zenodo.23350041 | 2026-10-13 | Exact probability-1 prime-field discrete logarithms in $\mathbb{F}_p^\times$ over $\mathcal{G}$ assuming OpenAI's flagged polygonal transform and exact factoring interfaces (uses lattice-point counts in dimensions up to 13) | Directly inspected `main.tex` Section 6 (lines 359--364): obtains $\operatorname{ord}_p(g)$ strictly by factoring the known group order $p - 1$ via OpenAI's factoring interface, and `prop:prime` requires supplied prime order $q$. Does not address unknown-order black-box order finding. |

---

## 3. Additional 2026 Hits Screened and Excluded

- **T. Newton, D.-A. German** (arXiv:2611.06909v1, 2026-11-04), *Arithmetic Depth, Minimal Gate Alphabets, and Exact Program-State Resources for Single-Qubit Dyadic Programs*: single-qubit dyadic synthesis; unrelated to order finding or group algorithms.
- **C. Liu, B. Meng** (arXiv:2611.22899v1, 2026-11-17), *A Dichotomy for Exact Quantum Circuit Amplitudes*: `#P`-hardness dichotomy for exact Holant/circuit amplitudes; unrelated to order finding.
- **Zenodo records** doi:10.5281/zenodo.23278107 and doi:10.5281/zenodo.25131314 (screened via Zenodo REST API on 2026-12-13): unrelated to quantum order finding or polygonal transforms.
- **2025--2026 ECDLP resource papers** (Chevignard--Fouque--Schrottenloher, Google Research, IonQ/Häner): bounded-error Shor resource estimates only; no exact probability-1 fixed-gate-set results.
- **Zenodo / DataCite search for `"polygonal transform"` and `"fixed finite gate set"`:** Myeongjin Kang (doi:10.5281/zenodo.23350040 / doi:10.5281/zenodo.23350041) was the sole matching Zenodo record as of 2026-12-13.
