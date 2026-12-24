# Prior-work search log, 23 December 2026

Question: are there earlier quantum LDPC codes with near-linear distance and addressable transversal
multi-controlled-Z gates on qudits of odd prime dimension, or with s >= 4 factors in odd characteristic?

## Channels and queries

Automated search (arXiv, OpenAlex with Semantic Scholar and Crossref fallbacks, TheoremSearch, zbMATH Open,
Zenodo records and DataCite, GitHub repositories, forks, code and google-deepmind/formal-conjectures pull
requests and issues), 387 hits in total, for the phrases:

- qudit quantum LDPC codes transversal non-Clifford gates
- transversal CCZ qLDPC near-linear distance addressable
- multi-controlled Z transversal gate quantum LDPC prime power qudit
- balanced product codes cup product transversal CCZ odd characteristic
- magic state distillation qudit quantum LDPC transversal
- addressable transversal non-Clifford gates good quantum LDPC

plus works citing, and later works of the first authors of, arXiv:2611.23762, arXiv:2609.26691 and arXiv:2410.14662.

Failed channels, searched again by hand: arXiv returned errors (rate limit, timeout) for three of the phrases, and
zbMATH Open returned a proxy error for one. The OpenAlex citer lookup for arXiv:2611.23762 returned only unrelated
records.

By hand (arXiv API, sorted by date, 23 December 2026): abstract searches for CCZ AND LDPC; transversal AND qudit AND
LDPC; non-Clifford AND LDPC AND transversal; qLDPC AND transversal AND non-Clifford; qLDPC AND CCZ (newest hit
22 December 2026); qudit AND non-Clifford AND transversal; product expansion AND quantum; addressable AND
transversal. Semantic Scholar citations of arXiv:2611.23762 (one citing work). The public repository of the
Tan--Zhu product-expansion manuscript (last commit 16 November 2026, unchanged).

## Relevant works found, with verdicts

| Work | What it does | Verdict |
|---|---|---|
| Tan--Zhu, arXiv:2611.23762v1 | qubit CCZ, distance N/log^2 N, N^{1-eps} addressable gates, assumes uniform product expansion | the construction extended here |
| Golowich--Tamo--Zhu, arXiv:2609.27801v1 | every prime-power alphabet, every r >= 3, constant weight, addressable, distance n^{(1-eps)/r} | polynomial distance; does not contain the result |
| Golowich--Lin, arXiv:2410.14662v1 | every prime-power alphabet, r >= 2, distance N^{1/r}/polylog, polylog weight | polynomial distance; does not contain the result |
| Li--Li--Han--Liu, arXiv:2609.26691v3 | characteristic two, linear distance, linearly many addressable gates (CCZ proved) | characteristic two only |
| Li--Li--Liu, arXiv:2604.01874v2 | characteristic two, almost-good codes, nontrivial multi-controlled-Z | characteristic two only |
| Guemard, arXiv:2510.19809; Gasnier--Guemard, arXiv:2606.27211 | good qudit codes with addressable C^{m-1}Z | not LDPC |
| Prakash, arXiv:2612.00419, arXiv:2612.00424 | good qutrit / large-alphabet codes with transversal non-Clifford gates | not LDPC |
| Guzman-Vega et al., arXiv:2611.31953 | obstruction for symmetric spectral qudit CSS codes | different question |
| Anqi Li, arXiv:2612.16305 (only work citing arXiv:2611.23762) | classical multiplicative locally testable codes | different question |
| Pullagurla, doi:10.5281/zenodo.25461804 | product expansion in every characteristic, conditional on the Tan--Zhu manuscript | used as an input (Corollary 3(2)) |

No Zenodo record, GitHub repository or formal-conjectures pull request stated the result.

Verdict: we found no earlier statement of the main theorem. This is not a claim of priority.
