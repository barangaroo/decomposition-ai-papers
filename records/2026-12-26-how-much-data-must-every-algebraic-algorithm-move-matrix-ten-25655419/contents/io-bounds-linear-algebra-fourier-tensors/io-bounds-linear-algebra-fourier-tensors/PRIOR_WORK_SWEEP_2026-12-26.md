# Prior-work search of 26 December 2026 (summary, repeated search)

This search repeats the earlier searches of the same day, with a working arXiv search and with
new queries for the oblivious-RAM result. The hits were screened by title, the plausible ones
were read at the abstract, and the closest ones were read in full where the text was openly
available. This file summarizes the search; it is not a claim of priority.

## Services searched

arXiv (two ways: by each query as an exact phrase, and by each query split into key terms
joined with AND, through the public arXiv search interface); OpenAlex keyword search and the
works citing three seed papers, with Crossref used where OpenAlex refused requests;
later works of the first authors of the seed papers; TheoremSearch (theorem statements);
zbMATH Open; Zenodo; DataCite (figshare, ResearchGate and other DOI registrations); two
registries of machine-checked or AI-produced mathematical claims (Palomar, Hexagon); GitHub
trackers of AI-produced mathematics; public GitHub repositories and forks, Lean repositories
with README files, and GitHub code and Markdown files; and a local copy of 230 public research
repositories, including the openly released Lean repositories of several AI laboratories.
No service failed. OpenAlex reached its daily request limit during the search; the affected
keyword and citation queries were answered by Crossref instead, which matches less precisely.

## Queries

Full phrases (each sent to every service):

1. "I/O lower bound all algorithms matrix multiplication exponent"
2. "red-blue pebble game lower bound determinant"
3. "communication lower bound fast matrix multiplication any algorithm"
4. "memory-independent parallel matrix multiplication lower bound"
5. "tensor contraction communication lower bound"
6. "external memory Fourier transform I/O complexity"
7. "I/O complexity polynomial multiplication lower bound"
8. "path routing I/O lower bound recursive matrix multiplication"
9. "oblivious RAM lower bound offline client work"
10. "differentially oblivious RAM lower bound"
11. "red-blue pebble"; 12. "communication lower bound"; 13. "I/O complexity";
14. "oblivious RAM lower bound"

Seed papers for citation search: Smith, Lowery, Langou and van de Geijn (arXiv:1702.02017);
Al Daas, Ballard, Grigori, Kumar and Rouse (arXiv:2205.13407); Ballard, Demmel, Holtz and
Schwartz (doi:10.1145/2395116.2395121).

Additional arXiv term searches (34 queries, terms joined with AND), covering: I/O and
matrix multiplication lower bounds; red-blue pebbling with Strassen and with determinant;
communication lower bounds for fast, rectangular and bilinear matrix multiplication; the
matrix multiplication exponent together with I/O or communication; memory-independent
bounds; tensor contraction and MTTKRP communication bounds; Brascamp–Lieb communication
bounds; external-memory and I/O bounds for the Fourier transform; I/O complexity of
polynomial, integer and Toom–Cook multiplication; recomputation in fast matrix
multiplication; path routing; I/O lower bounds for computation graphs; asymptotic spectrum
and I/O; offline oblivious RAM; oblivious RAM lower bounds; differentially oblivious lower
bounds.

## Hit counts

| Service | Hits |
|---|---|
| Hexagon | 306 |
| Zenodo | 290 |
| Later works of the seed papers' first authors (three seeds) | 621 |
| OpenAlex keyword search (with Crossref where OpenAlex refused) | 210 |
| DataCite | 199 |
| GitHub code and Markdown files | 160 |
| TheoremSearch | 140 |
| GitHub trackers of AI-produced mathematics | 136 |
| Lean repositories with README files | 120 |
| zbMATH Open | 98 |
| arXiv, exact phrases | 43 |
| Public GitHub repositories and forks | 39 |
| Local copy of 230 research repositories | 33 |
| Works citing the seed papers | 39 |
| Palomar | 25 |
| **Total, multi-service search** | **2459** |
| arXiv, term searches (34 queries; 126 distinct records returned) | 249 |

The exact-phrase arXiv search returns results only for short phrases: queries 11–13 returned
43 records, and queries 1–10 and 14 returned none, because arXiv requires the whole phrase to
occur verbatim. The term searches were run to cover those queries. Many hits from the
author and keyword searches are unrelated records that share a common word or an author's
given name.

## Nearest works found

- Hong and Kung (1981, doi:10.1145/800076.802486): I/O lower bounds in the red-blue pebble
  game for the schoolbook matrix multiplication graph and the FFT butterfly graph.
- Aggarwal, Chandra and Snir (1990, doi:10.1016/0304-3975(90)90188-n) and Irony, Toledo and
  Tiskin (2004, doi:10.1016/j.jpdc.2004.03.021): parallel communication lower bounds for
  classical matrix multiplication, including the memory-independent bound of order $n^2/P^{2/3}$.
- Ballard, Demmel, Holtz and Schwartz (J. ACM 2012, doi:10.1145/2395116.2395121;
  arXiv:1109.1693): edge-expansion I/O lower bounds of order $(n/\sqrt{M})^{\omega_0} M$ for
  Strassen's and Strassen-like algorithms, assuming no recomputation.
- Ballard, Demmel, Holtz, Lipshitz and Schwartz (SPAA 2012 brief announcement,
  doi:10.1145/2312005.2312021; arXiv:1202.3177): memory-independent bounds of order
  $n^2/P^{2/3}$ for classical and $n^2/P^{2/\omega_0}$ for Strassen's (and Strassen-like)
  matrix multiplication, without redundant computation and under load-balance assumptions.
- Scott, Holtz and Schwartz (SPAA 2015, doi:10.1145/2755573.2755594) and J. N. Scott, PhD
  thesis, University of California, Berkeley, 2015: path-routing I/O lower bounds for all
  recursive divide-and-conquer (bilinear) matrix multiplication algorithms, sequential and
  parallel, assuming no recomputation; tight for square and near-square recursive steps.
- Bilardi and De Stefani (WADS 2017, doi:10.1007/978-3-319-62127-2_16; arXiv:1605.02224):
  the Strassen I/O bound with recomputation allowed. Nissim and Schwartz (IPDPS 2019,
  doi:10.1109/ipdps.2019.00058) extend this to further fast matrix multiplication algorithms.
  De Stefani (arXiv:1904.12804; arXiv:1912.08045) treats hybrids of Strassen-like or
  Toom–Cook steps with classical steps.
- Smith, Lowery, Langou and van de Geijn (arXiv:1702.02017): the leading constant
  $2n^3/\sqrt{M}$ for classical matrix multiplication.
- Al Daas, Ballard, Grigori, Kumar and Rouse (SPAA 2022 brief announcement,
  doi:10.1145/3490148.3538552; full version arXiv:2205.13407): memory-independent parallel
  bounds with tight constants for classical rectangular matrix multiplication.
- Christ, Demmel, Knight, Scanlon and Yelick (arXiv:1308.0068): Hölder–Brascamp–Lieb bounds
  for nested-loop programs; Ballard, Knight and Rouse (IPDPS 2018) and Ballard and Rouse
  (SIAM PP 2020) for MTTKRP; Al Daas et al. (SIAM J. Matrix Anal. Appl. 2024) for
  multiple tensor-times-matrix; Solomonik, Demmel and Hoefler (SIAM J. Sci. Comput. 2021) and
  Ju, Zhang and Solomonik (Found. Comput. Math. 2023) for bilinear and nested bilinear
  algorithms.
- Jain and Zaharia (arXiv:1909.09791) and Bilardi, Scquizzato and Silvestri
  (arXiv:1707.02229): I/O and BSP lower bounds for a given computation graph, including FFT.
- Dinh, Goyal, Kimmerer, Demmel and Zhang (arXiv:2611.40250): instance-specific information-theoretic
  communication lower bounds for sparse matrix multiplication.
- Blanc, Dwivedi, Hansen, Limaye and Mahajan (arXiv:2609.17082): two-party algebraic
  communication lower bounds for polynomial evaluation and set recognition.
- Oblivious RAM: Goldreich and Ostrovsky (J. ACM 1996, doi:10.1145/233551.233553); Boyle and
  Naor (ITCS 2016, doi:10.1145/2840728.2840761), on offline lower bounds and their relation to
  sorting circuits; Larsen and Nielsen (CRYPTO 2018, doi:10.1007/978-3-319-96881-0_18);
  Komargodski and Lin (CRYPTO 2021; SIAM J. Comput. 2025, doi:10.1137/21m1428431); Weiss and
  Wichs (2018/2021); Cash, Drucker and Hoover (2020); Persiano and Yeo (EUROCRYPT 2019,
  doi:10.1007/978-3-030-17653-2_14) on differentially private RAMs; Chan, Chung, Maggs and Shi
  (SODA 2019; J. ACM 2022) on differentially oblivious algorithms; Thießen and Vahrenhold
  (ISAAC 2024, arXiv:2409.12021), an offline ORAM with perfect security.
- Two recent expositions of the $\omega \le 9/4$ result: Doğan, Lysikov, Sakabe and Walter
  (arXiv:2611.09716), via a fractional symmetrized tensor value; Y. Xie (arXiv:2610.17090),
  a survey of methods in the October 2026 release. Neither treats I/O or communication.

## Verdict

We found no earlier I/O or communication lower bound that holds for all algorithms (rather
than for a fixed computation graph, a fixed bilinear algorithm, or a fixed class of recursive
bilinear algorithms) for matrix multiplication, the determinant, inversion and factorizations,
tensor contractions or polynomial transforms, and no earlier treatment of I/O or communication
at the $9/4$ exponent. The closest results in scope are the path-routing bounds of Scott,
Holtz and Schwartz, which cover all recursive bilinear matrix multiplication algorithms
without recomputation. The oblivious-RAM queries returned lower bounds for online oblivious RAM, for offline
oblivious RAM with indivisible (balls-and-bins) storage, and for differentially oblivious
structures; we read them against the paper's Theorem 6 and found none that bounds the client
work of offline oblivious RAM without the indivisibility assumption (Section 9.5 of the paper). All
DOIs listed above were checked against Crossref on 26 December 2026. This is not a claim of
priority.
