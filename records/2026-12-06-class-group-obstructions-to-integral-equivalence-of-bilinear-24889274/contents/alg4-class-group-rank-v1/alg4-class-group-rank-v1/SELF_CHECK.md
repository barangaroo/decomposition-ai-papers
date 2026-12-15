# Self-check: alg4-class-group-rank v1 (WRITING_STANDARD.md)

Date: 2026-12-06. Package: class-group obstructions to integral equivalence of bilinear schemes over rings of integers, and integral bilinear rank of non-commutative orders (computer-assisted). Preprint, not peer reviewed.

## Gates
- [x] `claim_check.py` on paper, description and metadata: 0 BANNED; every REVIEW hit is justified below.
- [x] `cite_check.py` on paper, description and metadata (online, 2026-12-06): 2 arXiv ids and 11 DOIs found, 0 NOT FOUND, 0 UNCHECKED; each printed title matches the work cited.
- [x] Independent referee reports kept as `REFEREE.md` (round 1: PUBLISHABLE WITH CHANGES) and `REFEREE_ROUND2.md` (round 2: PUBLISHABLE).
- [x] Every round-1 change applied (see `REFEREE_ROUND2.md`, "Verification of Round-1 Blockers"); the three non-blocking packaging notes of round 2 applied (below).
- [x] Changes made while packaging are listed below; they are identifier, path, layout, wording and scope edits and one added related-work paragraph, with no change to any proof, certificate value or verifier assertion. The verifiers' output on the packaged files equals their output on the referee-reviewed files (diff, ignoring timings and the renamed identifiers).
- [x] Package rerun from a scratch directory; log in `logs/run_all.log`. The exact zip was also unzipped into a fresh directory and rerun; its log is kept beside the archive in the staging folder.
- [ ] `zenodo_api.py show` md5s equal local `md5 -q` (checked after upload; see the staging folder).

## Key values and scope match their source (sections 3, 4, 9)
- Title: the paper and the record title name the four results at the level proved: Theorem 1 (criterion and obstructions over $\mathcal{O}_K$), Theorems 3-4 (ranks of orders and group rings, with brackets for $\mathbb{Z}[D_4]$ and $\mathbb{Z}[Q_8]$). The title does not claim exact values of $R_{\mathbb{Z}}(\mathbb{Z}[G])$.
- Theorem 4A of the working draft is stated as the cited classical lemma of Alder-Strassen (Lemma 5.1; Bürgisser-Clausen-Shokrollahi 1997, Ch. 17.2; Bläser-Mayer-Shringi 2023, Lemma 5), in the abstract, section 5, the description and the README.
- Lean statements: stated in paper section 6 and 7; the Bézout witness for $(1+i)\in\mathfrak{p}_2\mathcal{O}_H$ is explicit. Lean covers 7 arithmetic and rank-witness statements; Lemma 2.1, Theorems 1A-1C and 2A and Lemma 5.1 are paper-only.
- Numbers (ranks 14 and 20, 13/13 and six sets, 10 < 11, brackets 16-22, 16-25, 17-21, 17-25, 12/12 mutations, 7/7 Lean theorems) were compared with `data/alg4_certificates.json` and `logs/run_all.log`. Runtimes in the paper (V1 3.09 s, V2 1105 ms, about 9 s total) are the archived log values; the working draft's earlier 20.39 s, 8.32 s and 1.75 s (and "Python 3.12") described a different run and are replaced; this machine runs Python 3.9.6.
- Only computed or proved values are listed. Exact $R_{\mathbb{F}_2}(\mathbb{F}_2[G])$ and $R_{\mathbb{Z}}(\mathbb{Z}[G])$ for $G=D_4,Q_8$ are stated as open within the brackets.

## Citations (section 7) and prior work (section 8)
- Looked up on 2026-12-06 (cite_check against arXiv, Crossref, DataCite): arXiv:1206.5501 (Lysikov, v2), arXiv:2602.13171 (Moran-Schwartz-Yuan, v1), and DOIs of Alder-Strassen 1981, Amitsur-Levitzki 1950, Bläser-Mayer-Shringi 2023, Bürgisser-Clausen-Shokrollahi 1997, de Groote 1975, 1978a, 1978b, Lenstra-Lenstra-Lovász 1982, Makarov 1977, Winograd 1971, and the author's earlier Zenodo record 10.5281/zenodo.24829787.
- Sources read in full versus checked by metadata: as stated in paper section 6 (Moran-Schwartz-Yuan, Howell-Lafon, Lysikov and Bläser-Mayer-Shringi were checked against primary sources by the referee and the author; the classical papers by metadata and standard statements). Shirshov 1957 and Howell-Lafon 1975 have no DOI and are cited from the printed record. No theorem number of a cited source is given except Bläser-Mayer-Shringi Lemma 5, Moran-Schwartz-Yuan Proposition 3 and Open Problem 1 (section 5), which the referee read in the source.
- Strongest baseline and prior work: round-1 referee search (arXiv API, DROPS/LIPIcs, web, Zenodo; 2026-12-06) found no earlier work on Theorems 1A-1C, 2A-2B, 3 or 4B-4C. The earlier record 10.5281/zenodo.24829787 (rational-coefficient criterion) is cited as related work, with the overlap stated: Lemma 2.1 re-proves its lattice-stabilization step.
- Borrowed methods credited: radical substitution (Alder-Strassen; Bläser-Mayer-Shringi), standard identity and word reduction (Amitsur-Levitzki; Shirshov), lattice reduction (Lenstra-Lenstra-Lovász). Search statement is dated in the paper (section 1).

## Verifiers (section 10)
- Every verdict line is printed after assertions in `verify/verifier_v1_py.py` and `verify/verifier_v2_cpp.cpp`; neither reads a saved verdict. `run_all.sh` exits non-zero on any failure.
- Mutation tests: 12 corrupted inputs (T1-T12, including the three referee mutations M1-M3 and an abelian-group substitution), all rejected by both verifiers.
- Not checked, and stated in the paper (section 7): the general proofs; the discovery of the 26 input schemes. `tools/` programs are provenance, not rerun.

## Packaging changes (after referee round 2)
1. Removed the stray "(§7.3)" self-reference in the bibliographic note (paper section 6).
2. Removed the internal project label from the header comment of `lean/Alg4Lean.lean`. Comment-only edit: the Lean build and the axiom audit were rerun and are clean (7/7).
3. Bundled the source schemes as `data/source_schemes.json` so that `run_all.sh` is self-contained. The file contains the four keys the verifiers read (`d4_wedderburn`, `q8_wedderburn`, `d4_rational_schemes`, `q8_rational_schemes`) copied unchanged from the author's earlier computation; other keys of that file (unused here) are omitted.
4. Renamed internal identifiers: the source file (`x77_grok_certs.json` to `source_schemes.json`), the certificate key `theorem_2_x77_arithmetic_census` to `theorem_2_census`, the certificate field `synapse` to `result`, and variable names in the verifiers and tools. Changed absolute and campaign-relative paths to archive-relative paths (`verify/`, `data/`, `tools/`). In `REFEREE*.md` only these identifiers, two scratch-directory paths and the internal-path remark were edited, plus a header note on file naming.
5. Rewrote `run_all.sh` for the archive layout (temporary directory for the C++ binary, `SKIP_LEAN` switch, both JSON files in the float audit).
6. Paper: typeset to PDF with `pandoc --pdf-engine=tectonic`; header block with title, author, affiliation, date, reserved DOI and status line; added the earlier Zenodo record as related work (section 1, references); section 6: "will carry ... obstructions" changed to "may carry ... we expect this but have not studied it", added bullets on the 26 given schemes and on AI-only review; section 7 rewritten with the archived runtimes, hardware and the exact commands; display equations and tables reflowed for the PDF.

## claim_check REVIEW hits
- `paper/paper.md:44, 46, 58` (`equivalently`): Lemma 2.1(1), Lemma 2.1(3) and Theorem 1A(i). Each is a two-way equivalence proved in the text (Lemma 2.1: lattices versus basis matrices over a discrete valuation ring; characteristic-polynomial integrality versus nonnegative valuations of the $\sigma_d$; Theorem 1A(i): the localization and its completion induce the same valuation).
- `paper/paper.md:236` (`PASS`): quoted verifier output, with the sentence stating it is printed after assertions and is not a claim.
- `paper/paper.md:260-261` (`optimal`): verbatim titles of de Groote (1978a, 1978b) in the reference list.
- `metadata_v1.json:5` (Unicode math): the record title uses Unicode math by the owner rule of 2026-12-04; the description uses LaTeX.

## Not done / open (also in the paper, section 6)
- Exact values of $R_{\mathbb{F}_2}(\mathbb{F}_2[D_4])\in[16,22]$, $R_{\mathbb{F}_2}(\mathbb{F}_2[Q_8])\in[17,21]$, $R_{\mathbb{Z}}(\mathbb{Z}[D_4])\in[16,25]$, $R_{\mathbb{Z}}(\mathbb{Z}[Q_8])\in[17,25]$.
- $\mathrm{GL}_4(\mathbb{Q})$-equivalence and quaternion orders with class number above 1.
- Formalization of the general proofs in Lean; review by a human specialist.
