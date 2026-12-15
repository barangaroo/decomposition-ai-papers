# Self-check: alg2-f13-fuglede-apolarity v1 (WRITING_STANDARD.md)

Date: 2026-12-06. The draft id and reserved DOI are recorded next to the archive (`draft_id.txt`), not inside it.

## Gates
- [x] `claim_check.py` on paper, description, metadata and README: 0 BANNED; every REVIEW hit justified below.
- [x] `cite_check.py` on paper, description and metadata (online, 2026-12-06): 4 arXiv ids and 6 DOIs, 0 NOT FOUND, 0 UNCHECKED. Printed titles match the cited works.
- [x] Independent referee: `REFEREE.md` (round 1, PUBLISHABLE WITH CHANGES) and `REFEREE_ROUND2.md` (round 2, PUBLISHABLE).
- [x] Every referee change applied (list below). Nothing was added to the mathematics after round 2. Packaging edits after round 2: title, author block, two sentences giving the theorem numbers of the cited preprint (round-2 non-blocking note), removal of an internal-identifier metadata key from the certificate generator and file (the generator and certificates are regenerated and compared in the fresh run below).
- [x] Package unzipped into a fresh folder and `bash run_all.sh` rerun there: exit 0 (see `logs/run_all.log`, from the staging run, and the fresh-unzip run of the final zip recorded outside the archive).
- [x] `zenodo_api.py show` md5s equal local `md5 -q` (recorded outside the archive, in `MD5SUMS.txt` and `show_pre.out`).

## Key values and scope match their source
- Title = Theorem 1 (no spectral subset of F_13^3 with 91 elements) plus the headings of Theorems 2-4; nothing stronger than the theorems. Theorem 1 is computer-assisted, as its statement says. The Lean file proves only ten integer/polynomial inequalities, and the paper says so (Section 4).
- Numbers in the paper's tables (planar DFS node counts, Macaulay table, orbit sizes 91, 182, 546, 1092, 1092, 9 normalized 7-point sets, 28 mu_3-crosses, 430,416 grids, 5,565 expander pairs) are produced and asserted by `generate_certs.py`, `verifier_v1_py.py` and `verifier_v2_cpp.cpp`; see `logs/run_all.log`.
- Cardinalities 39, 52, 65, 78 in F_13^3 are stated as not excluded.

## Citations and prior work
- Every id looked up on 2026-12-06 with `cite_check.py` (arXiv API, Crossref/DOI). Round 1 and round 2 referees also checked all ten identifiers by HTTP.
- Theorem/proposition numbers read in the source (versions as cited): Malikiosis arXiv:2212.13592v1 Thm 1.4; Ferguson-Iosevich arXiv:2610.30712v1 Thm 1.1, 1.3, 14.1, Lemmas 8.2, 8.4, 8.5, Prop. 8.6, 13.1; Fallon-Mayeli-Villano arXiv:1902.02936v2 Cor. 3, 5; the author's preprint doi:10.5281/zenodo.24829811 Thms 1-3, 6, 8, 9 and Cor. 4(1). Not re-read in the original printings: Macaulay 1927, Fuglede 1974 (stated in the paper).
- Strongest baselines: Malikiosis (130, 143, 156), the author's preprint (104-156 and 26), Ferguson-Iosevich (F_11^3 proved). Prior-work search dated 2026-12-06 (arXiv, Crossref, Semantic Scholar citers, Zenodo, web), stated in the paper as "not a claim of priority".
- Borrowed methods credited in the paper (Section 1, "Credit to prior methods").
- Related lab records: doi:10.5281/zenodo.24829811 (cited and listed as a related identifier). The F_2^8/F_2^9 records are not about F_13^3 and are not cited.

## Verifiers
- Every PASS printed comes from an assertion (`assert`/`throw`); a failing check exits non-zero and `run_all.sh` stops (`set -e`). No saved flags are read: the certificates are regenerated and compared field by field.
- Mutation tests: 14/14 (Python: 8 mathematical relaxations, 6 JSON-field corruptions) and 10/10 (C++) are rejected as required.
- What the verifiers do not check (stated in the paper, Section 4): Fourier orthogonality, Macaulay's theorem and the general arguments are prose; the Lean file covers ten inequalities only.
- Runtime. Staging run on Apple Silicon macOS (Python 3.9, Apple clang, Lean v4.36.0), `bash run_all.sh`: 77.7 s wall, 65.4 s user, exit 0. The paper quotes 85.70 s wall / 61.96 s user from the source-tree run after a clean Lean rebuild; the figures differ by machine load and are not a claim.

## claim_check REVIEW hits (all 0 BANNED)
- paper.md:17 "first non-vanishing homogeneous moment form": degree ordering of the moment forms, not a priority claim.
- paper.md:29 "equivalently, the characters ... form an orthogonal basis": exact equivalence of H H^* = |E| I with orthogonality of the character basis on L^2(E).
- paper.md:56 "equivalently, F_d^E in I(U_E)_d = ker V_d(U_E)": definitional (vanishing on U_E is membership in the kernel of the Veronese evaluation matrix).
- paper.md:190 "First we prove c_E <= 1": order of proof steps.
- paper.md:239 "Proposition 13.1 of arXiv:2610.30712v1": read in the source of v1; version cited.
- description_v1.html:1 and metadata description "first non-vanishing moment form": same as paper.md:17.
- metadata_v1.json title: Unicode math in the title is the owner's rule (titles in Unicode, descriptions in LaTeX); the description uses LaTeX.
- README.md:30 "first `lake build`" and README.md:36 "first failing assertion": ordinary sequence words.

## Referee changes applied
1. Citations corrected (Malikiosis title; Fallon-Mayeli-Villano online date; Ferguson-Iosevich theorem numbers, Prop. 8.6 name, Lemma 8.5; versions and DOI for Aten et al.).
2. Published preprint doi:10.5281/zenodo.24829811 credited in place of internal references (Thms 1-3, 6 with the single-C-program caveat, 8, 9).
3. Both verifiers run the normalized 7-point |D| <= 5 classification, the PGL(2,13) orbit partition of the 3,003 six-subsets and full K = 8 uniqueness; the Python verifier checks every certificate field and rejects float tokens.
4. Arithmetic fixed (8,239,764 and N_E >= 106); dual spaces clarified.
5. Internal identifiers and paths removed; Lean docstrings narrowed; author and AI disclosure added.
6. Round-2 note: the origin of m = 8 (Theorem 1 and Corollary 4(1) of the cited preprint) is now stated in Section 1; the leftover internal metadata key was removed from the generator and certificates.

## Not done / open (also in the paper's Scope section)
- Cardinalities 39, 52, 65, 78 in F_13^3 are open; |E| = 26 rests on the cited preprint, with its single-C-program caveat.
- No human specialist has read the proofs.
