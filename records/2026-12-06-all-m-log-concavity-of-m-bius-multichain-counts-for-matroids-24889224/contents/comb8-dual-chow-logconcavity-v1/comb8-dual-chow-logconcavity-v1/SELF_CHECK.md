# Self-check: comb8-dual-chow-logconcavity v1 (WRITING_STANDARD.md)

Date: 2026-12-06. Draft id: 24889224. Reserved DOI: 10.5281/zenodo.24889224.

## Gates
- [x] `claim_check.py` on paper (md and tex), description, metadata, README: 0 BANNED. REVIEW hits justified below.
- [x] `cite_check.py` on paper.md, description, metadata: 5 arXiv ids and 1 DOI, 0 NOT FOUND, 0 UNCHECKED (2026-12-06). Printed titles match the cited works. `arXiv:2610.17135` has a v2 (2026-11-30); theorem numbers in the paper were read in v1 and the paper says so.
- [x] Independent referee reports saved as `REFEREE.md` (three rounds). Final verdict, Round 3: PUBLISHABLE.
- [x] Every referee change applied (below).
- [x] Packaging changes after Round 3 (listed below) touch only file locations, the working tag in a file name, comments and the paper title and typesetting. No proof, lemma or verifier logic changed, so no new referee pass; the verifiers' output is unchanged (see "Packaging changes").
- [x] Archive unzipped into a fresh directory and `run_all.sh` rerun there; exit code 0. The run log is `fresh_unzip_run.log` in the record directory; the in-archive logs in `logs/` come from the same package contents before zipping.
- [ ] `zenodo_api.py show` md5s equal local `md5 -q`: checked after upload (see the report that accompanies the draft).

## Key values and scope match their source (sections 3, 4, 9)
- Title = Theorems 3 and 4 together: all-m log-concavity for rank <= 8, and the rank-9 barrier for convex-hull methods (Theorem 4 and Scope item 1 say exactly what "sharp" means: no linear or convex-hull inequality on normalized flag h-vectors reaches rank 9; log-concavity of M_M for all matroids of rank >= 9 is left open).
- Lean: the file proves the AM-GM step, filter telescoping, rank-2 all-m, a hard-coded 6-vertex instance, and the rank-8 and rank-9 chord statements. It does not formalize S_r or Weak-Bruhat order; the paper and README say so. No claim in the title or abstract depends on Lean alone.
- Numbers in abstract, Table 1 and description are copied from the paper source, which the referee checked against verifier output (0.989322, 0.892033, 0.818552, 0.926694, 21168085/24078649, 23222761/26215936, 1031741968201/1000000000000).
- Only computed values are listed. Section 4 values (minimum ratios over families) come from sweep scripts that are not in the archive; the paper now says they are not reproducible from the archive and were not independently re-run.

## Citations (section 7) and prior work (section 8)
- Ids looked up 2026-12-06 with `cite_check.py` (arXiv API, Crossref): 2605.28474, 2610.17135, 2611.37780, 2611.40956, math/0405535, DOI 10.1007/s00454-004-1137-z.
- Theorem, lemma and equation numbers were read in the LaTeX sources by the author and re-read by the referee (Round 1): BCEL v1 (Theorem A, eq. (7), Props 2.4, 2.6, Lemma 2.5, Lemmas 3.7, 3.9), Caiolo-Ferroni-Hoster v1 (Prop. 3.4, Thm 4.9, Conj. 7.3), Liu-Wang-Xiao v1 (Thm 1.2, Prop 2.4, Thm 3.2, Lemma 3.3, eqs. (3.7)-(3.8), Thm 4.7), Nyman-Swartz v2 (Prop 3.1, Lemmas 4.2, 4.3, Prop 4.4). Faustini-Nepal v1 checked for overlap (Section 4 treats F_M, Z_M and the dual left augmented G*_M, not H*, F*, M_M). Not read in the original: Picard 1976 (labelled in the paper; the converse in Theorem 2 is the only place it is used, and Theorem 3 does not depend on it). Stanley EC1 Sections 3.12-3.13 cited as the classical source and credited for Theorem 1(2).
- Strongest baseline: BCEL (ordinary Chow, zeta multichain counts) and Liu-Wang-Xiao (dual Chow, paving case). Known-bound check: Theorem 1(2) is classical and credited as such; the paper claims no priority.
- Search statement (dated 2026-12-06; arXiv, OpenAlex, Zenodo, web) is in Section 1 of the paper.

## Verifiers (section 10)
- Every PASS line comes from an assertion that can fail; no saved verdicts are read. Mutation test: 12 corrupted certificates (flow decrement, flipped edge, negative flow, duplicate edge, non-cover edge, 4BE <= A^2, tightened E, dropped edge, trailing tokens, 32-bit and 128-bit wraparound, large-m overflow), all rejected by both verifiers.
- The paper states what the verifiers do not check: the general proofs, the Nyman-Swartz containment, the r >= 21 tail of Theorem 4, Theorem 5 in general, and (for Lean) S_r and Weak-Bruhat order.
- Runtime and hardware: about 4 s on an Apple M5 Max, single thread (`logs/run_all.time`).

## claim_check REVIEW hits
- Paper lines containing "Theorem 3.2 / Lemma 3.3 / Theorem 1.2 / Conjecture 7.3" of other works (paper.md lines 25, 45, 178, 358, and the abstract item 1; paper.tex 164, 208, 287): numbers read in the source versions named in Citations above; each is given with its arXiv id and version.
- paper.md line 19 (Stanley section 3.12): classical textbook source, credited in the text; not claimed as ours.
- paper.md line 179, paper.tex 596 ("always real-rooted"): proved in the same sentence for loopless simple rank-4 matroids (Gamma_M is linear with positive coefficients).
- paper.md line 216, paper.tex 719 ("always a minimal labeling"): restates the proof of Nyman-Swartz Proposition 4.4 for NBC-bases.
- paper.md line 250, paper.tex 834 ("always satisfies lambda* < 1"): proved in the same sentence for every r >= 2 (f'(1) > 0).
- description_v1.html and metadata description: the numbered statements cited are Conjecture 7.3 of Caiolo-Ferroni-Hoster (arXiv:2605.28474v1), read in the source.
- metadata_v1.json title: Unicode math in the title is the owner rule of 2026-12-04; the claim_check suggestion to use LaTeX applies to descriptions only.
- README.md: "Theorem 5" line cites Liu-Wang-Xiao and Conjecture 7.3 as above.

## Referee changes applied (Rounds 1 to 3)
Round 1 (REVIEW required changes):
1. Theorem 4 ratios replaced by exact verifier values (0.879123 at lambda* = 35265/2463314; 0.885826 at 9/512; 0.989322, 0.892033, 0.818552, 0.926694).
2. Proof gaps closed: lambda* < 1 for all r >= 2; corrected ratio bound R(r+1)/R(r) < 5065/2259 < 9/4 < 3 < L(r+1)/L(r); continuity from q to infinity for r >= 13; converse direction of the rank-4 interlacing criterion by monotonicity of x/(1+x)^2; hypotheses c > 0, positive integers A, B, E, and proper rank-r subsets H.
3. Citations corrected (theorem and equation numbers, titles, versions), Stanley EC1 and Faustini-Nepal added to the references, uncited labels removed.
4. Theorem 1(2) credited to Stanley EC1 section 3.12 and Rota's sign theorem; novelty statement narrowed.
5. verify_cpp.cpp hardened (overflow-checked parsing, token-count checks, bounds before narrowing); mutations 9 to 11 added; 11 of 11 then rejected by both verifiers.
6. Lean scope clarified; internal tags removed; author, affiliation, status line and AI disclosure added.
Round 2:
7. Identity corrected to 3 C(r+2,2) - C(r+3,2) = r(r+2) and L(r+1)/L(r) = 3 + r(r+2)/(3^r - C(r+2,2)).
8. Faustini-Nepal scope corrected (F_M, Z_M, and G*_M; not chain polynomials).
9. verify_cpp.cpp: m bound reduced to 100, overflow-checked multiplication in binom128 and wd[d]; mutation 12 added; 12 of 12 rejected.
Round 3: PUBLISHABLE; one non-blocking packaging note (rename the internal tag in the Lean file name and namespace), applied below.

## Packaging changes after Round 3 (no change to proofs or verifier logic)
- Lean file and namespace renamed from the internal working tag to `lean/DualChowLogConcavity.lean` / `DualChowLogConcavity` (referee's packaging note). Output of `lean` differs from the Round 3 run only in the namespace prefix.
- Directory layout changed to the release layout: `verify/`, `data/certs/`, `lean/`, `logs/`, `paper/`. `ROOT` and certificate paths in `verify_py.py` and `test_tamper.py` and the default directory strings in `verify_cpp.cpp` and `generate_certificates.cpp` updated; `run_all.sh` writes its binary to a `mktemp` directory.
- Paper: title rescoped to what Theorems 3 and 4 prove (the working title also named Theorem 5); typeset to PDF from the Markdown with pandoc and tectonic; Table 1 drops the file-name column (file names follow `data/certs/flow_r{r}_m{m}.txt`); wording "zero floats", "clean-room", "adversarial" replaced; Section 4 states that its sweep scripts are not archived; reserved DOI added.
- Internal exploration scripts (`exploration/`) are not shipped: they import lab-internal modules and carry internal identifiers.
- Referee reports copied with internal working paths and tags removed.

## Not done / open (also in the paper's Scope section)
- Log-concavity of M_M for matroids of rank >= 9 is open; Conjecture 7.3 of Caiolo-Ferroni-Hoster is open for non-paving matroids.
- General proofs are not machine-checked; Lean covers only the parts listed above.
- No human specialist has read the proofs.
