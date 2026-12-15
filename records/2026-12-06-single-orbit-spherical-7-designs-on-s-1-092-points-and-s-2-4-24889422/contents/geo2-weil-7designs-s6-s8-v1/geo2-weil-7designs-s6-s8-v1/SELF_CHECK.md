# Self-check: geo2-weil-7designs-s6-s8 v1 (WRITING_STANDARD.md)

Date: 2026-12-06. Draft id: 24889422. Reserved DOI: 10.5281/zenodo.24889422. State: staged draft, not published.

## Gates
- [x] `claim_check.py` on paper, description, metadata, README: 0 BANNED; REVIEW hits justified below.
- [x] `cite_check.py` on paper and description: 14 arXiv ids and 3 DOIs, 0 NOT FOUND, 0 UNCHECKED; printed titles match the cited works.
- [x] Independent referee: `REFEREE.md` (round 1, PUBLISHABLE WITH CHANGES), `REFEREE_ROUND2.md` (round 2, PUBLISHABLE).
- [x] Every round-1 change applied (see below); round 2 confirmed them.
- [x] Packaging changes after round 2 touch no mathematics and no verifier logic (see below); no further referee pass needed for them.
- [x] Package unzipped fresh in an empty scratch directory; all verifiers rerun there; logs in `logs/`.
- [ ] `zenodo_api.py show` md5s equal local `md5 -q` (see MD5SUMS.txt and the draft check below).

## Key values and scope match their source (§3, §4, §9)
- Title: Theorems 3-5 (single-orbit 7-designs on S^6 and S^8, multi-orbit 9-designs), marked computer-assisted; no Lean claim. The S^8 design is stated as single-orbit and 48 points larger than the 2,400-point multi-orbit design of Delchev and Yordanov.
- Every number in the abstract, theorems and §5 is from the round-2 PROOF text, whose bounds the referee rechecked against fresh verifier output. This release repeats no new rounding.
- Only computed values are listed; negative numerical observations are labelled computational observations, not proofs.

## Citations (§7) and prior work (§8)
- All 14 arXiv ids and 3 DOIs resolved by `cite_check.py` on 2026-12-06 (includes the author's own record doi:10.5281/zenodo.24625972, cited as related work on a different construction; this upload is not a new version of it).
- Theorem, table and example numbers were read in the primary sources by the author and rechecked by the referee (listed in the paper's prior-work section). Unread sources (Delsarte-Goethals-Seidel 1977, Bannai-Damerell 1979/1980, Goethals-Seidel 1981, Sidelnikov 1999) are labelled "as cited in" in the paper and in the description.
- Strongest baselines side by side: 5,400 (Delchev-Yordanov) vs 1,092 on S^6; 2,400 vs 2,448 on S^8; unequal-weight 182 and 914 points acknowledged.
- Search statement dated 2026-12-06, with the OpenAlex and Zenodo API outage stated.

## Verifiers (§10)
- Every `PASSED ALL CHECKS` line follows runtime assertions; no saved verdicts are read.
- Mutation test: `test_tamper.py`, 17/17 corrupted certificates rejected by both verifiers (log in `logs/test_tamper.log`).
- Fresh-unzip runs, Apple M5 Max: `prove_molien_family_law.py` 20/20 primes; `verify_exact_python.py` 9.0 s; `verify_exact_cpp` 42.2 s (compiled `-O3 -std=c++17 -Wall -Wextra -Werror`, 0 warnings); `test_tamper.py` 85.3 s. All exit 0.
- Float-token audit: one grep hit, a trailing comment containing the word "float" in `verify_exact_cpp.cpp`; no executable use.
- What the verifiers do not check is stated in paper §5 and §7 (classical theorems, global completeness at p = 17 and for the multi-orbit 9-designs, prose proofs of Theorems 1 and 2).
- The generator scripts in `tools/` were not rerun.

## claim_check REVIEW hits
- paper line "new" (earlier-record paragraph): the phrase "not a new version of that record"; no novelty claim.
- paper "verdict word" (§6): quotes the verifiers' own final line, printed only after assertions hold.
- paper "first" (§6): "first run" of a timing; no priority claim.
- paper references 4, 7, 14, 16: "Problems", "optimal", "New", "New York" are inside verbatim titles or the publisher city of cited works.
- README "verdict word": same quoted verifier line as in the paper.
- REFEREE files contain the verifiers' `PASSED ALL CHECKS` line as quoted output.

## Referee changes applied (round 1; confirmed in round 2)
1. Pair list for the S^6 9-design deduplicated to 2 distinct pairs; 25 distinct designs in total.
2. C++ homogeneity check added (`sum(exp) == deg`), mutation `M4` added.
3. Theorem 3 completeness: 117-term integer Nullstellensatz certificate for x_0 = 0 emptiness and Bezout count 144; both verifiers match the 8 Krawczyk boxes to the 16 real roots of P_48.
4. Verifier blind spots closed symmetrically (distinctness, metadata, separation and strict strength on all designs, mandatory P_48, Q_24 degree); mutations M1-M7 added.
5. Bounds rounded outward; proof slips in Theorems 1 and 2 fixed.
6. Six citation and prior-art defects fixed; Goethals-Seidel 1981 credited; 9-design lower bounds and prior-work table added.
7. Local paths and internal identifiers removed; author, affiliation, preprint status and AI disclosure added.
Round 2 packaging reminder (bundle `molien_and_structure.py` with `prove_molien_family_law.py`): done.

## Packaging changes after round 2
- Comment in `verify_exact_python.py` reworded (one phrase naming internal scripts removed); no code change. `verify_exact_cpp.cpp` and all certificates are byte-identical to the round-2 versions.
- Verifiers and the five certificates live together in `verify/` (the layout the scripts expect).
- Paper typeset from the referee-approved text with these edits only: reserved DOI, licence line, sentence citing the related earlier record, section 6 (replay commands, fresh runtimes), a scope bullet on the unrerun generator code, table column widths and one display line break.
- REFEREE files: local absolute paths and internal path identifiers replaced by neutral words; no finding changed.

## Not done / open (also in the paper's Scope section)
- Univariate minimal polynomials and global completeness for p = 17 and for the multi-orbit 9-designs are not proved.
- Prose proofs are not formalised in Lean 4.
- OpenAlex and Zenodo prior-work APIs were unavailable on 2026-12-06; the search used arXiv, Crossref and the web.
- No human specialist has read the proofs.
