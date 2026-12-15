# Self-check: weyl-cusps-bcc-e8-leech v1 (WRITING_STANDARD.md)

Date: 2026-12-06. Draft id: 24889171. Reserved DOI: 10.5281/zenodo.24889171.

## Gates
- [x] `claim_check.py` on paper, description, metadata, README: BANNED = 0; the 2 REVIEW hits are listed below.
- [x] `cite_check.py` on paper, description, metadata: 3 arXiv ids and 1 other DOI resolve (printed titles match); 0 UNCHECKED. The only NOT FOUND is the record's own reserved DOI, which resolves after publication (same exception as in earlier records). With that one DOI line removed, 0 NOT FOUND.
- [x] Independent referee reports saved as `REFEREE.md` (Round 1: PUBLISHABLE WITH CHANGES; Round 2: PUBLISHABLE).
- [x] Every referee change applied (list below).
- [x] Packaging changes after Round 2 (file renames, one parenthetical, header lines) touch no mathematics; see "Changes made while packaging". The verifier, mutation and Lean layers were rerun after them.
- [x] Package unzipped fresh and every verifier rerun; log in the archive (`logs/run_all.log`) and the replay log kept next to the package.
- [ ] `zenodo_api.py show` md5s equal local `md5 -q`: filled in by the packaging report.

## Key values and scope match their source (§3, §4, §9)
- Title = the main results as the referee left them (spectra and cusp signs for the listed lattices and bodies, computer-assisted). It does not claim local maximality of the 3-ball; Scope item 1 of the paper says Theorem 1 is first order for single-degree harmonics only.
- Numbers in the abstract and description (188847548819188959079/8609344200000000000000, (152/13)^(1/8), (6968/129)^(1/12), (506/9)^(1/12), 979110, 940680) are copied from the paper and match the verifier output lines in `logs/run_all.log` (for example `gamma(K_inf, E8)^8 = 152/13`, `g(2)=979110`, `gamma^12 in [6968/129, 506/9]`).
- Only computed values listed: yes; BCC degrees 4..296 are certified by the verifiers and degrees ≥ 293 by the paper's analytic tail bound.
- Lean scope: stated literally in the paper (finite identities and two universal integer polynomial inequalities; no lattices, norms or harmonics).

## Citations (§7) and prior work (§8)
- arXiv ids looked up on 2026-12-06 with `cite_check.py`: 1212.2551v3, 1301.5895v3 (Kallus), 2609.22887v1 (Li–Zong). DOI 10.5281/zenodo.24527166 (author's earlier record) resolves.
- Sources not read in full: Venkov (1984), Böröczky (1986), Zong (2008), Conway–Parker–Sloane (1982) are cited for their stated results as recalled facts; the paper says Venkov was not read. No theorem numbers are cited.
- Prior-work search, 2026-12-06: arXiv export API (four keyword queries returning only the two Kallus papers) and web. OpenAlex returned HTTP 429 and the Zenodo search API timed out (several retries, also during packaging), so those were not searched; the paper and description say so. Not a priority claim.
- Strongest baselines for the 8-ball (1.41413038, 1.41409673198…) are quoted and Theorems 3 and 4 are labelled as bounds for non-spherical bodies only.
- Venkov attributed for the design properties, as the referee required.

## Verifiers (§10)
- Every success line comes from assertions that can fail. No saved flags are read; each verifier recomputes the values and compares with the certificate.
- Mutation test: 14 corrupted certificates, all rejected by both verifiers (`logs/run_all.log`); a referee run of 8 further mutations was also rejected (Round 2).
- What the verifiers do not check is stated in the paper (Section 4) and the README.

## claim_check REVIEW hits
- `paper/paper.md` references list (two entries): the word "new" occurs inside the verbatim titles of the cited works (Li–Zong, "New lattices with unexpected shallow deep holes"; Pullagurla, "New thinnest known lattice coverings…"). Not a claim.
- `REFEREE.md` (not a public claim; verbatim referee text) contains the word "resolved" and "new" in quoted referee sentences.

## Referee changes applied
Round 1 (all applied; confirmed by Round 2): corrected the Theorem 3 distance bound (‖h₀−w‖² ≥ 2, 25·2⁴ > 57/2); completed the Λ₂₄ lower bound (48 nearest displacements, distance ≥ √3 case); corrected decimals; removed the false "uniquely" and added the O(ε) and complement-separation steps; added exact Gram identities for the rank and kernel claims; fixed convexity and C² uniformity remarks; reframed the Venkov and Conway–Parker–Sloane facts as recalled and attributed, added Kallus, Böröczky, Zong, Li–Zong and the earlier Zenodo record; stripped internal identifiers; made both verifiers assert every certificate field; Lean file prints axioms for all 26 theorems.
Round 2 housekeeping notes, both applied:
1. Corrected the parenthetical about half-integer vectors with ‖h₀−w‖² = 2: there are 64 vectors (½, ±½⁷) of squared norm 2 (even number of minus signs) and 64 vectors (3/2, ±½⁷) of squared norm 4 (odd number of minus signs); checked by enumeration.
2. Added this `SELF_CHECK.md`, justified the REVIEW hits, checked the four IDs that `cite_check.py` had left UNCHECKED because of a local SSL fault (now all resolve), and renamed the internal `geo3_` file names.

## Changes made while packaging (no new mathematics)
- Renamed files and identifiers: `geo3_certificates.json` → `verify/certs/certificates.json`, Lean namespace `Geo3WeylCusps` → `WeylCusps`, certificate schema string `geo3_weyl_cusps_v2` → `weyl_cusps_v2` (edited in the certificate and both verifiers); paths in `run_all.sh` and the paper adjusted.
- Paper: prior-work statement now names the sources actually searched and the two that failed; reserved DOI line; hardware and runtime line replaced with the measured value; `\setminus` replaced by `\backslash` for PDF rendering.
- Rerun after these edits: Python verifier, C++17 verifier, 14/14 mutation tests, Lean (26 theorems, standard axioms only); all exit 0.

## Not done / open (also in the paper's Scope section)
- Theorem 1 is first order for single-degree perturbations; no full local or global maximality statement.
- E₈ result is at undeformed E₈; effect of full SL₈(ℝ) relaxation is open.
- Theorems 3 and 4 do not improve γ\*(B₂⁸) or γ\*(B₂²⁴).
- Analytic steps are on paper only. No human specialist has read the proofs.
