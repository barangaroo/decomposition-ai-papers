> **Correction (22 December 2026).** The value R(K_{2,5}, K_{2,8}) = 22 is NOT new. It was announced earlier in
> *ramsey-cells* (alejandrozarco), Zenodo 10.5281/zenodo.23196590, v1.0 of 6 October 2026. The prior-art check
> recorded below missed it. This package is an independent second proof. Read every "NEW exact value" below accordingly.

# Exact value: R(K_{2,5}, K_{2,8}) = 22

**Classification: NEW (exact value).** The previous bounds were 22 ≤ R ≤ 23. The lower bound is
already known; this package proves the new upper bound R ≤ 22.

PRIOR-ART (checked 2026-12-22): no prior settlement. DS1 rev.18 (24 Apr 2026) Table IVc still lists 22–23 [LoM3]. Liu–Du, Graphs Combin. 41 (2025) 30, is asymptotic only, R(K_{m,αn},K_{m,n}) = ((α^{1/m}+1)^m+o(1))n, and DS1 cites it for that alone. D'Ambrosio–Vergeres (Zenodo 21878985, Aug 2026) treat only near-diagonal pairs R(K_{2,n-1},K_{2,n}). Stevanović–Stanković (Zenodo 25480691, 21 Dec 2026) improve the neighbouring cells K2,4/K2,11 and K2,7/K2,10, not (5,8). Zenodo, arXiv and GitHub searches found nothing else. **Classification: NEW exact value.**

## Statement

**Theorem.** R(K_{2,5}, K_{2,8}) = 22. In other words:

1. **Upper bound.** Every red/blue colouring of the edges of K_22 contains a red K_{2,8} or a blue K_{2,5}.
2. **Lower bound.** Some red/blue colouring of K_21 has no red K_{2,8} and no blue K_{2,5}.

**Colour convention.** This is the convention used throughout the source work: `src/enc.py`,
`notes/lemmas.md` and `witness/check_lower.py`. BLUE goes with K_{2,5} and RED goes with K_{2,8}.
In the CNF, the edge variable x(u,v) = 1 means uv is RED. A colour class contains K_{2,m} exactly
when two vertices u ≠ v have at least m common neighbours in that colour; the colour of uv itself
does not matter. So a colouring of K_n avoids both graphs exactly when every pair u ≠ v satisfies

    red codegree  r(u,v) = |N_R(u) ∩ N_R(v)| ≤ 7     (no red K_{2,8})
    blue codegree b(u,v) = |N_B(u) ∩ N_B(v)| ≤ 4     (no blue K_{2,5})

Because the two colour names can be swapped, this is the same as the usual statement for
R(K_{2,5}, K_{2,8}).

**Previous bounds.** 22 ≤ R(K_{2,5}, K_{2,8}) ≤ 23, from Lortz–Mengersen, *J. Graph Theory* 43
(2003) [LoM3]. Radziszowski's dynamic survey DS1 rev. 18, Table IVc, still lists the value as 22–23.

| half | statement | status | depends on |
|---|---|---|---|
| lower | R ≥ 22 | known; witness re-checked here | an exact integer check (`witness/check_lower.py`) |
| upper | R ≤ 22 | **new** | lemmas A–M (written proofs in `notes/lemmas.md`), nauty cube lists, 2874 LRAT proofs each checked by cake_lpr |

## Lower half: the 21-vertex witness

`witness/circ21.txt` is the circulant colouring C_21(S). The edge ij is RED iff
(j − i) mod 21 ∈ S = {1, 3, 4, 5, 6, 9, 12, 15, 16, 17, 18, 20}. The colouring has red degree 12
and blue degree 8. Its maximum red codegree is 7 and its maximum blue codegree is 4, so it has no
red K_{2,8} and no blue K_{2,5}.

One-line check (standard library only, under a second):

    python3 witness/check_lower.py witness/circ21.txt

The checker was written from scratch for this package. It also rebuilds C_21(S) from its definition
and confirms that the file is exactly that circulant. `CHECK_OUTPUT.txt` holds its output, the
witness sha256, and two negative controls that the checker rejects.

## Upper half: proof architecture

Assume a colouring of K_22 with r ≤ 7 and b ≤ 4 for every pair. Let d_v denote the BLUE degree.
Every lemma has a written proof in `notes/lemmas.md`.

**Counting lemmas.** These are proved in writing, and `python3 src/audit.py coverage` re-checks
their arithmetic.

- **A (pair cap):** b(u,v) ≤ min(4, d_u + d_v − 13 − 2a(u,v)).
- **B (vertex penalty):** for every v, the penalty sum pen(v) ≤ d_v² − 18 d_v + 84.
- **C (degree range):** every d_v is in [7, 11].
- **D and H (second moments around vertex 0):** used as CNF constraints. Encoding `gen3` uses
  Lemma D; encoding `gen4` uses Lemma H, which applies the exact caps.
- **E (edge count):** 186 ≤ S = Σ d_v ≤ 212. Hence Δ := max d_v ∈ {9, 10, 11}.
- **F (Δ = 11):** G_B[N_B(0)] is 4-regular.
- **G (Δ = 9):** all degrees are 8 or 9, and G_B[N] has max degree ≤ 3, with further conditions.
- **J (Δ = 10, δ = 7).**
- **K (Δ = 10, δ ≥ 9):** an identity that leads to the (iii-A)/(iii-B) split. In (iii-B) the
  degree-10 vertices form a red clique of size k ∈ {2, 4, 6}.
- **L (Δ = 10, δ = 8).**
- **M:** the "all neighbours have degree 9" cases (9-1), (ii-1) and (iii-1).

**Case tree.** `src/audit.py` (`required_leaves`) encodes the case tree exactly. Each line below is
a family of cube leaves. A cube fixes the blue graph induced on N = N_B(0) to one graph from a
nauty list.

| case | family | cubes | cube list |
|---|---|---|---|
| Δ = 11 | `c11` | 266 | `geng -d4 -D4 11` (all 4-regular graphs on 11 vertices) |
| Δ = 9, (9-1) | `c91` | 123 | `geng -D3 9 12:13` |
| Δ = 9, (9-2) | `c98` (vertex 0 of degree 8); alternatively `c9`_i or `c92`_i for every i < 790 | 46 (or 790) | `geng -D2 8` (or `geng -D3 9` filtered) |
| Δ = 10, δ = 7 | `ci` | 29 | `geng -D2 7` |
| Δ = 10, δ = 8, (ii-1) | `cii1` | 123 | `geng -D3 9 12:13` |
| Δ = 10, δ = 8, rest | for each Lemma-L cube i < 420: `cii`_i, or `cii2`_i, or (`ciib`_i plus all 46 `ciia`) | 420 groups | `geng -D3 8` (≤ 4 isolated vertices); `ciia`: `geng -D2 8` |
| Δ = 10, δ ≥ 9, (iii-1) | `ciii1` | 123 | `geng -D3 9 12:13` |
| Δ = 10, δ ≥ 9, (iii-2,A) | `ciiiA` | 906 | `geng -D4 10 19:20` filtered |
| Δ = 10, δ ≥ 9, (iii-2,B) | `iiiB_k{2,4,6}_d{0..7}` | 24 | k ∈ {2,4,6} × 8 deficit partitions |

Five hard leaves are split further by pure case distinctions on 4 or 5 edge colours, with no lemma
involved: `c98_0042`, `ciia_0042`, `ciib_0096`, `ciib_0169` and `ciib_0338`. The branches are listed
in `notes/splits.json` and `notes/splits_human.txt`. The audit checks by enumeration that the
branches cover every assignment (`split_covers`). The entry for `c98_0042_s15` comes from a nested
split that was abandoned. It is harmless, because s15 also has its own direct proof.

**Totals.**

- The case tree has **2804 case groups**.
- **2972 leaf CNFs** were regenerated from the generators. All of them match the sha256 recorded
  at solve time (`AUDIT/cnfsha.out`, per-leaf list in `AUDIT/cnfsha_per_leaf.txt`).
- **2874 LRAT proofs** were re-checked with **cake_lpr**, a formally verified (CakeML) LRAT
  checker. Every one reported `s VERIFIED UNSAT` against its freshly regenerated CNF
  (`AUDIT/audit_proofs.txt`).
- `python3 src/audit.py tree` finds all 2804 groups covered **using only these re-checked leaves**
  (`AUDIT/tree_final.out`).

98 further recorded leaves (c9/c92/c98) are redundant alternatives for (9-2) and were not
independently re-checked; the proof does not use them.

Verified leaves by family:

| family | c11 | c9 | c91 | c92 | c98 | ci | cii | cii1 | cii2 | ciia | ciib | ciii1 | ciiiA | iiiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| leaves | 266 | 569 | 123 | 124 | 61 | 29 | 100 | 123 | 126 | 61 | 239 | 123 | 906 | 24 |

The counts for c98, ciia and ciib include 80 split-branch leaves.

**Symmetry breaking (lex-leader under block groups).** In each case, vertex 0 and N = N_B(0) are
fixed. In the cube cases, G_B[N] is also fixed to the listed graph H. What remains is the block
group: Sym(M) with M = V ∖ ({0} ∪ N) for cubes, Sym(N) × Sym(M) for monolithic instances, and the
finer product of Sym(blocks) for iii-B. Within that group the encoding takes the lexicographically
largest assignment (x = 1 for red, edges ordered row by row). It imposes x ≥_lex σ(x) only for
adjacent transpositions σ = (i, i+1) inside each block. This is sound because the lex-largest member
of every orbit satisfies all of these constraints. The extra case conditions, such as (9-2), (ii-2)
and (ii-β), are invariant under the block group. The auxiliary-variable definitions are one-sided
and are satisfied by every genuine solution. On n = 21, where solutions exist, the encodings were
checked to be SAT (`src/validate21b.py`). The referee also checked them at smaller parameters (see
below).

## Trust base

- **CaDiCaL 3.1.1** (git 601d873c26b9061c6f35a5a39d59a18ed175010e) is used only to **produce**
  proofs: `cadical -q --lrat --binary=false leaf.cnf leaf.lrat`. It is not trusted.
- **cake_lpr** (github.com/tanyongkiam/cake_lpr, git 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2;
  binary sha256 aead83bc…8155) is the only trusted proof checker. It was formally verified in
  CakeML.
- **nauty 2.8.8** `geng` and `labelg` produce the cube lists. `audit.py coverage` re-derives every
  family:
  - It re-checks the lemma condition on each listed graph.
  - It compares the list, as isomorphism classes via `labelg`, with an exhaustive scan of all graphs
    on 7, 8 and 9 vertices (`geng` without degree bounds). For `ciiiA` it scans all 1,889,887 graphs
    on 10 vertices with 19–20 edges.
  - **The completeness of c11 rests on nauty alone, plus the known count of 266** 4-regular graphs
    on 11 vertices (265 connected, OEIS A006820, plus K_5 ∪ K_6−M; `geng -u -d4 -D4 11` reports 266).
- **python-sat (pysat 1.9.dev27)** provides the cardinality encodings: `CardEnc`, with a sequential
  counter for the codegree bounds. The degree totalizers are hand-written in `src/gen2.py`. Its clauses are part of the trusted CNF generation, as are the
  generators in `src/`.
- **The written lemmas** (`notes/lemmas.md`) and the case split reduce the theorem to the leaf CNFs.
  This step is a mathematical argument that a reader must check. Its arithmetic is machine-checked by
  `src/lemmaC_check.py`, `src/lemmaE_check.py` and `audit.py coverage`.

## Referee verdict

**Verdict: the proof holds.** The independent referee re-ran the following. Their files are in
`AUDIT/referee/`.

- **Coverage audit:** `coverage.out` is identical to `AUDIT/coverage_final.out`.
- **Proof re-checks:** 95 leaves (`sample.txt`). These were a random sample across all families,
  plus several split branches and late leaves (`ciia_0043`, `ciia_0045`, `cii1_0099`, ...). The referee's own `recheck.py` regenerated each CNF,
  matched the CNF and proof hashes, and ran cake_lpr directly. Result: 95/95 OK (`recheck.jsonl`,
  about 5.2 GB of proof data).
- **Independent encoder:** the referee wrote a naive encoder (`myenc.py`) and checked it on small
  bipartite Ramsey numbers with drat-trim (`small1.out`, `small2.out`). Results:
  R(K_{2,3},K_{2,4}) = 12, R(K_{2,4},K_{2,4}) = 14, R(K_{2,3},K_{2,5}) = 13,
  R(K_{2,2},K_{2,4}) = 9 (SAT at 8 in `pipe2.out`), R(K_{2,2},K_{2,5}) = 11 and R(K_{2,4},K_{2,5}) = 16, with SAT witnesses
  verified exactly below each value.
- **Project generators on small cases:** the referee ran the project's `gen3`/`gen4` generators,
  with Lemma B, the lex-leader constraints and the vertex-0 maximum-degree split, on small cases
  (`pipe2.out`, `pipe3.out`). The union over D is SAT just below the known value and UNSAT at it,
  up to R(K_{2,5},K_{2,6}) = 20.
- **Tamper-test scripts:** `tamper.py` (drop or flip the last cube unit, drop a proof line) and
  `tamper2.py` (drop a proof line used by the final step) are included. Their console output was not
  saved to a file, so this package does not record their results.

Minor issues. These were collected from the source audit record during packaging. None of them
affects soundness.

1. c11 completeness depends on nauty `geng` alone, cross-checked only against the count 266. All
   other families were compared against an exhaustive scan.
2. The solve-time logs recorded only 16-hex prefixes of the LRAT sha256. `PROOF_HASHES.tsv` now
   gives full hashes. All 2874 match their recorded prefixes.
3. `logs/audit_proofs.txt` contains one transient `FAIL` line for `c91_0096` (empty cake_lpr
   output, which means the process was killed) and one `NO-PROOF` line for `cii1_0099`. Both leaves
   have later `OK` lines. `tree` counts only `OK` lines.
4. 98 recorded c9/c92/c98 leaves were never independently re-checked. They are redundant
   alternatives that the proof does not use.
5. The sources hard-code the absolute path of the original work directory (`ROOT`/`GENG`/`T` in
   `audit.py`, `cubegen.py`, `runner.py`, `cube9.py` and `cake.sh`). See "How to reproduce".
6. `notes/splits.json` contains the abandoned nested split `c98_0042_s15`. It is harmless.
7. The automorphism-based constructive search for a 22-vertex colouring (`src/aut.py`) kept no proof
   logs. That search is not part of the proof.

**Referee's verdict:** holds, with no soundness hole found. The referee was an independent agent, and its scripts are in
`AUDIT/referee/`. It re-derived every lemma by hand: identity (1), Lemmas A–M, the degree range S ∈ [186,212] (so Δ ∈ {9,10,11}),
the iii-B deficit partitions, every split, and the lex-leader symmetry breaking under the block groups. It also reviewed the
encoder and cube-generator code, ran the pipeline on smaller instances with known answers, and re-checked a random sample of
leaves with cake_lpr (`recheck.jsonl`: 95/95 OK), plus 2 proofs with the independent checker lrat-check. Its minor issues, none
affecting soundness:
(i) `logs/audit_proofs.txt` holds 2 stale non-OK lines (an OOM-killed c91_0096 run and an early NO-PROOF for cii1_0099); both
leaves have later OK lines, and `tree` reads OK lines only.
(ii) A README figure was stale (cnfsha "2680"; the current count is 2972).
(iii) The prose of Lemma L says pen(0)=0, but each non-neighbour of degree 8 adds 1; the proof only needs pen(0) ≥ 0.
(iv) The completeness of the c11 family rests on nauty, cross-checked against the known count of 266.
(v) The tamper-test outputs were not saved, so this package does not claim them.

## How to reproduce

The leaf CNFs and the gzipped LRAT proofs (about 24 GB together) are **not** included. The CNFs
are regenerated deterministically from `src/`, and `PROOF_HASHES.tsv` pins every one.

1. **Tools.** Put them under `<root>/tools/`, as `src/` expects:
   - `tools/cadical/build/cadical`: CaDiCaL at commit 601d873c26b9061c6f35a5a39d59a18ed175010e (3.1.1).
   - `tools/cake_lpr/cake_lpr`: cake_lpr at commit 2f20b1486c7c22d9e78417c6e956004b3f0bf1f2.
   - `tools/nauty/geng` and `tools/nauty/labelg`: nauty 2.8.8.
   - Python 3 with `python-sat` (pysat 1.9.dev27) and `networkx`.

   Then set the path constants to your checkout: `ROOT` in `src/audit.py` (line 15), `GENG` in
   `src/cubegen.py`, `ROOTSH`/`T` in `src/runner.py`, the geng path in `src/cube9.py`, and `D` in
   `src/cake.sh`.
2. **Lemmas and cube families.** Run `python3 src/audit.py coverage` and compare with
   `AUDIT/coverage_final.out`.
3. **Regenerate leaf CNFs.** `audit.gen_leaf(name, None)` returns the candidate CNF bytes for a
   leaf. For runner families it returns both the `gen3` and `gen4` variants, so keep the one whose
   sha256 equals the `cnf_sha256` column of `PROOF_HASHES.tsv`. For example:

       python3 -c "import sys,hashlib; sys.path.insert(0,'src'); import audit; \
         want={l.split()[0]:l.split()[1] for l in open('PROOF_HASHES.tsv') if not l.startswith('#')}; \
         nm='ciiiA_0079'; c=[c for c in audit.gen_leaf(nm,None) if hashlib.sha256(c).hexdigest()==want[nm]][0]; \
         open(nm+'.cnf','wb').write(c)"

   `src/runner.py` and `src/split_runner.py` are the original generate–solve–check drivers. They
   use `src/cubegen.py`, `src/cube11.py`, `src/cube9.py` and `src/gen_iiiB_cubes.py`.
4. **Solve.** Run `cadical -q --lrat --binary=false leaf.cnf leaf.lrat` with CaDiCaL at the commit
   above. A fresh run gives a different proof, because CaDiCaL proofs are not bit-reproducible
   across builds and options. `PROOF_HASHES.tsv` identifies the archived proofs; a new proof only
   needs to pass step 5.
5. **Check.** Run `cake_lpr leaf.cnf leaf.lrat`, which must print `s VERIFIED UNSAT`. It needs
   about 4.2 GB of RAM; `src/cake.sh` serialises runs. `python3 src/audit.py proofs --jobs J`
   automates steps 3–5 and writes `logs/audit_proofs.txt`. That command also needs the solve-time
   `logs/res*.txt` files and the proof directories, which are not shipped here.
6. **Coverage of the case tree.** Run:

       mkdir -p logs && cp AUDIT/audit_proofs.txt logs/ && python3 src/audit.py tree

   The expected output is `case-tree leaves required: 2804 groups; covered by re-checked proofs: 2804;
   missing: 0` and `ALL CASES COVERED (R(K_{2,5},K_{2,8}) = 22): True`. This was tested on the
   packaged `src/` and `notes/`.

During packaging, a sample of leaves (`ciiiA_0079`, `c11_000`, `iiiB_k2_d0`, `ciib_0096_s7`,
`c98_0042_s15` and `c9_204`) was regenerated from the packaged `src/` and matched the recorded CNF
sha256. `ciiiA_0079` was also re-checked end to end with cake_lpr (`s VERIFIED UNSAT`).

## Files

- `witness/circ21.txt` is the 21-vertex colouring (the list of RED edges). `witness/check_lower.py`
  is the stdlib checker, and `CHECK_OUTPUT.txt` holds its output.
- `notes/lemmas.md` holds all lemmas with proofs and the case split. `notes/splits.json` and
  `notes/splits_human.txt` hold the local edge-colour splits.
- `src/` contains the encoders (`enc.py`, `gen2.py`, `gen3.py`, `gen4.py`, `gen_max.py`), the cube
  generators (`cubegen.py`, `cube11.py`, `cube9.py`, `gen_iiiB*.py`), the drivers (`runner.py`,
  `split_runner.py`, `solve_cubes*.sh`, `queue*.sh`, `runq.sh`), the audit (`audit.py`,
  `audit_minlist.py`, `cake.sh`) and the lemma arithmetic checks (`lemmaC_check.py`,
  `lemmaE_check.py`). It also has validation and test scripts (`validate21*.py`, `test_gen*.py`)
  and constructive-search helpers (`aut.py`, `testaut.py`, `degseq.py`, `gauge.py`). `tally.py` is
  superseded by `audit.py`.
- `PROOF_HASHES.tsv` has one row for each of the 2874 leaves with an `OK` line in the audit log.
  Columns:
  - `cnf_sha256`: from the audit log, for the freshly regenerated CNF.
  - `lrat_sha256`: sha256 of the uncompressed LRAT text, recomputed during packaging. All 2874
    match the 16-hex prefix recorded at solve time.
  - `lrat_gz_sha256`: sha256 of the stored `.lrat.gz` file.
- `AUDIT/` contains `coverage_final.out`, `cnfsha.out`, `tree_final.out`, `cnfsha_per_leaf.txt`,
  `audit_proofs.txt` (the full re-check log) and `make_proof_hashes.py` (the script that built
  `PROOF_HASHES.tsv`). `AUDIT/referee/` holds the referee's run outputs and scripts.
