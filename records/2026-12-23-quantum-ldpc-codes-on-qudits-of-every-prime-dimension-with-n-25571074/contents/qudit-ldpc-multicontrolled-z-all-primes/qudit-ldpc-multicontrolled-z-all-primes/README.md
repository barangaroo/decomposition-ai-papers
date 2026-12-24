# Quantum LDPC codes on qudits of every prime dimension with near-linear distance and addressable transversal multi-controlled-Z gates, assuming unrefereed Tan–Zhu work

Aditya Reddy Pullagurla (decomposition.ai), 23 December 2026. DOI: 10.5281/zenodo.25571074. Preprint, not peer reviewed.

**Conditional record.** Theorems 1 and 5 and Corollaries 2 and 3 assume three inputs (Section 2.2 of the paper):
(I1) uniform product expansion of Reed–Solomon codes on coprime-degree subfield grids in characteristic p, which holds if
the statements and proofs of the Tan–Zhu product-expansion manuscript outside its Lemma 4.1 and Theorem 4.9 are correct over an algebraically closed field of characteristic p (the hypothesis of Corollary 3(2) of doi:10.5281/zenodo.25461804, quoted verbatim; the manuscript is unrefereed and not on arXiv);
(I2) the correctness of the steps of the unrefereed preprint arXiv:2611.23762v1 (Tan–Zhu) used here unchanged;
(I3) the distance results of Dinur, Lin and Vidick (arXiv:2402.07476v3), proved there in characteristic two, with the signs supplied in the paper.
Theorem 4 is unconditional.

## What is in this archive

- `paper/` — the paper (`qudit-ldpc-multicontrolled-z-all-primes.pdf`, LaTeX source) and `figures/make_fig1.py`,
  which writes the TikZ source `fig1.tex` of Figure 1.
- `verify/` — exact checks (Python 3, standard library only) of the sign, normalisation and arithmetic identities
  used in the proofs, on finite instances: `check_fields.py` (fields), `check_rings.py` (Z/p^rZ and Galois rings),
  `stress_fields.py` and `stress_rings.py` (separately written recomputations), `stress.py` (runs both and
  10 mutation tests), `common.py` (assertion guard). They do not check the paper's proofs or its
  asymptotic statements.
- `PRIOR_WORK_SEARCH_2026-12-23.md` — the dated prior-work search.
- `logs/` — fresh-unzip runs; `SHA256SUMS` — checksums of every file.

## Results (see the paper for exact statements)

- For every prime p, every s >= 3 and every 0 < ε < 1: s-tuples of F_p-qudit CSS codes of length N with bounded
  stabilizer weight, X- and Z-distances Ω(N/(log N)^{s−1}) and at least N^{1−ε} matched s-tuples of logical
  qudits on which any chosen subset of logical C^{s−1}Z_p gates is applied by a subset of one fixed depth-one
  physical layer (Theorem 1; conditional on (I1)–(I3)).
- Magic state fountain (Corollary 2) and, for s = 3, CCZ_p distillation with overhead exponent ε(1+o(1))
  under ideal Clifford operations (Corollary 3; conditional).
- Product expansion over a finite chain ring with constant ((1+1/ρ)^r − 1)^{−1} from constant ρ over the
  residue field (Theorem 4; unconditional), and the analogue of Theorem 1 on Z/p^rZ-qudits (Theorem 5; conditional on (I1)–(I3)).

## How to verify

```
cd verify
python3 check_fields.py   # last line: check_fields: all assertions passed            (3.0 s)
python3 check_rings.py    # last line: check_rings: all assertions passed             (0.1 s)
python3 stress.py         # last line: stress: 10 mutations rejected; independent recomputations agree   (2.4 s)
```

Times from `logs/` (Python 3.15.3, Apple M5 Max). Every script refuses to run under `python3 -O`.
Check the archive with `shasum -a 256 -c SHA256SUMS`.

Text and code were produced with substantial help from AI systems; the author directed the work.
Licences: see `LICENSE` (text CC BY 4.0, code MIT).
