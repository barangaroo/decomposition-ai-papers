# All-m log-concavity of Möbius multichain counts for matroids of rank at most 8, with a sharp rank-9 barrier for convex-hull methods (computer-assisted)

Preprint, not peer reviewed.  
Author: Aditya Reddy Pullagurla (decomposition.ai)  
Date: 2026-12-06  
Reserved DOI: 10.5281/zenodo.24889224

## Contents

- `paper/paper.pdf`, `paper/paper.tex`, `paper/paper.md` — the manuscript (Theorems 1 to 5, proofs, verification, scope and limits, references).
- `data/certs/` — 38 integer Weak-Bruhat cover-edge flow certificates `flow_r{r}_m{m}.txt` for `3 <= r <= 8`, `2 <= m < m0(r)`, and `manifest.txt` (about 12 MB).
- `verify/verify_py.py` — exact verifier 1 (Python standard library; `int` and `fractions.Fraction`; no floating point).
- `verify/verify_cpp.cpp` — exact verifier 2 (C++17, `__int128_t` and a base-10^9 BigInt class), sharing no code with verifier 1.
- `verify/test_tamper.py` — mutation tests: 12 corrupted certificates, each of which both verifiers must reject.
- `verify/generate_certificates.cpp` — generator of the certificates (Dinic max-flow on the right weak Bruhat order, 64-bit integers).
- `lean/DualChowLogConcavity.lean` — Lean 4.36.0 file, no Mathlib, no `sorry`, no `native_decide`.
- `run_all.sh` — runs the four verification layers.
- `logs/` — logs of a run of `run_all.sh` on a fresh unzip of this archive.
- `REFEREE.md` — independent referee reports (Rounds 1 to 3). `SELF_CHECK.md` — release self-check and change log.

## Results (see the paper for exact statements and scope)

1. **Theorem 1.** `M_M(m) = sum_d beta_d(M) C(m+d, r) = (-1)^r Z_M(-m)` (classical, via Stanley EC1 §3.12 and Rota's sign theorem), and a direct-sum amplification showing that a failure of `M_M(m)^2 >= M_M(m-1) M_M(m+1)` would make the dual Chow polynomials of `M^(+)n` fail log-concavity for large `n`.
2. **Theorem 2.** Normalized flag h-vectors of loopless matroids of rank `r` lie in the projection of a totally unimodular Weak-Bruhat filter polytope; strict log-concavity on it is equivalent to the existence of a nonnegative integer cover-edge flow.
3. **Theorem 3 (computer-assisted).** `M_M(m)^2 > M_M(m-1) M_M(m+1)` for every loopless matroid of rank `r <= 8` and every integer `m >= 2`.
4. **Theorem 4.** For every `r >= 9` the convex hull of normalized flag h-vectors of rank-`r` matroids contains vectors with `M(2)^2 < M(1) M(3)` (exact ratio of the example `61/62 PG(8,7) + 1/62 B_9`: 0.989322). No linear or convex-hull inequality on these vectors can prove log-concavity at rank 9 or above. Whether log-concavity holds for all matroids of rank >= 9 is not decided here.
5. **Theorem 5.** `F*_M(x) = (1+x) H*_M(x) + x H*_Tr(M)(x)` for all loopless `M`; a hyperplane-coalescence formula for `H*` and `F*` extending the paving case of Liu, Wang and Xiao (arXiv:2611.40956v1) to all loopless matroids; a rank-4 incidence identity. Conjecture 7.3 of Caiolo, Ferroni and Hoster (arXiv:2605.28474v1) is not proved for non-paving matroids.

## How to verify

Needs `python3`, a C++17 compiler (`c++`), and, for layer 4 only, Lean 4.36.0 (`$HOME/.elan/bin/lean` or `lean` on `PATH`; set `LEAN_BIN` to override).

```bash
bash run_all.sh
```

Tested on an Apple M5 Max (macOS), single thread, Python 3.9.6, Apple clang 21.0.0, Lean 4.36.0. Runtime: see `logs/run_all.time` (about 4 s).

Expected output, in order:

1. `verify/verify_py.py` exits 0: 5 of 5 sections, all 38 of 38 flow certificates verified, Taylor positivity for `r = 2..8` and minimality of `m0(r)`, the Theorem 4 checks, Theorems 1 and 5 on explicit lattices. Smallest certified ratio `1031741968201/1000000000000` at `r = 8, m = 13`.
2. `verify/verify_cpp.cpp` compiles with `-O3 -std=c++17 -Wall -Wextra -Werror` and exits 0: 4 of 4 sections, 38 of 38 certificates.
3. `verify/test_tamper.py`: baseline certificates accepted by both verifiers, 12 of 12 mutations rejected by both. Last line: `ALL 12 ADVERSARIAL TAMPER MUTATIONS CAUGHT BY BOTH INDEPENDENT VERIFIERS (12/12).`
4. Lean prints `#print axioms` for six theorems: `propext`, `Classical.choice`, `Quot.sound` only (the rank-9 chord theorem uses none).

Optional: regenerate the certificates (about 10 s): `c++ -O3 -std=c++17 verify/generate_certificates.cpp -o gen_certs && ./gen_certs data/certs`.

### What the code checks and does not check

The verifiers check the 38 finite certificates, the `r <= 8` Taylor polynomials, the finite witnesses of Theorem 4 and the `r <= 20` chord inequality, and Theorems 1 and 5 on explicit small lattices. The Lean file proves the AM-GM and filter-telescoping steps, rank-2 log-concavity for all `m`, one hard-coded 6-vertex rank-3 instance, and the rank-8 and rank-9 chord statements; it does not formalize `S_r` or Weak-Bruhat order. The general proofs (Theorem 1 amplification, the containment in Theorem 2, the `r >= 21` tail of Theorem 4, Theorem 5) are on paper and are not machine-checked. The exploratory sweeps in Section 4 of the paper are not reproducible from this archive.

## Licence

CC BY 4.0 (see `LICENSE`). All files in this archive are the author's own work; no third-party code is included.

## AI disclosure

Text and code were produced with substantial help from AI systems; the author directed the work.
