# Every (q+1)-arc in PG(p, q) is a normal rational curve for primes p ≥ 5 and powers q of p with q ≥ 2p + 3, and Chowdhury's Conjecture 1.14 holds in characteristic 3

Companion archive to the preprint of the same title (doi:10.5281/zenodo.24834840; 2026-12-04; preprint, not peer reviewed). Author: Aditya Reddy Pullagurla (decomposition.ai).

## What is proved

Theorems 1–4 of the paper are proved on paper (`paper/segre-arcs-p-plus-1.pdf`, Section 3). In brief:

1. Theorem 1 and Corollary 1.1: for every prime $p \ge 5$ and every power $q$ of $p$ with $q \ge 2p + 3$, every $(q+1)$-arc in $\mathrm{PG}(p, q)$ and in $\mathrm{PG}(q - p - 1, q)$ is a normal rational curve. The proof verifies the column-space condition of Chowdhury (arXiv:1511.03623v3, Theorem 1.12) at $k = p + 1$, $n = 1$. For $q = p^h$ with $h \ge 4$ even, or $h \ge 3$ odd and $q \ne 125$, this statement already follows from known bounds (Ball–Lavrauw 2018; Hirschfeld–Korchmáros 1996); the cases we did not find in the literature are $q = p^2$ ($p \ge 7$) and $q = 125$. The corollary also applies to $q = 25$, which is not counted as new (Chao–Kaneta 2001, not read, treats $23 \le q \le 29$). The MDS size bound of Ball–De Beule (2012) for $k \le 2p - 2$ does not classify $(q+1)$-arcs.
2. Theorem 2 and Corollary 2.2: Chowdhury's Conjecture 1.14 (arXiv:1511.03623v3) for $p = 3$ in all dimensions $k \le 4$ ($k = 4$ proved here; $k \le 3$ follows from Chowdhury's Theorem 1.13), and a conic criterion for $4$-dimensional $7$-arcs in characteristic $3$.
3. Theorem 3: an anti-complementary reduction for $k = p + r$.
4. Theorem 4: the kernel of Fan's operator $D_2^{(1)}$ (arXiv:2610.03740v2) on $6$-arcs, and the rank of $M_G^{\uparrow 1}$ for $5$-dimensional $8$-arcs in characteristic $3$.

Computational Result 5 (exhaustive check over $\mathrm{PG}(4, 27)$ and a computation on Glynn's $10$-arc in $\mathrm{PG}(4, 9)$) is established by the attached code.

## Contents

- `paper/` — preprint source (Markdown) and PDF.
- `verify/reproduce.sh`, `verify/cert_pg4_27_exhaustive.c`, `verify/cert_mds_classify.py` — main verifier (C99 and Python 3 standard library only; exact integer and finite-field arithmetic, no floating point; 7 mutation tests that must fail).
- `verify/independent/` — a second verifier written separately (no shared code): `cleanroom_pg4_27.cpp` (C++17) and `cleanroom_mds.py` (Python 3 + SymPy, the only non-standard dependency), run by `run_independent.sh`.
- `data/` — no stored witness files: every check recomputes its objects from the definitions.
- `logs/` — logs of both verifiers run on a fresh unpacking of this archive (paths stripped).

## How to verify

```bash
bash verify/reproduce.sh                       # needs cc (C99) and python3
pip install sympy                              # only for the independent verifier
bash verify/independent/run_independent.sh     # needs c++ (C++17) and python3 with SymPy
```

The independent runner calls `python3`, or the interpreter named in `PYTHON`. `PYTHON` must be a plain interpreter path (for example `PYTHON=/path/to/venv/bin/python3`), not a command with arguments. With uv, run the script inside the environment instead: `uv run --no-project --with sympy bash -c 'PYTHON=python bash verify/independent/run_independent.sh'`.

Expected: `verify/reproduce.sh` prints `pts=551881 valid_8arcs=123608 nrc=21 (rk69=21) non_nrc=123587 (rk70=123587) unexpected=0` and ends with `ALL_VERIFICATIONS_AND_7_MUTATIONS_COMPLETE.`; the independent verifier prints two sweep lines with `unexpected=0` and ends with `ALL CLEANROOM_MDS_V2 CHECKS PASSED`. Any failed assertion exits non-zero. Runtime on an Apple M5 Max, single thread: about 13 s and 15 s.

The code checks the finite-field and symbolic statements listed in Section 4 of the paper; it corroborates Theorems 1–4 on specific fields but does not check their proofs.

## License

Text: CC BY 4.0. Code: MIT. See `LICENSE`.
