# Examples at the limits of three reduction methods for Fuglede's conjecture over F_2^8 and F_2^9 (computer-assisted)

Aditya Reddy Pullagurla (Independent researcher, Sydney, Australia), 2026-12-06. DOI: 10.5281/zenodo.24829814. Preprint, not peer reviewed.

This archive contains a short note (`paper/fuglede-f2-9-method-limits.pdf`, source `.md`) and the programs that check every finite statement in it. The note gives three explicit examples in the setting of Ferguson and Iosevich, arXiv:2610.30712v1:

1. (Computational) An aperiodic 64-point spectral set in F_2^9 whose Fourier support (101 points, full span) contains no 8-point set T with T+T inside the support (the largest has 6 points), so the support test of Lemma 2.1 of arXiv:2610.30712v1 cannot give a tiling complement for any of its spectral partners. The set itself tiles by 112 three-dimensional subgroups.
2. A triply-even 64-point set Q* in F_2^8 with the Fourier properties recorded in Section 6.12 of arXiv:2610.30712v1 (three of the listed conditions on c = W/16 hold for every 64-point set; the content is: triply even and no 3-dimensional subspace in the support of c), with no 4-point tiling complement; its largest orthogonal character family has exactly 32 members (a dual function gives the weaker bound 42).
3. Examples showing that Theorem 6.10 of arXiv:2610.30712v1 fails with eighth-integral instead of quarter-integral coefficients, and that the triply-even hypothesis of Theorem 3.1 of aiXiv:2611.03171v1 (and of the plane-complement question of Section 6.12 of arXiv:2610.30712v1) cannot be replaced by doubly even.

The note also states how these examples relate to Z. Lin's unrefereed preprint aiXiv:2611.03171v1, which claims that every 64-point spectral set in F_2^9 tiles. None of the examples contradicts that claim. The examples do not decide Fuglede's conjecture in F_2^9.

## Contents

- `paper/` - the note (Markdown source and PDF).
- `data/witnesses.json` - the explicit sets (integer encoding explained in the file).
- `verify/verify_all.py` - verifier 1 (Python 3.9+, standard library only, exact integer arithmetic; 12 built-in mutations). Writes `verify/summary.json`.
- `verify/independent_check.py` - verifier 2, written separately with different algorithms (Python 3.9+ and PySAT, `pip install python-sat`; uses CaDiCaL 1.5.3 bundled with PySAT; 6 built-in mutations).
- `verify/witnesses_consistency.py` - checks that `data/witnesses.json` matches the sets written in both verifiers.
- `verify/mutation_test.py` - changes one witness value in a fresh copy of the package (6 mutations) and requires the affected program to exit nonzero.
- `verify/run_all.sh` - runs everything, plus an audit of `verify_all.py` for float literals and `/`, and a check that every program refuses to run under `python -O`; writes `logs/`.
- `logs/` - logs of a run from a fresh unzip of this archive.

## How to verify

```
bash verify/run_all.sh
```

Expected: the last line of `logs/run_all_summary.log` is `ALL SIX STEPS EXITED 0`; `logs/verify_all.log` ends with `[OK] ALL 4 CHECKS COMPLETED (exact integer arithmetic, standard library only); summary written to verify/summary.json.`; `logs/independent_check.log` ends with `[OK] ALL INDEPENDENT CHECKS COMPLETED.` Each OK or PASS line is printed only after the assertions before it succeed; any failure exits nonzero. All programs refuse to run under `python -O`.

Runtime on an Apple M5 Max, one thread, Python 3.9.6, PySAT 1.9.dev24: under 0.1 s for `verify_all.py`, under 0.3 s for `independent_check.py`, under 1 s for `mutation_test.py`. The archived run's times are in `logs/run_all_summary.log`. Without PySAT, `verify_all.py` and `witnesses_consistency.py` still run on their own.

## What is checked and what is not

Checked: every finite statement of Theorems 1-3 of the note (witness sets and invariants, Walsh spectra, clique numbers, the coset bound and the explicit 32-member family, the dual function), each by two separately written programs, and the stated properties of the example of Proposition 7.1 of arXiv:2610.30712v1. Clique numbers are found by branch-and-bound, by Bron-Kerbosch search and by SAT; the SAT calls emit no DRAT/LRAT proofs.

Not checked by the programs: the short hand-written arguments of Section 4 of the note, and the results of arXiv:2610.30712v1 and aiXiv:2611.03171v1.

## Licence

Text: CC BY 4.0. Code and data: MIT. See `LICENSE`. PySAT and CaDiCaL are not included.

Text and code were produced with substantial help from AI systems (Google Gemini, Anthropic Claude, OpenAI ChatGPT); the author directed the work.
