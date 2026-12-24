# A second proof that principal series of general linear groups over finite local principal ideal rings have exactly one regular constituent

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. Version 2, DOI 10.5281/zenodo.25571821. Preprint, not peer reviewed.

For n ≥ 2 and ℓ ≥ 2, every principal series representation I(χ) of GL_n(O/ϖ^ℓ) induced from a character χ of the diagonal torus contains exactly one irreducible regular constituent, with multiplicity one and dimension q^((ℓ−1)n(n−1)/2 − (n−d)) (q−1)^(n−d) [n]!_q, where d is the number of distinct restrictions of the χ_i to 1 + ϖ^(ℓ−1)O. Hence I(χ) is irreducible if and only if d = n. These are Conjecture 1.3 of Parashar (arXiv:2611.35876v1) and Conjecture 1.1 of Dagar (arXiv:2610.15762v1).

This result is not new. It was first proved, with the same construction and dimension formula, by Cinna Davis in pull request #1290 to github.com/1337isnot1337/solved-conjectures, merged on 8 December 2026, 15:16 UTC (https://github.com/1337isnot1337/solved-conjectures/pull/1290). This archive contains a second proof. By the author's account it was written without knowledge of that pull request; the archive contains no dated evidence of this. It argues two steps differently: multiplicity one follows Parashar's argument for GL_3(O_2) (proof of Theorem 6.8 in arXiv:2611.35876v1), carried to general n and ℓ, and for odd ℓ the Lagrangian property of the upper-triangular matrices is proved by a dimension count; the property itself is Hill's result (Hill 1995, Lemma 4.5, as summarized in Stasinski, arXiv:1704.03661v1, Section 5). Several lemmas coincide with lemmas of the pull request. Section 4 of the paper lists what is the same and what this note adds. We claim no priority.

## Contents

- `paper/parashar-regular-principal-series.pdf` and its Markdown source: statements, proofs, comparison with the earlier proof, verification, scope. `paper/figures/make_fig1.py` draws Figure 1.
- `verify/verify_exact_groups.py`: Python 3, standard library, exact cyclotomic arithmetic. Character inner products on GL_2 over Z/4Z, F_2[t]/(t^2), Z/8Z, F_2[t]/(t^3) and Z/9Z for every torus character; Lemmas 2–3 exhaustively on small groups; Lemma 4 in 24 cases; three negative controls.
- `verify/verify_heisenberg_mackey.cpp` and `verify/run_cpp.sh`: C++17, integer arithmetic. Lemmas 2–3 on all 86,016 elements of GL_3(Z/4Z) and GL_3(F_2[t]/(t^2)); Mackey double-coset checks on GL_3(Z/4Z), GL_2(Z/16Z), and sampled characters of GL_2(Z/32Z) and GL_2(Z/27Z) (order up to 393,216).
- `verify/stress.py`: Python 3, standard library, sharing no code with the other two programs. The regular-part count used by the earlier proof, done by brute force over F_q; double-coset checks and the regular part of I(χ) on GL_2 over Z/4Z, Z/8Z, Z/9Z, Z/16Z and on GL_3(Z/4Z); known cases; 5 mutations that must be rejected; refusal of `python3 -O`.
- `PRIOR_WORK_SWEEP_2026-12-23.md`: the dated prior-work search.
- `logs/`: output of a run from a fresh unzip of this archive.

## How to verify

From the unpacked directory, with Python 3.9 or later (assertions enabled) and a C++17 compiler called `c++`:

    shasum -a 256 -c SHA256SUMS
    cd verify
    python3 verify_exact_groups.py
    sh run_cpp.sh
    python3 stress.py

Expected output:

    Verified GL_2(Z/4Z) [even l=2, mixed char 2]: |G|=96, all 4 chars chi, 16 regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched (0.01s).
    Verified GL_2(F_2[t]/(t^2)) [even l=2, equal char 2]: |G|=96, all 4 chars chi, 16 regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched (0.02s).
    Verified GL_2(Z/8Z) [ODD l=3, mixed char 2]: |G|=1536, all 16 chars chi, 64 regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched (0.39s).
    Verified GL_2(F_2[t]/(t^3)) [ODD l=3, equal char 2]: |G|=1536, all 16 chars chi, 64 regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched (1.51s).
    Verified GL_2(Z/9Z) [even l=2, mixed char 3]: |G|=3888, all 36 chars chi, 324 regular-orbit Frobenius completeness checks, Parashar Conj 1.3 + dim formula + Dagar Conj 1.1 matched (1.80s).
    Verified Lemmas 2-3 exhaustively over all diagonals and matrices on GL_2(Z/4Z, F_2[t]/(t^2), Z/8Z, Z/9Z) and GL_3(F_2, F_3); Lemma 4 Lagrangian property on 24 cases up to n=4, p=5.
    Negative tamper tests: non-regular beta_0 gave 80 non-Borel conjugators; swapped-diagonal conjugator found; twisted regular irrep gave multiplicity 0 -- all caught.
    All assertions succeeded in 11.20s.

    Exhaustive Lemmas 2-3 on GL_3(Z/4Z) (all 86,016 matrices, 8 diagonal patterns + tamper test): matched.
    Exhaustive Lemmas 2-3 on GL_3(F_2[t]/(t^2)) (all 86,016 matrices, 8 diagonal patterns + tamper test): matched.
    Exact Mackey verification on GL_3(Z/4Z) (|G|=86,016, all 8 chars chi, all 8 regular orbits + all extensions): matched.
    Exact Mackey verification on GL_2(Z/16Z) (|G|=24576, ell=4, 64 chars chi, all 16 regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
    Exact Mackey verification on GL_2(Z/32Z) (|G|=393216, ell=5, 25 chars chi, all 16 regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
    Exact Mackey verification on GL_2(Z/27Z) (|G|=314928, ell=3, 16 chars chi, all 9 regular orbits): Parashar Conj 1.3 + dim + Dagar Conj 1.1 matched.
    All C++17 exact assertions succeeded in 2.21113s.

    Part A: regular upper-triangular counts and units of F_q[beta] match Theorem 1(4) in 2120 cases (n = 2, 3, 4; q = 2, 3, 4, 5, 7; l = 2 to 6).
    Part B: GL_2(Z/4Z) (order 96), all 4 torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
    Part B: GL_2(Z/8Z) (order 1536), all 16 torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
    Part B: GL_2(Z/9Z) (order 3888), all 36 torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
    Part B: GL_2(Z/16Z) (order 24576), all 64 torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
    Part B: GL_3(Z/4Z) (order 86016), all 8 torus characters: [G:H] = Theorem 1(4), <pi,pi> = <pi,I> = 1, regular part of I(chi) = [G:H], I(chi) irreducible iff d = n.
    Part C: Theorem 1(4) agrees with the n = 2 (Casselman, chi_1 != chi_2) and n = 3, l = 2 dimensions for 25 prime powers q < 60; d < n gives a proper constituent.
    Part D: 5 mutations rejected; python -O refused by both Python programs.
    All stress assertions held.

On an Apple M5 Max (one thread) the runs took about 12 s, 3 s (including compilation) and 20 s. Do not run Python with `-O` or compile with `-DNDEBUG`: every check is an assertion, and the programs refuse to run that way. SHA256SUMS covers every other file in the archive, including the logs.

The programs check finite instances only. They do not check the general proof, which is on paper, has not been formalized, and has not been peer reviewed.

## Changes in version 2

Version 1 (DOI 10.5281/zenodo.25556446) said that the programs run with Python 3.8 or later. verify/verify_exact_groups.py uses math.lcm, which was added in Python 3.9, so on Python 3.8 it stops with an error. Version 2 corrects the stated minimum to Python 3.9. The mathematics and the programs are unchanged. The logs come from a fresh run, so the run times that the programs print differ, and those quoted above now read about 12 s, 3 s and 20 s instead of 14 s, 5 s and 20 s; nothing else differs apart from the version number, the DOI and this note.

Licence: text CC BY 4.0, code MIT (see LICENSE). Text and code were produced with substantial help from AI systems; the author directed the work.
