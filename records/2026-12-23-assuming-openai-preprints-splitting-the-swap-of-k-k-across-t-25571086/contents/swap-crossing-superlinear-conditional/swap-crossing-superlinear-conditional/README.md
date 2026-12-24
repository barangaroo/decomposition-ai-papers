# Assuming OpenAI preprints, splitting the swap of kᴺ⊗kᴺ across two cuts needs total border rank above 2N for N ≥ 1,765,918

Aditya Reddy Pullagurla (decomposition.ai). 23 December 2026. DOI: 10.5281/zenodo.25571086. Preprint, not peer reviewed.

**Conditional record.** Except for Theorem 5 and Proposition 4, the results assume three hypotheses taken from two unrefereed OpenAI preprints, "Euclidean geometry in the asymptotic spectrum of tensors" (24 November 2026) and "The Tate conjecture for divisors in positive characteristic" (19 December 2026), github.com/openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2. Section 2 of the paper states them as Hypotheses O1 (Theorems 1.1, 1.2, 5.3, Equation (2.3) and Lemma 2.1 of the first preprint), O2 (its Theorem 4.1) and O3 (the reduction in the proof of Corollary 2.14 of the second preprint), with the places where each is used.

Write P̲(N) for the least r + R such that the swap of k^N ⊗ k^N lies in the Zariski closure of sums P + E, where P is a sum of r Kronecker products and E has rank at most R. Assuming O1, Theorem 3 gives P̲(N) ≥ 2N^μ*(N) for every field and every N ≥ 6, with μ*(N) = √2 − 1/log₂N − (2√2/log₂N − 1/(log₂N)²)^(1/2). Hence P̲(N) > 2N for every N ≥ 1,765,918; this threshold is certified in exact rational arithmetic. Growth N^(√2+o(1)) was known (OpenAI's crossing exponent, as stated by Peng, hexagon:2611.01470v1), and, assuming OpenAI's spectral plane book, Bulgaru (hexagon:2612.00814v4, proof of Theorem 19.1) proved the corresponding finite bound for a common bound on both ranks. Theorem 3 bounds the sum r + R through a concavity argument, which gains a factor 2.

Also in the paper: the exponent region for two crossing wires of arbitrary dimension sequences (Lemma 1, Theorem 2); Peng's vector bound in per-cut form (Proposition 6) and exact multi-wire exponents with integral constructions (Theorem 7); explicit characteristic-free constants for OpenAI's obstruction to exchanging two registers by block operators (Theorem 8, Corollary 9). Theorem 5 is unconditional: over every field, if SWAP_N ⊗ I ⊗ I with ancillas of dimensions a′, b′ lies in the closure of sums P + E with operator rank of P at most r and rank of E at most R, then R ≥ max_d d(N − rd) a′b′. For exact splittings without ancillas this is Bulgaru's Lemma 3.1; the closure and the ancillas are new. Proposition 4 (Hurwitz splittings) follows from Rossman and Zhu's polarization (arXiv:2512.01227v1, Lemma 3.15) with Hurwitz's theorem. Theorem 8 tracks the constants in OpenAI's proof of Lemma 2.12 of the second preprint, and Corollary 9 is stated over the algebraic closure of 𝔽_p, the field of its source.

The paper is paper/swap-crossing-superlinear-conditional.pdf, with its Markdown source and the Figure 1 script beside it. PRIOR_WORK_SEARCH_2026-12-23.md is the dated search log.

## How to verify

From the unpacked directory run the following, with Python 3.8 or later and assertions enabled. Only the standard library is used.

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/check.py --base
    python3 verify/check.py --mutate
    python3 verify/stress.py

Expected output:

    Exact checks hold for Theorems 2, 3, 5, 7, 8, Proposition 4
    and Corollary 9 (integer and rational arithmetic only).
    Base cases hold: N = 2 bound 1/4 attained, two wires with
    G = I_2, N = 2 Hurwitz identity.
    rejected: Proposition 4: N = 16 identity (sedenions: max_diff = 2)
    rejected: Theorem 7: Gram matrix beating alpha* = 2, k = 3, M = 3 (not PSD)
    rejected: Theorem 8: product margin above 1/2 at m = 16
    All 3 corrupted claims were rejected.
    Theorem 5 instances: 175 F_5 trials, 240 F_2 trials and the
    divergent family over Q respect the bound.
    Hurwitz ranks equal N over F_2, F_3, F_5, F_7.
    Theorem 7: primal and dual certificates agree for all 15 k = 3
    cut families and the k = 4 cases.
    60-digit check of N* = 1,765,918; S_0^s = N witness at N = 4;
    case m = 1024 log2(3); concavity grid; 5 corrupted claims rejected.
    Exact check 1,765,917 < 2^(m*) < 1,765,918 (one negative control).
    Region R(t, u) checked at 141 grid points.
    Theorem 5 exceeds the border bounds of Bulgaru's Theorem 1.2 in
    31 of the 780 cells with N <= 40.
    All stress checks hold.

Each run took under 0.2 s on an Apple M5 Max with one process. The logs in logs/ come from a fresh extraction of this archive; SHA256SUMS covers every other file. Both programs refuse to run under python3 -O.

verify/check.py uses integers and fractions only. verify/stress.py shares no code with it; it recomputes the finite claims by other methods, proves 1,765,917 < 2^(m*) < 1,765,918 with rational series bounds, and rejects corrupted claims (9 in total across both programs). The programs check the finite identities and inequalities used in the proofs. They do not check the prose proofs, the hypotheses taken from the OpenAI preprints, or the limiting arguments.

The text is licensed CC BY 4.0 and the code MIT (see LICENSE). Text and code were produced with substantial help from AI systems; the author directed the work.
