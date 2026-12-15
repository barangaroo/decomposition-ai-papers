# Skeptic notes on referee_math (X-107, v1 arXiv:2610.10599 and v2 extension)

Skeptic, 2026-11-28. Nothing under lit/ or the referee's own files was modified. All commands ran from this folder with `python -I`.

## What I re-did
1. I read main.tex lines 160-713 myself, step by step, and re-derived each step the referee marked C. That covers (eq:integer), (eq:expinsert), the clause and site increments, the Lemma 3.1 replica identities and the cubic, the induction and Poisson thinning in Lemma 4.1, f(K,0), (eq:vertex), Lemma 5.1, (eq:mixed) and (eq:musquare), Prop. 5.2, de-Poissonization, the variance, Chebyshev, the conditioning, and the no-repeat remark. I found no error the referee missed, and no step it called correct that fails.
   - Site increment: with fresh coins W2 and W3, the identity E_{a'} = E_a + W2*W3*b(x1,a) gives Z'/Z = 1 - q*R2*R3*<b>. This is exact, and the coins are averaged under P. The referee's note G4 is accurate.
   - Lemma 3.1: <bbb>^h = <prod_t b1 b2 b3>_h. The three seeds are independent, so averaging gives <B_h^3>_h. The site term gives C_h^2 <B_h>_h. The bracket B^3 - 3BC^2 + 2C^3 = (B-C)^2(B+2C) is >= 0, and it carries the weight -q^h/h. The sign is correct.
   - Lemma 4.1: the induction step is 3^N(f(K+1,L+N) + 2f(K,L+N) - 2Nd), which is at most 3^{N+1}(f(K,L+N+1) - 2(N+1)d/3). Correct.
   - (eq:mixed): a site's factor has mean 1 + (nu_j - 1)/(2n) + (nu_l - 1)/(2n). The exponent is (3 alpha/2)(nu_j + nu_l - 2). Correct.
   - Conditioning: r - 1 = (3n-2)/((n-1)(n-2)). The inequality r - 1 <= 6/n is equivalent to 3n^2 - 16n + 12 >= 0. An exact integer check shows it fails exactly for n = 1..4, so it holds for n >= 5, as the referee said.
2. I reran psi_scan.py from here (python3.12 -I). Its output is byte-identical to the referee's psi_scan.out (diff of 6 lines: IDENTICAL). See psi_rerun.out.
3. I wrote an independent implementation, my_psi.py. It is my own code, written from eq:psi, at Decimal precision 200, and it finds the zero by bisection, not by linear interpolation. It gives Psi_128(4.268) = -1.1202545238e-05 as an ESTIMATE. That agrees with the author's displayed -0.0000112025452384 to 10 digits. The zero of Psi_128 for the v1 law is 4.2678754 (estimate), matching the referee's interpolated 4.26788.
4. MMZ: I downloaded arXiv:cs/0309020 (v2, 24 Feb 2005) and decompressed its PDF streams with my own stdlib script, mmz_raw.py. The text reads: "Currently our best estimate is alpha_c(3) = 4.26675 +- 0.00015 (43). The error bars in table 1 and in Eq. (43) are given by +-2 sigma". The referee's citation is confirmed. Its intro also says alpha_c(K=3) ~ 4.267.
5. v2 Lean statements: I read PolynomialLog.lean in full. `exists_softened_bound` has exactly the statement the referee gives: there exists K in N with log(1-(1-delta)x) <= -P(x) + K*delta for all x in [0,1] and delta in (0,1]. The proof goes through the mean value theorem with K >= sup|P'| on [0,1]. `square_minorant` and `log_minorant` match B7. Quadratic.lean defines the weight 24 - 34x + 37x^2 over Beta(1,4/3) with normaliser 663/35, and has `moment_le` with constant 315/221. In exact Fractions: 1989/140, (4/3)(1989/140) = 663/35, and 27*35/663 = 315/221.

## Defects found in the referee's report (all small)
- REFEREE.md row 1 names "Lean's `LegalFormula` ... `Model.lean` lines 27-34" for v1. `LegalFormula` does not occur in v1 `lean/SatUpper`. It exists only in v2 `bound-4266785/lean/SatKUpper/{Model,ModelTransfer,LegalCounting}.lean`. v1 Model.lean defines `Clause` as an injective map Fin 3 -> Fin n plus signs, and `Formula` as Fin M -> Clause. The substance holds (it is the standard model with ordered distinct triples and iid clauses), but the citation mislabels the identifier.
- The "red flag" argument is heuristic. It relies on the bound being capped by the 1RSB value, and the referee correctly frames it as a non-proof.
- Independence: the referee compared its estimate with the author's displayed value, but only as a labelled estimate. Its script imports nothing from the author. The method is necessarily the paper's own formula. The bibliography values (5.191, 4.506, 4.4898, 3.52) and the LO attribution were not checked, and the referee says so.

## Verdict
The main claims stand. I found no mathematical error in v1, and none in the human-level v2 argument. Its numbers reproduce, and they are correctly labelled as estimates. The one correction is the v1 Lean identifier name.
