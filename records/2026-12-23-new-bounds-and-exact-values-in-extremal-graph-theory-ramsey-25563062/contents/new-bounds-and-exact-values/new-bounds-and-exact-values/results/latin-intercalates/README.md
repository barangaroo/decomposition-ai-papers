# Latin squares with many intercalates (OEIS A092237 and A307164)

## The problem

An intercalate is a 2x2 Latin subsquare: rows r, r' and columns c, c' with L[r][c] = L[r'][c'] and L[r][c'] = L[r'][c].
OEIS [A092237](https://oeis.org/A092237) asks for the maximum number of intercalates in a Latin square of order n.
[A307164](https://oeis.org/A307164) asks the same for diagonal Latin squares, where both diagonals are also transversals.
Exact values are known only for n <= 9, for n = 2^k (the elementary abelian 2-group meets the upper bound n^2(n-1)/4) and for n = 2^k - 1 (a construction meets n(n-1)(n-3)/4).
These upper bounds are due to Heinrich and Wallis (1980) and Kotzig and Zaks.
For every other order only lower bounds exist.
They come from Heinrich and Wallis's direct-product bound, from R. Bean's constructions for orders 2^a m and 2^a m + 1 (PhD thesis, Univ. Queensland 2001, now [arXiv:2606.12996](https://arxiv.org/abs/2606.12996), Chapter 5), and from E. I. Vatutin's computer searches.
Vatutin's searches are in the OEIS proving lists and in RuSCDays 2025, doi:10.1007/978-3-032-13127-0_33.
The problem matters for two reasons.
Intercalate-rich squares are the natural candidates for the largest critical sets (Bean's thesis, Ch. 4-5).
And the A092237 table is a recognised OEIS record table whose entries for n >= 10 are all lower bounds.

## Results

Every square below is in `certs/`, and `check.py` re-verifies it (see CHECK_OUTPUT.txt).
"Previous best" is the largest value we could find from any of these sources:
- the live OEIS entries and proving lists (a092237_2.txt, a307164_5.txt; OEIS covers only n <= 28),
- the proving list a092237_3.txt (orders 1..60), attached by E. I. Vatutin to a pending, not yet approved, edit of A092237 ("Vatutin draft" below),
- Bean's thesis constructions, rebuilt and recounted by `check.py`,
- Heinrich-Wallis products of all of the above, closed under repetition by `check.py`.

The upper bound column is the Heinrich-Wallis bound: n^2(n-1)/4 for even n, n(n-1)(n-3)/4 for odd n.

### A092237 (Latin squares)

| n | value (ours) | previous best | source of previous best | upper bound | classification |
|---|---|---|---|---|---|
| 22 | **1615** | 1497 | OEIS a092237_2.txt and Vatutin draft | 2541 | NEW-STRONG |
| 26 | **2545** | 2281 | Vatutin draft (published: 2197) | 4225 | NEW-STRONG |
| 27 | **3113** | 2376 | Vatutin draft (published: 1372, via A307164) | 4212 | NEW-STRONG |
| 29 | **4228** | 4192 | Vatutin draft (Bean prolongation gives 3640) | 5278 | NEW-STRONG |
| 30 | **5279** | 5265 | Vatutin draft | 6525 | NEW-STRONG |
| 34 | **6188** | 6177 | Vatutin draft | 9537 | NEW-STRONG |
| 35 | **5546** | 5272 | Vatutin draft | 9520 | NEW-STRONG |
| 38 | **8855** | 8788 | Vatutin draft | 13357 | NEW-STRONG |
| 43 | **11142** | 11112 | Vatutin draft | 18060 | NEW-STRONG |
| 45 | **15050** | 14784 | Bean, Thm 5.4.5 prolongation, m=11 (Vatutin draft: 14648) | 20790 | NEW-STRONG |
| 46 | **17355** | 16567 | Vatutin draft | 23805 | NEW-STRONG |
| 47 | **19306** | 14970 | Vatutin draft | 23782 | NEW-STRONG |
| 51 | **18368** | 18192 | Vatutin draft | 30600 | NEW-STRONG |
| 54 | **26393** | 19737 | Vatutin draft | 38637 | NEW-STRONG |
| 55 | **29297** | 7841 | Vatutin draft | 38610 | NEW-STRONG (weak baseline, see caveats) |
| 57 | **31396** | 16077 | Vatutin draft | 43092 | NEW-STRONG (weak baseline, see caveats) |
| 58 | **34767** | 34377 | Vatutin draft | 47937 | NEW-STRONG |
| 59 | **38794** | 2359 | Vatutin draft | 47908 | NEW-STRONG (weak baseline, see caveats) |
| 60 | **43188** | 43020 | Vatutin draft (= HW product 2 x 30) | 53100 | NEW-STRONG |

### A307164 (diagonal Latin squares)

| n | value (ours) | previous best | source of previous best | classification |
|---|---|---|---|---|
| 22 | **1615** | 887 | a307164_5.txt | NEW-STRONG: a row/column permutation of our new order-22 Latin square, so it beats every known Latin square of order 22 |
| 26 | **2545** | 1525 | a307164_5.txt | NEW-STRONG (same reason) |
| 27 | **3113** | 1372 | a307164_5.txt | NEW-STRONG (same reason) |
| 18 | **765** | 547 | a307164_5.txt | NEW-WEAK: a row/column permutation of Vatutin's draft order-18 Latin square (765), which is not itself diagonal |
| 19 | **1032** | 457 | a307164_5.txt | NEW-WEAK (same, from Vatutin draft 1032) |
| 23 | **2002** | 899 | a307164_5.txt | NEW-WEAK (same, from Vatutin draft 2002) |
| 25 | **2342** | 1888 | a307164_5.txt | NEW-WEAK (same, from Vatutin draft 2342) |
| 24 | **2736** | 2160 | a307164_5.txt | NEW-WEAK: same count as Bean's 8m square for m=3 and Vatutin's draft square; `check.py` shows Bean's square diagonalizes |
| 28 | **4116** | 2892 | a307164_5.txt | NEW-WEAK: same count as Bean's L' for m=7 (12m^3); Bean's square diagonalizes |
| 21 | **1260** | 785 | a307164_5.txt | NEW-WEAK: a row/column permutation of Bean's 4m+1 prolongation for m=5. Found while packaging; it replaces the refereed claim of 1248 (see below) |

"NEW-WEAK" means the value is strictly above the published A307164 bound, but the intercalate count is inherited from a known non-diagonal Latin square.
The only new step is finding two compatible transversals and permuting rows and columns to put them on the diagonals.
For 18, 19, 23 and 25 the source square is in the pending Vatutin draft, not yet on OEIS.
The certificates have the same row-pair and column-pair cycle-structure invariant as those draft squares.

### NOT-NEW but independent certificate

| n | sequence | value | previous best | source | classification |
|---|---|---|---|---|---|
| 20 | A307164 | 1500 | 1500 | A307164 comment and a307164_5.txt header | NOT-NEW, independent certificate (`not_new/DLS_order20.txt`) |

This matters a little because the order-20 square printed in a307164_5.txt has only **1100** intercalates by our count, not the 1500 in its header.
The V3R1T4S challenge page (below) reported this first.
Our square is a checked diagonal witness for a(20) >= 1500.
The V3R1T4S page also notes that the order-17 square in both a092237_2.txt and a307164_5.txt has 272 intercalates, not 736.
We confirm that count.

### Claims withdrawn after refereeing (NOT records, no certificate shipped)

The search produced the following squares, and they are valid Latin squares.
A referee showed that each value is beaten by a construction already in the literature, and `check.py` rebuilds those constructions and recounts them.

| n | sequence | our value | beaten by | source |
|---|---|---|---|---|
| 21 | A092237 | 1248 | 1260 | Bean Thm 5.4.5 (4m+1 prolongation, m=5) |
| 37 | A092237 | 7493 | 8028 | Bean Thm 5.4.5 (m=9) |
| 44 | A092237 | 13014 | 15972 | Bean Thm 5.2.2 (12m^3, m=11) |
| 49 | A092237 | 20671 | 20784 | Bean Thm 5.4.5 applied literally (Z2^2 x L', m=3, prolonged); his stated formula gives only 20400, the actual square has 20784 |
| 50 | A092237 | 19094 | 19361 | Heinrich-Wallis product of Vatutin's draft order-25 square (2342) with Z2 |
| 52 | A092237 | 20846 | 26364 | Bean Thm 5.2.2 (m=13) |
| 53 | A092237 | 23518 | 24700 | Bean Thm 5.4.5 (m=13) |
| 21 | A307164 | 1248 | 1260 | diagonalized Bean prolongation (found while packaging; our new certificate uses it) |

## Method

The squares come from a C++ search, which is not shipped here because only the certificates matter.
1. **Seeds.** The search started from Vatutin's proving-list squares and from direct products.
2. **Simulated annealing.** The moves were row, column and symbol cycle switches, scored with an exact incremental intercalate count.
3. **Chains across orders.** A square of order N was prolonged to order N+1 along a transversal, chosen by a weighted randomized DFS, sometimes after flipping a few intercalates first. An inexact contraction with a repair step went from N+1 down to N. Most records came from these chains, and both directions were run over 18..64.
4. **Diagonal squares.** These were made by searching for a transversal s1 and a second transversal paired with it, so that the two cells of each row pair can be placed at mirror positions. Rows and columns were then permuted so that the two transversals lie on the main diagonal and the anti-diagonal. This is a row/column permutation, so the intercalate count does not change.

## How to verify

```
cd research/results/latin-intercalates && python3 check.py
```

The checker uses only the Python 3 standard library and runs in a few seconds.
- It checks the Latin property, and the diagonal property for `DLS_*` files.
- It counts intercalates in two independent O(n^3) ways (row pairs and symbol pairs), and also by plain O(n^4) enumeration for n <= 30. All counts must match the claimed value in the file header.
- It rebuilds Bean's Chapter 5 squares from his definitions (L', Z2^k x L', and the Theorem 5.4.5 prolongations along his transversal T) and counts them.
- It closes the prior table under the Heinrich-Wallis product I(kl) >= l^2 I(k) + k^2 I(l) + 4 I(k) I(l), and prints the comparison and the verdict for every order, including the withdrawn claims.

Certificate format: the first line is `n count`, then n rows of symbols 0..n-1.

## Caveats

- **Orders above 28 have no published OEIS value.** For n >= 29 the only prior table is Vatutin's pending a092237_3.txt, plus Bean's constructions and products. We recounted every square printed in that draft (67 squares, orders 1..256): each one meets its header except order 17 (272, not 736). A value not yet posted anywhere (for example in Vatutin's newer work or in BOINC project results) could beat ours.
- **Weak baselines at 55, 57 and 59.** The draft values there (7841, 16077, 2359) are far below what any reasonable construction gives, so the huge margins say little.
  - At 57, Bean's prolongation theorem does not apply, because Z2 has no transversal, so his method excludes a = 3. If a comparable transversal existed, his formula would give 56*554 + 168 = 31192 < 31396.
  - A quick test with random (unstructured) transversals of Bean's squares gave far less than his structured transversal T.
- **Small margins.** At 30, 34, 43, 29 and 38 the margin over the previous best is only +11 to +67. A more careful prolongation of a known square could match these values.
- **What "prior construction" covered.** It means Bean's Chapter 5 squares exactly as defined (with his transversal T), the Heinrich-Wallis product, and the listed tables. We did not try all transversals or every product-then-prolong combination.
- **The DLS "NEW-WEAK" rows.** These are genuinely new values for A307164, but the intercalate count is inherited from a known Latin square. Only the diagonal arrangement is new. The order-21 DLS (1260) was found during packaging and was not seen by the referee. The checker fully verifies it.
- **Lower bounds only.** Nothing here proves any value is optimal.

## Credit and related work

- **Constructions and earlier bounds.** K. Heinrich and W. D. Wallis (Combinatorial Math. VIII, 1980) and R. Bean (thesis 2001, arXiv:2606.12996). All the refutations above use Bean's constructions.
- **Proving lists and the A092237/A307164 data.** E. I. Vatutin and coauthors, OEIS proving lists a092237_2.txt, a307164_5.txt and the pending a092237_3.txt. Most of our seeds are their squares, and the A307164 NEW-WEAK rows reuse their counts.
- **Competing claims.** The GitHub repository `elder-plinius/V3R1T4S` lists this problem as an open challenge (`known-unknowns/record-tables/latin-max-intercalates.md`, status "open as of 2026-10-30", orders 10..28). It records the miscounted order-17 and order-20 witnesses mentioned above. A GitHub code search on 22 Dec 2026 found no repository or issue that claims a value above ours at any order listed here.
