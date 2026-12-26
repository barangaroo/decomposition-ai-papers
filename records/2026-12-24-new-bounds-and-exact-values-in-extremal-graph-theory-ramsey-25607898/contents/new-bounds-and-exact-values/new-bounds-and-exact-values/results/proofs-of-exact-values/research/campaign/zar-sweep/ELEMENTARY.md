# Values that are correct but elementary (withdrawn from the count)
Outlines by an outside referee, forwarded by the campaign coordinator on 23 Dec 2026. They are **outlines, not written-out proofs**; steps marked LP were done by linear programming, not by
hand. "One-sided stops at u": iterated one-sided counting, nothing published as input, proves z <= u.

| cell | one-sided | outline |
|---|---|---|
| (24,44)=177 | 178 | e = 178: pair counting leaves 14 column sequences; total deficit >= 48 - sum k((k-1) mod 3) kills 13; left 5^6 4^34 3^4, every pair covered. Points on two 5-blocks are the edges of K6; three point-type cases, each killed by counting perfect matchings |
| (25,48)=193 | 194 | e = 194: 14 column sequences, deficits mod 3 kill 13; left 6^1 4^47 with 3 uncovered pairs. Each point of the 6-block has deficit 1, all others 0, so the uncovered pairs lie inside the 6-block, where all pairs are covered |
| (38,51)=290 | 291 | e = 291 leaves rows 8^25 7^13 (LP). a, b = number of 8-rows, 7-rows in a column: sum a = 200, sum C(a,2) <= 300, 7a+6b <= 50, every 7-row has sum(4-a) >= 3, so sum b(4-a) >= 39. 4 of 38 a-sequences survive, each dies in a few lines |
| (44,52)=335 | 336 | e = 336 leaves rows 8^28 7^16 (LP). sum a = 224, sum C(a,2) <= 378: 6 a-sequences; 7-rows need sum(4-a) >= 0, columns 7a+6b <= 51, kills 2; the other 4 by counting 7-rows along each 8-row |
| (45,53)=346 | 347 | rows >= 7 since U(44,53) = 340, at most 248 ones in 31 rows, so 8^32 7^13. sum a = 256, sum C(a,2) <= 496: 6 a-sequences; every 7-row needs sum(5-a) >= 3 (total 39), columns 7a+6b <= 52; two allow 36 and 38, the other 4 die by counting pairs of columns |
| (46,53)=353 | - | floor(46*346/45): deletion corollary of (45,53) |
| (48,49)=346 | 347 | U(47,49) = U(48,48) = 341. Columns 8^11 7^31 6^7, rows 8^11 7^37 or 8^12 7^35 6 (LP). A column of size 8 has sum(r-1) <= 48, so at most as many 8-rows as 6-rows; the 88 ones of the 8-columns then force >= 61 pairs of 8-columns to meet, but C(11,2) = 55 |
