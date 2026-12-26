# Referee report, round 2 (pairs, complete, missing)
Hashes: s2.sha (first snapshot); later pairs.py bd27b1ec3717dc43236c2f4545694c4469c0f0770ec8a45c60b6f409575cdb98, MISSING.md e28a7fd76b2ecb13e2c776c602c6b9dd3d739e200fd0350afd97565fccf225ef,
hybrid.jsonl a57668f9e04ffe08093bbc93382660d350d1f317e347fb22eef11e978b94bba1 (162), pairs.jsonl 7188f459c598f71fff6390b18bb08ae9b5d6eb923afa71ea076abcca2c93430a (211).
## Verdict
- Profile pairs (README, pairs.py, pair_enc.cpp): sound, no error found.
- (23,29)<=71, (24,28)<=71, (25,25)<=68, (24,32)<=77 hold as implications. All bounds assumed by the first three are reached from the ledgers + g10-theory 729ac59 by deletion.
- complete.py: right on the present files, but it trusts records: assumes=[] and farkas=None is accepted.
- MISSING.md: minimal under plan inputs only. The claim that these refutations settle all 13 is FALSE with the recorded (25,32), (26,32), (26,29) proofs:
  they read (25,27)<=71, (26,26)<=71. Ten refutations, not eight (nine, not seven, in the later version).
- A006856 (star bound) is an unlisted input of g10-theory and g10-e.
- 729ac59 holds 42 cell files, not 38.
## Code
mine2.py prec.py (records), recs.py, reach.py (closure), miss.py miss2.py (integer program), comp3.py rnd3.py own3.py big3.py (real graphs).
