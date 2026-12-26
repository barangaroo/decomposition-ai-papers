# Referee report: g8-theory, `implications.jsonl` at 0e2e50d

Scope given by the coordinator: (1) an own profile enumerator against their lists, (2) end-to-end reruns. The written proof and the text of the encoder
`penc.py` are with other reviewers; I did not review `penc.py`.

**Verdict on this scope: PASS. No missing profile, no unrecorded assumption, no proof that fails to reproduce.**

## 1. Profile lists (`my_profiles.py`, `compare_all.py`)
Own enumerator, written from README Lemmas 1-4. For each of the 48 lines it uses only the bounds in `assumes`; any other bound counts as "no bound", which can only lengthen my list.

- **All 48 lines: my list equals the stored list exactly.** No uncovered profile, no extra stored profile, no lookup outside `assumes`.
  This includes (18,23) 99 profiles, (15,22) 43, (16,22) 27, (19,25) 23, (17,18) 11, (22,24) 8, (21,26) 6, (22,25) 4.
- Row splits: where a profile is stored split by outside-row degrees, the multisets I derive from my own degree sequences are all covered.
- 22 lines have an empty list (pure counting). Mine is empty for the same 22.
- Earlier, on the interim ledger, both root rules and both orientations of 19 lines (76 lists) were also equal. These include `w` lists with up to a few hundred profiles.

**Independence.** I had seen the source of `prof.profiles` and `row_splits` while writing an adapter, before I wrote my enumerator. I had not seen `degseqs` or `joint`.
My first version followed the 29b493e README, which did not mention the joint bound, and it listed more profiles than theirs in some cases. I then read `joint`, derived the bound and
wrote my own version:

*Joint bound.* In Lemma 3(3) put L_c = sum of mu_r over the rows r on column c. The first two parts equal sum_c [(t-1) L_c (d_c-1) + L_c^2] - sum mu_r^2 d_r, with
sum d_c = K, sum L_c = sum mu_r d_r, b <= d_c <= dmax', and 0 <= L_c <= g d_c when every mu_r <= g. The minimum over all integers with these properties is a valid
lower bound. In mode `d` only rows of maximum degree have mu_r > 0, so the weighted mean is over those rows, as the root rule needs. **Sound.** The README at b0d8fd7 now contains it.

## 2. End to end (`rerun.py`, logs in `logs/`)
**All 280 stored proofs were run again** with their encoder and U = the recorded `assumes` only (any other lookup raises an error): CaDiCaL, proof streamed into `cake_lpr`.
280 of 280 `s VERIFIED UNSAT`, 280 equal CNF hashes, 280 equal proof hashes.

The older `interim_ledger.jsonl` must not be used: of the lines I rebuilt, 9 of the 21 have CNF hashes that the present encoder does not reproduce. The authors say so too.

## Not checked
- `penc.py` against the written proof, and whether a real graph with a listed profile always satisfies its CNF. The thread's own referee report covers this.
- `discharge.py` and `climb.py`. `chain.py` replays the implications with its own rules instead.
- The reruns use the same encoder and the same solver binary, so they confirm the records, not the encoder.
