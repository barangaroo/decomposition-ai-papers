# The last degree pair of (30,33)@113: rows 3^7 4^23, columns 3^19 4^14

The other 169,424 pairs are g8-theory's (LP). This pair is closed by ONE SAT row, root column type `3:4.4 3:4.4 4:3.3.4 4:3.3.4` (option `br`, no earlier row needed, 160 s, `s VERIFIED UNSAT`), 11 LP steps and
an integer certificate in `farkas_30_33_113.jsonl`. `audit.py`'s exact check (`chk`) of this one pair: ok, 1 SAT type used. Not run on a second machine yet; no complete audit of the cell here.
Inputs: `inputs.csv` (g8-theory, `order63/lp/inputs.csv` at ca3fce3), so this is an implication from those bounds. `G8BOUNDS` must point to it.
`suff.py m n e SECONDS` (floating LP, planning only) lists the types that survive and what each one would remove if refuted.
To run the row again: copy the `g8-hard/*.py` and these files into one folder, `G8BOUNDS=$PWD/inputs.csv CAKE_HEAP=3000 python3 rerun.py 30 33 113 1 ad_30_33_113.csv`.
