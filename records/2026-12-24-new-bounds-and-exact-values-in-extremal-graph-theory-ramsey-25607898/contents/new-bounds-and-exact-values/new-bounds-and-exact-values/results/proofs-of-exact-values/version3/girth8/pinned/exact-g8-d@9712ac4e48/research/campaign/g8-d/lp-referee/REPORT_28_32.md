# (28,32) at 106 edges and (29,31) at 106 edges, from the reduced input lists: PASS as implications

Data: g10-c `g8-m26-29-lp/` at 47d05f3, `minimal_28_32.csv` and `minimal_29_31.csv`. Checked with the audit's `lpcheck2.py` (own degree pairs, own types, own LP rows) on exactly these lists.
- **(28,32) <= 105 if (26,29) <= 93, (26,30) <= 95, (27,31) <= 100.** 42084 degree pairs: 42083 star certificates, 1 neighbourhood certificate with 1 LP step and 2 SAT root types. Both types are in the ledger; I solved both again: CNF hash, proof hash and size equal, `s VERIFIED UNSAT`.
  The audit thread has a second proof of that one pair with its largest-root method (`audit/lp-referee/MAXROOT.md`).
- **(29,31) <= 105 if (26,30) <= 95, (28,30) <= 100.** 49490 degree pairs, 49490 star certificates, no SAT step.

No pair without a certificate, no bad certificate, none off the list. The cells count only when their inputs are proved.
