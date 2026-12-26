# Two cells outside the table: (25,34) at 103 edges and (26,36) at 110 edges

Data: g8-theory `outer/` at 2b63cb6. Checked with the audit's `lpcheck2.py` (own degree pairs, own types, own LP rows, exact integers) on exactly the listed inputs.
- **(25,34) <= 102: PASS.** 1520 degree pairs: 1518 star certificates, 1 neighbourhood certificate without SAT, 1 with one SAT root type. I solved that CNF again: CNF hash, proof hash and size equal, `s VERIFIED UNSAT`. All 63 inputs are proved in the strict chain.
- **(26,36) <= 109: PASS.** 5482 degree pairs: 5480 star and 2 neighbourhood certificates, no SAT step. Input list: the audit thread's `audit/lp-referee/inputs69_26_36.csv` (8822ef6b), 69 bounds, all proved in the strict chain. (g8-theory's own `minimal_26_36.csv` at 3f69ed1 has (26,31) <= 98, which is not proved; with the proved 99 all certificates stay valid.)
- Lower bounds: `graph_25_34_102.txt` and `graph_26_36_109.txt`, own reader and own breadth-first search: 102 and 109 edges, girth 8.

No pair without a certificate, no bad certificate, none off the list. These cells are outside the table of the campaign; nothing is said about novelty.
