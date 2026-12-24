# LP certificates made here: (26,31) at 99 edges and (27,33) at 106 edges

g8-theory reported (df4d7ae0, `strict_counts/`) that these bounds follow from proved bounds by counting alone. This is an independent proof of the same two statements with another method: integer Farkas certificates of the star LP for every degree pair, no SAT step.
Made with g10-c's `certify_pairs.py`; inputs `minimal_m_n.csv` = all bounds of the strict derivation that fit into the cell (267da661), none of them open. (28,33) <= 108 then follows by deleting one vertex.
| cell | refuted | degree pairs | certificates | check by the audit's `lpcheck2.py` (own lists, own rows) |
|---|---|---|---|---|
| (26,31) <= 98 | 99 | 8712 | 8712 star | all valid, none missing, none off the list |
| (27,33) <= 105 | 106 | 16470 | 16470 star | all valid, none missing, none off the list |
