# Second proof of ex(16,22) <= 57 (girth >= 8), run by the coordinator

Column-type method of `../../g8-b/` (`run_types.py 22 16 58 3 --rowmin 2`): the 16-side is taken as the columns. All 42 degree sequences are
`s VERIFIED UNSAT` (`types_22_16_58.csv`). It shares no code with the g8-c proof. Inputs:
- column degrees >= 3 = 58-55, from ex(15,22) <= 55, i.e. one column deletion from g8-b's certified ex(15,21) <= 53;
- row degrees >= 2 = 58-56, from ex(16,21) <= 56: 57 edges on 16 rows have a row of degree <= 3, leaving >= 54 > 53 >= ex(15,21).

Then ex(16,23) <= 59: 60 edges on 23 columns have a column of degree <= 2, leaving >= 58 > 57.
