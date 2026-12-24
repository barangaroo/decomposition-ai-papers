# Why the audit encoder is sound

Claim: if a bipartite graph with sides m,n, the required girth and at least E edges exists, then `encode(fam,m,n,E,U)` is satisfiable,
provided U(k,l) >= ex(k,l) for all smaller cells. So a verified refutation gives ex(m,n) <= E-1. (Only this direction is needed for upper bounds.
Lower bounds come from explicit graphs checked by `acheck.py`.)

Delete edges until exactly E remain, giving G. Everything below holds for every such G, or for one relabelling of it.

1. **Cycles, row-graph form.** `c[a,b]` is true when rows a,b have a common column (the CNF only forces it upwards; set it exactly).
   - C4-free: two rows share at most one column. This is a sequential at-most-one over the columns.
   - C6-free: if a,b lie in column j, and d meets a and b, then d is in j. Otherwise the three columns are distinct and give a 6-cycle
     (two of them can coincide only if that column holds a, b and d, which with C4-freeness is j).
   - C8-free: if a,b have no common column, at most one row d meets both. For two such rows d,e the columns ad,db,ae,eb: ad=db would put a,b in one column,
     and the same for ad=eb. If ad=ae and db=eb then d,e share two columns (C4). If exactly one of these holds we get a 6-cycle. Otherwise all four are distinct: an 8-cycle.
2. **Cycles, path-counting form** (`cyc='paths'`, used for the second run). C4 is excluded by direct clauses.
   For r not in column c, two rows a at distance 2 from r and in c give two paths r-*-a-c of length 3, hence a cycle of length <= 6.
   For rows r,t with no common column, two columns c,d of t that both end such a 3-path from r give two different r-t paths of length 4, hence a cycle of length <= 8.
3. **Totalizers.** Each node counts the ones in k rows (or k columns). By deletion that number is at most U(k,n) and at least E-U(m-k,n).
4. **Deletion lemma for small sets.** For a set S of a rows and b columns, G-S has at most U(m-a,n-b) edges and loses sum(deg)-e(S) edges.
   So sum(deg) >= E-U(m-a,n-b)+(number of edges known to be inside S). Used for vertex pairs, edges, 3-vertex paths and 4-vertex paths.
5. **Symmetry.** Put a row of maximum degree first. Order its D columns by non-increasing degree and put them before the other columns.
   Then, over all permutations of rows 1.. and of columns D.., take the matrix whose row-major reading is lexicographically largest.
   Rows 1.. are then lex non-increasing, and so are the columns D.. (swapping an out-of-order pair would increase the reading).
   By C4-freeness each row i>=1 meets at most one of the first D columns, so sorted rows meet column 0 first, then column 1, and so on, in blocks.
   Hence the first D columns are also lex non-increasing (an earlier non-empty block starts higher; empty blocks come last because degrees do not increase). Column D-1 beats column D in row 0.
6. **Case split** (`cube_list`, `drive.cubes`). Row 0 has some degree D in the range of item 3. There is one cube per D, plus 'low' for D < ceil(E/m).
   An unsolved D is replaced by all non-increasing degree sequences of its D columns within the range of item 3 and with sum(d_i-1) <= m-1
   (the second neighbourhoods are disjoint, by C4-freeness). The forced blocks are those of item 5.

   A sequence cube that is still unsolved is split once more by the number a of rows of degree D: a = 1, 2, 3, 4 or a >= 5. Row 0 has degree D and D is the maximum, so a >= 1
   and these cases are complete.
7. **Root choice** (`root_choice`, only inside degree-sequence cubes). In item 5, among all rows of maximum degree D, take as row 0 one whose
   non-increasing sequence of column degrees is lexicographically largest. The rest of item 5 is unchanged. In the cube (D; d_0>=...>=d_{D-1}) each row
   of degree D then has a sequence <= (d_0,...): none of its columns has degree above d_0, and at most as many have degree d_0 as in the root sequence.

8. **Counting lemma for a cube** (`counting_feasible`, used with item 7). In the cube (D; d_0>=...) let k be the multiplicity of d_0, a the number of rows of degree D,
   c, b_0, b_l the numbers of columns of degree > d_0, = d_0, < d_0. Then: (i) E <= aD+(D-1)(m-a), as D is the maximum row degree, so a >= E-(D-1)m, and a >= 1.
   (ii) By item 7 a row of degree D meets no column of degree > d_0, so those c columns live on the other m-a rows and carry s <= U(m-a,c) edges, and s >= (d_0+1)c.
   (iii) By item 7 a row of degree D meets at most k columns of degree d_0, so at least a(D-k) edges lie at the b_l columns of smaller degree; these carry between cl*b_l and (d_0-1)b_l
   edges, where cl is the least possible column degree. (iv) All aD edges of the rows of degree D lie at columns of degree <= d_0. (v) The three groups sum to E.
   If no (a,c,b_0,b_l) satisfies (i)-(v) the cube is empty. Such cubes are recorded with verdict `COUNTING LEMMA` and have no CNF; they are re-checked by plain arithmetic.
   Item 8 needs only the bounds U and no solver.

**The table U** (`bounds.py`) contains only: the star lemma ex(m,n) <= n+f(m) with f = floor(m^2/4) for girth 8 (Mantel) and, for girth 10 and m <= 10, f_4(m), found by brute force
for m <= 6 and by averaging for 7..10; one-step min-degree deletion ex(m,n) <= floor(m*ex(m-1,n)/(m-1)), and the same for columns; and cells refuted in this directory.
Afzaly-McKay data is not used anywhere in it.

**Tests.** `brute.py`: 400 checks against exhaustive search without SAT, with and without symmetry, both cycle encodings, and with vacuous and tightest-possible U: 0 failures.
`wit_in_cnf.py`: every certificate graph in range, relabelled as in item 5, satisfies the CNF at its own edge count. `cube_test.py`: it lies in exactly one listed cube and satisfies it.
