# Method and soundness proof

z(m,n) = largest number of ones in an m x n 0/1 matrix in which two different rows share at most one common column (equivalently, two
different columns share at most one common row). C2(x) = x(x-1)/2. P = rows, L = columns.

`check.py` rebuilds, by induction on m+n, a table U(m,n) >= z(m,n). **No published bound is an input.** U(m,n)=0 if a side is 0; U(1,n)=n.
Deleting ones keeps the property, so if no matrix has exactly e ones then z(m,n) <= e-1.

## Start value
u = the minimum of
- the convexity bound: sum C2(d_j) <= C2(P) for the column sums d_j (each row pair lies in at most one column), and the same for rows;
- floor(m U(m-1,n)/(m-1)) and floor(n U(m,n-1)/(n-1)) (average over all one-row or one-column deletions).

Then e = u is refuted, u drops by 1, and so on. While working on (m,n), U(m,n) is the current u (already proved).

## Level 1: one side
Suppose a P x L matrix has exactly e ones. Its non-increasing column sequence d satisfies sum d = e, sum C2(d_j) <= C2(P), and
d_1+...+d_j <= U(P,j) for every j (those j columns are a P x j matrix). `sequences` lists all such d; its cut-offs are only
"sum unreachable" and "even the balanced completion exceeds the pair budget".

Let the distinct column sizes be k_1 > k_2 > ..., with n_i columns of size k_i. The type of a row is t, t_i = number of its ones in columns
of size k_i. Every row type satisfies
- t_i <= n_i and sum t_i(k_i-1) <= P-1 (other rows met through different columns of the row are different);
- (deletion) delete the row and any j of its columns. What is left is (P-1) x (L-j) with e - |t| - sum over the deleted columns of (k-1) ones,
  so |t| + sum(k-1) >= e - U(P-1,L-j). The test uses the j smallest columns.

With x_t = number of rows of type t >= 0: sum x_t = P; sum x_t t_i = k_i n_i; sum x_t C2(t_i) <= C2(n_i); sum x_t t_i t_j <= n_i n_j (i != j),
since a pair of columns has at most one common row. A certificate is an integer combination of these rows (multipliers >= 0 on the
inequalities), whose left side has, over the box 0 <= x_t <= P, a minimum larger than its right side. So there is no solution.

If every column sequence (or every row sequence, exchanging the roles) is refuted, e is impossible.

## Level 2: both sides
Otherwise the matrix has a surviving column sequence c **and** a surviving row sequence r. For each pair (c,r) the variables are x_t (rows of
type t over column classes, with |t| a size in r), y_u (columns of type u over row classes) and optionally f_tu = number of ones in a row of
type t and a column of type u. Valid constraints:
- class sizes; ones per class, on both sides; ones in (row class j, column class i) counted from x equals the count from y; pair caps on both sides;
- for sets A of column classes and B of row classes, the ones in B x A are at most U(|B|,|A|);
- sum_u f_tu over columns of size k_i = t_i x_t; sum_t f_tu over rows of size r_j = u_j y_u;
- reach by class: a row p of type t in class j0 meets every other row at most once, so over its columns, sum (u_j - [j=j0]) <= N_j - [j=j0].
  Summed over the rows of type t: sum_u f_tu (u_j - [j=j0]) <= x_t (N_j - [j=j0]). The same for columns.

A certificate is a binary tree: an inner node splits an integer variable v into v <= a and v >= a+1. A leaf is either an integer
combination as above (box: 0 <= x_t <= P, 0 <= y_u <= L, 0 <= f <= e, tightened by the splits) or a single point: all x_t and y_u fixed.

## Level 3: SAT
At a single-point leaf the types of all rows and columns are known. `sattype.py` writes the CNF: rows and columns are sorted by type; variable
a_ij; for every row i and column size k, the exact number of ones in the columns of size k; the same for columns; two rows share at most one
column; if sum C2(c_j) = C2(P), two rows share exactly one. Permuting rows of equal type and columns of equal type maps solutions to solutions.
Take the solution whose a, read row by row, is lexicographically largest in its orbit; then consecutive equal-type rows are lexicographically
non-increasing and so are consecutive equal-type columns. (If two equal-type columns were out of order, exchange them: the first row where they
differ is the first place where the matrix changes, and it gets larger. Rows: the same.) These orderings are added, so UNSAT means no matrix
with these types exists. The proof is checked by `cake_lpr` (`satproofs.py`, `satproofs.csv`).

## What must be trusted
`check.py` (standard library only), `sattype.py` with python-sat's cardinality encodings (the CNF generator), and `cake_lpr`.
OR-tools, HiGHS and CaDiCaL only find the certificates. A SAT answer is a matrix; it is checked directly and used as a lower bound.

## Order of rows in the certificates (0-based index of a multiplier)
Level 1: [sum x = P], [ones in class i, i = 0..K-1], then the inequalities [C2 cap of class i, i = 0..K-1], [pair caps (a,b), a<b, in the order
(0,1),(0,2),(1,2),(0,3),...: outer loop b, inner loop a]. Classes are by decreasing size; types are in lexicographic order.
Joint system, equalities: row classes (j), column classes (i), ones per column class from x (i), ones per row class from y (j), blocks (i outer,
j inner), then with f: per row type t, the columns classes i with t_i>0; per column type u, the row classes j with u_j>0.
Joint system, inequalities: for x then for y: for i: C2 cap (i), then pair caps (i,j) for j<i; block bounds U for A (bit mask over column classes,
ascending) and B (bit mask over row classes, ascending), **listed only if** U(|B|,|A|) < min(ones in A, ones in B); then with f: per row type t,
reach for j = 0..; per column type u, reach for i = 0.. .
