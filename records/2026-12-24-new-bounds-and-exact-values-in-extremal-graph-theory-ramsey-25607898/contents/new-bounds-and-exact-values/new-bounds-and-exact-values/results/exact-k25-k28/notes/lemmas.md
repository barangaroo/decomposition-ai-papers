# R(K_{2,5},K_{2,8}) on 22 vertices: problem statement, lemmas used before SAT

## Problem
R(K_{2,5},K_{2,8}) is the least N such that every red/blue colouring of E(K_N) contains a blue K_{2,5}
or a red K_{2,8} (the colour names are interchangeable; we fix BLUE <-> K_{2,5}, RED <-> K_{2,8}).
A copy of K_{2,m} in a colour class G means two vertices u,v and m further vertices adjacent (in G) to both;
the colour of uv itself is irrelevant. So a colouring of K_22 avoids both iff for every pair u != v
  b(u,v) := |N_B(u) ∩ N_B(v)| <= 4   and   r(u,v) := |N_R(u) ∩ N_R(v)| <= 7.
Known: 22 <= R <= 23 (Lortz-Mengersen; DS1.18 Table IVc). R = 23 iff such a colouring of K_22 exists.

Notation: n = 22, d_v = blue degree, a(u,v) = 1 if uv blue. For u != v the 20 other vertices w split into
blue-common, red-common and mixed, hence
  r(u,v) = 20 - (d_u - a) - (d_v - a) + b(u,v).                                   (1)

## Lemma A (pair cap).  b(u,v) <= cap(u,v) := min(4, d_u + d_v - 13 - 2a(u,v)).
Proof: b <= 4 is the blue condition; r <= 7 with (1) gives b <= d_u + d_v - 13 - 2a.  (Equivalent to the
original pair condition given the degrees.)

## Lemma C (degree range).  Every blue degree d_v lies in [7, 11].
Proof. Fix v, N = N_B(v) (|N| = d), M = N_R(v) (|M| = r = 21 - d).
(i) d >= 12 impossible. Every x in N has at most 4 blue neighbours inside N (they are common blue
neighbours of x and v), so at least d-5 red neighbours inside N. Every y in M has at most 4 blue
neighbours in N (common blue nbrs of y,v), so at least d-4 red neighbours in N. Count pairs
{w1,w2} ⊂ N with a common red neighbour z (z != v since v is blue to N):
  sum_{pairs in N} r(w1,w2) >= sum_{x in N} C(d-5,2) + sum_{y in M} C(d-4,2) = d C(d-5,2) + (21-d) C(d-4,2),
while it is <= 7 C(d,2). For d = 12..21 the left side exceeds the right side
(504>462, 652>546, 819>637, 1005>735, 1210>840, 1434>952, 1677>1071, 1939>1197, 2220>1330, 2520>1470).
(ii) d <= 6 impossible, symmetric with colours swapped: each y in M has <= 7 red neighbours in M (common red
nbrs of y and v) so >= r-8 blue nbrs in M; each x in N has <= 7 red nbrs in M (common red nbrs of x,v) so
>= r-7 blue nbrs in M. Counting blue common neighbours of pairs in M (v is red to M):
  r C(r-8,2) + d C(r-7,2) <= 4 C(r,2); fails for r = 15..21 (483>420, 628>480, 792>544, 975>612,
1177>684, 1398>760, 1638>840).   (Table re-computed by src/lemmaC_check.py.)

## Lemma B (vertex counting).  For every vertex v,
  pen(v) := sum_{u in N_B(v)} max(0, d_u + d_v - 19) + sum_{u notin N_B(v), u != v} max(0, 17 - d_u - d_v)
           <= d_v^2 - 18 d_v + 84.
Proof. Double counting blue 2-paths v-w-u: sum_{u != v} b(u,v) = sum_{w in N_B(v)} (d_w - 1).
By Lemma A, sum_{w in N_B(v)} (d_w - 1) <= sum_{u != v} cap(u,v). Split the right side:
for u in N_B(v):  (d_u - 1) - cap(u,v) = d_u - 1 - min(4, d_u+d_v-15) = (14 - d_v) + max(0, d_u+d_v-19);
for u notin N_B[v]: cap(u,v) = min(4, d_u+d_v-13) = 4 - max(0, 17-d_u-d_v).
Hence d_v(14-d_v) + sum_{N} max(0,d_u+d_v-19) <= 4(21-d_v) - sum_{non-N} max(0,17-d_u-d_v), i.e. the claim.
(Identity min/max: x - min(4,y) = max(x-4, x-y).)  The right side is 7,4,3,4,7 for d_v = 7..11.
In the CNF: P(v,u,j) (j=1,2,3) is forced true whenever the penalty of u at v is >= j (the penalty is at
most 3 when all degrees are in [7,11]); a totalizer bounds sum_u,j P(v,u,j) <= d^2-18d+84 conditional on d_v = d.
Since P vars are only lower-bounded by the definitions, the added clauses are satisfiable by every genuine
colouring (set P(v,u,j) = [penalty >= j]).

## Lemma E (edge count).  93 <= #blue edges <= 106.
Proof. sum_pairs b = sum_v C(d_v,2) <= 4*231 = 924 and sum_pairs r = sum_v C(21-d_v,2) <= 7*231 = 1617.
Since C(21-d,2) = C(d,2) + 210 - 20d, the second is sum_v C(d_v,2) <= 20 S - 3003 with S = sum d_v.
By convexity sum C(d_v,2) >= min over integer sequences with sum S, attained by near-equal degrees.
S <= 184 gives min sum C >= 680 > 20*184 - 3003 = 677 (and smaller S is worse), so S >= 186 (S even).
S >= 213 gives min sum C >= 927 > 924. So 186 <= S <= 212.  (Checked by src/lemmaE_check.py.)

## Symmetry breaking (cube on D = max blue degree, D in {9,10,11})
Given any valid colouring, D = max_v d_v is in [9,11] (D <= 11 by Lemma C, D >= 9 since S >= 186 > 22*8).
Relabel so that vertex 0 has blue degree D and N_B(0) = {1..D}. Then all blue degrees are <= D.
The group H = Sym({1..D}) x Sym({D+1..21}) preserves these properties. Order the edge variables
x(u,v) (u<v) row-wise (lexicographically by (u,v)) and choose, in the H-orbit of the relabelled colouring,
the lexicographically largest assignment (x = 1 for red). It satisfies x >=lex sigma(x) for each
transposition sigma = (i j), i<j in the same block. For such sigma the positions changed are exactly those
involving exactly one of i,j; the earliest one in row-wise order is (k,i) for the least k (k notin {i,j})
with x(i,k) != x(j,k) [for k<i it is (k,i) in row k, before (k,j); for k>i it is (i,k) in row i, which
precedes rows k and j]. Hence x >=lex sigma(x) iff the sequence (x(i,k))_{k notin{i,j}, k ascending} is
lexicographically >= (x(j,k))_k. We add this only for adjacent pairs (i,i+1) inside each block. (Encoding:
chain of 'prefix-equal' auxiliaries with one-directional definitions, which genuine lex-max solutions satisfy.)

## Lemma D (second moments around vertex 0; used in gen3).  With N = N_B(0) = {1..D}, M = {D+1..21}, for
z != 0 let rho_N(z), beta_N(z) be the numbers of red / blue neighbours of z in N \ {z} (similarly for M).
Double counting common neighbours of pairs inside a set S (vertex 0 is blue to all of N, red to all of M):
  sum_{pairs in N} r = sum_{z!=0} C(rho_N(z),2)                <= 7 C(D,2)
  sum_{pairs in N} b = C(D,2) + sum_{z!=0} C(beta_N(z),2)      <= 4 C(D,2)
  sum_{pairs in M} b = sum_{z!=0} C(beta_M(z),2)               <= 4 C(21-D,2)
  sum_{pairs in M} r = C(21-D,2) + sum_{z!=0} C(rho_M(z),2)    <= 7 C(21-D,2)
Encoding: per z a full totalizer t_k <-> [count >= k]; C(c,2) = sum_{k>=2} (k-1)[c>=k]; each t_k is copied
(k-1) times into fresh literals implied by t_k; an at-most (k-min totalizer) bounds their number.

## Lemma H (exact-cap second moments; used in gen4). Same identities, but with the pair bounds of Lemma A
and its red analogue: by (1), b <= 4 - pb with pb = max(0, 17 + 2a - d1 - d2) (this is r <= 7), and
r <= 7 - pr with pr = max(0, d1 + d2 - 17 - 2a) (this is b <= 4). Hence e.g.
  sum_{z!=0} C(beta_N(z),2) + C(D,2) + sum_{pairs in N} pb <= 4 C(D,2), etc. Pair penalties are encoded by
indicators q_j forced true when (adjacency, degree thresholds) imply penalty >= j (j = 1..5).

## Lemma F (case D = 11).  If vertex 0 has blue degree 11 then G_B[N] is 4-regular and every y in M has
3 or 4 blue neighbours in N, at most one has 3 (so the number of blue N-M edges is >= 39).
Proof. x in N: lambda_x := beta_N(x) = b(0,x) <= 4, so rho_N(x) = 10 - lambda_x >= 6. y in M: beta_N(y) =
b(0,y) <= 4, so rho_N(y) = 11 - beta_N(y) >= 7. By Lemma D (first line), sum_{z != 0} C(rho_N(z),2) <= 385,
while the minimum possible is 11*15 + 10*21 = 375. Raising some rho above its minimum costs at least
C(7,2)-C(6,2) = 6 (x in N) or C(8,2)-C(7,2) = 7 (y in M); two raises cost >= 12 > 10, raising one value by
2 costs >= 13 > 10. So at most one z has rho_N(z) above its minimum, by exactly one. If that z is in N then
sum_{x in N} lambda_x = 43 is odd, contradicting the handshake lemma in G_B[N]. Hence all lambda_x = 4,
and all beta_N(y) = 4 except at most one equal to 3.  []
Cube cover: G_B[N] is isomorphic to one of the 266 4-regular graphs on 11 vertices listed by nauty
`geng -d4 -D4 11` (complete isomorph-free generator); relabel N so that G_B[N] equals the listed graph H,
graph vertex i -> label i+1. The relabelled colouring keeps vertex 0's properties; Sym(M) still acts, so
lex-leader constraints are imposed only inside M (none inside N).

## Lemma G (case D = 9).  If the maximum blue degree is 9 then every degree is 8 or 9, and with vertex 0 of
degree 9: G_B[N] has max degree <= 3, sum_{x in N} max(0, 2 - lambda_x) <= 3, every y in M has >= 1 blue
neighbour in N and sum_{y in M} beta_N(y) >= 45.
Proof. A vertex v of degree 7 has 14 non-neighbours u, each of degree <= 9, each contributing
max(0, 17 - 7 - d_u) >= 1 to pen(v) in Lemma B, but pen(v) <= 7^2 - 18*7 + 84 = 7: contradiction.
So degrees are in {8,9}. For vertex 0 (degree 9) define slack s(u,0) = cap(u,0) - b(u,0) >= 0 (Lemma A).
From the proof of Lemma B: pen(0) + sum_u s(u,0) = 9^2 - 18*9 + 84 = 3 (it is an identity), and pen(0) = 0
since d_x + 9 - 19 <= 0 for neighbours and 17 - 9 - d_u <= 0 for non-neighbours. So sum_u s(u,0) = 3.
For x in N, cap(x,0) = min(4, d_x - 6) = d_x - 6 in {2,3}, b(x,0) = lambda_x, so lambda_x <= 3 and
s(x,0) >= 2 - lambda_x; hence sum_x max(0, 2 - lambda_x) <= 3. For y in M, cap(y,0) = min(4, d_y - 4) = 4
and b(y,0) = beta_N(y), so sum_y (4 - beta_N(y)) <= 3, i.e. sum_y beta_N(y) >= 45, and beta_N(y) >= 1. []
Cube cover: G_B[N] is isomorphic to one of the 790 graphs on 9 vertices with max degree <= 3 (from
`geng -D3 9`, 1165 graphs) satisfying sum max(0, 2 - deg) <= 3; relabel N accordingly; lex only inside M.

## Case split (covers every hypothetical colouring of K_22)
By Lemma C all blue degrees lie in [7,11]; by Lemma E, S = sum d >= 186 > 22*8, so Delta := max degree is 9, 10 or 11.
  Case 11: Delta = 11.  Vertex 0 of degree 11, N = {1..11}; all degrees <= 11. Lemma F -> 266 cubes (cubes11/).
  Case 9:  Delta = 9.   Lemma G -> degrees in {8,9}; vertex 0 of degree 9; 790 cubes (cubes9/).
  Case 10: Delta = 10, all degrees in [7,10], some degree = 10 (clause OR_v [d_v >= 10] is added). Split by delta = min degree:
   (i)   delta = 7: vertex 0 = a vertex of degree 7, N = {1..7}. Lemma J -> 29 cubes.
   (ii)  delta = 8: vertex 0 = a vertex of degree 8, all degrees in [8,10]. Lemma L -> 420 cubes.
   (iii) delta >= 9: all degrees in {9,10}. Lemma K:
         (iii-A) some degree-10 vertex has a degree-10 blue neighbour: it is vertex 0. 906 cubes.
         (iii-B) the degree-10 vertices are pairwise blue-non-adjacent: monolithic instance (lex in N and M).
In every case the relabelling group that fixes the case's choice of vertex 0, N and the cube graph on N is
Sym(M) (cubes) or Sym(N) x Sym(M) (monolithic), so the lex-leader constraints of the first section apply
inside those blocks only.

## Lemma J (case i).  Vertex 0 of degree 7, all degrees <= 10.  Then (a) G_B[N] has max degree <= 2;
(b) G_B[M] is 6-regular (|M| = 14); (c) every x in N has 7 or 8 blue neighbours in M, at most one has 8.
Proof. (a) lambda_x = b(0,x) <= cap(x,0) = min(4, 7 + d_x - 15) = d_x - 8 <= 2.
(b),(c): y in M: rho_M(y) = r(0,y) <= 7 so beta_M(y) = 13 - rho_M(y) >= 6; x in N: rho_M(x) = r(0,x) <= 7 so
beta_M(x) = 14 - rho_M(x) >= 7. Lemma D (third line): sum_{z != 0} C(beta_M(z),2) <= 4 C(14,2) = 364, minimum
14*15 + 7*21 = 357. One raise costs >= 6, two cost >= 12 > 7; a raise of y in M makes sum_{y in M} beta_M(y)
= 85 odd (handshake in G_B[M]); so only one x may have beta_M(x) = 8.  []
Cubes: the 29 graphs on 7 vertices with max degree <= 2 (geng -D2 7). Added constraints: beta_M(y) = 6 for
y in M; 7 <= beta_M(x) <= 8 for x in N; sum_{x in N} beta_M(x) <= 50.

## Lemma L (case ii). Vertex 0 of degree 8, all degrees in [8,10]. Then G_B[N] has max degree <= 3 and at most
4 isolated vertices.  Proof: lambda_x <= cap(x,0) = min(4, d_x - 7) = d_x - 7 <= 3. The identity
pen(0) + sum_u s(u,0) = 8^2 - 18*8 + 84 = 4 gives sum_{x in N} (d_x - 7 - lambda_x) <= 4, and each isolated
x contributes d_x - 7 >= 1.  []  Cubes: 420 graphs (geng -D3 8, <= 4 isolated vertices).

## Lemma K (case iii). All degrees in {9,10}, vertex 0 of degree 10, t := number of degree-10 neighbours
of 0. Then sum_{x in N} (4 - lambda_x) + sum_{y in M} (4 - beta_N(y)) = 4 - t.
Proof: pen(0) = t (neighbour penalty d_x + 10 - 19 = 1 iff d_x = 10; non-neighbour penalty 17 - 10 - d_u < 0);
cap(x,0) = min(4, d_x + 10 - 15) = 4, cap(y,0) = min(4, d_y + 10 - 13) = 4; and pen(0) + sum s = 4.  []
(iii-A): t >= 1, so sum_x (4 - lambda_x) <= 3; it equals 40 - 2 e(G_B[N]) hence is even, so <= 2:
G_B[N] has max degree <= 4 and >= 19 edges: 906 graphs (geng -D4 10 19:20). Also sum_y beta_N(y) >= 41.
(iii-B): if no two degree-10 vertices are blue-adjacent, they form a red clique K; for u,v in K,
r(u,v) = 20 - 10 - 10 + 0 + b(u,v) = b(u,v) <= 4 while r(u,v) >= |K| - 2, so |K| <= 6. Also t = 0 gives
e(G_B[N]) >= 18 and sum_y beta_N(y) >= 40.

## Case iii-B refinement (cubes_iiiB/, 24 cubes; used if the monolithic iii-B run does not finish)
k := |K| in {2,4,6} (K = degree-10 vertices; S = 198 + k even; k <= 6 by Lemma K's clique argument; k >= 1
since Delta = 10). Vertex 0 in K; all of N = N_B(0) have degree 9 (K is blue-independent), so t = 0 and by
Lemma K: sum_x (4 - lambda_x) = delta_N in {0,2,4} (even, since = 40 - 2e) and sum_y beta_N(y) = 40 + delta_N.
The multiset of deficits 4 - lambda_x is a partition of delta_N into parts <= 4: (), (1,1), (2), (1,1,1,1),
(2,1,1), (2,2), (3,1), (4) — 8 cubes per k. Labelling: N sorted by lambda nonincreasing; M = K\{0} first
(labels 11..10+k-1), then the degree-9 vertices of M. The group preserving all this is
prod Sym(equal-lambda blocks of N) x Sym(K\{0}) x Sym(M\K); lex-leader for adjacent transpositions in each
block. Added: exact lambda_x per vertex, degree of every vertex fixed (10 on K, 9 elsewhere), K red clique,
sum_y beta_N(y) >= 40 + delta_N.

## Second split of case (iii) (degrees in {9,10}, Delta = 10) actually used
  (iii-1) some degree-9 vertex has no degree-10 blue neighbour: it is vertex 0. Lemma M -> 123 cubes.
  (iii-2) every degree-9 vertex has a degree-10 blue neighbour (encoded with auxiliaries a_vu -> blue(vu),
          a_vu -> d_u >= 10, clause [d_v >= 10] OR_u a_vu). Combined with (iii-A)/(iii-B) for the choice of vertex 0.
## Lemma M (iii-1). Vertex 0 of degree 9 with all neighbours of degree 9 (all degrees in {9,10}). Then
G_B[N] has max degree <= 3 and 12 or 13 edges, and sum_y beta_N(y) >= 45.
Proof: pen(0) = 0 (9+9-19 < 0; 17-9-d_u < 0), so sum_u s(u,0) = 3. cap(x,0) = min(4, 9+9-15) = 3, so
lambda_x <= 3 and sum_x (3 - lambda_x) <= 3; this sum is 27 - 2e, odd, so e in {12,13}. cap(y,0) =
min(4, 9 + d_y - 13) = 4 so sum_y (4 - beta_N(y)) <= 3, i.e. sum_y beta_N(y) >= 45.  []
Cubes: geng -D3 9 12:13 (123 graphs).
## Encodings per cube family: gen3 (Lemma D) for cubes11, cubes9, case i, case ii indices 0..79 and 83..84;
gen4 (Lemma H, exact caps; no Lemma D) for case ii indices 80..82 (test_ii4) and 85.. , iii-1, iii-A.
Both validated on n = 21 (circulant and a non-regular 21-vertex solution): SAT where they must be.

## Split of case Delta = 9 used for the slow tail (cube indices >= 619)
  (9-1) some degree-9 vertex has only degree-9 neighbours: it is vertex 0. As in Lemma M (pen(0) = 0 since
        17-9-d_u <= 0 for d_u >= 8; cap(x,0) = 3; cap(y,0) = 4): G_B[N] has max degree <= 3 and 12 or 13 edges,
        sum_y beta_N(y) >= 45.  123 cubes (geng -D3 9 12:13), prefix c91_.
  (9-2) every degree-9 vertex has a degree-8 blue neighbour (aux-variable clause). Original Delta=9 cubes
        (vertex 0 any degree-9 vertex) with this extra clause, prefix c92_, used for indices 619..789.
  Cubes c9_0..c9_618 were solved without the extra clause, so they cover both sub-cases.

## Split of case (ii) (Delta = 10, delta = 8, all degrees in [8,10]) used for cube indices 96 and 101..419
  (ii-1) some degree-9 vertex has only degree-9 blue neighbours: it is vertex 0 (D = 9, N = {1..9}, |M| = 12).
         pen(0) = 0 (neighbours: 9 + 9 - 19 < 0; non-neighbours: 17 - 9 - d_u <= 0 as d_u >= 8), so by the identity
         pen(0) + sum_u s(u,0) = 9^2 - 18*9 + 84 = 3 the slacks sum to 3. cap(x,0) = min(4, 9+9-15) = 3 for x in N,
         so lambda_x <= 3 and sum_x (3 - lambda_x) <= 3; the sum equals 27 - 2e(G_B[N]) (odd), so e in {12,13}.
         cap(y,0) = min(4, 9 + d_y - 13) = 4 (d_y >= 8), so sum_y (4 - beta_N(y)) <= 3, i.e. sum_y beta_N(y) >= 45.
         Cubes: geng -D3 9 12:13 (123 graphs, same list as Lemma M), prefix cii1_. Extra clauses: d_x = 9 on N,
         some vertex of degree 8 (delta = 8), some vertex of degree >= 10 (Delta = 10), sum_y beta_N(y) >= 45.
  (ii-2) every degree-9 vertex has a blue neighbour of degree 8 or 10. Clause per v: [d_v <= 8] OR [d_v >= 10]
         OR_u a_vu with a_vu -> blue(vu), a_vu -> not([d_u >= 9] and not [d_u >= 10]).  Vertex 0 = a degree-8 vertex
         as in Lemma L; same 420 cubes, prefix cii2_.
  (ii-1) or (ii-2) always holds (negation of (ii-1) = every degree-9 vertex has a blue neighbour of degree != 9).
  Both extra conditions are invariant under relabelling, so the lex-leader constraints in M stay valid.
  Coverage of case (ii): for each i < 420, cii_i or cii2_i; and all cii1_i (checked by src/audit.py).

## Re-cover of (9-2) by a degree-8 vertex (family c98_, 46 cubes) [added 2026-12-22 afternoon]
In case Delta = 9 all degrees are 8 or 9 (Lemma G). In sub-case (9-2) every degree-9 vertex has a degree-8 blue
neighbour, so a degree-8 vertex exists (Delta = 9 gives a degree-9 vertex). Take it as vertex 0 (D = 8, N = {1..8},
|M| = 13). For x in N: lambda_x = b(0,x) <= cap(x,0) = min(4, 8 + d_x - 15) = d_x - 7 <= 2 (Lemma A, a = 1).
So G_B[N] has maximum degree <= 2: one of the 46 graphs of `geng -D2 8`. CNF: gen4 with D = 8, degrees in [8,9]
(D_is_max off), lex-leader inside M only, plus the (9-2) clause. All relabellings fixing vertex 0 and N pointwise
preserve every added condition, so lex in M stays valid.
Coverage: Delta = 9 = (9-1) u (9-2); (9-1) by all c91_ (123); (9-2) by all c98_ (46) -- or, alternatively, for every
i < 790 by c9_i or c92_i. The audit accepts either.

## Re-split of case (ii) (Delta = 10, delta = 8, degrees in [8,10]) [added 2026-12-22 afternoon]
  (ii-1) as before (cii1_, 123 cubes).
  (ii-alpha) some degree-8 vertex has no degree-10 blue neighbour: vertex 0 := it. Then d_x <= 9 on N, so
          lambda_x <= cap(x,0) = d_x - 7 <= 2: G_B[N] is one of the 46 graphs of `geng -D2 8`. Family ciia_.
  (ii-beta) every degree-8 vertex has a degree-10 blue neighbour. Within (ii-2) (i.e. not (ii-1)), vertex 0 := any
          degree-8 vertex, Lemma L cubes (420); both clauses (beta) and (ii-2) are added. Family ciib_.
  Case (ii) = (ii-1) u (ii-alpha) u ((ii-beta) n (ii-2)), since not (ii-1) = (ii-2) and not (ii-alpha) = (ii-beta).
  Per cube i < 420 the audit accepts cii_i, or cii2_i (needs all cii1_), or ciib_i (needs all cii1_ and all ciia_).

## Local split of leaf c98_0042 (H = C8, the only slow c98 cube; monolithic run timed out at 1200 s)
Branch on the colours of the 4 edges 2-21, 2-15, 3-21, 3-15 (DIMACS variables 60, 54, 78, 72): 16 branches
c98_0042_s0..s15, branch j = the j-th of the 2^4 sign patterns (listed explicitly in notes/splits.json). This is a pure
case distinction on variable values, so it needs no lemma; src/audit.py (split_covers) checks by enumeration that the
16 unit patterns cover all 2^4 assignments. 14 branches die immediately (lex-leader in M); s13 and s15 took 486 s / 569 s.
(A further split of s15 on edges 2-20,3-20,4-21,4-15,2-14 was started and abandoned once s15 was solved directly; its
entry in splits.json is harmless: the coverage check accepts s15 through its own proof.)

## Local split of leaf ciia_0042 (H = C8, family ciia; added 2026-12-22 evening)
Same pure case distinction as for c98_0042 (same D = 8, same vertex labels, same DIMACS variables since gen4 numbers
x(u,v) identically): the 4 edges 2-21, 2-15, 3-21, 3-15 (variables 60, 54, 78, 72), 16 branches ciia_0042_s0..s15,
branch j = j-th sign pattern of itertools.product((1,0), repeat=4), listed in notes/splits.json; coverage of all 2^4
assignments is checked by audit.split_covers (at split time and in `audit.py coverage`).

## Local split of leaf ciib_0338 (H = GCOf?w; monolithic ciib_0338 timed out at 1200 s, cii2_0338 at 900 s)
Pure case distinction on the colours of the 4 edges 1-15, 1-16, 7-21, 8-21 (DIMACS variables 35, 36, 140, 153 in the
ciib/gen4 encoding), 16 branches ciib_0338_s0..s15 (sign patterns in notes/splits.json, coverage machine-checked by
audit.split_covers). Motivation (not needed for soundness): by the lex-leader constraints in M the row x(.,1) is
non-increasing on M = {9..21}, so x(1,15), x(1,16) encode d_1; 7 and 8 are the degree-3 vertices of H.
Branches that time out (TL 900 s) are split again (nested splits ciib_0338_s<j>, recorded the same way).

## Local split of leaf ciib_0096 (H = G?BDbO; monolithic ciib_0096 timed out at 1200 s)
Same 4 edges 1-15, 1-16, 7-21, 8-21 (variables 35, 36, 140, 153), 16 branches ciib_0096_s0..s15, recorded in
notes/splits.json, coverage machine-checked (audit.split_covers). Pure case distinction; no lemma needed.

## Local split of leaf ciib_0169 (H = G?bB@o; monolithic ciib_0169 timed out at 1200 s)
Same 4 edges 1-15, 1-16, 7-21, 8-21 (variables 35, 36, 140, 153), 16 branches ciib_0169_s0..s15, recorded in
notes/splits.json, coverage machine-checked (audit.split_covers). Pure case distinction; no lemma needed.

## Case (ii) completion (2026-12-22 evening)
Groups 101..292 are covered by ciib_i + all 46 ciia_ (ciia_0042 via its 16-branch split); groups 96, 169 and 338 by
the splits of ciib_0096, ciib_0169, ciib_0338 above (cii2_0338 timed out and is not used). The (ii-alpha)/(ii-beta)
re-split is stated in "Re-split of case (ii)"; audit.required_leaves encodes exactly that alternative.
