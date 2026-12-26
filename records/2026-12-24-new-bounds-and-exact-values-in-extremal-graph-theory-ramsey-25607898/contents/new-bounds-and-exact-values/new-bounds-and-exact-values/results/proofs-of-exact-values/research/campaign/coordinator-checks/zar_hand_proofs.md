# Hand proofs for five Zarankiewicz values

Found on 23 Dec by two sceptical reviewers who were asked to show that no computer is needed. **Status: written by one reviewer each; a second referee is reading them.** The values are also certified by the
counting certificates and SAT leaves in `../zar-sweep/`, so they do not depend on these proofs. Rows are points, columns are blocks. Script names refer to the reviewers' scratch folders and are not kept here.

## z(26,33)=161 (162 refuted)

**Status:** hand proof found. **Inputs:** No published value and no value from the ledger. Only one-sided convexity (24x33<=151) and the lemma z(25,33)<=156, proved above.

SETUP. 26 points, 33 blocks, any two blocks share <=1 point, sum of block sizes 162.
LEMMA: z(25,33)<=156. Suppose 157.
- Convexity on 24 points (276 pairs) gives <=151, so every point has degree r>=6. Put e=r-6; sum e = 7.
- A block of size>=7 meets >=35 others, but there are only 32. So sizes are <=6.
- Let x,n4,n3,n2 count blocks of size 6,4,3,2. The pairs used are 298+x+n3+3n2 <= 300. A point with excess e has sum(5-size) over its blocks >= 4e.
- x=2 (then no triple, all pairs covered): a 6-block A has s = excess on A <= 2 and exactly 2-s blocks disjoint from it. The points off A lie on 7-s disjoint blocks in total. s=2 needs 5 incidences in no block. s=1 needs one block with six 7-points, i.e. a 6-block with s=6>2. s=0 needs two blocks of sizes 4..6 with total 7. All impossible.
- x<=1: count pairs of blocks of size<=4 meeting at excess points. A point on t triples needs >= C(4e-t,2) such pairs. With 0,1,2 triples the total needed is >=42, 33, 24. Available are at most 36, 28, 15. Contradiction.

THEOREM. Suppose 162 on 26 points.
(1) By the lemma r>=6. Put e=r-6, sum e = 6. Sizes are <=6 as before. Pairs used are 318+x+n3+3n2, so the number of uncovered pairs is u=7-x-n3-3n2>=0. Also W := n4+2n3+3n2 = 3+x. A point with a 6-blocks and small weight w (sum of 5-size over blocks of size<=4) lies in d=1-a+w uncovered pairs if r=6, and d=w-a-3 if r=7. A point with r=8 needs w>=7. At least 20 points have r=6 and those on no 6-block have d>=1, so 2u>=20-6x, hence x>=2.
(2) Let A be a 6-block and s its excess. Then s<=2, exactly 2-s blocks are disjoint from A, and they contain in total 6-s+U_A incidences (U_A = uncovered pairs from A to outside). s=2 is impossible (4 incidences, no block). If s=1, one block D contains five 7-points. D is not a 6-block (its s would be 5), so |D|=5 and its five points need 5*3=15 weight from distinct small blocks, but W=3+x<=10. So s=0: no point of S={points with e>0} lies on any 6-block, and exactly two blocks E1,E2 miss A, they contain S, and |E1|+|E2|=6+U_A.
(3) Neither E is a 6-block (it would have no excess point, so U_A>=6 and the other E would be a 6-block containing S).
- A 5-block E1 with k points of S needs weight 3k. (5,5): 9 against W<=6 (u>=4 forces x<=3). (5,4): the quad has 4 points of S, needing 1+8=9>7, or else E1 has >=3, needing 9>7. (5,3): 9>8. (5,2): 12>10.
- A point with r=8 lies on both E's and needs w>=7. That forces W>=11 for (4,4) and (4,3), >=13 for (4,2), and >=9 for (3,3), where n3>=2 gives x<=5 and W<=8. So S is six 7-points.
- (4,2): 12>10. (4,3), x<=5, W<=8: k1=3 on the quad with the triple disjoint from it needs 1+6+2=9, and k1=4 needs 9.
- (4,4), u>=2, x<=5, W<=8: 3+3 points of S need 1+6+1=8. So x=5, n4=8, u=2, every S-point has c=3 (c = number of quads), d=0.
- (3,3), U_A=0: S is the disjoint union of E1,E2. The three points of E1 each need one more small block, so W>=2+3+2=7, x>=4.
Hence in every case the 6-blocks pairwise meet, so sum over points of C(a,2) = C(x,2).
(4) Case x=5, n4=8, u=2. Every 6-block has U_A=2, so both uncovered pairs have exactly one end on each 6-block, and the two ends y,z of each pair satisfy a_y+a_z=5. Off S: sum c = 32-18 = 14, a=1+c-d, sum C(a,2)=10.
- Four distinct ends: their c=a sums to 10, their C(a,2) sums to >=8. The other points carry c=4 with a=1+c, adding >=4. 12>10.
- Common end y with a=t: the ends carry c = (t+1)+2(5-t). The rest carry 3+t. So the sum is >= C(t,2)+2C(5-t,2)+3+t = 23,16,12,11,13,18 for t=0..5, always >10.
(5) Cases with two disjoint triples E1,E2 partitioning S.
- x=4, n3=3, n4=1: the points of E1 need three further distinct small blocks; only one quad and one triple remain. No.
- x=5, n3=2, n4=4, u=0: S-points have c=1. The other points have a=1+c, sum c=10, sum C(1+c,2)=10, so c<=1. Each quad meets all five 6-blocks, so the a's on it sum to 5, but they are all 0 or 2. No.
- x=4, n3=2, n4=3, u=1: the uncovered pair {y,z} avoids all 6-blocks (U_A=0). Let j = number of y,z in S; these have c=2. Off S, sum c=6-j and sum C(1+c,2)=6. If j>=1 some point has c=2, a=3. A quad through it has a's summing to 4 (it meets all four 6-blocks), but the remaining a's are 0, 2 or 3. No. So j=0.
(6) The rigid structure.
- 6-blocks A1..A4 meet in six points P_ij. The three quads are {P_ij,P_kl,s,s'}. S consists of six 7-points. y,z lie on no small or 6-block. There are 12 ordinary points, three on each A_i. The other 24 blocks have size 5 and each meets every A_i.
- A 5-block contains at most one P (P_ij,P_ik lie on A_i, P_ij,P_kl lie on a quad). So the six blocks through y are {y,P_ij,o_k,o_l,s}, one for each ij. Same for z.
- P_ij has exactly one more block {P_ij,o_k,o_l,s,s'}. The remaining six 5-blocks are four ordinary points (one per group) plus one point of S. Call the four points a Q-set.
- An ordinary point of group k lies on A_k, one y-block, one z-block, one P-block and two Q-sets. So the y-, z- and P-blocks give three perfect matchings M_y,M_z,M_w of the 12 ordinary points, each with exactly ONE edge between each pair of groups. Together these 18 edges are exactly the pairs from different groups in no common Q-set. Call this graph L.
(7) The 6 Q-sets are vertices and ordinary points are edges (each in two Q-sets, no repeats). This gives a 4-regular graph on 6 vertices, the octahedron +-1,+-2,+-3, and the four groups are disjoint perfect matchings. A perfect matching is F(a,b,c)={ {a1,b2}, {-b2,c3}, {-c3,-a1} } with signs a,b,c. Two are disjoint iff the triples differ in >=2 places, so WLOG the groups are the four triples with abc=+. L joins disjoint edges of different groups. Label the edge of group k of type 12, 23, 31 by the ordered pair (k,t), where t is the group obtained from k by flipping the signs (a,b), (b,c), (c,a). Then (k,t) is joined in L exactly to (k',t) for the two other k', and to (t,k). So L is four triangles T_t={(k,t): k!=t} plus the links (k,t)-(t,k).
(8) Three perfect matchings partition L, each uses at most one edge of a triangle, so each uses exactly one edge of every T_t. Take M_y and let (k,t) be the vertex of T_t missed by its T_t-edge. Then (k,t) is matched to (t,k), so the M_y-edge in T_k also misses (t,k). With {m,n} the other two groups, M_y contains (m,t)(n,t) and (m,k)(n,k), two edges between groups m and n. This contradicts (6). QED.

CHECKS: v26.py and v26b.py confirm the lists of size sequences, the surviving (E1,E2) options in (3), and (7)-(8) by brute force: all 30 systems of four disjoint matchings, 0 decompositions of L into matchings with one edge per pair of groups. Steps (1),(2),(4),(5),(6) are short arithmetic checked by hand only.

## z(21,37)=142 (143 refuted)

**Status:** hand proof with a tiny finite check. **Inputs:** No published value and no value from the ledger. Only z(20,37)<=137, one step of convexity (3*37=111 pairs, then 26 more quads use 78 of the remaining 79). It is also column U1 of the audit.

(1) Reduction (by hand). Convexity gives z(20,37)<=137, so all point degrees are >=6, and since the sum is 143=7*21-4 at least four points have degree 6. The deficit of a point is d=20-sum(size-1); the total deficit is 2(210-pairs used). A degree-6 point on a5 5-blocks and no 6-block has d>=2-a5.
- Without a 6-block, with x5 5-blocks, the pairs used are >=207+x5.
- x5=0: need >=8, have <=6. x5=2: at most one point is on both 5-blocks, need >=3, have <=2. x5=3: total 0, but at most 3 points lie on two 5-blocks.
- x5=1: need >=4, have <=4. So exactly four degree-6 points, all on the 5-block, carry all the deficit; but uncovered pairs would then lie inside that block. No.
- The only sequence with a block of size>=6 is 6^1 4^29 3^7, with all pairs covered.
Point types (quads,triples): on the 6-line (5,0),(3,3),(1,6), outside (6,1),(4,4),(2,7). If all six line points are (5,0), 30 quads are needed but only 29 exist. If five are (5,0) and one is (3,3), an outside point is (4,4): at least 3 of its 4 triples miss the line, but only 2 of its 8 blocks can. If one is (1,6), the seventh triple covers the same three points as its quad. So four line points p1..p4 are (5,0), two points x,y are (3,3), and all 15 outside points are (6,1).

(2) Structure. The 15 outside points are the seventh triple T={t1,t2,t3}, the 6-set X (on the x-triples) and the 6-set Y (on the y-triples). The three quads missing the line partition X u Y into Q1,Q2,Q3. Each p_j has two quads giving triangles across Q1,Q2,Q3 and three quads {p_j,t,q,q'}, one for each pair of Q's. So there are 8 triangles and each of the 12 points lies on exactly two. View points as edges of a simple cubic graph G on the 8 triangles; Q1,Q2,Q3 are then a proper 3-edge-colouring. Let R join two points (edges of G) of different colour and no common triangle; R is 4-regular with 24 edges. Each p_j is a pair {u,v} of non-adjacent vertices of G, the four p_j form a perfect matching on V(G), and the six edges of G missing u and v must split into 3 disjoint R-pairs ({u,v} is then 'usable'). The remaining 12 R-edges come from the lines through x and y. They form a 2-regular graph H in which X and Y are each closed and alternately coloured x,y, so H is two 6-cycles.

(3) G=K4+K4 (by hand). R is a K_{2,2} between A_i and B_j (i!=j), where A_i,B_i are the pairs of opposite edges of the two K4's. The six K_{2,2} go round a cycle A1B2,B2A3,A3B1,B1A2,A2B3,B3A1, alternately odd and even.
- Each p_j lies entirely in the odd or the even ones. If s of them are odd, H has 4-s edges in each odd and s in each even K_{2,2}. s=0,4 gives 4-cycles, s=1,3 gives a 12-cycle. So s=2, with p1,p2 odd and p3,p4 even.
- Any two p's agree in exactly one class A_c and exactly one class B_c'. The pairs p1,p2 and p3,p4 agree in the same classes (with opposite elements), and c=c', since otherwise two p's share an R-edge. Take c=1: p1,p2 contain a in A1 and b in B1, p3,p4 contain a',b'. The hexagons are X={a',b'} u B2 u A3 and Y={a,b} u A2 u B3.
- Each t_i gives a perfect matching of R with one edge from each p_j, one X-edge and one Y-edge. It has the same number of edges in each odd K_{2,2}, so its number of odd edges is a multiple of 3 between 2 and 4, hence 3: exactly one edge in each of the six K_{2,2}.
- Take the t whose X-edge is at a' and lies in A1B2. Then a is matched in B3A1. The p3,p4 edges there use a', so this is the Y-edge. So p1,p2 supply the A3B1 and A2B3 edges, say p1 in A3B1 with element g1 of A3 and p2 in A2B3 with element h2 of A2. The B2A3 edge uses the other element g2, from p3 say. The B1A2 edge uses h1, from p4. p1 contains h1 and g1. p4 contains h1 and differs from p3 on A2, so p3 contains h2. Then p3 contains a',h2,g2 and p1 contains a,h1,g1: they agree nowhere, but any two p's agree in exactly one A-class. Contradiction.

(4) G connected (tiny finite check). There are 7 such 3-edge-coloured graphs up to isomorphism and colour permutation. Vertices are 0..7, an edge is written as its two ends, colours are separated by |.
G1: 04 15 26 37|07 14 25 36|01 23 45 67. Usable: 02,16,34,57, the only matching. Two edge-disjoint choices, equivalent, each leaving H with cycles 3,3,6.
G2: 04 15 26 37|07 14 25 36|01 23 46 57. Usable: 02,06,13,16,24,34; vertices 5 and 7 are in none.
G3: 04 15 26 37|07 14 25 36|01 27 35 46. Every usable pair meets {0,1,4}, so no perfect matching.
G4: 04 15 26 37|07 14 25 36|02 13 46 57. No usable pair.
G5: 04 15 26 37|07 14 25 36|02 16 34 57. Usable: 01,06,17,67,23,24,35,45, each with a unique splitting. The 4 matchings give one leftover graph, with cycles 4 and 8.
G6: 04 15 26 37|07 14 25 36|06 17 24 35. Usable: 05,16,27,34,01,12,23,03,45,56,67,47. 9 matchings, 16 edge-disjoint choices in 4 orbits, with leftover cycles 12; 12; 4,4,4; 3,3,3,3.
G8 (cube, colours = directions): 01 23 45 67|02 13 46 57|04 15 26 37. No usable pair.
In no case is H two hexagons, so 143 is impossible.

STATUS OF THE CHECK: part (4) was enumerated by a short Python program in seconds. It is small enough to redo by hand, but I did not replace it by an argument. The same program also finds no completion for K4+K4 (0 of 192), confirming the conclusion of (3). v21.py confirms the 11 size sequences and the point-type cases in (1).

**What this reviewer did not check:**

- I did not formally verify either proof or have a second party read it. For z(26,33), steps (1), (2), (4), (5) and (6) were checked by hand only; the programs cover the size sequences, the (E1,E2) options in step (3), and steps (7)-(8).
- For z(21,37), the individual intermediate claims in the K4+K4 argument were not each programmed. Only its conclusion was confirmed, by exhaustive search of that case.
- The list of 7 connected coloured cubic graphs comes from my own enumeration (64 labelled cases reduced by isomorphism and colour permutation), not from a printed table.
- I did not find an argument that removes the 7-graph table for z(21,37). I do not claim that none exists.
- I did not rerun the repository's certificates, and I did not re-verify the lower bounds 142 and 161 (existence of the matrices).

## z(31,35)=194 (195 impossible)

**Status:** hand proof found. **Inputs:** Only z(30,35)<=189. This is elementary: U1 of the audit (one-sided counting from convexity and deletion), which I recomputed with my own code. It is not in print as far as the repository table shows (its published upper bound there is 192). The remark shows how to do without it. No published value, LP or SAT.

COMPLETE HAND PROOF, about half a page.
Setup. 31 points (rows), 35 blocks (columns), 195 ones; d_p = degree of point p, k = block size, x_k = number of blocks of size k. Two blocks share at most 1 point.

(0) Every d_p >= 6, since deleting a point leaves at least 195-d_p ones and z(30,35)<=189. So the numbers d_p-6 are >=0 and sum to 9. Write C2(k)=5k-15+f(k) with f(k)=(k-5)(k-6)/2 and F=sum f. Then sum C2(k)=450+F<=465, so F<=15 and exactly D=15-F pairs of points are uncovered.

(1) No block Z has size k>=7. A point p off Z has at least k-d_p uncovered pairs to Z, so sum_{p not in Z}(k-d_p)<=D<=15-f(k). Also sum_{p in Z}(k-d_p)<=k(k-6). Adding, 31k-195-k(k-6)<=15-f(k). This is false for k=7 (15<=14) and for k=8,...,11. For k>=12, f(k)>15.

(2) Degrees. All blocks now have k<=6 and sum over blocks of (6-k)=210-195=15. The blocks through p satisfy sum(k-1)<=30, so sum_{B on p}(6-k)>=5d_p-30. Hence d_p<=9. Two points of degree >=8 would give at least 5*16-60-4=16>15 (a common block has size >=2). So the degrees above 6 are 7^9, or 8,7^7, or 9,7^6. Let A be the set of these n=9, 8, 7 points and a_B=|B cap A|.

(3) For integers 0<=a<=k: C2(a)>=(7-k)a-c_k with c_6=1, c_5=3, c_4=6, c_3=9, c_2=9, c_1=6, c_0=0. Sum over all blocks, using sum_B(7-k)a_B>=sum_A(6d_p-30)=6n+54, sum c_k x_k=45+x6-3x2-9x1-18x0 (from sum(6-k)=15), and sum C2(a_B)<=C2(n). This gives x6>=6n+9-C2(n), i.e. x6>=27, 29, 30 for n=9, 8, 7.

(4) Blocks missing a 6-block B. B meets sum_{p in B}(d_p-1) of the other 34 blocks. A point p not in B lies on at least d_p-6 blocks that miss B.

Case n=9 (all degree 7). B misses 4-a_B blocks, and together they must contain all 9-a_B points of A outside B. So a_B<=2: for a_B=3 one block would contain 6 points of A, so it would be a 6-block with a=6, but a<=4 for 6-blocks; for a_B=4 no missing block is left. If a_B=2 and B cap A={x,y}, two blocks avoiding x and y contain the other 7 points of A. Let N be the number of such B; a pair {x,y} lies on at most one B.
The 6-blocks carry at most x6+N ones of A, so the 35-x6 smaller blocks carry at least 63-x6-N. With C2(a)>=2a-3:
36 >= sum C2(a) >= 2(63-x6-N)-3(35-x6)+e = 21+x6-2N+e,
where e is the sum of C2(a)-(2a-3) over the small blocks. A 4-trace (block with a=4) contributes 1 to e and a 5-trace contributes 3. (Traces >=4 occur only on small blocks.)
- Some 5-trace S. One of the two missing blocks must be S, since otherwise each contains at most one of the >=3 remaining points of S. So {x,y} is a pair of the 4 points A\S, N<=6, and x6<=36-21+12-3=24. Contradiction.
- All traces <=4, with t 4-traces. Two missing blocks containing 7 points must include a 4-trace S, and the other contains exactly 3 of the 5 points of A\S. Two different such triples share at most 1 point, so there are at most 2 per S and N<=2t. Four 4-subsets of a 9-set with pairwise intersections <=1 would need 4+3+2+1=10 points, so t<=3. Then x6<=15+2N-t<=15+3t<=24. Contradiction with x6>=27.

Case n=8 (p0 of degree 8, seven points of degree 7).
- If p0 is in B, then B misses 2-a' blocks, where a' is the number of its degree-7 points, and they must contain the other 7-a'. This forces a'=0.
- If p0 is not in B, then p0 needs 2 missing blocks and there are 4-a'. So a'<=2, and for a'=2 both missing blocks pass through p0 and together contain the other 5 degree-7 points.
The blocks through p0 cut the seven points into disjoint parts of size <=4. The number N of ways to choose two parts with total 5 is at most 3, and N=3 only for parts 4,1,1,1, when a 5-trace exists.
Here the ones of A number 8+49=57, and sum C2(a)<=28. With the slightly weaker value 55: 28>=2(55-x6-N)-3(35-x6)+e, so x6<=23+2N-e<=27. Contradiction with x6>=29.

Case n=7 (p0 of degree 9, six of degree 7). A 6-block through p0 with a' other points of A misses 1-a' blocks, which would have to contain 6-a'>=5 points of A outside it. For a'=0 this is a block containing 6 points of A. It is then a 6-block with sum_{p}(d_p-1)=36>34, impossible. For a'>=1 no missing block is left. So p0 is on no 6-block and x6<=35-9=26. Contradiction with x6>=30. QED.

REMARK (removes the only input). The bound d_p>=6 can also be avoided by the same counting. Allow lower degrees; let n be the number of points of degree >=7 and 9+delta the sum of their d-6.
(a) n<=3 is impossible: f(k)>=max(5-k,k-6) gives d<=10 and at most one point of degree >=9.
(b) Taking 9 points of degree >=7 (or all of them if 4<=n<=8), (3) with c_k=0 for k>=7 gives x6+sum_{k>=7}3(k-6)x_k-3x2-9x1-18x0>=27, hence F>=7 and D<=8.
(c) A k-block with 7<=k<=11 would need 191k-6k^2-975<=63-f(k), which is false (68<=62 for k=7).
(d) A point of degree d<=5 has at least 5(6-d) uncovered pairs, so delta<=3. If delta>=1, (3) gives x6>=30, which forces sizes 6^30 3^5 with D=0. Contradiction.

Checks run: arithmetic of all steps; the tangent inequalities for all k,a; an exact DP confirming the bounds 27/29/30 on size distributions; brute force of the packing facts (t<=3, 2 triples in 5 points, N<=3). My own recomputation gives the same 16 column and 2 row sequences as the audit; the argument above does not need that list. A second, structural proof was also worked out: the 6-blocks complete to a projective plane of order 5.

## z(29,34)=180 (181 impossible)

**Status:** hand proof found. **Inputs:** Only z(28,34)<=175. This is elementary: U1 of the audit (one-sided counting from convexity and deletion), recomputed with my own code. The published upper bound in the repository table is 177, so it is U1, not print. No LP or SAT.

COMPLETE HAND PROOF, about half a page.
Setup. 29 points, 34 blocks, 181 ones.

(0) d_p>=6 because z(28,34)<=175. So sum(d_p-6)=7. With f(k)=(k-5)(k-6)/2 and F=sum f: sum C2(k)=395+F<=406, so F<=11 and D=11-F pairs are uncovered.

(1) No block has size k>=7: as for 31x35, 29k-181-k(k-6)<=11-f(k), which is false for k=7 (15<=10), 8, 9, 10. For k>=11, f(k)>11.

(2) Let A be the n points of degree >=7. The ones in A number 6n+7. For p in A, sum_{B on p}(6-k)>=5d_p-28, total 2n+35. For 0<=a<=k: C2(a) >= 0, a-1, 2a-3, 3a-6, 4a-7, 5a-5 for k=6,5,4,3,2,1. From sum(k-5)=11: x5=23-2x4-3x3-4x2-5x1-6x0 and x6=11+x4+2x3+3x2+4x1+5x0. Summing over blocks,
x4+3x3+3x2-6x0 >= 2n+12-C2(n)   (*)
and more precisely, C2(n) may be replaced by C2(n)-(uncovered pairs inside A)-(excess of C2(a) over the bound above). For n<=5 the right side is >=12>F, impossible. For n=7 (all degree 7) it is 5, and for n=6 (degrees 8,7^5) it is 9. Together with F<=11 this gives x1=x0=0 and x6>=15 if n=7; x2=0 and x6>=17 if n=6.

(3) n=7. A 6-block B with a_B=a points of A meets 30+a of the other 33 blocks, so it misses 3-a, and every point of A outside B lies on a missing block. Hence a<=2 (for a=3 nothing is missed but 4 points of A are outside).
- If a=2, the one missing block contains the other 5 points of A.
- If a=1 and B cap A={x}, two blocks avoiding x contain the other 6 points of A.
Let W be the number of ones of A in 6-blocks. The 34-x6 smaller blocks carry 49-W, so with C2(a)>=2a-3:
sum C2(a) >= 2(49-W)-3(34-x6)+e' = 3x6-4-2W+e',
where e' is 1 for each 4-trace and 3 for each 5-trace. On the other hand sum C2(a) <= 21-v, where v is any set of uncovered pairs inside A. (Traces >=3 occur only on blocks of size <=5.)
(i) All traces <=3. Then a=2 never happens, and for a=1 the set A\x is a union of two disjoint 3-traces K1 and K2. The point x is unique: for x' in K1, the 3-trace through x in the new partition has the form {x,s,t} with s in K1 and t in K2, so the other one contains 2 points of K2 and is not K2. So W<=(6-blocks through x)<=5, and 3x6-4-10<=21, giving x6<=11. Contradiction.
(ii) A 5-trace K, with A=K+{y,z}. For a=1 a point x in K is impossible, since the other 4 points of K cannot lie in two other blocks. So K is one of the two missing blocks. For a=2 the missing block is K. So every 6-block that contains a point of A contains y or z and misses K. Of the 7 blocks through y, exactly 5-u miss-free, i.e. 2+u miss K, where u is the number of uncovered pairs from y to K; the same for z. So W<=4+v, v = uncovered pairs between {y,z} and K, all inside A. Then 3x6-4-8-2v+3<=21-v, so 3x6<=30+v<=36. Contradiction.
(iii) Largest trace 4, on a block S; the other points of A are y,z,w. As in (ii), a=2 never happens; for a=1 the point x is one of y,z,w and S is one of the two missing blocks. A point x has 7-|S|+u(x,S) blocks missing S.
  |S|=4: W<=9+v, v = uncovered pairs between {y,z,w} and S, inside A. By the sharp form of (*), F>=5+1+v, so v<=D<=5-v and v<=2. Then 3x6-4-18-2v+1<=21-v, so 3x6<=42+v<=44. Contradiction with x6>=15.
  |S|=5: W<=6+v. A 5-block with a=4 has excess 6-3=3 in (*), so D<=3 and v<=3. Then 3x6<=36+2v<=42. Contradiction.

(4) n=6 (p0 of degree 8, five points of degree 7, so 43 ones in A; D<=2). B misses 3-e_B blocks, e_B=sum_{p in B}(d_p-6). A point p of A outside B needs d_p-6 of them (p0 needs two).
- e_B>=3 is impossible.
- e_B=2 forces p0 in B with no other point of A, and a missing 5-trace K equal to the five degree-7 points.
- e_B=1 forces B cap A={x} with d_x=7 and two missing blocks, both through p0, containing the other four degree-7 points.
If the 5-trace K exists: e_B=1 is impossible, because each block through p0 has at most one point of K, so two of them cannot contain four. Of the 8 blocks through p0 at most 3+D<=5 miss K, so W<=5.
If it does not exist: the blocks through p0 cut the five points into disjoint parts. The point x must be such that the other four form exactly two parts that avoid x, so at most 2 points x are possible (parts 3,1,1). Each is on at most 4 six-blocks, since x2=x1=0 and 28-25=3 leaves no room for two more blocks. So W<=8.
Then 15>=2(43-W)-3(34-x6), so 3x6<=31+2W<=47 and x6<=15. Contradiction with x6>=17. QED.

Checks run: all arithmetic, the list of size distributions allowed by (*), an exact DP confirming that every distribution excluded by (*) for n=7 is truly excluded, and a brute force of the covering lemmas in (3) over all pairs of subsets of a 7-set. My own recomputation gives the same 12 column sequences (10 under the audit's deletion ledger order) and 2 row sequences; the proof does not use the list.

## z(22,35)=143 (144 impossible)

**Status:** hand proof with a tiny finite check. **Inputs:** Only z(21,35)<=138. It is elementary (U1, recomputed with my own code) and also equals the published value in the repository's table base.csv. Finite checks: y6.py (378 nodes) and dfs.py (667 nodes for the two hexagon systems).

HAND REDUCTION to three small explicit configurations; one is killed by hand, the other two plus one further case need about 1000 search nodes in total (pure Python, under a second, no SAT).
Setup. 22 points, 35 blocks, 144 ones.

(0) d_p>=6 since z(21,35)<=138; sum(d_p-6)=12. C2(k)=4k-10+g(k), g=(k-4)(k-5)/2, G=sum g: 226+G<=231, so G<=5 and D=5-G pairs are uncovered.

(1) A = points of degree >=7, n=|A|. For p in A, sum_{B on p}(4-k)>=3d_p-21. With C2(a) >= 0, a-1, 2a-3, 3a-6 for k=6,5,4,3 (4a-7 for k=2, 0 for k>=7) one gets G>=9n-37-C2(n): 5, 7, 8, 8, 7 for n=12, 11, 10, 9, 8, so n=12 or n<=7. For n<=7 the points of degree d>7 need sum(4-k)>=3(d-7), total 3(12-n)>=15. But blocks of size <4 supply at most 15, with equality only for five 3-blocks and n=7; then the at least 15 incidences of points of degree 8 with five 3-blocks would need 15>C2(5) pairs of 3-blocks to meet (a point of degree 9 would need six 3-blocks). So n=12: degrees 7^12 6^10, G=5, D=0: EVERY pair is covered and every inequality is tight. No 7-block (each of the 15 points off it would need degree >=7).
Tightness gives for a = number of A-points: a=3 on 3-blocks (they lie inside A), a in {2,3} on 4-blocks, a in {1,2} on 5-blocks, a in {0,1} on 6-blocks. For p in A: n5+2n6=n3. For p in B (the 10 points of degree 6): n5+2n6=3 and n3=0. Sizes: x3+x6=5, x5=4+x3-2x6.

(2) x6>=1. If a 6-block L contains a point of A, it misses 34-31=3 blocks; each of the 11 points of A off L is on exactly one of them and no point of B is on any, so they are 3-blocks inside A. But 9 is not 11. So every 6-block lies in B, and two of them would need 11>10 points. So x6=1: sizes 6,5^6,4^24,3^4, L={6 points of B}, and the 4 blocks missing L are the 3-blocks and partition A. Hence n3=n5=1 on A.
The other B-points q1..q4 have n5=3, those on L have n5=1, so the six 5-blocks are {qa,qb,l_ab,ab+,ab-}, one for each edge ab of K4, and A = {ab+,ab-}. Each q_c lies on the 4-blocks {q_c,l_ab,x,y} for the three edges ab not containing c, with x in {ad+,ad-}, y in {bd+,bd-} and d the fourth vertex. l_ab lies on two further 4-blocks, each with 3 points of A: one contains cd+, the other cd-, and they share out the 4 remaining points of the edges adjacent to ab. The pairs left over must form the four disjoint 3-blocks.
FINITE CHECK 1: up to sign changes there are 2^6=64 choices for the q-blocks. The whole tree has 378 nodes, 12 complete assignments of 4-blocks survive, and in none do the 12 uncovered pairs form 4 disjoint triangles.

(3) x6=0: sizes 5^9 4^21 3^5. Each B-point is on three 5-blocks and three 4-blocks. The sum of a over 5-blocks is 15, so six 5-blocks have 3 B-points (set V) and three have 4 (set U). View each of the 10 B-points as a triple of 5-blocks: these are 10 triples on 9 points, pairwise sharing <=1, and the 6 uncovered pairs form a 2-regular graph R on V, so R is two triangles or a hexagon. Nine 4-blocks contain two B-points (= the 9 disjoint pairs of triples; call them doubles) and 2 A-points; the other twelve contain one B-point t and 3 A-points, and t lies on |t cap U| of these. A point of A on i 5-blocks (a vertex, R-edge or R-triangle) is on i 3-blocks and 7-2i 4-blocks, and its 4-blocks must split the triples avoiding its 5-blocks.
Case R = two triangles V1,V2, BY HAND. The triples together with V1,V2 form an STS(9)=AG(2,3), with V1,V2,U a parallel class. So U is itself one of the 10 triples; it meets all the others and lies only on three single 4-blocks.
- An A-point with i=2 (both in V1) would leave U and three triples through the third point of V1, with no disjoint pair, hence four 4-blocks instead of 3; impossible.
- Three A-points lie on the 5-blocks of U (i=1). The other nine have i in {0,1,3} with total i 12, and at most one point has i=3 for each of V1,V2. So there are exactly two with i=3 (t1,t2), six with i=1 and one with i=0 (r).
- t1 and t2 each lie on three of the five 3-blocks, so they share one.
- r is on no 5- or 3-block, and the only 4-block of t1 (and of t2) is one through U. r lies on just one 4-block through U, so t1 and t2 are both on it. Then t1,t2 are on two common blocks. Contradiction.
Case R = hexagon. Exactly 2 triple systems up to isomorphism (U a triple, or not).
FINITE CHECK 2: choosing the A-points one at a time (150 and 141 possible point patterns) gives search trees of 278 and 389 nodes, with 24 and 16 complete fillings of the 4- and 5-blocks. In none do the 15 uncovered A-pairs split into five 3-blocks. (The same program finds no filling at all in the two-triangle case: 10 nodes.)

I did not find a computer-free argument for the hexagon case or for Check 1. For the hexagon with U a triple, counting along the rung and hexagon doubles only gives consistent relations (n2=n0+3, n1=6-2n0 for the numbers n_i of A-points off U with i 5-blocks). Both residues are small enough to be tabulated by hand in principle. The case still does not need SAT, LP or a two-sided integer program. The two finite checks were run with one implementation each. They agree with the unsatisfiable SAT leaves listed in the repository but have not been cross-checked by a second program of mine: a generic CP-SAT model of the two-triangle case and of one hexagon case timed out at 100 s.

**What this reviewer did not check:**

- The proofs were checked by me and by small programs for the arithmetic and the finite lemmas, not by a second reader or a proof assistant. The verbal steps (which missing blocks are forced) should be read once by another referee.
- The inputs z(30,35)<=189, z(28,34)<=175 and z(21,35)<=138 come from my own floating-point LP version of one-sided counting. I matched the final sequence counts with the audit, but wrote no hand proofs of these three bounds. For 31x35 the remark replaces the input.
- The remark removing z(30,35)<=189 is given in condensed form. Its arithmetic was checked, but it was not written out in full.
- For 22x35 the finite checks y6.py and dfs.py were each run with one implementation only. An independent second program is advisable. A generic CP-SAT cross-check timed out at 100 s on two of the three triple systems and was stopped before the third.
- No literature search was made for these proofs or for the values themselves.
- Other cells of the sweep were not examined; whether the missing-block argument kills them is open.
