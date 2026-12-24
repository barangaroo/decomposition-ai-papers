# Extension to columns 2^z 3^x 4^y

Everything in `PROOF.md` is kept; only the changes are listed. All row degrees are >= 3 and y >= 1. Encoder `enc42.py`, runner `run42.py`, tests `test42.py`.

- **Types.** A point of the root line is (d,f,h): degree, further size-4 lines, further size-2 lines, f+h <= d-1. Its further lines carry 3f + 2(d-1-f-h) + h = 2(d-1)+f-h
  further points. They are all distinct as in Lemma 1, so 4 + sum(2(d-1)+f-h) <= M. Also sum f <= y-1 and sum h <= z.
- **Lemma 2 is unchanged.** Its score 2(d-3)+f involves only degrees and size-4 lines, and its proof does not use the sizes of the other lines. `roots` keeps the types with score >= smin.
- **Short joins.** H[u,v] is true for exactly the size-2 lines {u,v} outside the ball; they contain no root point, since all lines on root points are in the ball. There are NH = z - sum h
  of them. H[u,v] implies that u,v are joined and that no third point is joined to both. A joined pair outside the ball needs a third point joined to both unless H holds. In a ball line of size 2 the pair
  has no such third point (rule "off a line").
- **Degrees.** The number of points joined to v is the sum of |l|-1 over its lines, 2 deg v + (size-4 lines on v) - (size-2 lines on v). In the exact count the H[u,v] at v enter
  positively and the constant bv is +1, 0 or -1 for a ball line of size 4, 3 or 2.
- **Symmetry.** Generators and argument as before; only further lines of equal size are swapped. H is a function of the graph, so it is transported by renumbering.
