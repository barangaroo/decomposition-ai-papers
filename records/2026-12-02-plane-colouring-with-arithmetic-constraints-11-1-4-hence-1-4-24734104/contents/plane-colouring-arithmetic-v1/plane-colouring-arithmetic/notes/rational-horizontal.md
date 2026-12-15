> Lab research note, copied for this record on 2 December 2026. The final paragraph of the original (a further denominator test for five-chromatic witnesses) was removed because that statement was not checked for this record. File names refer to `../rational-horizontal/`.

# Two vertical generators force a fourth colour

Research note, 1 December 2026.

For a point set S, let χ(S,d) be the chromatic number of the graph on S joining pairs at Euclidean distance d. For a squarefree positive integer N define L(N) = ℤ × √N ℤ. The notation L(1,11) below means ℤ × (ℤ + √11 ℤ).

## Result

At the same forbidden distance 30,

    χ(L(1,11),30) = 4,        max_N χ(L(N),30) = 3.

This gives a negative answer to the single-radical comparison posed immediately after Theorem 2.1 in the authors' manuscript of Axenovich, Choi, Lastrina, McKay, Smith and Stanton. It also proves

    χ(ℚ × ℚ(√11),1) = 4,      χ(ℚ × ℝ,1) ≥ 4.

The global question whether χ(ℚ × ℝ,1) equals four remains open in this investigation. We found no earlier answer to the single-radical comparison in the material searched. Priority and independent external review remain open.

## A finite witness

In witness.json each integer triple (x,y,z) denotes the point (x/30, (6y + z√11)/30). Multiplying by 30 puts every point in L(1,11). The set has 68 vertices and 150 unit-distance edges, with no triangle. The standard-library checker regenerates the entire induced graph from the coordinates. For a difference indexed by (a,b,c), the conditions for unit distance are bc = 0 and a² + 36b² + 11c² = 900. These follow by comparing the rational and √11 coefficients in the squared distance.

Run `python3 verify.py` from this directory. The checker tests the supplied four-colouring on every edge. It then exhausts the possible three-colourings. Fixing two different colour names on a single edge preserves feasibility by permutation of the colour names. Every further decision branches over every remaining permissible colour. Forced colours propagate along all incident edges. A separate SAT implementation also excluded three colours. The supplied three-colourings after deleting each of the 68 vertices establish vertex-criticality.

See [a second proof at distance 42](distance-42.md) using the two irrational vertical generators √3 and √5 from the original number-field search.

## Upper bound for the mixed plane

Theorem 2.3 of Axenovich et al. supplies a four-colouring for every integer forbidden distance on the mixed lattice when none of the vertical radicands is 7 modulo 8. Here the radicands are 1 and 11. Clearing the coordinate denominators of any finite subset of ℚ × ℚ(√11) places it in the lattice at an integer forbidden distance. The de Bruijn–Erdős compactness theorem gives the same upper bound for the full rational vector space. The finite witness attains it.

## Upper bound for every single radical

The following argument works at any positive integer distance d. Let N>1 be squarefree and choose a prime p dividing N. An edge difference has the form (a,b√N), with a² + Nb² = d². If p divides d, reduction modulo p forces p to divide a. Then p² divides Nb², so squarefreeness forces p to divide b as well. Divide a,b,d by p and repeat.

Write t for the exponent of p in d and D = d/pᵗ. Then pᵗ divides a, and a/pᵗ ≡ ±D modulo p. The label floor(x/pᵗ) modulo p sends each edge to an edge of the cyclic graph with steps ±D. This graph is an odd cycle for odd p and a single edge for p=2, so three colours always suffice.

For N=1 use p=2 and t equal to the exponent of 2 in d. If d is even, the squares modulo four show that both a and b are even. After cancelling all such factors, the resulting a and b have opposite parity. Thus the parity of floor(x/2ᵗ) + floor(y/2ᵗ) gives a two-colouring.

At d=30 the single-radical lattice L(3) contains the equilateral triangle (0,0), (30,0), (15,15√3). This gives equality in the maximum over N.

## Sources

- Axenovich et al., *On the Chromatic Number of Subsets of the Euclidean Plane*, Graphs and Combinatorics 30 (2014), 71–81. See Section 2 of the [authors' manuscript](https://iag.math.kit.edu/downloads/discrete-math/MA-papers/a-choi-lastrina-mckay-smith-stanton-eucl.pdf) and the [journal record](https://doi.org/10.1007/s00373-012-1249-9).
- The broader equality and strict-inequality questions on ℚ × ℝ also appear in [Open Problems in Euclidean Ramsey Theory](https://coge.elte.hu/WERT/radoicic.pdf).
- Galán reports χ(ℚ(√11)²)=4 for the ambient field plane and supplies an independently specified 76-vertex graph. The finite horizontal-coordinate constraint in this note is stronger than inclusion in that plane. [Quadratic plane notes](https://github.com/decalion89/chromatic-number-of-the-plane/blob/main/notes/quadratic_planes.md).
