> Lab research note, copied for this record on 2 December 2026. **The character-lemma proof below was not independently checked for this record.** The record states the distance-42 result on the strength of the finite certificate (`../rational-horizontal/distance-42-*.json`, checked by `verify42.py` and `../verify/cr_lattice_witnesses.py`) together with Theorem 2.3 of Axenovich et al. for the upper bound.

# A short proof using two irrational generators

Let V = ℤ × (√3 ℤ + √5 ℤ). Join two points when their Euclidean distance is 42. This graph has chromatic number exactly four. Consequently the unit-distance graph on ℚ × (√3 ℚ + √5 ℚ) also has chromatic number exactly four. This space embeds into the Cartesian plane over ℚ(√3,√5,√7) from the original search.

## A character forced by three colours

We use the following direction of the winding lemma for abelian Cayley graphs. If a lattice graph with a finite symmetric set S of translation steps admits three colours, it admits a homomorphism φ from its lattice to ℝ/ℤ with φ(s) in the closed arc I = [1/3,2/3] for every s in S. This is the necessity direction of Galán's [Theorem W](https://github.com/decalion89/chromatic-number-of-the-plane/blob/main/notes/winding_lemma.md). A proof for the finite-rank case follows below.

Write α = φ(1,0). Three steps summing to zero have character values whose representatives in I sum to an integer. Their sum is 1 or 2, forcing the three values to be all 1/3 or all 2/3. Thus each side of a triangle has image of order three.

The horizontal step (42,0) is the base of an equilateral triangle with tip (21,21√3). Hence 42α has order three and 126α = 0. The step (6,24√3) is another triangle side. Rotating it by 60 degrees gives (−33,15√3), and the difference of those two vectors also has length 42. Reflection gives a triangle for (6,−24√3). Adding the two reflected steps shows that 36α = 0. Since gcd(126,36) = 18, we have α = r/18 for an integer r coprime to 3.

For (a,b) equal to (22,16), (28,14), or (38,8), both (a,b√5) and (−a,b√5) have length 42. Since their character values belong to I, the distance of 2aα from the nearest integer is at most 1/3. But 2aα = ar/9. The residues of a modulo 9 are 4,1,2. Multiplication by r permutes the three invertible residue classes up to sign, so one of ar is ±4 modulo 9. Its distance divided by 9 from the nearest integer is 4/9. This contradiction proves the lower bound.

Theorem 2.3 of [Axenovich et al.](https://iag.math.kit.edu/downloads/discrete-math/MA-papers/a-choi-lastrina-mckay-smith-stanton-eucl.pdf) gives the upper bound at every integer distance, since the radicands 3 and 5 both differ from 7 modulo 8. Clearing denominators and applying compactness proves the same upper bound for the rational span. Scaling the lower bound by 1/42 proves equality there.

## Proof of the character lemma for lattices

Choose one orientation s₁,…,sₖ of each unoriented step. The map h from ℤᵏ sending its standard basis vectors to these steps has image equal to the subgroup they generate. Pull the assumed three-colouring back along h, writing colours in ℤ/3. Along each positive coordinate edge record the unique sign +1 or −1 equal to the colour change modulo 3. Along a negatively traversed edge reverse the sign. Around a coordinate square the sum is even, divisible by 3, and at most 4 in absolute value. It is therefore zero. Swapping consecutive steps and cancelling inverse steps now shows that path integration gives a well-defined integer height H on ℤᵏ.

For any relation n in the kernel of h, all signs are n-periodic. Thus H(x+n)−H(x) is a constant C(n), divisible by 3 because the endpoint colours coincide. Its parity is the parity of the sum of the components of n, since each increment is ±1. Average each of the k positive-coordinate signs over the boxes [−L,L]ᵏ, and pass to one subsequence on which all averages converge, to numbers bⱼ in [−1,1]. Translating the box by a fixed vector changes each mean by a quantity tending to zero. Averaging the increments along any fixed path to n therefore gives C(n) = Σ nⱼ bⱼ.

Set wⱼ = 1/2 + bⱼ/6. Each wⱼ belongs to I. On any relation n the sum Σ nⱼwⱼ = (3Σnⱼ + C(n))/6 is an integer by the divisibility and parity just proved. Thus sⱼ ↦ wⱼ modulo 1 defines the required character on the generated subgroup. It extends to the full ambient lattice by Smith normal form, since multiplication by every positive integer is surjective on ℝ/ℤ. Negating a step preserves the arc I. This proves the lemma used above.

## Independent finite check

The accompanying 101 integer triples (x,b,c) represent the points (x/42,(b√3+c√5)/42). The checker regenerates all 210 unit edges and exhausts all three-colour assignments. The four-colour assignment is the pair of bits x modulo 2 and floor((x+b+c)/2) modulo 2. An edge with odd horizontal displacement flips the first bit. An edge with even horizontal displacement has both vertical coefficients even (at most one is nonzero). Dividing its squared distance by four gives 21², odd, so the sum of the three halved displacements is odd and the second bit flips.

Run `python3 verify42.py distance-42-points.json distance-42-colours.json`.
