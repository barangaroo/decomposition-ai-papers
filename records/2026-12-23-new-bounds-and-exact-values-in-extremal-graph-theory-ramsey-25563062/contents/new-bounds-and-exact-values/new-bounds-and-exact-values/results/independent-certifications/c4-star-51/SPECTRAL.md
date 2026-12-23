# f(51) ≤ 59 by a spectral argument (hand proof + one exact integer computation)

**Credit.** This argument is the one sketched in the unrefereed repository
github.com/zach7036/c4-star-ramsey (`R_C4_K1_51.md`: "deficiency graph", "spectral sign balance",
"psi_d(7)" norm test). We did not copy any code from it. Below, every step is re-derived from
scratch, and the only computation is redone by our own `norm_check.py`.

**Claim.** There is no C4-free graph G on 59 vertices with δ(G) ≥ 8. Hence R(C4, K_{1,51}) ≤ 59, and
with the certified witness `../../lower/g58_n51.txt`, **R(C4, K_{1,51}) = 59**.

**Proof.**

1. By `../WRITEUP.md` §2(a), G is 8-regular. Let A be its adjacency matrix. Since G is C4-free, two
   distinct vertices have at most one common neighbour.

2. **The deficiency graph D.** Let D be the graph on V(G) in which u ≠ v are adjacent iff they have
   no common neighbour. Then (A²)_{uv} = 1 − D_{uv} for u ≠ v, and (A²)_{vv} = 8. So
   **A² = 7I + J − D.**

   Fix v. Its 8 neighbours w each have 7 further neighbours u ≠ v, and these 56 vertices u are
   distinct (codegree ≤ 1). They are exactly the vertices u ≠ v that share a neighbour with v. So v
   has 58 − 56 = 2 non-partners, and **D is 2-regular**: a disjoint union of cycles of lengths
   3 ≤ ℓ ≤ 59. The spectrum of D therefore consists of numbers μ = 2cos(2πj/ℓ). Each such μ has the
   form 2cos(2πk/d) with gcd(k, d) = 1 and d | ℓ, so d ≤ 59.

3. **A commutes with D.** A commutes with J (G is regular) and with A², hence with D = 7I + J − A².
   A and D are symmetric and leave 1^⊥ invariant, so on 1^⊥ they have a common orthonormal
   eigenbasis. For an eigenvalue θ of A on 1^⊥, take a common eigenvector x with Dx = μx. Then
   θ²x = A²x = 7x − μx, so **θ² = 7 − μ** for some eigenvalue μ of D.

4. **Galois bookkeeping.** A1 = 8·1, so the characteristic polynomial of A is (x − 8)q(x), where
   q is the characteristic polynomial of A on 1^⊥. Since the characteristic polynomial of A lies in
   Z[x] and x − 8 is monic, q ∈ Z[x] is monic. trace A = 0, so **the roots of q sum to −8**
   (with multiplicity). Factor q into monic irreducibles p over Q and fix
   one p with a root θ. Then [Q(θ) : Q(θ²)] ≤ 2.

   * **Case [Q(θ) : Q(θ²)] = 2.** Then x² − θ² is the minimal polynomial of θ over Q(θ²), so −θ is
     conjugate to θ. Hence p(−x) = ±p(x). It cannot be −p(x), since that would force p(0) = 0 and
     p = x, while θ ≠ 0 because θ² ≥ 5. So p is even, and **the roots of p sum to 0.**
   * **Case [Q(θ) : Q(θ²)] = 1.** Then θ ∈ Q(θ²) = Q(μ), where μ = 7 − θ² = 2cos(2πk/d) with
     gcd(k, d) = 1, as in step 2.
     * d = 1: μ = 2 and θ² = 5. Then θ ∈ Q, impossible.
     * d = 2: μ = −2 and θ² = 9, so θ = ±3 and p = x ∓ 3.
     * d ≥ 3: Q(μ) is the real cyclotomic field of degree φ(d)/2. The conjugates of μ are
       2cos(2πk'/d) with gcd(k', d) = 1, so N_{Q(μ)/Q}(7 − μ) = ψ_d(7), where ψ_d is the minimal
       polynomial of 2cos(2π/d). On the other hand 7 − μ = θ² with θ ∈ Q(μ) an algebraic integer,
       so N(7 − μ) = N(θ)² with N(θ) ∈ Z. So **ψ_d(7) would be a perfect square.**

5. **Computation.** `norm_check.py` computes ψ_d(7) exactly for 3 ≤ d ≤ 59, as the square root of
   |Res(Φ_d, x² − 7x + 1)| evaluated in Q(√5). None of these values is a perfect square. Log:
   `norm_check.log`; for example ψ_3(7) = 8, ψ_4(7) = 7, ψ_5(7) = 55. So the case d ≥ 3 never
   occurs.

6. **Conclusion.** Every irreducible factor of q is even (root sum 0) or x ∓ 3. If a and b are the
   multiplicities of 3 and −3, then −8 = 3a − 3b. This is impossible because 3 ∤ 8. ∎

## Remarks

* **Independence from SAT.** This proof uses only the 8-regularity part of the structure lemma. The
  cube-and-conquer route in `../WRITEUP.md` is a separate certificate, and it is **not completed**:
  see `../WRITEUP.md` §7.
