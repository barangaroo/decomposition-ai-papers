> Excerpt (one section) of a lab note of 1 December 2026, copied for this record on 2 December 2026. The method (reduction at a split place to the finite graph $H_q$, Proposition C) and the values chi(H_4) = 4 and chi(H_9) = 3 are due to D. Galán, notes/local_colourings.md, sections 9 and 12, https://github.com/decalion89/chromatic-number-of-the-plane . New here: the explicit 5-colouring of H_25 and the packaged 30 | D statement. Checked by ../verify/cr_denominator_test.py and ../verify/cr_single_radical_and_h25.py.

# Denominator test (excerpt)

## A denominator test for rational traces

Let finitely many complex units u_j have rational traces T_j = u_j + conjugate(u_j). Let D be the least common multiple of the reduced denominators of the traces. A six-chromatic graph in the ring they generate requires 30 | D. For positive integral Polymath indices the condition is 30 | lcm(t_j).

For p not dividing D, each generator and its inverse is integral at any place above p and reduces to a root of X²−T_j X+1 in F_(p²). Map z to the pair of residues (z, conjugate(z)) at that place. A unit difference maps to (h,1/h). Write H_q for the graph on F_q² with these differences. Projection onto one coordinate 4-colours H₄. At p=3 all the possible quadratic roots have inverse equal to their cube. Thus the image has the three-colouring of the four norm-one steps ±1,±j in F₉, j²=−1, given by a+bj ↦ a+b mod 3.

At p=5 write the two entries as a+bt and c+dt, with t²=2. Colour by b+2c. For a unit difference c=a/(a²−2b²). If b=0 the colour change is nonzero. Otherwise put s=a/b. Vanishing forces b²=−2s/(s²−2), which takes the values 0,2,3,2,3 at s=0,1,2,3,4. None is a nonzero square. This verifies the five-colour obstruction even for graphs leaving E. A denominator divisible by 30 is a necessary condition only.
