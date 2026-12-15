"""Residue counts c_j = #{a in A : a = j mod 5^k} used in Lemma 2 (exact integers; asserts the claimed values)."""
A1 = sorted({(225*a + 100*b + 180*c) % 900 for a in range(2) for b in range(3) for c in range(5)})
A2 = sorted({(450*a + 300*b + 576*c) % 900 for a in range(2) for b in range(3) for c in range(5)})
A = sorted([2*x for x in A1] + [2*y + 1801 for y in A2])
assert len(A) == 60 and max(A) == 3553
claimed = {1: (36, 6, 6, 6, 6), 2: (6, 12, 6, 6, 6), 3: (1, 2, 0, 2, 1), 4: (1, 0, 0, 0, 0), 5: (1, 0, 0, 0, 0)}
for k in range(1, 9):
    d, s = 5**k, 5**(k-1)
    c = [sum(1 for a in A if a % d == j*s) for j in range(5)]
    assert c[0] != c[1], (k, c)          # c_0 != c_s  => Phi_{5^k} does not divide A(X)
    if k in claimed: assert tuple(c) == claimed[k], (k, c, claimed[k])
    print(k, d, c)
print("Lemma 2 counts OK for k = 1..8")
