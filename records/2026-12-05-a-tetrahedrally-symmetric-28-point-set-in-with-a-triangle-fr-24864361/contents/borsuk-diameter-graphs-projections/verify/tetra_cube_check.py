"""Independent exact check using the antipodal quotient of the cubical surface.

Run with python3 tetra_cube_check.py. This program does not import tetra_verify.py.
"""
from collections import Counter
from itertools import combinations, product


# Rational interval endpoints have denominator 1000.
scale = 1000
lo = (292, 353, 105, 480, 140)
hi = (296, 354, 113, 480, 140)


def parameter_check():
    a, b, c, d, e = range(5)
    assert 8 * lo[b]**2 < scale**2 < 8 * hi[b]**2
    # F(c,b) is increasing in c and b.
    def f_c(c_val, b_val):
        return (b_val+lo[d])**2 + (b_val+lo[e])**2 + (c_val+lo[e])**2

    assert f_c(lo[c], hi[b]) < scale**2 < f_c(hi[c], lo[b])
    def f_a(a_val, b_val, c_val):
        return 2 * (a_val+b_val)**2 + (a_val+c_val)**2
    assert f_a(lo[a], hi[b], hi[c]) < scale**2 < f_a(hi[a], lo[b], lo[c])
    assert 4 * (lo[d]**2+lo[e]**2) == scale**2


def point(indices):
    centered = tuple(2*t-3 for t in indices)
    faces = sum(abs(t)==3 for t in centered)
    # Pairs encode a sign and a variable index, in order (a,b,c,d,e).
    if faces == 3:
        variables = [0]*3
    elif faces == 2:
        variables = [1 if abs(t)==3 else 2 for t in centered]
    else:
        variables = [3 if abs(t)==3 else 4 for t in centered]
    return tuple((1 if t>0 else -1, v) for t,v in zip(centered,variables))


def lengths_polynomial(p, q):
    coeff = Counter()
    for (s,i),(t,j) in zip(p,q):
        coeff[i,i] += 1
        coeff[j,j] += 1
        coeff[tuple(sorted((i,j)))] -= 2*s*t
    return Counter({k: v for k, v in coeff.items() if v})


def upper_bound(p, q):
    """Bound actual squared distance times scale squared."""
    total = 0
    for (s, i), (t, j) in zip(p,q):
        total += max(abs(s*x-t*y) for x in (lo[i], hi[i]) for y in (lo[j], hi[j]))**2
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    parameter_check()
    vertices = [v for v in product(range(4), repeat=3) if 0 in v or 3 in v]
    reps = [v for v in vertices if sum(v)%2 == 1]
    assert len(vertices)==56 and len(reps)==28 and len({point(v) for v in reps})==28
    adj = {v:set() for v in reps}
    unit = [
        Counter({(0,0):3, (0,1):4, (0,2):2, (1,1):2, (2,2):1}),
        Counter({(1,1):8}),
        Counter({(1,1):2, (3,3):1, (4,4):2, (2,2):1, (1,3):2, (1,4):2, (2,4):2}),
        Counter({(3,3):4, (4,4):4}),
    ]
    freq = Counter()
    other_bound = 0
    for v,w in combinations(reps,2):
        # A quotient edge joins one representative to the antipode of the other.
        distance_to_antipode = sum(abs(x-(3-y)) for x,y in zip(v,w))
        if distance_to_antipode==1:
            coeff = lengths_polynomial(point(v),point(w))
            freq[unit.index(coeff)] += 1
            adj[v].add(w)
            adj[w].add(v)
        else:
            other_bound = max(other_bound,upper_bound(point(v),point(w)))
    assert other_bound < scale**2 and list(sorted(freq.values())) == [6,12,12,24]
    # Four-color assignment from the bit triple modulo complementation.
    def color(v):
        return (v[0]%2 ^ v[2]%2, v[1]%2 ^ v[2]%2)
    assert len({color(v) for v in reps})==4
    for v,w in combinations(reps,2):
        if w in adj[v]:
            assert color(v)!=color(w)
            assert not adj[v] & adj[w]

    print("All 378 pairs checked via cubical indexing.")
    print("Unit edges by polynomial:", [freq[i] for i in range(4)])
    print("All other squared distances bounded by",other_bound,"/",scale**2)
    print("No triangles. Explicit proper four-coloring (necessity of four colours: paper, Section 3).")


if __name__ == '__main__':
    main()
