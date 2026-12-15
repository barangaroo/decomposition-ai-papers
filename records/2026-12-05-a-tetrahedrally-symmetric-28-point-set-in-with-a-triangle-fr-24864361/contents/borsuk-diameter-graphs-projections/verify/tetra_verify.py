"""Exact check of a tetrahedrally symmetric 28-point diameter graph, stdlib only."""
from collections import Counter
from itertools import combinations, permutations, product


# Intervals have rational endpoints with common denominator Q. A signed
# coordinate is encoded by +/-1 through +/-5, referring to a,b,c,d,e.
Q = 100000
box = {1:(29388,29389), 2:(35355,35356), 3:(10818,10819),
       4:(48000,48000), 5:(14000,14000)}


def prove_parameter_boxes():
    # Use sharper b and c first; then the coarser table suffices for pairs.
    p = 10**12
    b0, b1 = 353553390593, 353553390594
    c0, c1 = 108180973614, 108180973615
    a0, a1 = 293882057533, 293882057534
    d, e = 48*p//100, 14*p//100
    assert 8*b0*b0 < p*p < 8*b1*b1
    # Root enclosures by monotonicity. Use higher precision b,c when
    # their uncertainty would dominate the final decimal of the next root.
    from math import isqrt
    t = 10**36
    B = isqrt(t*t//8)
    D, E = 48*t//100, 14*t//100
    assert 8*B**2 <= t*t < 8*(B+1)**2
    r0 = t*t-(B+1+D)**2-(B+1+E)**2
    r1 = t*t-(B+D)**2-(B+E)**2
    C0, C1 = isqrt(r0)-E, isqrt(r1)+1-E
    assert c0*t <= C0*p <= C1*p <= c1*t
    A0, A1 = a0*(t//p), a1*(t//p)
    assert 2*(A0+B+1)**2+(A0+C1)**2 < t*t
    assert 2*(A1+B)**2+(A1+C0)**2 > t*t
    for i,(l,h) in enumerate([(a0,a1),(b0,b1),(c0,c1),(d,d),(e,e)],1):
        assert box[i][0]*p <= l*Q <= h*Q <= box[i][1]*p
    assert 4*(d*d+e*e) == p*p


def orbit(point):
    return {tuple(s*u for s,u in zip(signs,vec))
            for vec in permutations(point)
            for signs in product([-1,1],repeat=3) if signs[0]*signs[1]*signs[2]==1}


def pattern(p,q):
    # Each difference is represented by its five linear coefficients.
    rows = []
    for x,y in zip(p,q):
        row = [0]*5
        row[abs(x)-1] += 1 if x>0 else -1
        row[abs(y)-1] -= 1 if y>0 else -1
        sign = next((1 if z>0 else -1 for z in row if z),1)
        rows.append(tuple(sign*z for z in row))
    return tuple(sorted(rows))


def upper_sq(rows):
    total = 0
    for row in rows:
        lo = hi = 0
        for i,k in enumerate(row,1):
            v = (k*box[i][0],k*box[i][1])
            lo += min(v)
            hi += max(v)
        total += max(lo*lo,hi*hi)
    return total


def coloring(adj,k):
    colors = {}
    def search():
        if len(colors)==len(adj):
            return colors.copy()
        forbidden = {v:{colors[w] for w in adj[v] if w in colors}
                     for v in adj if v not in colors}
        v = max(forbidden,key=lambda w:(len(forbidden[w]),len(adj[w]),w))
        # Unused colors are interchangeable, so try the first new color.
        for color in range(min(k,len(set(colors.values()))+1)):
            if color not in forbidden[v]:
                colors[v] = color
                answer = search()
                if answer is not None:
                    return answer
                del colors[v]
        return None
    return search()


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    prove_parameter_boxes()
    unit = {pattern((1,1,1),(-2,-2,-3)):"AB",
            pattern((2,2,-3),(-2,-2,-3)):"BB",
            pattern((-2,-2,-3),(4,5,5)):"BC",
            pattern((4,5,5),(-4,-5,5)):"CC"}
    # These are precisely the four unit identities in the note.
    pts = sorted(orbit((1,1,1)) | orbit((-2,-2,-3)) | orbit((4,5,5)))
    adj = {v:set() for v in range(len(pts))}
    count = Counter()
    upper = 0
    for i,j in combinations(adj,2):
        sig = pattern(pts[i],pts[j])
        if sig in unit:
            adj[i].add(j)
            adj[j].add(i)
            count[unit[sig]]+=1
        else:
            upper = max(upper,upper_sq(sig))
    assert len(pts)==28 and sum(count.values())==54
    assert upper < 834*Q**2//1000
    assert all(not adj[i].intersection(adj[j]) for i in adj for j in adj[i])
    assert coloring(adj,3) is None
    colors = coloring(adj,4)
    assert colors is not None and all(colors[i]!=colors[j] for i in adj for j in adj[i])
    print("28 vertices; exact diameter edges by type:",dict(sorted(count.items())))
    print("Other squared distances <=",upper,"/",Q**2)
    print("No triangles. Exact chromatic number 4.")


if __name__=="__main__":
    main()
