"""Exhaust the Frobenius gate orbits by exact binary linear algebra."""
from itertools import combinations
from math import gcd


def canonical(vectors):
    rows = {}
    for x in vectors:
        while x:
            i = x.bit_length() - 1
            if i in rows:
                x ^= rows[i]
            else:
                rows[i] = x
                break
    for i in sorted(rows):
        for j in rows:
            if j > i and rows[j] >> i & 1:
                rows[j] ^= rows[i]
    return tuple(rows[i] for i in sorted(rows, reverse=True))


def residual(x, basis):
    for row in basis:
        if (x >> (row.bit_length() - 1)) & 1:
            x ^= row
    return x


def normal(n, modulus):
    def mul(a, b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            a <<= 1
            if a >> n:
                a ^= modulus
            b >>= 1
        return v
    q = 1 << n
    for first in range(1, q):
        e = [first]
        while len(e) < n:
            e.append(mul(e[-1], e[-1]))
        if len(canonical(e)) == n:
            coord = [0]
            for b in e:
                coord += [x ^ b for x in coord]
            back = {x:i for i,x in enumerate(coord)}
            return mul, e, back
    raise ValueError(n)


def solve(n, modulus, k, shrink=False):
    q = 1 << n
    pairs = list(combinations(range(n), 2))
    def wedge(a, b):
        return sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1) << h
                   for h,(i,j) in enumerate(pairs))
    def rot(a):
        return ((a << 1) & (q-1)) | (a >> (n-1))
    generators = {wedge(a,b):(a,b) for a,b in combinations(range(1,q), 2)}
    mul, e, back = normal(n, modulus)
    conjugate = e[k:] + e[:k]
    values = [back[mul(e[i], conjugate[j]) ^ mul(e[j], conjugate[i])] for i,j in pairs]
    target = canonical(sum(((x>>i)&1)<<j for j,x in enumerate(values)) for i in range(n))
    orbits = []
    while generators:
        a,b = generators[next(iter(generators))]
        sequence = []
        while wedge(a,b) in generators:
            x = wedge(a,b)
            generators.pop(x)
            sequence.append((x,a,b))
            a,b = rot(a),rot(b)
        orbits.append(sequence)
    print("field",q,"k",k,"normal",e[0],"orbit sizes",sorted(set(map(len,orbits))),"count",len(orbits))
    assert all(len(o)==n for o in orbits)
    # U lies in W if and only if dim W - dim ((W+U)/U) = dim U.
    orbit_rows = [canonical(h for h,a,b in o) for o in orbits]
    residues = [canonical(residual(h,target) for h,a,b in o) for o in orbits]
    assert all(len(w)-len(r)<n for w,r in zip(orbit_rows,residues))
    best = []
    for i,j in combinations(range(len(orbits)), 2):
        r = canonical(residues[i]+residues[j])
        if len(r)>n:
            continue
        w = canonical(orbit_rows[i]+orbit_rows[j])
        if len(w)-len(r)==n:
            best.append((len(w),i,j))
    print("two-orbit solutions",len(best))
    if best:
        print("span sizes", {r:sum(s == r for s,_,_ in best) for r in sorted({s for s,_,_ in best})})
        for i in min(best)[1:]:
            print(" seed masks",orbits[i][0][1:])
    if shrink:
        atoms = [h for orbit in orbits for h,_,_ in orbit]
        seeds = [canonical(orbit_rows[i]+orbit_rows[j]) for _,i,j in sorted(best)]
        smallest = 2*n
        visited = set()
        def descend(w, available):
            nonlocal smallest
            if w in visited:
                return
            visited.add(w)
            independent = []
            for x in available:
                if residual(x,canonical(independent)):
                    independent.append(x)
            if not all(residual(t,canonical(independent))==0 for t in target):
                return
            if len(independent)<smallest:
                smallest=len(independent)
                print("witness without orbit constraint",smallest,independent,flush=True)
            if smallest <= (7 if n==5 else 11):
                return
            if len(independent)<len(w):
                descend(canonical(independent),available)
                return
            rb = canonical(residual(x,target) for x in w)
            labels = {}
            for x in available:
                a = residual(x,target)
                code=0
                for j,h in enumerate(rb):
                    if a & (1<<(h.bit_length()-1)):
                        code ^= 1<<j
                        a ^= h
                assert a==0
                labels[x]=code
            for mask in range(1,1<<len(rb)):
                inside=[x for x,c in labels.items() if bin(mask&c).count("1")%2==0]
                if len(inside)<n:
                    continue
                basis = canonical(inside)
                if len(basis)>=n and all(not residual(t,basis) for t in target):
                    descend(basis,inside)
        for w in dict.fromkeys(seeds):
            if smallest <= (7 if n==5 else 11):
                break
            descend(w,[x for x in atoms if not residual(x,w)])
        print("descent",n,k,smallest,"tested spans",len(visited),flush=True)
    return len(best)


if __name__ == '__main__':
    for n,modulus in [(5,0x25),(7,0x83)]:
        for k in range(1,(n+1)//2):
            if gcd(n,k)==1:
                solve(n,modulus,k,True)
