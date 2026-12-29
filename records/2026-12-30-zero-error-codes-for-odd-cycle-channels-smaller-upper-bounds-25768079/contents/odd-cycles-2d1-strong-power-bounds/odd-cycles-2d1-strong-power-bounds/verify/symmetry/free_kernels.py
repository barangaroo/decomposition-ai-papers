"""Free order-81 subgroups of Z9^5, modulo signed coordinate permutations."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import itertools

BASE = (9, 1)  # Encode (x,y) as 9*x+y.
PM = [min(9*x+y,9*(-x%9)+(-y%9)) for x,y in itertools.product(range(9),repeat=2)]
RAYS = sorted(set(PM))
PIVOTS = {}
for i,j in itertools.permutations(RAYS,2):
    a,b = divmod(i,9)
    c,d = divmod(j,9)
    det = (a*d-b*c)%9
    if det%3==0:
        continue
    inv = pow(det,-1,9)
    for flip in (1,-1):
        PIVOTS[i,j,flip] = tuple(PM[9*((inv*(d*x-c*y))%9)+((flip*inv*(-b*x+a*y))%9)]
                                 for x,y in itertools.product(range(9),repeat=2))

def charts(cols):
    """Every normalized chart obtainable from this five-column matrix."""
    result = set()
    for i,j in itertools.permutations(range(5),2):
        rem = [cols[k] for k in range(5) if k not in (i,j)]
        for s in (1,-1):
            t = PIVOTS.get((cols[i],cols[j],s))
            if t:
                result.add(tuple(sorted(t[k] for k in rem)))
    return result

def small_kernel_word(cols):
    return any(all((a*(v//9)+b*(v%9))%9 in (0,1,8) for v in cols)
               for a,b in itertools.product((0,1,8),repeat=2) if (a,b)!=(0,0))

def all_classes():
    seen=set()
    for triple in itertools.combinations_with_replacement(RAYS,3):
        if triple in seen: continue
        orbit=charts(BASE+triple)
        assert triple==min(orbit)
        seen.update(orbit)
        yield triple
    assert len(seen)==12341

def enumerated():
    triples=list(all_classes())
    return len(triples),[t for t in triples if not small_kernel_word(BASE+t)]

if __name__=='__main__':
    orbits,kernels=enumerated()
    print(orbits,'total;',len(kernels),'admissible free kernels')
