"""Independent enumeration on regular 2h-gons for short-arc piercing kernels.

Every used antipodal pair has one or both physical normal marks on its two
ends. Assign the first start to rank zero, choose the double-occupied pairs,
and then choose sides for the remaining pairs. Number the physical endpoints
by cyclic rank, allowing the end of one arc to equal the start at index i+k.
"""
from itertools import combinations


def rank_sets(points):
    for h in range((points + 1) // 2, points + 1):
        for doubles in combinations(range(h), points - h):
            covered = set(doubles)
            points_at_zero = sorted(covered | {i+h for i in covered})
            if 0 not in covered:
                points_at_zero.append(0)
            singles = [i for i in range(1, h) if i not in covered]
            for flags in range(1 << len(singles)):
                others = [i+h*((flags>>j)&1) for j,i in enumerate(singles)]
                yield h, sorted(points_at_zero + others)


def rotated(mask, offset, n):
    return ((mask << offset) | (mask >> (n-offset))) & ((1 << n)-1)


def crossings_eliminated(n, h, arcs, choices, all_masks):
    period = 2*h
    valid = all_masks
    prior = []
    for i,(x,y) in enumerate(arcs):
        alternatives = ((x,(y+h)%period),((x+h)%period,y))
        for e,(s,t) in enumerate(alternatives):
            lo, hi = sorted((s,t))
            for j,f,p,q in prior:
                # Exactly one endpoint is on each of the two open sides.
                if (lo<p<hi and (q<lo or q>hi)) or (lo<q<hi and (p<lo or p>hi)):
                    valid &= ~(choices[i][e] & choices[j][f])
            if not valid:
                return 0
        prior.extend((i,e,p,q) for e,(p,q) in enumerate(alternatives))
    return valid


def allows_heights(h, arcs, assignment):
    # A pair of mutually reachable height classes must have equal heights.
    # Then all such edges are planar diameter segments. Disjoint planar
    # diameter segments with four distinct cyclic endpoints always cross.
    relation = {(i,i) for i in range(h)}
    for i,(x,y) in enumerate(arcs):
        x,y=x%h,y%h
        relation.add((y,x) if (assignment >> i)&1 else (x,y))
    for via in range(h):
        relation |= {(x,y) for x,j in relation for k,y in relation if j==k==via}
    level = [(x,y) for x,y in arcs
             if (x%h,y%h) in relation and (y%h,x%h) in relation]
    for (x,y),(z,w) in combinations(level,2):
        if len({x,y,z,w})<4: continue
        lo,hi=sorted((x,y))
        if (lo<z<hi)==(lo<w<hi): return False
    return True


def replay(n,k,tie_masks):
    total = short = noncrossing = positive = 0
    possibilities = 1<<n
    all_masks = (1<<possibilities)-1
    choices = []
    for i in range(n):
        affirmative = sum(1<<m for m in range(possibilities) if (m>>i)&1)
        choices.append((all_masks ^ affirmative, affirmative))
    for tied in tie_masks:
        if any(rotated(tied,j,n)<tied for j in range(n)):
            continue
        # The i-th forward arc ends in the gap immediately before start i+k.
        ranks = []
        nb = 0
        for j in range(n):
            ranks.append(nb)
            nb += 1
            if not (tied >> ((j+1-k)%n))&1:
                nb += 1
        ends = [(ranks[(i+k)%n] - (1-((tied>>i)&1)))%nb for i in range(n)]
        for h, positions in rank_sets(nb):
            total += 1
            arcs = [(positions[a],positions[b]) for a,b in zip(ranks,ends)]
            short += all((b-a)%(2*h)<=h for a,b in arcs)
            valid = crossings_eliminated(n,h,arcs,choices,all_masks)
            if valid:
                noncrossing+=1
                if n == 10:
                    assert h == 5 and positions == list(range(10))
                    assert valid == (1 << 341) | (1 << 682)
                while valid:
                    bit = valid & -valid
                    if allows_heights(h,arcs,bit.bit_length()-1):
                        positive += 1
                        break
                    valid ^= bit
    return total,short,noncrossing,positive


if __name__ == "__main__":
    for n,k,masks,expected in (
            (7,2,range(128),(282772,268612,0,0)),
            (10,3,[1023],(3363,2403,1,0))):
        counts=replay(n,k,masks)
        assert counts==expected, (n,counts)
        print(n, k, *counts, flush=True)
