"""Independently check the scaled construction, including a literal product tensor."""
import itertools as it
import math
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit("Verification requires assertions. Rerun without -O.")

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from mixed import local, scaled


def rational_dimension(entries):
    """Sparse column basis with exact Fraction coordinates and normalized pivots."""
    columns = {}
    for (row,col),x in entries.items():
        if x:
            columns.setdefault(col,{})[row] = Fraction(x)
    basis = {}
    for column in columns.values():
        while column:
            i = min(column)
            p = column[i]
            if i not in basis:
                basis[i] = {j:x/p for j,x in column.items()}
                break
            for j,x in basis[i].items():
                y = column.get(j,0)-x*p
                if y:
                    column[j] = y
                else:
                    column.pop(j,None)
    return len(basis)


def direct_ranks(entries,digits):
    """Relabel each entry via an explicit tuple of digit pairs, without index arithmetic."""
    words = list(it.product(*(range(n) for n in digits)))
    ranks = []
    seen = set()
    for flips in it.product((False,True),repeat=len(digits)):
        assert flips not in seen
        seen.add(flips)
        reshaped = {}
        for (i,j),v in entries.items():
            pairs = [(b,a) if flip else (a,b) for a,b,flip in zip(words[i],words[j],flips)]
            key = tuple(zip(*pairs))
            assert key not in reshaped
            reshaped[key] = v
        ranks.append(rational_dimension(reshaped))
    assert len(ranks)==len(seen)==1<<len(digits)
    return ranks


def error(entries,unit,modulus,size,tolerance_denominator):
    # Nearest multiples in integer units. This does not presume which error was used.
    total = 0
    for target,v in entries:
        assert type(v) is int
        residue = (target*unit-v)%modulus
        total += min(residue,modulus-residue)**2
    assert total*tolerance_denominator<=size*unit**2
    return total


def inspect_matrix(M,digits,a,d,base):
    p = math.prod(digits)
    unit,modulus = base**(d*(p-a)),base**(d*p)
    assert len(M)==p and all(len(row)==p for row in M)
    assert all(M[i][i]==unit for i in range(p))
    entries = {(i,j):v for i,row in enumerate(M) for j,v in enumerate(row) if v}
    e = error(((int(i==j),v) for (i,j),v in entries.items()),
              unit,modulus,p,base**(2*d)-1)
    ranks = direct_ranks(entries,digits)
    assert set(ranks)=={a}
    return len(ranks),e


def tensor():
    # The four labels occupy slots (0,1,2), (3,4), (1,4) and (3).
    # Split the six-symbol label into a ternary and an untouched binary digit.
    M = scaled((3,3),4,7)
    unit,modulus = 2**35,2**63
    T = {}
    cost = []
    for i,j,k,l,m,c,f,g in it.product(range(6),range(6),range(6),range(3),
                                       range(3),range(2),range(2),range(2)):
        eq = i==j==k and l==m and c==f
        v = M[3*(i//2)+l][3*(j//2)+m] if j==k and i%2==j%2 and c==f else 0
        cost.append((int(eq),v))
        if v:
            T[(i,(j,c),k,(l,g),(m,f))] = v
    assert len(cost)==15552 and sum(i for i,_ in cost)==72
    assert 4*72*36<=4**7-1
    e = error(cost,unit,modulus,72,4**7-1)
    _,e0 = inspect_matrix(M,(3,3),4,7,2)
    assert e==8*e0>0
    ranks = []
    for S in ({0,3},{0,4}):
        def sides(word):
            return (tuple(t for i,t in enumerate(word) if i in S),
                    tuple(t for i,t in enumerate(word) if i not in S))
        mat = {sides(word):v for word,v in T.items()}
        assert len(mat)==len(T)
        ranks.append(rational_dimension(mat))
    assert ranks==[8,16]
    print("Five parties, 15552 coordinates, target ranks 18 and 36, constructed ranks 8 and 16")


def rejected(check):
    try:
        check()
    except AssertionError:
        return
    raise AssertionError("A damaged witness survived")


def attacks():
    M = scaled((3,3),4,7)
    for i,j,change in [(0,0,1),(0,8,2**34),(8,0,2**63)]:
        # Wrong diagonal, excessive upper error and an allowed multiple raising rank.
        T = [list(row) for row in M]
        T[i][j] += change
        rejected(lambda: inspect_matrix(T,(3,3),4,7,2))
    # A rank-optimal one-digit matrix can become full rank upon regrouping.
    A = local(9,2)
    entries = {(i,j):v for i,row in enumerate(A) for j,v in enumerate(row) if v}
    assert direct_ranks(entries,(3,3))==[2,9,9,2]
    assert direct_ranks(entries,(9,))==[2,2]
    from check import audit_masks, rearrangements
    from mixed import witness
    actions = list(rearrangements((3,3)))
    audit_masks((3,3),actions)
    rejected(lambda: audit_masks((3,3),[actions[0]]*4))
    rejected(lambda: audit_masks((3,3),actions[:-1]))
    bad = [x[:] for x in actions]
    bad[1][1] += 1
    rejected(lambda: audit_masks((3,3),bad))
    good = witness((3,3),2)
    assert direct_ranks({(i,j):v for i,row in enumerate(good)
                         for j,v in enumerate(row) if v},(3,3))==[2]*4
    # Reject a rank claim one below and one above the correct rank.
    correct = {(i,j):v for i,row in enumerate(M) for j,v in enumerate(row) if v}
    dims = direct_ranks(correct,(3,3))
    assert dims==[4]*4 and all(set(dims)!={k} for k in (3,5))
    for file in ("mixed.py","check.py","stress.py","bases.py","train.py","products.py","outside.py","../paper/figures/support.py"):
        res = subprocess.run([sys.executable,"-B","-O",str(HERE/file)],
                             capture_output=True,text=True,timeout=10)
        assert res.returncode and "Verification requires assertions" in res.stderr
    print("Rejected three witness and three exchange mutations, two false ranks and optimized execution of all scripts")
    print("One-digit construction regrouped as 3 by 3 gives ranks 2 9 9 2")


def graphs():
    # All simple subgraphs of a fixed labelled K_{3,3}. Count cuts directly, fixing
    # the first vertex on side 0. Also count components via graph reachability.
    universe = list(it.product(range(3),range(3,6)))
    subsets = [set(e for i,e in enumerate(universe) if mask>>i&1) for mask in range(512)]
    cutsets = [{(i,j) for i,j in universe if word[i]!=word[j]}
               for word in it.product((0,1),repeat=6) if not word[0] and any(word)]
    counts = []
    for chosen in subsets:
        if not chosen:
            counts.append(0)
            continue
        count = sum(chosen<=cut for cut in cutsets)
        seen,components = set(),0
        for v in range(6):
            if v in seen:
                continue
            components += 1
            frontier = {v}
            while frontier:
                x = frontier.pop()
                seen.add(x)
                frontier |= {a for edge in chosen if x in edge for a in edge}-seen
        assert count==2**(components-1)
        counts.append(count)
    checks = 0
    for graph in subsets:
        for k in (1,2,3):
            exists = any(set(it.product(U,V))<=graph for U in it.combinations(range(3),k)
                         for V in it.combinations(range(3,6),k))
            maximum = max((c for J,c in zip(subsets,counts) if len(J)>=k*k and J<=graph),
                          default=0)
            assert (maximum>=2**(6-2*k))==exists
            checks += 1
    assert checks==1536
    print(checks,"graph thresholds checked on the 512 subgraphs of labelled K_3,3")



def main():
    count = actions = 0
    for digits in ((2,),(3,),(2,2),(2,3),(3,3),(2,2,3),(3,5),(2,3,3),(5,5),(7,7)):
        p = math.prod(digits)
        for a in range(1,p):
            d = 1 if a%2 else (2*p).bit_length()
            k,_ = inspect_matrix(scaled(digits,a,d),digits,a,d,2)
            count += 1
            actions += k
    for digits,a,d,base in [((7,7),17,7,2),((2,2,2,3),13,8,2),((3,3,3),13,2,3),
                            ((3,5),8,1,5),((2,3,5),1,1,6),((5,7),19,9,2)]:
        k,_ = inspect_matrix(scaled(digits,a,d,base),digits,a,d,base)
        count += 1
        actions += k
    assert (count,actions)==(139,682)
    print(count,"scaled matrices and",actions,"direct partial-transpose ranks")
    tensor()
    attacks()
    graphs()


if __name__=="__main__":
    main()
