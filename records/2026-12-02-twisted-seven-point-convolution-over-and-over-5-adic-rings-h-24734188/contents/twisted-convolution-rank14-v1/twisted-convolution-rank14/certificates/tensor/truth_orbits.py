"""Count admissible pairs of orbit banks directly with seven-variable truth tables."""
from itertools import combinations
from math import comb
from certificate import field_product, parity, N, BETA


def insert(x, rows):
    while x:
        high = x.bit_length() - 1
        if not rows[high]:
            rows[high] = x
            return True
        x ^= rows[high]
    return False


def targets(e):
    values=[]
    for x in range(128):
        v=0
        for i,b in enumerate(e):
            if x>>i&1:
                v^=b
        values.append(v)
    reverse={v:i for i,v in enumerate(values)}
    output=[]
    for k in [1,2,3]:
        power=[]
        for normal,v in enumerate(values):
            y=v
            for j in range(k):
                y=field_product(y,y)
            power.append(reverse[field_product(v,y)])
        for normal in range(128):
            lin=0
            for i in range(N):
                if normal>>i&1:
                    # Only the unit entries are needed; take them from raw field products.
                    y=e[i]
                    for j in range(k):
                        y=field_product(y,y)
                    lin ^= reverse[field_product(e[i],y)]
            power[normal]^=lin
        output.append([sum(((value>>i)&1)<<x for x,value in enumerate(power)) for i in range(N)])
    return output


def check():
    e=[BETA]
    for i in range(1,N):
        e.append(field_product(e[-1],e[-1]))
    desired=targets(e)
    linear=[sum(parity(a&x)<<x for x in range(128)) for a in range(128)]
    def gate(a,b):
        return (linear[a]&linear[b])^linear[a&b]
    representatives={gate(a,b):(a,b) for a,b in combinations(range(1,128),2)}
    orbits=[]
    while representatives:
        a,b=next(iter(representatives.values()))
        bank=[]
        for _ in range(N):
            q=gate(a,b)
            del representatives[q]
            bank.append(q)
            a,b=((a<<1)&127)|(a>>6),((b<<1)&127)|(b>>6)
        orbits.append(bank)
    count=[0,0,0]
    for bank1,bank2 in combinations(orbits,2):
        echelon=[0]*128
        for row in bank1+bank2:
            insert(row,echelon)
        for i,space in enumerate(desired):
            # Membership test using a fresh copy: successful reductions leave echelon unchanged.
            rows=echelon.copy()
            if all(not insert(row,rows) for row in space):
                count[i]+=1
    assert count==[215,268,239]
    print("All 72,390 bank pairs: counts for x^3, x^5, x^9 =",count)
    for n in [79,81]:
        assert comb(2*n,(n-3)//4)>2**n
    assert 8*9**7 > 16*8**7
    print("Verified both base binomial inequalities and induction factor for n>=79.")


if __name__=='__main__':
    check()
