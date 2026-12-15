"""Independent replay via columns of the translated designs and modular rank."""
from collections import defaultdict
from itertools import combinations


def modular_rank(words, k, prime=65521):
    # Word bit i specifies a column's sign on batch i.
    pivots = {}
    for w in words:
        row = [(1-2*((w>>i)&1)) % prime for i in range(k)]
        for i in range(k):
            if not row[i]:
                continue
            if i not in pivots:
                inv = pow(row[i], prime-2, prime)
                pivots[i] = [(x*inv)%prime for x in row]
                break
            c = row[i]
            row = [(a-c*b)%prime for a,b in zip(row,pivots[i])]
    return len(pivots)


def replay(m, poly, shifts, use_field_trace):
    q = 2**m
    exponent = [1]
    for _ in range(q-2):
        x = exponent[-1]*2
        exponent.append(x^poly if x>=q else x)
    assert len(set(exponent)) == q-1
    log = {x:i for i,x in enumerate(exponent)}
    def char(h,x):
        if not use_field_trace:
            return bin(h & x).count('1')%2
        if not h:
            return 0
        j = (log[h]+log[x])%(q-1)
        acc = 0
        for _ in range(m):
            acc ^= exponent[j]
            j = (2*j)%(q-1)
        assert acc in (0,1)
        return acc

    labels = []
    for j,x in enumerate(exponent):
        row_character = q*x + exponent[3*j%(q-1)]
        mask = sum(char(h,exponent[5*j%(q-1)])<<i for i,h in enumerate(shifts))
        labels.append((row_character,mask))
    groups = defaultdict(list)
    groups[0].append(0)
    for t,a in labels:
        groups[t].append(a)
    for ((t,a),(u,b)) in combinations(labels,2):
        groups[t^u].append(a^b)
    for ((t,a),(u,b),(v,c)) in combinations(labels,3):
        groups[t^u^v].append(a^b^c)
    # Dephase each block by a column. Multiplying a whole row by -1
    # and permuting columns preserve rank. Use a canonical representative.
    known = set()
    rank = 0
    for cols in groups.values():
        key = min(tuple(sorted(w^z for w in cols)) for z in cols)
        if key not in known:
            assert modular_rank(key,len(shifts)) == len(cols)
            known.add(key)
        rank += len(cols)
    print(q-1, "factors:", rank, "independent model columns;",
          len(known), "distinct rank checks over F_65521")
    return rank


if __name__ == "__main__":
    assert replay(5,37,[0,1,2,4,8,16],False) == 4992
    assert replay(7,131,[0,8,36,62,64,74,96,120,10,42,54,68,92,112,126,27,51,57,67,95,101,105],True) == 341504
