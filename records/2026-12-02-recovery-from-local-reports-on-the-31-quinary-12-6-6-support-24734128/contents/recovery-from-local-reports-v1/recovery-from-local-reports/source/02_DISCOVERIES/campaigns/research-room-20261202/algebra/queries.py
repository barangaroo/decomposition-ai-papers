"""Certify six- and seven-site query optima for the actual quinary CSS code states."""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[3]
SOURCE = LAB / "02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"
CUTS = list(combinations(range(12), 6))
INV = (0, 1, 3, 2, 4)

def reduce_rows(rows, n=6):
    b = {}
    for r in rows:
        row = list(r)
        for j in range(n):
            v = row[j]
            if v:
                if j in b:
                    row = [(x-v*y)%5 for x,y in zip(row,b[j])]
                else:
                    b[j] = [INV[v]*x%5 for x in row]
                    break
    return b

def rank(rows):
    return len(reduce_rows(rows))

def kernel_line(eq):
    b = reduce_rows(eq)
    if len(b) == 6:
        return None
    assert len(b) == 5
    w = [0]*6
    w[next(iter(set(range(6))-b.keys()))] = 1
    for i in reversed(sorted(b)):
        w[i] = -sum(b[i][j]*w[j] for j in range(i+1,6))%5
    return w

def data(matrix):
    columns = list(zip(*matrix))
    out = {}
    for idx,A in enumerate(CUTS):
        w = kernel_line([columns[j] for j in range(12) if j not in A])
        if w is not None:
            out[idx] = w
    assert rank(out.values()) == 6
    return out

def common_basis(x,z):
    candidates = sorted(x.keys()&z.keys())
    active = set()
    while True:
        outside = sorted(set(candidates)-active)
        r = len(active)
        def exchange(d, left, i):
            return rank([d[j] for j in left]+[d[i]]) == len(left)+1
        roots = [i for i in outside if exchange(x,active,i)]
        ends = {i for i in outside if exchange(z,active,i)}
        todo = deque(roots)
        previous = {i:None for i in roots}
        found = None
        while todo:
            i = todo.popleft()
            if i in ends:
                found = i
                break
            if i in active:
                nbr = (j for j in outside if j not in previous and exchange(x,active-{i},j))
            else:
                nbr = (j for j in active if j not in previous and exchange(z,active-{j},i))
            for j in nbr:
                previous[j]=i
                todo.append(j)
        if found is None:
            R=set(previous)
            # This elementary partition bounds EVERY common independent subset.
            assert rank([x[i] for i in set(candidates)-R])+rank([z[i] for i in R]) == r
            return active, R
        path = set()
        while found is not None:
            path.add(found)
            found=previous[found]
        active ^= path
        assert len(active)==r+1 and rank([x[i] for i in active])==len(active) and rank([z[i] for i in active])==len(active)

def extend(d, I):
    basis=list(I)
    for i in sorted(d):
        if i not in basis and rank([d[j] for j in basis+[i]]) > len(basis):
            basis.append(i)
    assert len(basis)==6
    return set(basis)

def main():
    results={}
    universal=set(range(len(CUTS)))
    for item in json.loads(SOURCE.read_text())["classes"]:
        x,z = data(item["G"]),data(item["H"])
        I,R=common_basis(x,z)
        menu = sorted(extend(x,I)|extend(z,I))
        assert len(menu)==12-len(I)
        allowed = set(range(len(CUTS)))-(x.keys()|z.keys())
        universal &= allowed
        results[item["name"]] = {"menu":menu,"common":sorted(I),"certificate_R":sorted(R),"balanced_information_splits": len(allowed)}
    print("6-local minimum query histogram",Counter(len(r["menu"]) for r in results.values()))
    print("Universal information splits",len(universal), "first", CUTS[min(universal)] if universal else None)
    return {"index":"Indices are zero-based lexicographic 6-subsets of sites 0..11","classes":results,"universal_splits":[CUTS[i] for i in sorted(universal)]}

if __name__=="__main__":
    (HERE/"witnesses.json").write_text(json.dumps(main(),indent=1)+"\n")
