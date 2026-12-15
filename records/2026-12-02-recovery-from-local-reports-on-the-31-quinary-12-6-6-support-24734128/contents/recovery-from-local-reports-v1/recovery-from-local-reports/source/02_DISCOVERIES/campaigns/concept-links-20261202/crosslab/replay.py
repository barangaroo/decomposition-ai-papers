"""Independent, standard-library replay from local equations and orthogonal spaces."""
from itertools import product
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DISC = HERE.parents[2]
DATA = DISC / "campaigns/x35-code-matroid-conjectures/data/code_classifications_manifest.json"


def arithmetic(q):
    if q == 4:
        def mul(a,b):
            v = (a if b&1 else 0) ^ (a << 1 if b&2 else 0)
            return v ^ 7 if v&4 else v
        return lambda a,b: a ^ b, lambda a:a, mul
    return lambda a,b:(a+b)%q, lambda a:-a%q, lambda a,b:(a*b)%q


def nullspace(rows, width, q):
    add, neg, mul = arithmetic(q)
    a = [list(r) for r in rows]
    pivots = []
    for j in range(width):
        i = len(pivots)
        h = next((h for h in range(i,len(a)) if a[h][j]), None)
        if h is None:
            continue
        a[i], a[h] = a[h], a[i]
        inv = next(x for x in range(q) if mul(a[i][j],x)==1)
        a[i] = [mul(v,inv) for v in a[i]]
        for l in range(len(a)):
            if l!=i and a[l][j]:
                c = neg(a[l][j])
                a[l] = [add(u,mul(c,v)) for u,v in zip(a[l],a[i])]
        pivots.append(j)
    out = []
    for h in set(range(width))-set(pivots):
        x = [0]*width
        x[h] = 1
        for i,j in enumerate(pivots):
            x[j] = neg(a[i][h])
        out.append(x)
    return out


def replay(G, asks, q):
    k,n = len(G),len(G[0])
    add, _, mul = arithmetic(q)
    def dot(x,y):
        z=0
        for u,v in zip(x,y):
            z=add(z,mul(u,v))
        return z
    outside_checks, kernels = [], []
    for A in asks:
        A = [j-1 for j in A]
        submatrix = [[row[j] for j in A] for row in G]
        for line in nullspace(submatrix,len(A),q):
            padded=[0]*n
            for j,x in zip(A,line):
                padded[j]=x
            outside_checks.append(padded)
        kernels.append(nullspace(zip(*submatrix),k,q))
    assert len(nullspace(outside_checks,n,q))==k
    # A character is observed exactly when it is trivial on the projection kernel.
    if all(kernels):
        for a in product(range(q),repeat=k):
            assert any(all(dot(a,h)==0 for h in ker) for ker in kernels)
    return len(asks)


if __name__ == "__main__":
    requests=json.loads((HERE/"queries.json").read_text())
    expected={"10_5_5_q4":6, "12_6_6_q3":6, "12_6_6_q4":7, "12_6_6_q5":7}
    datasets=json.loads(DATA.read_text())["datasets"]
    for d in datasets:
        name=d["dataset_id"]
        if name not in expected:
            continue
        items=d["classes"]
        if name=="12_6_6_q5":
            items=json.loads((DISC.parent/d["source"]).read_text())["classes"]
        for item in items:
            assert replay(item["G"],requests[name][item["name"]],d["q"])==expected[name]
        print(name,len(items),"support and weight tests passed")
