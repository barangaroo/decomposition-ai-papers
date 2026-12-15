"""Find projective check menus, with explicit six-question supports."""
from itertools import combinations, product
from pathlib import Path
import json
import numpy as np

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[2] / "results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"


def inverse(matrix):
    # Return None for a singular square matrix.
    n = len(matrix)
    a = np.column_stack((matrix, np.eye(n,dtype=int))) % 5
    for j in range(n):
        hits = np.flatnonzero(a[j:,j])
        if len(hits) == 0:
            return None
        i = j + hits[0]
        a[[i,j]] = a[[j,i]]
        a[j] = (a[j]*pow(int(a[j,j]),-1,5))%5
        for i in range(n):
            if i != j:
                a[i] = (a[i]-a[i,j]*a[j])%5
    return a[:,n:]


def menu(item, rng):
    H, G = np.array(item["H"]), np.array(item["G"])
    points = np.array([v for v in product(range(5),repeat=6)
                       if next((x for x in v if x),0)==1])
    rows = (points@H)%5
    keep = np.count_nonzero(rows,axis=1)==6
    points, rows = points[keep], rows[keep]
    checks = [[int(j)+1 for j in np.flatnonzero(r)] for r in rows]
    infos = []
    for cols in combinations(range(12),6):
        if inverse(G[:,cols]) is not None:
            infos.append([i+1 for i in cols])
            if len(infos) == 3:
                break

    # For check distance 3, the parity check matrix must have nine
    # pairwise nonproportional nonzero columns over F5.
    for _ in range(10000):
        base = list(rng.choice(len(rows),size=6,replace=False))
        change = inverse(points[base])
        if change is None:
            continue
        coords = (points@change)%5
        frames = np.flatnonzero(np.all(coords!=0,axis=1))
        if len(frames)==0:
            continue
        a = int(frames[0])
        other = sorted(set(range(len(rows)))-set(base)-{a})
        rng.shuffle(other)
        for b,c in combinations(other[:28],2):
            extra = coords[[a,b,c]].T
            parity = np.vstack(((-extra)%5,np.eye(3,dtype=int)))
            keys = [tuple((r*pow(int(next(x for x in r if x)),-1,5))%5) for r in parity]
            if len(set(keys)) == 9:
                return {"one_loss": [checks[j] for j in [*base,a]]+infos[:2],
                        "two_losses": [checks[j] for j in [*base,a,b,c]]+infos}
    raise RuntimeError(item["name"])


if __name__ == "__main__":
    rng = np.random.default_rng(20261202)
    items = json.loads(DATA.read_text())["classes"]
    out = {i["name"]: menu(i,rng) for i in items}
    assert len(out)==31
    (HERE/"menus.json").write_text(json.dumps(out,separators=(',',':'))+'\n')
    print("31 distinct support classes: 9 and 12 queries constructed")
