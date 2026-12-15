"""Independent, exact finite-field check of the rational phase rescue on M_28."""
from itertools import combinations
from pathlib import Path
from math import isqrt
import json

ROOT = Path(__file__).resolve().parents[4]
DATA = ROOT / "02_DISCOVERIES/results/E2-finite-field-rank/ff-ranks-small-extensions/data/f5_6/classes.json"


def invertible(rows, p):
    a = [list(row) for row in rows]
    for j in range(5):
        k = next((i for i in range(j, 5) if a[i][j] % p), None)
        if k is None:
            return False
        a[j], a[k] = a[k], a[j]
        inv = pow(a[j][j], -1, p)
        for i in range(j+1, 5):
            c = a[i][j]*inv % p
            for l in range(j+1, 5):
                a[i][l] = (a[i][l] - c*a[j][l]) % p
    return True


def main():
    prime = 1000000009
    assert all(prime % d for d in range(2,isqrt(prime)+1))
    for g in range(2,prime):
        root = pow(g,(prime-1)//4,prime)
        if root*root % prime == prime-1:
            break
    z = (3+4*root)*pow(5,-1,prime)%prime
    assert z != 0
    c = next(k for k in json.loads(DATA.read_text())["classes"] if k["name"] == "M_28")
    words = [(0,)*12]
    for row in c["G"]:
        words = [tuple((a+t*b)%5 for a,b in zip(w,row)) for w in words for t in range(5)]
    contrib = [tuple(5**i * v for i,v in enumerate(w)) for w in words]
    whole = [sum(w) for w in contrib]
    values = [pow(z, m*m%(prime-1), prime) for m in whole]
    cutmask = {sum(1 << i for i,digit in enumerate(w) if digit)
               for w in words if sum(bool(digit) for digit in w) == 6}
    checked = 0
    exceptional = 0
    for subset in combinations(range(12),6):
        mask = sum(1<<i for i in subset)
        if 0 not in subset or mask not in cutmask or (4095 ^ mask) not in cutmask:
            continue
        exceptional += 1
        by_left = {}
        for w,m,val in zip(contrib,whole,values):
            left = sum(w[i] for i in subset)
            by_left.setdefault(left, []).append((m-left, val))
        blocks = {}
        for row in by_left.values():
            row.sort()
            cols = tuple(b for b,_ in row)
            assert len(cols)==5
            blocks.setdefault(cols, []).append([v for _,v in row])
        assert len(blocks)==625
        for block in blocks.values():
            assert len(block)==5 and invertible(block,prime)
            checked += 1
    assert (exceptional,checked)==(30,18750)
    print(f"p={prime}, i={root}, z={z}, all {checked} maximal block determinants nonzero on {exceptional} cuts")


if __name__ == "__main__": main()
