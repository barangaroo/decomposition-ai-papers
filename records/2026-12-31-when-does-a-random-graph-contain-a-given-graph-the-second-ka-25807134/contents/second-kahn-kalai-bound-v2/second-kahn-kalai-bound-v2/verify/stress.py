"""Additional finite checks of the graph, tree and sampling steps."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from pathlib import Path
from subprocess import run
import sys
import tempfile

if not __debug__:
    raise SystemExit("Refusing -O. Assertions are required.")

BASE = Path(__file__).resolve().parent


def graphs():
    # Count labelled images on four vertices modulo automorphisms using edge sets.
    edges = list(combinations(range(4), 2))
    def orbit(mask):
        return {sum(1 << edges.index(tuple(sorted((p[u], p[v]))))
                    for i, (u,v) in enumerate(edges) if mask & (1 << i))
                for p in permutations(range(4))}
    images = [orbit(mask) for mask in range(64)]
    for h in range(1, 64):
        copies = images[h]
        for sub in range(64):
            if sub & ~h:
                continue
            lhs = Q(sum(sub & ~c == 0 for c in copies), len(copies))
            rhs = Q(sum(f & ~h == 0 for f in images[sub]), len(images[sub]))
            assert lhs == rhs
    assert len(images[1]) == 6 and len(images[0]) == 1
    assert Q(1, 2*len(images[1])) == Q(1, 12)
    assert comb(2, 1)*2 == 4
    for r in range(2, 301):
        assert 2*comb(2*r, r) < 4**r
        assert 2*r**r < 4**r*factorial(r)
        # Changing 4 to 3 at r=2 breaks the crude binomial exclusion.
    assert 2*comb(4, 2) > 3**2
    caps = [1,3,7]+[2**i for i in range(4, 24)]
    def level(l):
        return next(i for i,m in enumerate(caps) if m >= l)
    for h in list(range(2, 150))+[z+d for z in caps[2:-3] for d in (-1, 0, 1)]:
        assert level(h) <= h.bit_length()-1
        assert level(4*h+1) >= level(h)+2
    # g=2 does not suffice for this two-index gap.
    assert level(2*2+1) == 2


def tree():
    # Root labels, child arc labels and masses. Equal labels have different subtrees.
    root = [(3,[12,48,24],2), (5,[10,34,48],1), (24,[3,33,6],2), (3,[20,36,40],1)]
    assert all(a & b == 0 for a, children, _ in root for b in children)
    weights = [Q(w,6) for _,_,w in root]
    assert sum(weights) == 1
    paths = {a|b for a, children, _ in root for b in children}
    explored = [0,0,0]
    for k in [0,1,2]:
        for w in range(64):
            # A child retains at least two out of three starting arcs,
            # each of which can supply a residual of size at most one.
            def keep(children):
                return [next((b for b in children if not b & ~(w|c) and
                              (b & ~w).bit_count() <= 1), None) for c in children]
            sub = [keep(children) for a,children,p in root]
            good = [s.count(None) <= 1 for s in sub]
            ledger = Counter()
            for ci, (c,_,_) in enumerate(root):
                for bi,(b,_,_) in enumerate(root):
                    if good[bi] and not b & ~(w|c) and (b & ~w).bit_count() <= k:
                        assert b & ~w & ~c == 0
                        ledger[bi] += weights[ci]
                        break
            mass = sum(ledger.values())
            if mass < Q(2,3):
                continue
            explored[k] += 1
            for j in range(1,64):
                initial = sum(weights[i] for i,(a,_,_) in enumerate(root) if not j & ~a)
                after = sum(p for i,p in ledger.items() if not j & ~(root[i][0] & ~w))/mass
                assert after <= initial*Q(3,2)
            for bi in ledger:
                for b in sub[bi]:
                    if b is None:
                        continue
                    residual = (root[bi][0] | b) & ~w
                    assert any(not p & ~(residual|w) for p in paths)
            if k == 0:
                assert all(not root[i][0] & ~w for i in ledger)
    assert all(0 < count < 64 for count in explored)
    # Selecting the first present label biases a child requiring the other bit.
    assert [w for w in range(4) if w & 2 and not w & 1] == [2]
    assert sum(not w & 1 for w in range(4)) == 2
    return explored


def schedule():
    # Generate the joint union law for two coordinates with an adaptive split.
    # Starting at the second round, also test conditioning on the stopping count.
    for count in range(1,6):
        step = Q(1,6)
        probs = [step/(1-i*step) for i in range(count)]
        union = Counter()
        for draws in product(range(4), repeat=count):
            mass = prod(p**s.bit_count()*(1-p)**(2-s.bit_count()) for p,s in zip(probs,draws))
            cut = next((i for i,w in enumerate(draws,1) if w), count)
            mask = 0
            for w in draws:
                mask |= w
            union[cut,mask] += mass
        p = count*step
        for m in range(4):
            assert sum(union[k,m] for k in range(1,count+1)) == p**m.bit_count()*(1-p)**(2-m.bit_count())
        for cut in range(1,count):
            total = sum(union[cut,m] for m in range(4))
            # Conditional on a nonempty draw at cut, both edges are present
            # at the end either immediately or after seeing the one missing edge.
            u = probs[cut-1]
            w = Q(count-cut,6-cut)
            assert union[cut,3]/total == (u*u+2*u*(1-u)*w)/(1-(1-u)**2)


def checked(cmd, fail=""):
    proc = run([sys.executable, "-B", *cmd], cwd=BASE, capture_output=True, text=True, timeout=45)
    if fail:
        assert proc.returncode != 0 and fail in proc.stderr, (cmd, proc.stderr)
    else:
        assert proc.returncode == 0, (cmd, proc.stderr)
    return proc.stdout


def main():
    rows = (BASE/"checkpoints.txt").read_text().splitlines()
    text = (BASE.parent/"paper"/"second-kahn-kalai-bound-v2.md").read_text()  # Appendix of the paper
    appendix = text.split("## Appendix.",1)[-1].split("```text\n")[1].split("```")[0]
    def numbers(lines):
        return [tuple(map(Q, row.split())) for row in lines]
    assert numbers(appendix.splitlines()[1:]) == numbers(rows)
    graphs()
    counts = tree()
    schedule()
    print("graph, tree and sampling checks. Retained draws for k = 0, 1, 2:", counts)
    raw = checked(["verify.py"])
    audit = checked(["audit.py"])
    assert "33208009/50000000" in raw and "66416019/10^8" in audit
    assert Q(33208009,50000000)*10**8 + 1 == 66416019
    checked(["micro_test.py"])
    checked(["micro_test.py","--base"])
    programs = ["verify.py", "audit.py", "micro_test.py"]
    for program in programs:
        checked([program, "--mutate"], "AssertionError")
    for program in programs+["stress.py"]:
        checked(["-O",program], "-O")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"bad.txt"
        for bad in [rows[:-1], rows[1:2]+rows[0:1]+rows[2:],
                    [rows[0].replace("0.769","0.604")]+rows[1:],
                    rows[:-1]+[rows[-1].replace("e-98","e-99")]]:
            assert rows != bad
            path.write_text("\n".join(bad)+"\n")
            for program in programs[:2]:
                checked([program,"--file",str(path)], "AssertionError")
    print("3 internal mutants and 4 edited tables rejected (11 rejection checks), 4 optimized runs refused")


if __name__ == "__main__":
    main()
