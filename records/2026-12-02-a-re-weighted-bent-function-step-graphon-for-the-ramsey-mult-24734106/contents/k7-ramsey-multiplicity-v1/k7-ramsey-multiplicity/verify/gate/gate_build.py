"""Build gate_count input files.
  cand   : from the candidate certificate JSON (A, D, n) -- data only
  pr495  : PR #495 construction rebuilt from its README text description
  dem2026: merged [Dem2026] construction rebuilt from the 89d.md text
Bit convention: z_i = bit i of the integer z (any coordinate permutation
gives an isomorphic Cayley graphon)."""
import json, sys

D = 1000000


def bits(z):
    return [(z >> i) & 1 for i in range(10)]


def n1(z):
    b = bits(z); return sum(1 for i in range(4) if b[2 * i] + b[2 * i + 1] == 1)


def n2(z):
    b = bits(z); return sum(1 for i in range(4) if b[2 * i] == 1 and b[2 * i + 1] == 1)


def Q(z):
    b = bits(z); return (n2(z) + (b[8] | b[9])) % 2


def inF(z):
    b = bits(z)
    return (b[8] == 1 and n1(z) == 0 and n2(z) % 2 == 0) or (b[8] == 0 and b[9] == 1 and n1(z) == 4)


def inW(z):
    b = bits(z)
    return z != 0 and b[8] == 0 and b[9] == 0 and n1(z) == 0 and n2(z) % 2 == 0


def inG(z):
    b = bits(z)
    return (b[8] == 1 and n1(z) == 0 and n2(z) % 2 == 1) or (b[8] == 0 and b[9] == 0 and n1(z) == 4)


def dem2026():
    A = []
    for z in range(1024):
        if inF(z):
            A.append(2 * 93877)
        elif inW(z):
            A.append(2 * 467743)
        else:
            A.append(D if Q(z) == 0 else 0)
    F = [z for z in range(1024) if inF(z)]; W = [z for z in range(1024) if inW(z)]
    assert len(F) == 32 and len(W) == 7 and all(Q(z) == 1 for z in F) and all(Q(z) == 0 for z in W)
    assert sum(1 for z in range(1024) if Q(z) == 0) == 496
    return A


def pr495():
    A = []
    for z in range(1024):
        Qp = Q(z) ^ (1 if (inF(z) or inG(z)) else 0)
        if inW(z):
            assert Qp == 0; A.append(2 * 496309)
        elif inG(z):
            assert Qp == 1; A.append(8 * 18003)
        else:
            A.append(D if Qp == 0 else 0)
    assert sum(1 for z in range(1024) if inG(z)) == 32
    return A


def write(path, n, Dv, A):
    with open(path, "w") as f:
        f.write("%d %d\n%s\n" % (n, Dv, " ".join(map(str, A))))


if __name__ == "__main__":
    which, out = sys.argv[1], sys.argv[2]
    if which == "cand":
        d = json.load(open(sys.argv[3]))
        A = d["A"]; Dv = int(d["D"]); n = int(d["n"])
        assert len(A) == 2 ** n and all(isinstance(a, int) and 0 <= a <= Dv for a in A)
        write(out, n, Dv, A)
    elif which == "pr495":
        write(out, 10, D, pr495())
    elif which == "dem2026":
        write(out, 10, D, dem2026())
