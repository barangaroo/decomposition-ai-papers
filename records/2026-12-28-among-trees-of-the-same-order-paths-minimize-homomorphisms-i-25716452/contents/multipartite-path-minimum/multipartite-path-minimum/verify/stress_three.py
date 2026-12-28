"""Three colours: cross-check both counts, the displayed identities of the proof and rejection of altered inputs."""
from itertools import product
from math import prod
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

import networkx as nx
import sympy as sp

HERE = Path(__file__).resolve().parent
PALETTES = ((1, 1, 1), (7, 7, 7), (1, 2, 2), (2, 2, 9), (1, 3, 4),
            (1, 2, 101), (101, 102, 103), (1, 1, 1000000))


def rec(T, weights):
    a, b, c = weights
    B = b+c
    r = b*c

    def value(node, parent):
        h, p, q = 1, 1, 0
        raw = list(weights)
        for child in T[node]:
            if child == parent:
                continue
            x, y, z, totals = value(child, node)
            u, v = a*x+r*z, y
            h, p, q = h*(B*y+2*r*z), p*u+r*q*v, p*v+q*u
            s = sum(totals)
            raw = [w*(s-z0) for w, z0 in zip(raw, totals)]
        return h, p, q, raw

    h, p, q, raw = value(next(iter(T)), None)
    return a*h+B*p+2*r*q, sum(raw)


def sets(T):
    # Direct independent-set enumeration. Each surviving component contributes
    # its bipartition sizes for Z and only its order parity for F.
    nodes = set(T)
    bipartite = nx.bipartite.color(T)
    for mask in range(1 << len(T)):
        I = {i for i in nodes if mask >> i & 1}
        if any(v in I for u in I for v in T[u]):
            continue
        R = nodes-I
        sides = []
        while R:
            v = R.pop()
            left = [v]
            i = j = 0
            while left:
                u = left.pop()
                i += bipartite[u]
                j += 1-bipartite[u]
                for v in T[u]:
                    if v in R:
                        left.append(v)
                        R.remove(v)
            sides.append((i, j))
        yield len(I), sides


def count(partitions, weights):
    a, b, c = weights
    F = Z = 0
    for n, sides in partitions:
        Z += a**n*prod(b**i*c**j+b**j*c**i for i, j in sides)
        F += a**n*prod((b*c)**((i+j)//2)*(b+c if (i+j) % 2 else 2)
                       for i, j in sides)
    return F, Z


def brute(T, weights):
    return sum(prod(weights[i] for i in word)
               for word in product(range(3), repeat=len(T))
               if all(word[x] != word[y] for x, y in T.edges))


def graphs():
    tests = actual = 0
    for n in range(1, 12):
        baseline = {a: rec(nx.path_graph(n), a)[1] for a in PALETTES}
        shapes = nx.nonisomorphic_trees(n) if n > 1 else [nx.empty_graph(1)]
        for T in shapes:
            assert set(T) == set(range(n))
            terms = list(sets(T))
            for a in PALETTES:
                f, z = rec(T, a)
                assert (f, z) == count(terms, a)
                assert z >= f >= baseline[a]
                nonpath = max(dict(T.degree).values()) > 2
                assert (z > f) == (nonpath and a[1] != a[2])
                assert (z > baseline[a]) == (nonpath and a[0] < a[2])
                if n <= 7:
                    assert brute(T, a) == z
                    actual += 1
                tests += 1
    print("independent-set cases", tests, "with full enumeration", actual)


def identities():
    # Identities displayed in the three-colour proof (Sections 2 and 4), checked symbolically.
    h, p, q, z, u, v, a, f, g, t, B = sp.symbols("h p q z u v a f g t B")
    prodv = (h*z, p*u+q*v, p*v+q*u)
    slack = prodv[0]-prodv[1]-a*prodv[2]
    sub = {h: p+a*q+f, z: u+a*v+g}
    assert sp.expand(slack.subs(sub)-((a**2-1)*q*v+f*(u+a*v)+g*(p+a*q)+f*g)) == 0
    assert sp.expand(prodv[1]-t*prodv[2]-((p-t*q)*(u-t*v)+(1-t**2)*q*v)) == 0
    # Section 4.4: the two identities for delta, epsilon, zeta.
    D = B/2
    delta, eps, zeta = B+2*t-B**2*t, B**2*t**2-B*t-4*t**2+2, 2-B*t
    assert sp.simplify(D*eps-delta-(B**2-4)*t*(1+B*t)/2) == 0
    assert sp.simplify(D*delta+eps-2*zeta-(B**2-4)*(1-B*t+2*t**2)/2) == 0
    k = sp.symbols("k", positive=True)
    assert sp.simplify(delta.subs({B: k+1/k, t: 1/k})-(1/k-1/k**3)) == 0
    # Leaf move: C L + 1 - D (C + L) >= L^2 + 1 - B L = 1 - t L when C >= L >= D, with L = B - t.
    C, L = sp.symbols("C L")
    assert sp.expand((C*L+1-D*(C+L))-(L**2+1-B*L)-(C-L)*(L-D)) == 0
    assert sp.expand((L**2+1-B*L).subs(L, B-t)-(1-t*(B-t))) == 0
    print("cone closure, parity product, two-step move and leaf-move identities checked")


def guards():
    for name in ("three_signs.py", "three_reconstruct.py", "stress_three.py"):
        cmd = [sys.executable, "-O", "-B", str(HERE/name)]
        r = subprocess.run(cmd, capture_output=True, check=False)
        assert r.returncode and b"SystemExit" not in r.stderr and b"Traceback" not in r.stderr
    for name in ("three_signs.py", "three_reconstruct.py"):
        cmd = [sys.executable, "-B", str(HERE/name), "--mutate"]
        r = subprocess.run(cmd, capture_output=True, check=False)
        assert r.returncode and b"AssertionError" in r.stderr
    # A subtler mutation: in the cubic-arm case with T' = V_0 and eta = 1/B, check g_0(d) twice instead of
    # g_0(d) and g_0(D). Both programs must reject it through their named coverage and fingerprints.
    import tempfile
    patches = {
        "three_signs.py": ("                for u in (left[0], center, right[0], left[1], right[1]):",
                           "                dup = U is cube and T is rays[0] and eta != 0\n"
                           "                for u in (left[0], center, right[0], left[1], left[1] if dup else right[1]):"),
        "three_reconstruct.py": ('                check(vals[4], "two edges")',
                                 '                check(vals[0] if (i == 2 and required is not P1 and T is unit and eta.n) '
                                 'else vals[4], "two edges")'),
    }
    with tempfile.TemporaryDirectory() as tmp:
        for name, (old, new) in patches.items():
            src = (HERE/name).read_text()
            assert src.count(old) == 1, name
            (Path(tmp)/name).write_text(src.replace(old, new))
            r = subprocess.run([sys.executable, "-B", str(Path(tmp)/name)], capture_output=True, check=False)
            assert r.returncode and b"AssertionError" in r.stderr, (name, r.stderr[-300:])
    print("three optimization refusals, two middle-coefficient mutants and two duplicated-endpoint mutants rejected")


if __name__ == "__main__":
    graphs()
    identities()
    guards()
