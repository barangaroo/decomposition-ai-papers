"""Adversarial checks of both programs and the finite certificate."""
from pathlib import Path
import os
import resource
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Assertions required. Rerun without -O.")

DIR = Path(__file__).resolve().parent
PYTHON = sys.executable


def residue(a, b):
    """Multiply modulo X^4-X^3-1203X^2+803X+320000."""
    z = [0]*7
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            z[i+j] += u*v
    for k in range(6, 3, -1):
        for i, m in enumerate((-320000, -803, 1203, 1)):
            z[k-4+i] += z[k]*m
    return z[:4]


def edge_count(n, edges):
    """hom(T, H) for the tree with these edges, by its own rooted recursion over the four levels."""
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    assert len(edges) == n - 1

    def vec(i, par):
        x = [1, 1, 1, 1]
        for j in adj[i]:
            if j != par:
                a, b, c, d = vec(j, i)
                y = (a + 400*b, a + 3*c, b + 800*d, c)
                x = [s*t for s, t in zip(x, y)]
        return x

    x = vec(0, -1)
    return sum(m*t for m, t in zip((1, 400, 1200, 960000), x))


def family_edges(kind, n):
    """P_n; E_n = P_(n-1) plus a pendant at its third vertex; D_n = P_(n-2) plus pendants at its
    third vertex and at its third vertex from the other end (the same vertex when n = 7)."""
    if kind == "P":
        return [(i, i+1) for i in range(n-1)]
    if kind == "E":
        return [(i, i+1) for i in range(n-2)] + [(2, n-1)]
    return [(i, i+1) for i in range(n-3)] + [(2, n-2), (n-5, n-1)]


def boundaries():
    # The three order-7 through 10 sequences, from explicit small trees.
    seeds = [
        (498962158974001, 498919881388401, 498999486206401),
        (1005564401582401, 1011405462076801, 1015605820011201),
        (401900468261728001, 401767002184174801, 401680432970312401),
        (812082733516913601, 817388711763360401, 822086050009807201),
    ]
    for n, row in zip(range(7, 11), seeds):
        assert row == tuple(edge_count(n, family_edges(k, n)) for k in "PED"), n
    for n in (7, 8, 9, 10, 79, 80, 81, 82, *range(10860, 10872), 11000, 11001, 30000):
        # Reduce X^(n-7) by binary exponentiation in the polynomial ring.
        a, b, k = [1, 0, 0, 0], [0, 1, 0, 0], n-7
        while k:
            if k & 1:
                a = residue(a, b)
            b = residue(b, b)
            k >>= 1
        totals = [sum(u*v for u, v in zip(a, seq)) for seq in zip(*seeds)]
        p, e, d = totals
        assert min(totals)>0 and len(set(totals)) == 3
        if n == 7:
            assert e < p < d
        elif n%2 or n >= 10868:
            assert d < e < p
        elif n == 10866:
            assert d < p < e
        elif n == 10864:
            assert p < d < e
        else:
            assert p < e < d
    # Sum over the four levels of the central vertex's image.
    w = (1, 400, 1200, 960000)
    star = sum(m*d**2*s**3 for m, d, s in zip(w, (401, 4, 801, 1), (2001, 2804, 804, 801)))
    assert star == 402065063319533201
    assert star*100000 > 100040*seeds[2][0]
    assert star*100000 < 100041*seeds[2][0]
    # D_7 violates the proposed uniform gap if it is accidentally included.
    assert seeds[0][2]*seeds[2][0] < star*seeds[0][0]
    print("Polynomial ring checks at 23 orders and the exact five-arm equality.")


def execute(argv, cwd):
    return subprocess.run(argv, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=90)


def broken(argv, cwd, marker):
    result = execute(argv, cwd)
    assert result.returncode != 0 and marker in result.stderr.lower(), (
        argv, result.returncode, result.stderr[-350:])


def attacks(tmp):
    # No core dumps when the intentionally malformed files reach a C++ assertion.
    resource.setrlimit(resource.RLIMIT_CORE, (0, resource.getrlimit(resource.RLIMIT_CORE)[1]))
    for script in ("verify.py", "micro_test.py", "stress.py"):
        broken([PYTHON, "-O", DIR/script], tmp, "assertions required")
    prefix = Path(os.environ.get("GMP_PREFIX", "/opt/homebrew"))
    build = [os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-isystem", prefix/"include",
             DIR/"independent.cpp", "-L"+str(prefix/"lib"), "-lgmpxx", "-lgmp", "-o", tmp/"v"]
    broken(build + ["-DNDEBUG"], tmp, "must run with assertions")
    built = execute(build, tmp)
    assert built.returncode == 0, built.stderr
    print("Three -O refusals and one -DNDEBUG refusal.")
    # Check valid controls using the identical binaries that face the mutations.
    primary = [PYTHON, DIR/"verify.py", "--folder"]
    secondary = [tmp/"v"]
    for cmd in (primary, secondary):
        ok = execute(cmd+[DIR], tmp)
        assert ok.returncode == 0 and "4989897" in ok.stdout and "37011" in ok.stdout, ok.stderr
    points = (DIR/"points.txt").read_text().splitlines()
    weights = (DIR/"weights.txt").read_text().splitlines()
    changed = points[0].split()
    changed[1] = str(int(changed[1])*2)
    data = [
        ([" ".join(changed)] + points[1:], weights),
        (points, weights[:-1]),
        (points, weights[:-1] + ["0"]),
        (points, weights[:35] + ["0 -1"] + weights[36:]),
        (points, weights + ["0"]),
    ]
    assert len(data) == 5 and weights[-1] != "0"
    for pts, wt in data:
        (tmp/"points.txt").write_text("\n".join(pts)+"\n")
        (tmp/"weights.txt").write_text("\n".join(wt)+"\n")
        broken(primary+[tmp], tmp, "assertionerror")
        broken(secondary+[tmp], tmp, "assert")
    broken([PYTHON, DIR/"micro_test.py", "--mutate"], tmp, "10866")
    broken([PYTHON, DIR/"verify.py", "--mutate"], tmp, "separation")
    print("Five corruptions rejected by both programs and two false mathematical bounds rejected.")


if __name__ == "__main__":
    boundaries()
    with tempfile.TemporaryDirectory() as directory:
        attacks(Path(directory))
