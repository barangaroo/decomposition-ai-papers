"""Dual calculation of the first two orders, in characteristic 101."""
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")

from itertools import product, combinations
from pathlib import Path
import os
import shlex
import subprocess
import tempfile

from stress import refusal
from collections import Counter
P = 101
W = [10000, -202, -200, 100, 402, 101, -201, -9798, -10101]
D = range(9)
SQUARE = tuple(product(D, repeat=2))
BASE = {'017': 1, '058': 1, '124': 1, '155': -1, '233': 1, '356': 1, '466': 1}


def key(i, j, k):
    return ''.join(str(x) for x in sorted((i, j, k)))


def value(i, j, k):
    return BASE.get(key(i, j, k), 0)


def wt(t):
    return sum(W[j] for j in t)


def reduce_rows(equations):
    """Sparse elimination. Each pivot is the largest index in its row."""
    table = {}
    for z in equations:
        q = {x: v % P for x, v in z.items() if v % P}
        while q:
            c = max(q)
            a = q.pop(c)
            if c not in table:
                table[c] = {x: (v*pow(a, -1, P)) % P for x, v in q.items()}
                break
            for x, v in table[c].items():
                t = (q.get(x, 0)-a*v) % P
                if t:
                    q[x] = t
                else:
                    q.pop(x, None)
    return table


def solutions(table, universe):
    for x in universe:
        if x in table:
            continue
        y = {x: 1}
        for c, r in sorted(table.items()):
            t = -sum(y.get(j, 0)*a for j, a in r.items()) % P
            if t:
                y[c] = t
        yield y


def initial(variant):
    # In the second case, use the whole 15 + 36 + 51 + 63.
    bits = (('00', '11', '33', '66', '36 63'),
            ('00', '11', '13 31', '16 61', '15 36 51 63'))[variant]
    lines = [{tuple(map(int, w)): 1 for w in item.split()} for item in bits]
    cuts = [{(i, j): value(k, i, j) for i, j in SQUARE} for k in D]
    tab = reduce_rows(lines+cuts)
    assert len(tab) == 14
    # The free coordinates in each normal vector give the quotient H/E.
    normals = list(solutions(tab, SQUARE))
    normal = {next(x for x in n if x not in tab): n for n in normals}
    assert len(normal) == 67
    assert all(len({wt(x) for x in r}) == 1 for r in normals)
    return sorted(tab), normal, cuts


def triple(i, pair):
    j, k = pair
    return (min(i, j), max(i, j), k)


def lifting(variant, step, perturb=True):
    pivots, normal, cuts = initial(variant)
    product_rows = {(i, b): {triple(i, a): v for a, v in h.items()}
                    for i in D for b, h in normal.items()}
    coords = tuple(x for x in product(D, repeat=3) if x[0] <= x[1])
    ker = list(solutions(reduce_rows(product_rows.values()), coords))
    assert len(ker) == 14
    unknown = {(a, b): (0, a, b) for a in pivots for b in normal
               if wt(b)-wt(a) == step}
    eq = []
    # Apolarity of the nine moving slices in graph coordinates.
    for i, v in enumerate(cuts):
        for b, h in normal.items():
            line = {unknown[a, b]: v[a] for a in pivots if (a, b) in unknown}
            if step == 2 and perturb:
                line[(-1,)] = -sum(y for (j, k), y in h.items() if key(i, j, k) == '255')
            eq.append(line)
    # Independent corrections to each partially symmetric tensor.
    for t, vec in enumerate(ker, 1):
        degree, = {wt(x) for x in vec}
        for (i, b), row in product_rows.items():
            if wt(b)+W[i] != degree+step:
                continue
            z = {(t, x): a for x, a in row.items()}
            for a in pivots:
                if (a, b) in unknown:
                    z[unknown[a, b]] = -vec.get(triple(i, a), 0)
            eq.append(z)
    tab = reduce_rows(eq)
    ranks = Counter(x[0] for x in tab)
    return len(unknown), ranks[0], ranks[0]+ranks[-1], len(tab)-ranks[0]-ranks[-1]



def dual_tests(test):
    # Each term records a signed coefficient of a bilinear map,
    # with the required pair of input coordinates and its output label.
    for a, b in combinations(D, 2):
        for i, j, sign in ((a, b, 1), (b, a, -1)):
            if test == 0:
                for c, d in combinations(D, 2):
                    yield (i, c), (j, d), (a, b, c, d), sign
                    yield (i, d), (j, c), (a, b, c, d), -sign
            else:
                for k in D:
                    yield ((i, k) if test == 1 else (k, i)), (j,), (a, b, k), sign


def layers(test, blocks):
    # Find all linear functionals on the target that annihilate products
    # involving slices. Evaluate on the remaining basis inputs.
    terms = list(dual_tests(test))
    monomials = sorted({y for x, u, y, a in terms})
    eq = {}
    for (i, j), u, y, coeff in terms:
        for k in D:
            v = value(i, j, k)
            if v:
                eq.setdefault((k, u), Counter())[y] += v*coeff
    piv = reduce_rows(eq.values())
    assert len(piv) == (665 if test == 0 else 80)
    functionals = {}
    for q in solutions(piv, monomials):
        degree, = {wt(x) for x in q}
        functionals.setdefault(degree, []).append(q)
    assert len(functionals) == (136 if test == 0 else 85)
    assert sum(map(len, functionals.values())) == (631 if test == 0 else 244)
    dual_values = {}
    for x, u, y, sign in terms:
        dual_values[x, u] = [sign*q.get(y, 0) % P for q in functionals.get(wt(y), ())]
    for degree, basis in sorted(functionals.items()):
        data = []
        for index, (w, rows) in enumerate(blocks.items()):
            inputs = (blocks.get(degree-w, []) if test == 0 else
                      [(i,) for i in D if W[i] == degree-w])
            entries = [v for s, t in product(rows, inputs)
                       for v in dual_values.get((s, t), [0]*len(basis))]
            if any(entries):
                data.append([index, len(inputs), *entries])
        yield [test, len(basis), len(data)], data


def emit(file):
    blocks = {}
    first = set()
    for i, j in SQUARE:
        w = W[i]+W[j]
        if w not in first and any(value(i, j, k) for k in D):
            first.add(w)
            continue
        blocks.setdefault(w, []).append((i, j))
    assert len(first) == 9 and len(blocks) == 36 and sum(map(len, blocks.values())) == 72
    print(len(blocks), file=file)
    for members in blocks.values():
        print(len(members), *[10*i+j for i, j in members], file=file)
    heights = [list(layers(t, blocks)) for t in range(3)]
    print(sum(map(len, heights)), file=file)
    for test in heights:
        for header, rows in test:
            print(*header, file=file)
            for row in rows:
                print(*row, file=file)


def check_independent():
    folder = Path(__file__).resolve().parent
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "stress_support"
        for source in ("support.cpp", "stress_support.cpp"):
            proc = subprocess.run(compiler+["-std=c++17", "-DNDEBUG", "-E",
                                  str(folder/source)], capture_output=True)
            assert proc.returncode and b"Verification requires assertions" in proc.stderr
        subprocess.run(compiler+["-std=c++17", "-O3", str(folder/"stress_support.cpp"),
                                 "-o", str(exe)], check=True)
        with tempfile.TemporaryFile("w+") as file:
            emit(file)
            file.seek(0)
            text = subprocess.check_output([str(exe)], stdin=file, text=True)
        assert "695 after pair tests" in text and "two spaces" in text
        print(text.strip(), flush=True)


def verify():
    assert all(sum(W[int(i)] for i in t) == 0 for t in BASE)
    assert W[2]+2*W[5] == 2
    check_independent()
    for i, j in product(range(2), (1, 2)):
        size = ((28, 19), (28, 20))[i][j-1]
        aux = ((90, 76), (85, 82))[i][j-1]
        assert lifting(i, j) == (size, size, size+int(j == 2), aux)
        assert lifting(i, j, False) == (size, size, size, aux)
    print("Characteristic 101. The dual systems have 28 independent variables at order one. "
          "Both order-two systems are inconsistent only with the perturbation.")
    refusal(("ordinary", "stress_ordinary"))
    print("Checked refusal of disabled assertions in Python and C++.")


if __name__ == "__main__":
    verify()
