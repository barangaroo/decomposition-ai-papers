"""Attempts to break the checks (standard library).  Every attack must be caught.
1. Lemma 2 by exhaustion: no proper 3-colouring of C5 has all colour multiplicities of one parity; and the
   unique arrangement of 5 pseudolines (5 triangles + pentagon) is not 3-colourable by brute force.
2. False variant of Lemma 2 ('edge-disjoint triangles plus any even leftover forces 4 colours') is refuted by
   the 8-pseudoline arrangements with the maximum 16 triangles (all wiring words of them; one projective class).
3. Corrupted certificates: braid moves, changed letters and a non-maximal arrangement are rejected by recount.py.
4. Perturbed witness: changing one coordinate of a normal changes the graph and is rejected.
5. Every program refuses python -O."""
import sys, os, json, random, subprocess, tempfile, itertools
from common import proj_seqs, graph, triangle_partition, three_colouring
import witness26
from small import classes, canon
here = os.path.dirname(os.path.abspath(__file__)); rng = random.Random(2026); caught = 0; total = 0
def attack(name, was_caught):
    global caught, total
    total += 1; caught += bool(was_caught)
    assert was_caught, "attack not caught: " + name

# 1
for t in (0, 1):
    attack("C5 parity t=%d" % t, not any(all(c[i] != c[(i + 1) % 5] for i in range(5)) and all(c.count(a) % 2 == t for a in range(3))
                                         for c in itertools.product(range(3), repeat=5)))
sq5 = {l: [x for x in range(5) if x != l] for l in range(5)}; N5, E5 = graph(sq5)
attack("n=5 brute force", not any(all(c[u] != c[w] for u, w in E5) for c in itertools.product(range(3), repeat=N5)))
# 2
n16 = 0; cls16 = set()
for w in classes(7):
    sq = proj_seqs(7, list(w)); N, E = graph(sq); tris, rest = triangle_partition(N, E)
    if len(tris) == 16:
        n16 += 1; cls16.add(canon(sq)); attack("even-leftover variant on an n=8 arrangement", three_colouring(N, E) is not None)
assert n16 > 0
# 3
def recount_rejects(D):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "word_n0.json"); json.dump(D, open(p, "w"))
        r = subprocess.run([sys.executable, os.path.join(here, "recount.py"), p], capture_output=True, text=True)
        return r.returncode != 0
D50 = json.load(open(os.path.join(here, "words", "word_n50.json")))
for _ in range(10):
    w = list(D50["word"])
    i = rng.randrange(len(w) - 2)
    while not (w[i] == w[i + 2] and abs(w[i] - w[i + 1]) == 1): i = (i + 1) % (len(w) - 2)
    w[i:i + 3] = [w[i + 1], w[i], w[i + 1]]           # braid move: a different simple arrangement
    attack("braid move", recount_rejects({"m": D50["m"], "word": w}))
for _ in range(5):
    w = list(D50["word"]); i = rng.randrange(len(w)); w[i] = 1 + (w[i] % (D50["m"] - 1))
    attack("changed letter", recount_rejects({"m": D50["m"], "word": w}))
attack("non-maximal 26-line arrangement", recount_rejects({"m": 25, "word": [r for k in range(24, 0, -1) for r in range(1, k + 1)]}))
# 4
for _ in range(5):
    Nm = [list(x) for x in witness26.NORMALS]; i = rng.randrange(25); j = rng.choice([0, 2])
    Nm[i][j] += rng.choice([-1, 1]) * rng.randrange(2000, 20000)
    Nm = [tuple(x) for x in Nm]
    try:
        sq = witness26.seqs_affine(Nm); N, E = graph(sq); tris, rest = triangle_partition(N, E)
        attack("perturbed witness", len(tris) != 215 or len(rest) != 5)
    except AssertionError:
        attack("perturbed witness (not simple or not 4-regular)", True)
# 5
progs = sorted(f for f in os.listdir(here) if f.endswith(".py"))
for f in progs:
    r = subprocess.run([sys.executable, "-O", os.path.join(here, f)], capture_output=True, text=True)
    attack("-O " + f, r.returncode != 0 and "Verification requires assertions" in (r.stdout + r.stderr))
print("STRESS OK: %d of %d attacks caught (Lemma 2 exhaustive on C5 and n=5; the even-leftover variant refuted on %d "
      "wiring words (%d projective class) of 8 pseudolines with 16 triangles; 16 corrupted certificates and 5 perturbed witnesses rejected; "
      "%d programs refuse -O)" % (caught, total, n16, len(cls16), len(progs)))
