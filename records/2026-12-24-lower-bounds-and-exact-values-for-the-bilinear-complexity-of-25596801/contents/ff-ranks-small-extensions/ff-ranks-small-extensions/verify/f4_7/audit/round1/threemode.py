if not __debug__:
    raise SystemExit("Verification requires assertions: do not run with python -O")
# [package copy] Edited: optional env F47_CLASSES (default "0 1") restricts which classes are processed
# (quick.sh uses "0"). Reads mine_X{c}.txt and paut_semi_M_{c}.json from the current directory.
# Independent auditor 3-mode reduction: from the auditor's own 2-mode MI sets X_c (c=0,1),
# compute all valid (s2, s3) with s2, s3, s2^{-1} s3 in X_c, reduce modulo the gauge group
# (g,h,k) in PAut_semi^3 : (s2,s3) -> (g s2 h, g s3 k), and write sieve inputs for
# every orbit representative x Frobenius choices (f2,f3), plus random extra pairs (gauge check).
import json, sys, random, os
FROB = [0, 1, 3, 2]
N = 15
def comp(a, b): return tuple(a[b[j]] for j in range(N))   # (a o b)(j) = a(b(j))
def inv(a):
    r = [0]*N
    for j in range(N): r[a[j]] = j
    return tuple(r)
def apply(sig, G, frob):
    out = [[0]*N for _ in G]
    for r in range(len(G)):
        for j in range(N):
            x = G[r][j]; out[r][sig[j]] = FROB[x] if frob else x
    return out
classes = json.load(open(sys.argv[1]))['classes']
outdir = sys.argv[2]; os.makedirs(outdir, exist_ok=True)
random.seed(7)
summary = []
for c in tuple(int(x) for x in os.environ.get('F47_CLASSES', '0 1').split()):
    X = [tuple(map(int, l.split())) for l in open(f'mine_X{c}.txt') if l.strip()]
    Xs = set(X)
    V = [(a, b) for a in X for b in X if comp(inv(a), b) in Xs]
    A = [tuple(p) for p in json.load(open(f"paut_semi_{classes[c]['name']}.json"))]
    seen = set(); reps = []
    for v in V:
        if v in seen: continue
        reps.append(v); stack = [v]; seen.add(v)
        while stack:
            s2, s3 = stack.pop()
            for g in A:
                for w in ((comp(g, s2), comp(g, s3)), (comp(s2, g), s3), (s2, comp(s3, g))):
                    if w not in seen: seen.add(w); stack.append(w)
    assert seen == set(V), "orbit closure left V (X not invariant?)"
    line = f"class M_{c}: |X|={len(X)} valid 3-mode pairs={len(V)} gauge orbits={len(reps)}"
    print(line); summary.append(line)
    G = classes[c]['G']
    extra = random.sample(V, min(20, len(V)))
    for tag, lst in (('rep', reps), ('rnd', extra)):
        for i, (s2, s3) in enumerate(lst):
            for f2 in (0, 1):
                for f3 in (0, 1):
                    with open(f'{outdir}/M{c}_{tag}{i:03d}_f{f2}{f3}.txt', 'w') as f:
                        f.write('15 7 6 6\n')
                        for M in (G, apply(s2, G, f2), apply(s3, G, f3)):
                            for row in M: f.write(' '.join(map(str, row)) + '\n')
