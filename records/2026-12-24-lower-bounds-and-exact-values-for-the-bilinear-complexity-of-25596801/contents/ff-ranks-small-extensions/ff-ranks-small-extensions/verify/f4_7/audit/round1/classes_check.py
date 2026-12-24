# Independent auditor check of the 4 claimed [15,7,7]_4 class representatives:
# min distance, dual distance, |S6(dual)|, |PAut_mon|, |PAut_semi|, and mass formula.
import json, itertools, sys
MUL = [[0]*4 for _ in range(4)]
LG = {1:0, 2:1, 3:2}; EX = [1, 2, 3]
for a in range(1, 4):
    for b in range(1, 4):
        MUL[a][b] = EX[(LG[a]+LG[b]) % 3]
INV = {1:1, 2:3, 3:2}
FROB = [0, 1, 3, 2]
N = 15

def span(rows):
    words = [tuple([0]*N)]
    for r in rows:
        new = []
        for w in words:
            for a in range(1, 4):
                new.append(tuple(w[i] ^ MUL[a][r[i]] for i in range(N)))
        words += new
    return words

def rref(M, ncols):
    M = [list(r) for r in M]; piv = []; r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c]), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        iv = INV[M[r][c]]; M[r] = [MUL[iv][x] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [M[i][j] ^ MUL[f][M[r][j]] for j in range(ncols)]
        piv.append(c); r += 1
    return M[:r], piv

def nullspace(M, ncols):
    R, piv = rref(M, ncols)
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for f in free:
        v = [0]*ncols; v[f] = 1
        for i, c in enumerate(piv):
            v[c] = R[i][f]  # char 2: -x = x
        basis.append(v)
    return basis

def supp(w): return frozenset(i for i in range(N) if w[i])

def analyze(G, name):
    C = span(G)
    H = nullspace(G, N)
    D = span(H)
    wd = {};
    for w in C:
        k = sum(1 for x in w if x); wd[k] = wd.get(k, 0)+1
    dd = {}
    for w in D:
        k = sum(1 for x in w if x); dd[k] = dd.get(k, 0)+1
    S7 = {supp(w) for w in C if len(supp(w)) == 7}
    S8 = {supp(w) for w in C if len(supp(w)) == 8}
    S6d = {supp(w) for w in D if len(supp(w)) == 6}
    # permutation automorphisms of the set systems (S7,S8,S6d)
    fam = [(S7, 7), (S8, 8), (S6d, 6)]
    allsets = [(s, k) for (F, k) in fam for s in F]
    famsets = [F for F, _ in fam]
    autos = []
    masks = [[sum(1<<i for i in S) for S in F] for F in famsets]
    subs = []
    for ms in masks:
        sb = set()
        for m in ms:
            sub = m
            while True:
                sb.add(sub)
                if sub == 0: break
                sub = (sub-1) & m
        subs.append(sb)
    full = [set(ms) for ms in masks]
    img = [-1]*N
    def rec(i, used):
        if i == N:
            autos.append(tuple(img)); return
        for j in range(N):
            if used >> j & 1: continue
            img[i] = j
            ok = True
            for fi in range(3):
                for m in masks[fi]:
                    if m >> i & 1:
                        part = m & ((1 << (i+1)) - 1)
                        t = 0
                        for x in range(i+1):
                            if part >> x & 1: t |= 1 << img[x]
                        if (t not in subs[fi]) if part != m else (t not in full[fi]):
                            ok = False; break
                if not ok: break
            if ok: rec(i+1, used | (1 << j))
        img[i] = -1
    rec(0, 0)
    # monomial / semilinear check for each permutation
    Hrows = H
    def is_monomial(perm, frob):
        # sigma(C): coordinate i -> perm[i]; new_col[perm[i]] = old_col[i]
        Gs = [[0]*N for _ in range(7)]
        for r in range(7):
            for i in range(N):
                x = G[r][i]
                Gs[r][perm[i]] = FROB[x] if frob else x
        # unknown d (15): for each row g, each parity row h: sum_j h_j d_j g_j = 0
        eqs = []
        for g in Gs:
            for h in Hrows:
                eqs.append([MUL[h[j]][g[j]] for j in range(N)])
        ns = nullspace(eqs, N)
        sols = span_small(ns)
        return any(all(v) for v in sols)
    def span_small(basis):
        vs = [[0]*N]
        for b in basis:
            vs = vs + [[v[i] ^ MUL[a][b[i]] for i in range(N)] for v in vs for a in range(1, 4)]
        return vs
    mon = sum(1 for p in autos if is_monomial(p, False))
    semi_list = [p for p in autos if is_monomial(p, False) or is_monomial(p, True)]
    semi = len(semi_list)
    json.dump(semi_list, open('paut_semi_'+name+'.json','w'))
    # diagonal automorphisms dimension (identity perm)
    ident = tuple(range(N))
    eqs = []
    for g in G:
        for h in Hrows:
            eqs.append([MUL[h[j]][g[j]] for j in range(N)])
    diag_null = len(nullspace(eqs, N))
    mass = 720*576*len(S6d)
    print(f"{name}: d={min(k for k in wd if k)} dual_d={min(k for k in dd if k)} "
          f"A7={wd.get(7)} B6={dd.get(6)} |S7|={len(S7)} |S8|={len(S8)} |S6d|={len(S6d)} "
          f"|Aut(S7,S8,S6d)|={len(autos)} |PAut_mon|={mon} |PAut_semi|={semi} diag_nullity={diag_null} "
          f"mass=720*576*|S6d|/|PAut_mon|={mass//mon if mass % mon == 0 else mass/mon}")
    sys.stdout.flush()
    return mass // mon, wd

d = json.load(open(sys.argv[1]))
tot = 0
for c in d['classes']:
    m, wd = analyze(c['G'], c['name'])
    tot += m
print("TOTAL predicted normalized matrices:", tot, "(auditor's independent enumeration: 18040320)")
