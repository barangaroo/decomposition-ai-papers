#!/usr/bin/env python3
"""For each scheme classified 'F4^5 x F16' by gate_f4_partition_verifier.py, give an explicit
isotopy certificate that the 9-term residual block is isotopic to multiplication in F_16:

Residual T_S : F_256 x F_256 -> F_256 has left/right kernels K_L, K_R (each of F_2-codim 4)
and image span W_S (dim 4). Pick a0 notin K_L, b0 notin K_R. L(x)=T_S(x,b0), R(y)=T_S(a0,y)
are bijections F_256/K_L -> W_S and F_256/K_R -> W_S (nonsingularity). The Kaplansky/Albert
isotope  c1 o c2 := T_S(L^-1 c1, R^-1 c2)  on W_S (16 elements) is checked to be a commutative,
associative ring with identity and no zero divisors, i.e. the field F_16 (Wedderburn).
This certifies isotopy to F_16 directly (no appeal to semifield classification, which in
F_2-dimension 4 alone would NOT suffice: proper semifields of order 16 exist).
"""
import json, sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from gate_f4_partition_verifier import load, evalT

def check(path, residual):
    _, terms = load(path)
    blk = [terms[i] for i in residual]
    Us = [t[0] for t in blk]; Vs = [t[1] for t in blk]
    par = lambda z: bin(z).count("1") & 1
    sigL = lambda x: tuple(par(u & x) for u in Us)
    sigR = lambda y: tuple(par(v & y) for v in Vs)
    # coset representatives of F_256/K_L via signatures
    repL, repR = {}, {}
    for x in range(256):
        repL.setdefault(sigL(x), x)
        repR.setdefault(sigR(y := x), y)
    assert len(repL) == 16 and len(repR) == 16, (len(repL), len(repR))
    a0 = next(x for s, x in repL.items() if any(s))
    b0 = next(y for s, y in repR.items() if any(s))
    Lmap = {evalT(blk, x, b0): x for x in repL.values()}
    Rmap = {evalT(blk, a0, y): y for y in repR.values()}
    if len(Lmap) != 16 or len(Rmap) != 16:
        return False, "L or R not bijective"
    C = sorted(Lmap)
    assert sorted(Rmap) == C
    o = lambda c1, c2: evalT(blk, Lmap[c1], Rmap[c2])
    one = evalT(blk, a0, b0)
    tab = {(c1, c2): o(c1, c2) for c1 in C for c2 in C}
    if any(tab[(c1, c2)] not in Lmap for c1 in C for c2 in C):
        return False, "not closed"
    comm = all(tab[(a, b)] == tab[(b, a)] for a in C for b in C)
    assoc = all(tab[(tab[(a, b)], c)] == tab[(a, tab[(b, c)])] for a in C for b in C for c in C)
    ident = all(tab[(one, a)] == a == tab[(a, one)] for a in C)
    nzd = all(tab[(a, b)] != 0 for a in C for b in C if a and b)
    return comm and assoc and ident and nzd, dict(comm=comm, assoc=assoc, ident=ident, no_zero_div=nzd)

if __name__ == "__main__":
    n_ok = n = 0
    for line in open(sys.argv[1]):
        r = json.loads(line)
        if r.get("verdict") != "F4^5 x F16":
            continue
        n += 1
        ok_any = False
        for d in r["details"]:
            if d["residual"] and len(d["residual"]) == 9:
                ok, info = check(r["file"], d["residual"])
                if ok:
                    ok_any = True; break
        n_ok += ok_any
        print(json.dumps({"file": r["file"], "isotopic_to_F16": ok_any, "info": info}))
    print(json.dumps({"summary": {"F4^5xF16_schemes": n, "isotopy_to_F16_certified": n_ok}}))
