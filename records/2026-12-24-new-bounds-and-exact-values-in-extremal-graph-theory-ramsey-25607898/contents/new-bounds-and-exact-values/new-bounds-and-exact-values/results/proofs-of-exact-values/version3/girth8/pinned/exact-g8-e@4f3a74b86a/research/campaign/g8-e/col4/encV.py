#!/usr/bin/env python3
"""encU's CNF (unchanged file) plus the clauses of Lemma D7 in PROOF5.md, for cells with mark = 1 and all H-degrees >= 3: the root r is a size-4 line of LARGEST score.  Used by runV.py only."""
import confU, encU, enc4
def build(M, Y, E, T5, c, units=None, hi=5):
    S, r, rd = c; B = confU.fan(S, r) + sum(2 * (d - 3) for d in rd); assert min(rd) >= 3 and B <= M - 20; real = enc4.build
    def wrap(R, y, ty, sb, un, lab, hook, keep, counts):
        _, ball, out, _ = encU.place(S, Y, r, rd); ix = {l: i for i, l in enumerate(out)}; big = [(g, L) for g, L in enc4.Ball(M, ty).lines if len(L) == 3]; assert len(big) == len(ball)
        def h(rest, NL, X, _S, P, ge, cl, new, card):
            hook(rest, NL, X, _S, P, ge, cl, new, card)
            for v in rest: cl.append([ge[v, 3]])                               # no row of degree 2 in H (D0)
            def atmost(L, k):
                if k < 0: cl.append([])
                elif k == 0: cl.extend([-z] for z in L)
                elif k < len(L): card('atmost', L, k)
            for l, (g, L) in zip(ball, big):                                   # excess of a ball line: its root point's is known
                atmost([ge[v, k] for v in L for k in range(4, hi + 1)], (B - confU.fan(S, l)) // 2 - (ty[g][0] - 3))
            for l in out:
                Z = []
                for v in rest:
                    for k in range(4, hi + 1): z = new(); Z.append(z); cl.append([-X[ix[l], v], -ge[v, k], z])
                atmost(Z, (B - confU.fan(S, l)) // 2)
        return real(R, y, ty, sb, un, lab, h, keep, counts)
    enc4.build = wrap
    try: return encU.build(M, Y, E, T5, c, units=units, hi=hi)
    finally: enc4.build = real
