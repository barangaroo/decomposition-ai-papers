#!/usr/bin/env python3
"""Referee: re-derive the values cited by deps.csv from ex(19,25)<=58 and ex(20,25)<=60 (and (20,28)<=64).
del_: a graph with E edges has a column of degree <= E//n, so E - E//n <= ex(m,n-1).
count: columns all of degree >= 2 and Lemma 2 (exact minimum of sum w^2) leaves no profile."""
from ref_profiles import enum,msq
def del_(m,n,E,prev): return E-E//n>prev
def count(m,n,E,prev):
    assert E-prev>=2
    for p in enum(m,n,E):
        W=sum(c*k*(k-1) for k,c in p.items());Q=sum(c*k*(k-1)**2 for k,c in p.items());mm=msq(m,W,max(p))
        if mm is not None and m+W+mm-Q<=m*m: return False
    return True
print("---- deps")
print("(19,26)<=60 from (19,25)<=58 by deletion", del_(19,26,61,58))
print("(20,26)<=62 from (20,25)<=60 by deletion", del_(20,26,63,60))
print("(19,27)<=61 from (19,26)<=60 by Lemmas 1,2", count(19,27,62,60))
print("(20,27)<=63 from (20,26)<=62 by Lemmas 1,2", count(20,27,64,62))
print("(20,29)<=66 from (20,28)<=64 by deletion", del_(20,29,67,64))
