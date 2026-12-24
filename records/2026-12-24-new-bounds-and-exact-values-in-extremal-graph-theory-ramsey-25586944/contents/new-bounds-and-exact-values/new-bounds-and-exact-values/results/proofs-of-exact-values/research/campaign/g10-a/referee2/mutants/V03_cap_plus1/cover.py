#!/usr/bin/env python3
"""Cover CNFs.  cover_cnf says: `rows` slots each get one item (sorted by item index), every tally in `eqs` has its
exact total, the weight tally is <= cap, and the assignment is none of the listed multisets.  UNSAT = list complete.
  profile cover:       slots = columns, items = sizes 2..,  tally = size - 2, total E-2n
  distribution cover:  slots = rows, items = the allowed row types (Lemmas 2,4), tallies s, b_1, b_2,.., weight w (Lemma 3)
"""
from henc import Enc
def cover_cnf(rows,vals,totals,wts,cap,listed):
    """vals[i]: tuple of tallies of item i; listed: list of {item: count}"""
    E=Enc(); N=len(vals)
    if N==0:
        v=E.new(); E.add([v]); E.add([-v]); return E
    t=[[E.new() for _ in range(N)] for _ in range(rows)]
    for r in range(rows):
        E.add(t[r])
        for i in range(N):
            for j in range(i): E.add([-t[r][i],-t[r][j]])
    # sorted: h[r][i] = item index of slot r is >= i
    h=[]
    for r in range(rows):
        hr=[None]
        for i in range(1,N):
            v=E.new(); hr.append(v)
            for j in range(N): E.add([-t[r][j],v if j>=i else -v])
        h.append(hr)
    for r in range(rows-1):
        for i in range(1,N): E.add([-h[r][i],h[r+1][i]])
    def bits(val):
        """per-slot unary bits of val - min(val); returns bits and the total offset"""
        lo=min(val); out=[]
        for r in range(rows):
            for k in range(lo+1,max(val)+1):
                v=E.new(); out.append(v)
                for j in range(N): E.add([-t[r][j],v if val[j]>=k else -v])
        return out,lo*rows
    for q,tot in enumerate(totals):
        b,off=bits([v[q] for v in vals]); E.card(b,tot-off,'eq') if tot-off>=0 else E.add([])
    if wts is not None:
        b,off=bits(wts); E.card(b,cap-off+1,'le')
    for L in listed:
        seq=[i for i in sorted(L) for _ in range(L[i])]; assert len(seq)==rows
        E.add([-t[r][seq[r]] for r in range(rows)])
    return E
