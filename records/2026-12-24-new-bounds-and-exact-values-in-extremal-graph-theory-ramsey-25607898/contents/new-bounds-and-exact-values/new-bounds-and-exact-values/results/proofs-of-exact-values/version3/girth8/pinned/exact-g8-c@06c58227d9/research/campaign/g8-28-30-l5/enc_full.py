#!/usr/bin/env python3
"""CNF of one vector (splitlp.vectors) of a row root type; all degrees are then fixed.  Two encodings of the same statement; either refutation is enough.
mode 'p': ../g8-hard2/encode_block.py with points = columns and blocks = rows (its S7 and C6 active), plus the deletion cuts below.
mode 'l': mode 'p' plus the live-type constraint (SPLIT.md, S5).
mode 'r': rooted_full.py.
Deletion cuts of mode 'p' (all from req[a][b] = 101 - ex(28-a,30-b) <= number of ones meeting any a rows and b columns; checked by cuts_ok):
  a degree-3 column has at most one degree-3 row (2 rows, 1 column);  a degree-3 row has a degree-4 column (1 row, 3 columns);
  a degree-4 row has at most two degree-3 columns that also lie on a degree-3 row (4 rows, 3 columns)."""
import importlib.util, itertools, os
from pysat.card import CardEnc, EncType
import bounds, rooted_full
from collections import Counter
from splitlp import R, C, M, N, E, V, NAME
HERE = os.path.dirname(os.path.abspath(__file__))
_s = importlib.util.spec_from_file_location('encode_block', HERE + '/../g8-hard2/encode_block.py'); eb = importlib.util.module_from_spec(_s); _s.loader.exec_module(eb)
REQ = bounds.table(M, N, E)


def cuts_ok():
    """ones met by a tree of a rows and b columns = degree sum - (a + b - 1)"""
    return 3 * 3 - 2 < REQ[2][1] and 4 * 3 - 3 < REQ[1][3] and 6 * 3 + 4 - 6 < REQ[4][3]


def block_instance(ty, vec, f):
    D = len(ty); far = N - D - sum(d - 1 for _, t in ty for d in t); q = []
    for (k, t), p in zip(ty, vec):
        r = sorted(((d, tuple([4] * c + [3] * (d - 1 - c))) for d, c in p), reverse=True); q.append((tuple(d for d, _ in r), tuple(v for _, v in r)))
    q.sort(reverse=True)
    return N, tuple(sorted(R, reverse=True)), D, tuple(t for t, _ in q), tuple(x for _, v in q for w in v for x in w) + tuple([4] * f + [3] * (far - f))


def mode_p(ty, vec, f):
    m, D, k, types, cube = block_instance(ty, vec, f)
    top, cl, x = eb.build(m, D, k, types, {0: 3, 3: 3, 4: 3}, cube, ((99,),))
    left = sorted(D, reverse=True); left.remove(k); size = [k] + [s for t in types for s in t]
    for s in size[1:]: left.remove(s)
    size += left; dg = [len(t) + 1 for t in types] + list(cube); assert cuts_ok(); y = {}
    for p in range(m):
        if dg[p] == 3:
            l = [x[p][j] for j in range(len(D)) if size[j] == 3]; cl += [[-a, -b] for a, b in itertools.combinations(l, 2)]
            top += 1; y[p] = top; cl += [[-a, top] for a in l]                 # y[p] is true if p lies on a row of degree 3
    for j in range(len(D)):
        if size[j] == 3: cl.append([x[p][j] for p in range(m) if dg[p] == 4])
        else:
            l = []
            for p in y: top += 1; cl.append([-x[p][j], -y[p], top]); l.append(top)
            if len(l) > 2: e = CardEnc.atmost(lits=l, bound=2, top_id=top, encoding=EncType.seqcounter); cl += e.clauses; top = max(top, e.nv)
    return top, cl


def mode_r(ty, vec, f):
    D = len(ty); o = []
    for (k, t), p in zip(ty, vec):
        assert tuple(d for d, _ in p) == tuple(t)
        for d, c in p: o += [4] * c + [3] * (d - 1 - c)
    o += [4] * f + [3] * (N - D - len(o) - f)
    return rooted_full.build(R, C, D, ty, REQ, blk=True, cd={D + i: v for i, v in enumerate(o)})


def mode_l(ty,vec,f,zero):
    """mode p, plus: the root type of every row and every column is a type of splitlp.V that is not in `zero` (types already proved absent)."""
    top,cl=mode_p(ty,vec,f); m,D,k,types,cube=block_instance(ty,vec,f); n=len(D)
    X=lambda p,j:p*n+j+1            # encode_block numbers x first, row-major
    left=sorted(D,reverse=True); left.remove(k); size=[k]+[s for t in types for s in t]
    for s in size[1:]: left.remove(s)
    size+=left; dg=[len(t)+1 for t in types]+list(cube)
    def new():
        nonlocal top; top+=1; return top
    def counter(L,cap):
        """o[q] <-> at least q+1 of L true (q<cap)"""
        prev=None
        for l in L:
            cur=[]
            for q in range(cap):
                s=new(); cur.append(s); a=prev[q] if prev else None; b=(True if q==0 else prev[q-1] if prev else None)
                if a: cl.append([-a,s])
                if b is True: cl.append([-l,s]); cl.append([-s,l]+([a] if a else []))
                elif b: cl.append([-l,-b,s]); cl.append([-s,l]+([a] if a else [])); cl.append([-s,b]+([a] if a else []))
                else: cl.append([-s]+([a] if a else []))
            prev=cur
        return prev
    rows3=[j for j in range(n) if size[j]==3]; pts4=[p for p in range(m) if dg[p]==4]
    c3={p:counter([X(p,j) for j in rows3],dg[p]) for p in range(m)}      # number of degree-3 rows on column p
    c4={j:counter([X(p,j) for p in pts4],size[j]) for j in range(n)}      # number of degree-4 columns on row j
    ex=lambda c,q:[l for l in ([c[q-1]] if q>0 else [])+([-c[q]] if q<len(c) else [])]
    def side(V1,deg,cnt,other,odeg,ocnt,XX,s):
        # vertex v of degree d; other vertex u with category (odeg u, number a of its neighbours of 'special' degree)
        cats=sorted({(odeg[u],a) for u in other for a in range(odeg[u]+1)}); C1={}
        for u in other:
            for a in range(odeg[u]+1):
                q=new(); C1[u,a]=q; e=ex(ocnt[u],a); cl.extend([-q,l] for l in e); cl.append([q]+[-l for l in e])
        for v in V1:
            d=deg[v]; L={}
            for u in other:
                for a in range(odeg[u]+1):
                    w=new(); cl.extend([[-w,XX(v,u)],[-w,C1[u,a]],[w,-XX(v,u),-C1[u,a]]]); L.setdefault((odeg[u],a),[]).append(w)
            T=[]
            for i in NAME:
                if i in zero or V[i][0]!=s or V[i][1]!=d: continue
                # category of neighbour (k,t): number of special-degree vertices among t plus v itself; special = 3 seen from rows, 4 seen from columns
                sp=3 if s==0 else 4; T.append(Counter((k_,sum(x==sp for x in t)+(d==sp)) for k_,t in V[i][2]))
            cc={c:counter(L[c],min(d,len(L[c]))) for c in cats if c in L}; sel=[]
            for t in T:
                if any(c not in cc for c in t): continue
                z=new(); sel.append(z)
                for c in cc:
                    for l in ex(cc[c],t.get(c,0)) if t.get(c,0)<=len(cc[c]) else [None]:
                        cl.append([-z]+([l] if l else []))
            cl.append(sel)
    side(range(n),size,None,range(m),dg,c3,lambda j,p:X(p,j),0)
    side(range(m),dg,None,range(n),size,c4,lambda p,j:X(p,j),1)
    return top,cl
def text(ty, vec, f, mode, zero=()):
    nv, cl = mode_l(ty, vec, f, zero) if mode == 'l' else (mode_p if mode == 'p' else mode_r)(ty, vec, f)
    return 'p cnf %d %d\n' % (nv, len(cl)) + ''.join(' '.join(map(str, c)) + ' 0\n' for c in cl)
