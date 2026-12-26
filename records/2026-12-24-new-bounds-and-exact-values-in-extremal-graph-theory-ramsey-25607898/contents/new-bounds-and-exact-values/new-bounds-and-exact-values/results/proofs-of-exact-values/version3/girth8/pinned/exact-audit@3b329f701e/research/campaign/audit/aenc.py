#!/usr/bin/env python3
"""Audit encoder, written from the definition without reading the project's encoders.

CNF(fam,m,n,E): there is an m x n 0/1 matrix with exactly E ones whose bipartite graph (rows,columns)
has no C4,C6 (fam g8) or no C4,C6,C8 (fam g10).  See SOUNDNESS.md for the proofs.

Cycle encoding: over the "row graph".  c[a,b] is implied by rows a,b having a common column.
  C4 : for each row pair, sequential at-most-one over the common columns (prefix variables t).
  C6 : a,b in column j and row d meets both a and b  => d in column j.
  C8 : a,b have two common neighbours d,e in the row graph => c[a,b].
Cardinality: bounded totalizer (unary merge tree), once over rows and once over columns; every node that
  covers k full rows is truncated to [E-U(m-k,n), U(k,n)] (likewise columns) for a table U of proved bounds.
Symmetry: row 0 has maximum row degree; rows 1.. lex non-increasing; columns lex non-increasing;
  columns meeting row 0 have non-increasing degree.
"""
import sys, itertools

class CNF:
    def __init__(s): s.nv=0; s.cl=[]
    def new(s): s.nv+=1; return s.nv
    def add(s,*c): s.cl.append(c)
    def text(s):
        out=["p cnf %d %d"%(s.nv,len(s.cl))]
        out+=[" ".join(map(str,c))+" 0" for c in s.cl]
        return "\n".join(out)+"\n"

class Node:
    """unary counter: lit(k) means count>=k; True for k<=lo, False for k>hi."""
    def __init__(s,lo,hi,v): s.lo,s.hi,s.v=lo,hi,v
    def ge(s,k):
        if k<=s.lo: return True
        if k>s.hi: return False
        return s.v[k-s.lo-1]

def clause(F,lits):
    out=[]
    for l,sign in lits:      # sign=+1 literal, -1 negated
        if l is True or l is False:
            if (l is True)==(sign>0): return
            continue
        out.append(l*sign)
    F.add(*out)

def merge(F,a,b,lo,hi):
    lo=max(lo,a.lo+b.lo); hi=min(hi,a.hi+b.hi)
    if lo>hi: F.add(); hi=lo     # empty clause: bounds are contradictory
    o=Node(lo,hi,[F.new() for _ in range(hi-lo)])
    for k in range(1,hi-lo): F.add(-o.v[k],o.v[k-1])
    for i in range(a.lo,a.hi+1):
        for j in range(b.lo,b.hi+1):
            # a>=i & b>=j -> o>=i+j ;   a<=i & b<=j -> o<=i+j
            clause(F,[(a.ge(i),-1),(b.ge(j),-1),(o.ge(i+j),1)])
            clause(F,[(a.ge(i+1),1),(b.ge(j+1),1),(o.ge(i+j+1),-1)])
    return o

def count_bits(F,bits,lo,hi):
    """balanced totalizer on literals, root truncated to [lo,hi]"""
    if len(bits)==1:
        nd=Node(0,1,[bits[0]])
        if lo>=1: F.add(bits[0])
        if hi<=0: F.add(-bits[0])
        return nd
    h=len(bits)//2
    N=len(bits)
    a=count_bits(F,bits[:h],max(0,lo-(N-h)),min(h,hi)); b=count_bits(F,bits[h:],max(0,lo-h),min(N-h,hi))
    return merge(F,a,b,lo,hi)

def lines_total(F,lines,E,lohi):
    """lines: list of literal lists; lohi(k) = proved range for the number of ones in any k lines."""
    leaves=[count_bits(F,l,*lohi(1)) for l in lines]
    def rec(ls):
        if len(ls)==1: return ls[0]
        h=len(ls)//2
        a=rec(ls[:h]); b=rec(ls[h:])
        return merge(F,a,b,*(lohi(len(ls)) if len(ls)<len(lines) else (E,E)))
    rec(leaves)
    return leaves

def lex_ge(F,u,v):
    """u >= v lexicographically (first position most significant)"""
    e=None
    for i,(x,y) in enumerate(zip(u,v)):
        if e is None: F.add(x,-y)
        else: F.add(-e,x,-y)
        if i==len(u)-1: break
        ne=F.new()
        pre=() if e is None else (-e,)
        F.add(*pre,x,y,ne); F.add(*pre,-x,-y,ne)
        e=ne

def cycles(F,X,g10):
    m=len(X); n=len(X[0]); c={}
    for a in range(m):
        for b in range(a+1,m):
            t=None
            for j in range(n):
                w=(-X[a][j],-X[b][j])
                if t is not None: F.add(*w,-t)
                nt=F.new(); F.add(*w,nt)
                if t is not None: F.add(-t,nt)
                t=nt
            c[a,b]=c[b,a]=t
    for a in range(m):
        for b in range(a+1,m):
            for d in range(m):
                if d in (a,b): continue
                for j in range(n): F.add(-X[a][j],-X[b][j],-c[a,d],-c[b,d],X[d][j])
    if g10:
        for a in range(m):
            for b in range(a+1,m):
                o=[d for d in range(m) if d not in (a,b)]
                for d,e in itertools.combinations(o,2): F.add(-c[a,d],-c[b,d],-c[a,e],-c[b,e],c[a,b])

def cycles_paths(F,X,g10):
    """Second, different cycle encoding: count paths of length 3 and 4 instead of using row-graph triangles/squares.
    C4: direct 4-literal clauses.
    s[r,a]   <= a common column (rows r,a at distance 2).
    y[r,c,a] <= r not adjacent c, s[r,a], x[a][c]          (path r-*-a-c of length 3)
    C6: for r,c non-adjacent, at most one a with y[r,c,a]   (sequential counter; its last prefix is q[r,c])
    C8: for rows r,t with no common column, at most one column c with q[r,c] & x[t][c]   (paths r-*-*-c-t of length 4)."""
    m=len(X); n=len(X[0]); s={}; q={}
    for a,b in itertools.combinations(range(m),2):
        for c,d in itertools.combinations(range(n),2): F.add(-X[a][c],-X[b][c],-X[a][d],-X[b][d])
        v=s[a,b]=s[b,a]=F.new()
        for c in range(n): F.add(-X[a][c],-X[b][c],v)
    for r in range(m):
        for c in range(n):
            t=None
            for a in range(m):
                if a==r: continue
                y=F.new(); F.add(X[r][c],-s[r,a],-X[a][c],y)
                nt=F.new(); F.add(-y,nt)
                if t is not None: F.add(-y,-t); F.add(-t,nt)
                t=nt
            q[r,c]=t
    if g10:
        for r in range(m):
            for t in range(m):
                if r==t: continue
                for c,d in itertools.combinations(range(n),2):
                    F.add(-q[r,c],-X[t][c],-q[r,d],-X[t][d],s[r,t])

def degsum(F,edges,nodes,need):
    """edges present => sum of the degree counters `nodes` >= need"""
    pre=[-e for e in edges]
    def rec(i,rest,lits):
        # lits: disjuncts "deg_i >= k_i+1"; under their negation deg_i<=k_i
        nd=nodes[i]
        if i==len(nodes)-1:
            l=nd.ge(rest)
            if l is not True: F.add(*pre,*lits,*([] if l is False else [l]))
            return
        minrest=sum(x.lo for x in nodes[i+1:])
        for k in range(nd.lo,nd.hi+1):
            if rest-k<=minrest: break
            l=nd.ge(k+1); rec(i+1,rest-k,lits+([] if l is False else [l]))
    if sum(x.lo for x in nodes)<need: rec(0,need,[])

def local_bounds(F,X,rows,cols,m,n,E,U):
    """Deletion lemma: for a set S of a rows and b columns, (sum of degrees in S) - e(S) >= E-U(m-a,n-b)."""
    R=range(m); C=range(n)
    q=E-U(m-1,n-1)
    for r in R:
        for c in C: degsum(F,[X[r][c]],[rows[r],cols[c]],q+1); degsum(F,[],[rows[r],cols[c]],q)
    for r,s in itertools.combinations(R,2): degsum(F,[],[rows[r],rows[s]],E-U(m-2,n))
    for c,d in itertools.combinations(C,2): degsum(F,[],[cols[c],cols[d]],E-U(m,n-2))
    if m<3 or n<3: return
    q=E-U(m-2,n-1)+2
    for r,s in itertools.combinations(R,2):
        for c in C: degsum(F,[X[r][c],X[s][c]],[rows[r],rows[s],cols[c]],q)
    q=E-U(m-1,n-2)+2
    for c,d in itertools.combinations(C,2):
        for r in R: degsum(F,[X[r][c],X[r][d]],[cols[c],cols[d],rows[r]],q)
    q=E-U(m-2,n-2)+3
    for r,s in itertools.permutations(R,2):
        for c,d in itertools.combinations(C,2):
            degsum(F,[X[r][c],X[s][c],X[r][d]],[rows[r],cols[c],rows[s],cols[d]],q)
            degsum(F,[X[r][d],X[s][d],X[r][c]],[rows[r],cols[d],rows[s],cols[c]],q)

def star_bounds(F,X,rows,cols,m,n,E,U,kmax=4):
    """Deletion lemma for a star: row r with k of its columns, k=3..kmax (and the same with sides exchanged).
    sum of the k+1 degrees - k >= E-U(m-1,n-k).  Encoded with leaf-weight literals:
    if r has degree <= d then the k chosen leaves together have degree >= need-d; written out only for leaves of
    the smallest possible total, i.e. clause: not all k leaves <= l when k*l+d < need."""
    for A,rr,cc,W in ((X,rows,cols,lambda k:U(m-1,n-k)),([list(t) for t in zip(*X)],cols,rows,lambda k:U(m-k,n-1))):
        for r in range(len(A)):
            for l in range(max(c.lo for c in cc),max(c.lo for c in cc)+2):
                # low[c]: c adjacent to r and deg c <= l
                low=[]
                for c in range(len(cc)):
                    v=F.new(); g=cc[c].ge(l+1)
                    if g is not True: F.add(*((-A[r][c],v) if g is False else (-A[r][c],g,v)))
                    low.append(v)
                cnt=None
                for d in range(rr[r].lo,rr[r].hi+1):
                    for k in range(3,min(kmax,d,len(cc)-1)+1):
                        if k*l+d-k>=E-W(k): continue
                        # deg r<=d forbids k low leaves
                        if cnt is None: cnt=count_bits(F,low,0,len(low))
                        g=rr[r].ge(d+1); h=cnt.ge(k)
                        clause(F,[(g,1),(h,-1)])
                        break

def encode(fam,m,n,E,U,dual=False,sym=True,cyc='rowgraph',stars=0):
    """U(k,l): proved upper bound on ex_fam(k,l), for (k,l)<(m,n) only."""
    F=CNF(); X=[[F.new() for _ in range(n)] for _ in range(m)]
    T=[list(r) for r in zip(*X)]
    (cycles if cyc=='rowgraph' else cycles_paths)(F,X,fam=='g10')
    if dual: cycles(F,T,fam=='g10')
    def R(k): return (max(0,E-U(m-k,n)), min(E,U(k,n)))
    def C(k): return (max(0,E-U(m,n-k)), min(E,U(m,k)))
    rows=lines_total(F,X,E,R); cols=lines_total(F,T,E,C)
    local_bounds(F,X,rows,cols,m,n,E,U)
    if stars: star_bounds(F,X,rows,cols,m,n,E,U,stars)
    if sym:
        for r in range(1,m):
            for k in range(rows[r].lo+1,rows[r].hi+1): F.add(-rows[r].ge(k),rows[0].ge(k))
        for r in range(1,m-1): lex_ge(F,X[r],X[r+1])
        for j in range(n-1): lex_ge(F,T[j],T[j+1])
        for j in range(n-1):
            for k in range(cols[j].lo+1,cols[j].hi+1): F.add(-X[0][j+1],-cols[j+1].ge(k),cols[j].ge(k))
    F.rows,F.cols=rows,cols
    return F,X

def cube_list(m,n,E,U):
    """Complete case split for encode(...): ('low',D0): row 0 has degree < D0=ceil(E/m) (impossible for a maximum row, refuted by
    the solver); else (D,d_0>=...>=d_{D-1}): degree of row 0 and of its D columns, over the full ranges the proved bounds allow."""
    lo,hi=max(0,E-U(m-1,n)),min(E,U(1,n),n); cl,ch=max(0,E-U(m,n-1)),min(E,U(m,1),m); D0=-(-E//m)
    out=[('low',D0)] if D0>lo else []
    for D in range(max(lo,D0),hi+1):
        # rows 0 plus the disjoint second neighbourhoods: sum(d_i-1)<=m-1 (C4-freeness)
        def rec(seq,room):
            if len(seq)==D: out.append((D,)+seq); return
            for d in range(min(ch,seq[-1] if seq else ch,room+1),max(cl,1)-1,-1): rec(seq+(d,),room-(d-1))
        rec((),m-1)
    return out

def apply_cube(F,X,cube):
    m=len(X); n=len(X[0])
    if cube[0]=='low':
        g=F.rows[0].ge(cube[1])
        if g is True: F.add()
        elif g is not False: F.add(-g)
        return
    D=cube[0]
    for j in range(n): F.add(X[0][j] if j<D else -X[0][j])     # columns are lex sorted with row 0 first
    r=1
    for j,d in enumerate(cube[1:]):
        for k,s in ((d,1),(d+1,-1)):
            g=F.cols[j].ge(k)
            if g is True or g is False: assert (g is True)==(s>0)
            else: F.add(s*g)
        # rows 1.. are lex sorted and each meets at most one of these columns: blocks are consecutive
        for i in range(1,m): F.add(X[i][j] if r<=i<r+d-1 else -X[i][j])
        r+=d-1

def root_choice(F,X,cube):
    """Row 0 may be chosen, among the rows of maximum degree D, with lexicographically largest non-increasing degree sequence of its
    columns.  Then in cube (D,d_0>=...>=d_{D-1}) every row of degree D has (i) no column of degree > d_0 and (ii) at most
    mult(d_0) columns of degree d_0 (clauses written for mult<=2 only)."""
    if cube[0]=='low' or len(cube)<2: return
    D,seq=cube[0],cube[1:]; d0=seq[0]; k=seq.count(d0); n=len(X[0])
    for r in range(1,len(X)):
        g=F.rows[r].ge(D)
        for j in range(n): clause(F,[(X[r][j],-1),(g,-1),(F.cols[j].ge(d0+1),-1)])
        if k<=2 and k<D:
            for J in itertools.combinations(range(n),k+1):
                clause(F,[(g,-1)]+[(X[r][j],-1) for j in J]+[(F.cols[j].ge(d0),-1) for j in J])

def counting_feasible(m,n,E,U,cube):
    """False only if the degree-sequence cube is impossible by the counting lemma of SOUNDNESS.md item 8 (no solver involved)."""
    if cube[0]=='low' or len(cube)<2: return True
    D,seq=cube[0],cube[1:]; d0=seq[0]; k=seq.count(d0); cl=max(0,E-U(m,n-1))
    for a in range(max(1,E-(D-1)*m),m+1):                      # a rows of degree D, the others <= D-1
        for c in range(n+1):                                   # c columns of degree > d0; they avoid the a rows
            smax=U(m-a,c) if c and a<m else 0
            if (d0+1)*c>smax: continue
            for b0 in range(n-c+1):                            # b0 columns of degree exactly d0, bl of smaller degree
                bl=n-c-b0
                lo,hi=max(cl*bl,a*(D-k)),(d0-1)*bl             # edges at the bl columns
                if lo>hi or a*D>hi+d0*b0: continue
                if lo+d0*b0+(d0+1)*c<=E<=hi+d0*b0+smax: return True
    return False

def canonical(M):
    """bring a 0/1 matrix into the form the symmetry constraints ask for (constructive form of the proof)"""
    M=[list(r) for r in M]; m=len(M); n=len(M[0])
    cd=[sum(c) for c in zip(*M)]
    i=max(range(m),key=lambda r:(sum(M[r]),sorted((cd[j] for j in range(n) if M[r][j]),reverse=True))); M[0],M[i]=M[i],M[0]
    order=sorted(range(n),key=lambda j:(-M[0][j],-sum(M[r][j] for r in range(m)) if M[0][j] else 0))
    M=[[r[j] for j in order] for r in M]; D=sum(M[0])
    while True:
        old=M
        M=[M[0]]+sorted(M[1:],reverse=True)
        T=[list(c) for c in zip(*M)]
        T=T[:D]+sorted(T[D:],reverse=True)
        M=[list(r) for r in zip(*T)]
        if M==old: return M
