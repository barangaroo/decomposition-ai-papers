"""Two-sided configuration LP (README section 6). A = Cell(m,n), B = Cell(n,m): the same graph read from its rows and from its columns.
A configuration is addressed as (side, index), side 0 = A, 1 = B."""
import numpy as np, highspy, scipy.sparse as sp
import local
from local import INF
class Joint:
    def __init__(s,A,B):
        assert (A.m,A.n,A.e)==(B.n,B.m,B.e); s.c=(A,B)
        s.ct=[{(k,tuple(sorted(map(int,r)))):(k,j) for k,g in c.g.items() for j,r in enumerate(g)} for c in s.c]
        s.tid=[{t[1]:i for i,t in enumerate(c.ty)} for c in s.c]
        s.pr=[[s.project(x,f) for f in s.c[x].cf] for x in(0,1)]
    def project(s,x,f):
        """root of side x with configuration f, seen as a column of the other side: its column type there (None if not on the list)"""
        c=s.c[x];o=1-x;r=[]
        for q in f[1]:
            t=s.tid[o].get(tuple(sorted(c.ty[u][0] for u in c.members(q))))
            if t is None: return None
            r.append(t)
        return s.ct[o].get((c.ty[f[0]][0],tuple(sorted(r))))
    def live(s,dead):
        L=[[i for i in range(len(s.c[x].cf)) if (x,i) not in dead and s.pr[x][i] is not None] for x in(0,1)]
        while True:
            N=[]
            for x in(0,1):
                c=s.c[x]; have={(c.cf[i][0],q) for i in L[x] for q in c.cf[i][1]}; img={s.pr[1-x][i] for i in L[1-x]}
                N.append((have,img))
            def ok(x,q,memo):
                if (x,q) not in memo:
                    have,img=N[x]; memo[x,q]= q in img and all((t,q) in have for t in set(s.c[x].members(q)))
                return memo[x,q]
            memo={}
            M=[[i for i in L[x] if ok(1-x,s.pr[x][i],memo) and all(ok(x,q,memo) for q in s.c[x].cf[i][1])] for x in(0,1)]
            if M==L: return L
            L=M
    def lp(s,L,cost):
        if not L[0] or not L[1]: return 'inf','no live configuration'
        rid={};R=[];C=[];V=[];r=4;c=0;order=[]
        def row(k):
            nonlocal r
            if k not in rid: rid[k]=r;r+=1
            return rid[k]
        for x in(0,1):
            A=s.c[x]
            for i in L[x]:
                t,ch,_=A.cf[i];order.append((x,i))
                R+=[2*x,2*x+1];C+=[c,c];V+=[1,A.ty[t][0]]
                for q in ch: R.append(row((x,t,q)));C.append(c);V.append(1)
                q=s.pr[x][i];g=s.c[1-x].members(q)
                for u in set(g): R.append(row((1-x,u,q)));C.append(c);V.append(-g.count(u))
                c+=1
        A=s.c[0];b=np.zeros(r);b[:4]=A.m,A.e,A.n,A.e
        M=sp.csc_matrix((np.array(V,float),(R,C)),shape=(r,c))
        def solve(M,cost):
            k=M.shape[1];P=highspy.HighsLp();P.num_col_=k;P.num_row_=r;P.col_cost_=np.array(cost,float);P.col_lower_=np.zeros(k);P.col_upper_=np.full(k,INF)
            P.row_lower_=b;P.row_upper_=b;P.a_matrix_.format_=highspy.MatrixFormat.kColwise;P.a_matrix_.start_=M.indptr;P.a_matrix_.index_=M.indices;P.a_matrix_.value_=M.data
            h=highspy.Highs();h.setOptionValue('output_flag',False);h.setOptionValue('threads',1);h.passModel(P);h.run();return h
        h=solve(M,[cost(z) for z in order])
        if h.getModelStatus()==highspy.HighsModelStatus.kOptimal:
            x=h.getSolution().col_value;return 'feas',[z for k,z in enumerate(order) if x[k]>1e-7]
        E=sp.identity(r,format='csc');h=solve(sp.csc_matrix(sp.hstack([M,E,-E])),[0]*c+[1]*(2*r));y=np.array(h.getSolution().row_dual)
        Mi=sp.csc_matrix((np.array(V,dtype=np.int64),(R,C)),shape=(r,c));n0=len(L[0])
        for sc in(1,2,3,4,6,12,60,10**3,10**5,10**7):
            z=np.rint(y*sc).astype(np.int64);v=Mi.T@z
            z[0]-=max(0,int(v[:n0].max()));z[2]-=max(0,int(v[n0:].max()));v=Mi.T@z
            if v.max()<=0 and int(z[0])*A.m+int(z[1])*A.e+int(z[2])*A.n+int(z[3])*A.e>0:
                return 'inf',{'base':[int(a) for a in z[:4]],'delta':[[x,t,q[0],q[1],int(z[k])] for (x,t,q),k in rid.items() if z[k]]}
        return 'numeric',None
