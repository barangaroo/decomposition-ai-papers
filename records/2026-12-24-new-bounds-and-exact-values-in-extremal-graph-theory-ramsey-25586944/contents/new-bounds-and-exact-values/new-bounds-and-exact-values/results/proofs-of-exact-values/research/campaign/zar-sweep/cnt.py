"""count integer (x,y) solutions of the joint system per leftover pair (CP-SAT enumeration), limit"""
import sys,json
sys.argv=['x']+sys.argv[1:]
from joint import *; import sweep1
from ortools.sat.python import cp_model
S='/tmp/claude-0/s/905588967860/scratchpad/'
def enum(P,L,e,c,r,U,limit=300,only='xy',tl=20):
    names,eq,le=build(P,L,e,c,r,U); m=cp_model.CpModel(); v=[m.NewIntVar(0,max(P,L)*8 if a[0]=='f' else max(P,L),'') for a in names]
    for q,b in eq: m.Add(sum(a*v[i] for i,a in q.items())==b)
    for q,b in le: m.Add(sum(a*v[i] for i,a in q.items())<=b)
    I=[i for i,a in enumerate(names) if a[0] in only]; sols=[]; import time; t0=time.time()
    # projection enumeration by blocking
    s=cp_model.CpSolver(); s.parameters.num_workers=1
    while len(sols)<limit and time.time()-t0<tl:
        st=s.Solve(m)
        if st==cp_model.INFEASIBLE: return sols,True
        x=[s.Value(v[i]) for i in I]; sols.append({names[i]:a for i,a in zip(I,x) if a})
        bs=[]
        for i,a in zip(I,x):
            if a:
                b=m.NewBoolVar(''); m.Add(v[i]<=a-1).OnlyEnforceIf(b); bs.append(b)
        m.AddBoolOr(bs)   # another solution with the same totals must lower some positive coordinate
    return sols,False
if __name__=='__main__':
    U=sweep1.Led({tuple(map(int,k.split(','))):v for k,v in json.load(open(S+'ub2a.json')).items()}); left=json.load(open(S+'left2a.json'))
    import time
    for k in sys.argv[1:]:
        m,n=map(int,k.split(','))
        for c,r,_ in left[k][:3]:
            t=time.time(); a,ok=enum(m,n,sum(c),c,r,U,100,'x',6); b,ok2=enum(m,n,sum(c),c,r,U,100,'y',6)
            print(k,cls(c),cls(r),'row-sols',len(a),ok,'col-sols',len(b),ok2,round(time.time()-t,1),flush=True)
            if len(a)<4: print(a)
