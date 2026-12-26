"""cfgtest.py THEORYDIR : every row and every column configuration of known extremal graphs (e = their number of edges) must be on my lists, and stay live in the one-sided and two-sided closure."""
import sys,glob,re,os
src=open('cfg.py').read(); a,b=src.index('F4=['),src.index('import types as _t'); pre=src[:src.index('Z=json.load')]; exec(pre.replace('CF=os.path.abspath(sys.argv[1]),sys.argv[2]','CF=os.path.abspath(sys.argv[1]),None'))
IN={}
for f in ('certified_upper.csv','certify/aux_certified.csv'):
    for r in csv.DictReader(open(f'{RES}/{f}')):
        if r['cake_lpr_verdict'].strip()=='s VERIFIED UNSAT': k=(int(r['m']),int(r['n'])); IN[k]=min(IN.get(k,999),int(r['ex']))
m=n=0; exec(src[a:b]); sys.path.insert(0,'..'); import acheck; n1=n2=lost=0
for f in sorted(glob.glob(RES+'/certs/*.g6')):
    M,N,E=map(int,re.search(r'm(\d+)_n(\d+)_e(\d+)',f).groups())
    if not 11<=M<=21 or N-M>5 or M+N>37: continue
    B=acheck.matrix(acheck.g6(open(f).read()),M); e=sum(map(sum,B)); assert e==E; m,n=M,N; U.cache_clear(); FS=[]; GS=[]
    try: sd=[Side(M,N),Side(N,M)]
    except AssertionError: continue
    for x,A in ((0,B),(1,[list(z) for z in zip(*B)])):
        C=[[i for i in range(len(A)) if A[i][j]] for j in range(len(A[0]))]; R=[[j for j in range(len(A[0])) if A[i][j]] for i in range(len(A))]; ty=[tuple(sorted(len(C[j]) for j in r)) for r in R]; ct=[tuple(sorted(ty[i] for i in c)) for c in C]
        g={(ty[i],tuple(sorted(ct[j] for j in R[i]))) for i in range(len(A))}; GS.append(g); n1+=len(g); lost+=len(g-sd[x].F)
        if g-sd[x].F: print('LOST',f,x)
    A,Bb=live2(sd[0].F,sd[1].F); lost+=len(GS[0]-A)+len(GS[1]-Bb)+len(GS[0]-live1(sd[0].F)); n2+=1; print(M,N,E,len(sd[0].F),len(sd[1].F),flush=True)
print('graphs',n2,'configurations',n1,'lost',lost)
