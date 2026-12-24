"""published baseline: survey closure + PBD facts (PRIOR2) , closed under one-line deletion (ub and lb) and adding a line with one 1. writes base.csv"""
import csv,re
S='/tmp/claude-0/s/905588967860/scratchpad/'
L={};U={};src={}
for r in csv.DictReader(open(S+'lit/implied.csv')): k=(int(r['m']),int(r['n'])); L[k]=int(r['lb']); U[k]=int(r['ub'])
for l in open(S+'lit2/spec_out.txt'):
    g=re.match(r'(exists|excluded) \((\d+), (\d+)\) (\d+)',l)
    if g:
        k=(int(g[2]),int(g[3])); e=int(g[4]); src[k]=g[1]+' PBD'
        if k in U:
            if g[1]=='exists': L[k]=max(L[k],e)
            else: U[k]=min(U[k],e-1)
s=lambda a,b:(min(a,b),max(a,b)); ch=True
# m<18: Tan/Kay/Roman table (n<=40), else Roman, closed by deletion
from sweep1 import roman
D='/home/user/balazsborsik/zarankiewicz/scripts/util/latex/best_known_results/K22/'
for f in ('merged_results.txt','merged_fix_results.txt'):
    for i,l in enumerate(open(D+f)):
        for j,x in enumerate(l.split()):
            if j>=i and int(x) and i+2<18: U[i+2,j+2]=min(int(x),U.get((i+2,j+2),10**9))
for m in range(2,18):
    for n in range(m,61): U[m,n]=min(U.get((m,n),10**9),roman(m,n),roman(n,m)); L[m,n]=0
import json
from math import comb,floor
from fractions import Fraction as F
for k,v in json.load(open(S+'lb.json')).items():      # Borsik's published matrices
    m,n=map(int,k.split(','))
    if m<18: L[m,n]=v[0]
for m in range(4,18):                                  # Chen-Horsley-Mammoliti arXiv:2310.12685 Thm 1.1 (C(m,2)/3<=n<=C(m,2)), trivial beyond
    C=comb(m,2)
    for n in range(m,61):
        if 3*n>=C and n<=C:
            if m%2==0 and 3*n<=C+m: v=floor(F(m*(3*m-4),14)+F(12*n,7))
            elif m%6==5 and n==-(-C//3): v=floor(F(m*(m-1),4)+F(3*n,2))-1
            else: v=floor(F(m*(m-1),4)+F(3*n,2))
            assert L[m,n]<=v<=U[m,n],(m,n,L[m,n],v,U[m,n]); L[m,n]=U[m,n]=v
        elif n>C: L[m,n]=U[m,n]=C+n
# Chen-Horsley-Mammoliti arXiv:2202.05507 Thm 1.5, lambda=1, both orientations. A=(C(m,2)+n C(k+1,2))/k ; no plane of order 6
c2=lambda x:x*(x-1)//2
T15=[]
for k0 in list(U):
    for m,n in {k0,k0[::-1]}:
        for k in range(2,m):
            h=k*(k-1)+1; M=c2(m)
            if (M-n*c2(k))%k: continue
            A=(M+n*c2(k+1))//k
            i=(m-1)%(k-1)==0 and M*(k+1)-2*c2(k)*max(h,k+1)<n*c2(k)*(k+1) and n*c2(k)<M
            ii=(m-1)%k==0 and M<n*c2(k+1) and n*c2(k+1)*(k+1)<M*(k+1)+2*c2(k+1)*max(h,k)
            iii=k==7 and (m-1)%k==0 and n*c2(k+1)*(k+1)==M*(k+1)+2*h*c2(k+1)
            if (i or ii or iii) and U[k0]>A-1: T15.append((k0,U[k0],A-1)); U[k0]=A-1
print('Thm 1.5 improves',[t for t in T15 if t[0][0]>=18])
P20=set()
# known constructions: incidence sub-blocks of PG(2,7) and PG(2,8) (best found, sub.cpp); Hoffman-Singleton 50x50 with 365 (Shmalo) minus an incident
# row and column; squares 38, 39, 40 from github daniel-munro/leaps-in-bounds; PBD facts are read from spec_out above
import glob
for f in glob.glob(S+'sub_out/*.txt'):
    for l in open(f):
        a=l.split()
        if len(a)==3+int(a[0]):
            k=s(int(a[0]),int(a[1]))
            if k in L: L[k]=max(L[k],int(a[2]))
for k,v in (((49,49),352),((38,38),238),((39,39),247),((40,40),257)): L[k]=max(L[k],v)
while ch:
    ch=False
    for k in sorted(U):
        for a,b in (k,k[::-1]):          # a = number of lines on the side being deleted
            q=s(a-1,b)
            if q in U:
                u=U[q]*a//(a-1); l=L[k]-L[k]//a
                if u<U[k]: U[k]=u; ch=True
                if l>L[q]: L[q]=l; ch=True
                if L[q]+1>L[k]: L[k]=L[q]+1; ch=True
            # DHS 2013 Prop 3.20, alpha=1: largest row degree beta (a rows, b columns)
            u=max(min(a*be,(a-1)+be+(U.get(s(a-1,b-be),10**9) if a-1>1 and b-be>1 else max(a-1,b-be) if b-be else 0)) for be in range(1,b+1))
            if u<U[k]: U[k]=u; ch=True; P20.add(k)
print('Prop 3.20 improves',sorted(k for k in P20 if k[0]>=18))
assert all(L[k]<=U[k] for k in U)
csv.writer(open('base.csv','w')).writerows([('m','n','lb','ub','pbd')]+[(*k,L[k],U[k],src.get(k,'')) for k in sorted(U)])
print('exact in baseline (m>=18)',sum(L[k]==U[k] for k in U if k[0]>=18))
