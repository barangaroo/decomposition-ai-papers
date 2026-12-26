#!/usr/bin/env python3
"""cover208147.py SPEC LIST.jsonl ... : are the leaves of the lists disjoint, and what share of the product of all choices do they fill?  Complete exactly if disjoint and the shares add up to 1 (argument in recheck.py).  Prints what is missing."""
import sys,json,os,math
from fractions import Fraction
from collections import Counter
src=open(os.path.dirname(os.path.abspath(__file__))+'/recheck.py').read(); m=31; exec(src[src.index('def parts(t)'):src.index('def leaf(P')]); col=parts(open(sys.argv[1]).read())[3]; L=[]
for f in sys.argv[2:]: X=[json.loads(x) for x in open(f)]; L+=X; print(f.split('/')[-1],len(X),'first',dict(Counter(x['first'] for x in X)),'second',dict(Counter(x['second'] for x in X)),'second = first',sum(x['first']==x['second'] for x in X))
B=[{int(j):z for j,z in x['choices']} for x in L]; assert all(len(b)==len(x['choices']) and all(j in col and 0<=z<col[j] for j,z in b.items()) for b,x in zip(B,L)); bad=sum(not any(a.get(j,z)!=z for j,z in b.items()) for i,a in enumerate(B) for b in B[i+1:])
sh=sum(Fraction(1,math.prod(col[j] for j in b)) for b in B); print('choices per column',{j:v for j,v in col.items() if v>1},'leaves',len(B),'pairs not disjoint',bad,'share',sh,float(sh),'COMPLETE' if bad==0 and sh==1 else 'not complete')
def miss(fix,B,d=0):
    """boxes not covered, following the first column on which the leaves split"""
    if not B: return [fix]
    if any(all(fix.get(j)==z for j,z in b.items()) for b in B): return []
    f=Counter(j for b in B for j in b if j not in fix); j=f.most_common(1)[0][0]; return [q for z in range(col[j]) for q in miss({**fix,j:z},[b for b in B if b.get(j,z)==z],d+1)]
if sh!=1: M=miss({},B); print('open boxes',len(M),'share',float(sum(Fraction(1,math.prod(col[j] for j in b)) for b in M)),M[:12])
