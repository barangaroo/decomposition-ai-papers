#!/usr/bin/env python3
"""Ball splits in mixed cells.   selftest_balls.py WORK.  Made-up, complete ball rows for the (24,27) pair must give the route 'ball split' and drop g8-e's col4 files; with one ball missing the lemma must be used."""
import sys,os,shutil,tempfile
import adapters as A
W=os.path.abspath(sys.argv[1]); bad=0; C='/research/campaign/'
for name,skip in (('complete (made-up rows)',None),('ball 4000 missing',4000),('last ball missing',4226)):
    A.defects.clear(); t=tempfile.mkdtemp()
    for k,b,q in (('b','claude_exact-g8-b','g8-b/conditional'),('b','claude_exact-g8-b','g8-b-lp'),('e','claude_exact-g8-e','g8-e/col4')): shutil.copytree((W+'/'+b if k=='b' else os.path.dirname(os.path.abspath(__file__))+'/lemmas')+C+q,t+'/'+k+C+q)
    shutil.copytree(W+'/claude_exact-g8-b/research/results',t+'/b/research/results')
    c=t+'/b'+C+'g8-b-lp/certified_mixed.csv'; s=open(c).read().splitlines(True); open(c,'w').write(s[0]+''.join(l for l in s if l.startswith('g8,24,27')))
    f=t+'/b'+C+'g8-b/conditional/balls_24_27_85.csv'; L=open(f).read().splitlines(True)[:1]
    L+=['"4x4,3x23|4x13,3x11|c4d3|%d|4227",%064x,%064x,1,s VERIFIED UNSAT,1\n'%(i,i+1,i+9) for i in range(4227) if i!=skip]; open(f,'w').writelines(L)
    I=A.mixed(t+'/b',t+'/b'+C+'g8-b-lp/',t+'/e'); F=[x for i in I for x in i['files']]; route='ball split' if skip is None else 'lemma'
    ok=len(I)==1 and not A.defects and I[0]['routes']=={'LP':504,route:1} and any('/col4/' in x for x in F)==(route=='lemma') and any(x.endswith('balls_24_27_85.csv') for x in F)==(route!='lemma')
    bad+=not ok; print(name,'ok' if ok else 'WRONG',flush=True); shutil.rmtree(t)
sys.exit(bad)
