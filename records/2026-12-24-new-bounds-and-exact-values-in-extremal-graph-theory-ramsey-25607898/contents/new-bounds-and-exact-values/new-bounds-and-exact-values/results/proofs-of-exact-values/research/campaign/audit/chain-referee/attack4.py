#!/usr/bin/env python3
"""attack4.py CHAINDIR ZARCHECKOUT TMP : attacks on adapters.g8hard and its .audited cache (g8-d c84b769).  Copies only."""
import csv,glob,os,shutil,subprocess,sys
CH,Z,TMP=map(os.path.abspath,sys.argv[1:4]); shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(CH,TMP+'/chain',ignore=shutil.ignore_patterns('.audited','selftest*')); sys.path.insert(0,TMP+'/chain')
import adapters as A
real=subprocess.run; runs=[0]
def counted(*a,**k): runs[0]+=1; return real(*a,**k)
A.subprocess.run=counted; T=TMP+'/z'; d=T+'/research/campaign/g8-hard/'
def fresh(cells=(',23,32,',)):
    shutil.rmtree(T,ignore_errors=True); shutil.copytree(Z,T); R=open(d+'certified.csv').read().splitlines(True); open(d+'certified.csv','w').writelines([R[0]]+[l for l in R[1:] if any(c in l for c in cells)])
def go(nm,note=''):
    runs[0]=0; A.defects.clear()
    try: O=A.g8hard(T); r=[(i['m'],i['n'],i['ub'],{k:v for k,v in i['inputs'].items()}) for i in O]
    except Exception as x: r='exception '+type(x).__name__
    print('%-52s audit.py run %d times; accepted: %s; defects %s %s'%(nm,runs[0],r,[str(x)[:90] for x in A.defects],note),flush=True)
fresh(); go('1 clean, empty cache'); go('2 clean again')
F=['ad_23_32_94.csv','farkas_23_32_94.jsonl','pairfar_23_32_94.jsonl','minimal_23_32.csv','assumes_23_32.csv','audit.py','bounds.py','nbhd_lp.py','star_lp.py','rooted.py','run_rooted.py','../../results/bipartite-girth8-rect/exact_table.csv']
stale=[]
for f in F:
    fresh(); p=d+f; s=open(p).read(); open(p,'w').write(s+('\n# touched\n' if f.endswith('.py') else ' ')) ; runs[0]=0; A.defects.clear(); keep=A.AUDITED; shutil.copy(keep,keep+'.b')
    try: A.g8hard(T)
    except Exception: pass
    if runs[0]==0: stale.append(f)
    shutil.move(keep+'.b',keep)
print('3 each of the %d files audit.py reads changed in turn: cached PASS kept for %s'%(len(F),stale or 'none'),flush=True)
fresh(); s=open(d+'audit.py').read(); open(d+'audit.py','w').write("print('x'); print('AUDIT PASS')\n"); go('4 audit.py replaced by one that always passes','(only the pin can notice this)')
open(A.AUDITED,'w').write(''); fresh(); go('5 cache refilled')
# rename: the same files presented as a proof for another cell / a lower bound
def rename(m,n,g):
    fresh(); t='%d_%d_%d'%(m,n,g+1)
    for a in ('ad_%s.csv','farkas_%s.jsonl','pairfar_%s.jsonl'): shutil.copy(d+a%'23_32_94',d+a%t)
    if (m,n)!=(23,32): shutil.copy(d+'assumes_23_32.csv',d+'assumes_%d_%d.csv'%(m,n))
    L=open(d+'certified.csv').read().replace('g8,23,32,93,','g8,%d,%d,%d,'%(m,n,g)); open(d+'certified.csv','w').write(L)
rename(26,29,93); go('6 (23,32) files renamed as a proof of (26,29)<=93'); rename(23,32,92); go('7 the same as a proof of the FALSE bound (23,32)<=92')
A.AUDITED=None; rename(26,29,93); go('8 attack 6 with the cache off (--hashes all)')
# column clash: bounds.py reads `ex` first, the adapter reads `ex_at_most`
fresh(); R=list(csv.DictReader(open(d+'minimal_23_32.csv')))
with open(d+'minimal_23_32.csv','w') as f:
    f.write('m,n,ex_at_most,ex\n')
    for r in R: f.write('%s,%s,%d,%s\n'%(r['m'],r['n'],int(r['ex_at_most'])+5,r['ex_at_most']))
go('9 extra column ex: audit uses the true inputs, chain is told +5')
fresh(); R=list(csv.DictReader(open(d+'minimal_23_32.csv'))); open(d+'minimal_23_32.csv','w').write('m,n,ex_at_most\n'+''.join('%s,%s,%d\n'%(r['m'],r['n'],int(r['ex_at_most'])+(i==len(R)-1)) for i,r in enumerate(R))); go('10 one input weakened by 1 (column ex_at_most)')
shutil.rmtree(TMP)
