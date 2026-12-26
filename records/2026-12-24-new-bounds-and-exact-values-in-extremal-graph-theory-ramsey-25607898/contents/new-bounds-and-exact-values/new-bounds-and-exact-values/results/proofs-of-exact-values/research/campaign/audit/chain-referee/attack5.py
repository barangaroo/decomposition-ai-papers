#!/usr/bin/env python3
"""attack5.py CHAINDIR TMP : attacks on the pairs/hard.csv route of adapters.pairs.  Copies only."""
import os,shutil,sys
CH,TMP=map(os.path.abspath,sys.argv[1:3]); shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(CH,TMP); sys.path.insert(0,TMP)
import adapters as A, chain as C
def test(cell,label,row,want):
    p=TMP+'/pairs/pairs_%d_%d_%d.csv'%cell; src=CH+'/pairs/pairs_%d_%d_%d.csv'%cell; R=A.rows(src); t=[r['type'] for r in R if r['type'].split('|')[0]!=r['type'].split('|')[1]][0]; D,Q=t.split('|')
    L=open(src).read().splitlines(); open(p,'w').write('\n'.join([L[0]]+[l for l in L[1:] if t not in l])+'\n')
    m,n,e,ty,ver,sha=row(cell,D,Q); open(TMP+'/pairs/hard.csv','w').write('m,n,e,type,cnf_sha,proof_sha,verdict\n%d,%d,%d,"%s",%s,%s,%s\n'%(m,n,e,ty,sha,os.urandom(32).hex(),ver))
    A.defects.clear(); C.fsha.cache_clear(); I=A.pairs(p,'g8-chain',True,A.LOC); C.set_ref(I); got=(A.parse(D),A.parse(Q)) in I[0]['pairs']; reg=[C.regen(j) for j in I[0]['regen'] if j[0]==sha]
    print('%-58s pair covered %-5s (expected %-5s) refereed %-5s hash regenerates %s'%(label,got,want,I[0]['ref'],reg)); shutil.copy(src,p); os.remove(TMP+'/pairs/hard.csv')
rnd=lambda:os.urandom(32).hex(); a=(20,21,65); b=(21,21,67)
test(a,'(20,21): right row, invented hash',lambda c,D,Q:(*c,D+'|'+Q,A.OK,rnd()),True)
test(a,'(20,21): row for another edge number',lambda c,D,Q:(c[0],c[1],c[2]+1,D+'|'+Q,A.OK,rnd()),False)
test(a,'(20,21): transposed pair (not a square cell)',lambda c,D,Q:(*c,Q+'|'+D,A.OK,rnd()),False)
test(a,'(20,21): cell written as (21,20)',lambda c,D,Q:(c[1],c[0],c[2],D+'|'+Q,A.OK,rnd()),False)
test(a,'(20,21): timeout instead of a proof',lambda c,D,Q:(*c,D+'|'+Q,'UNKNOWN',rnd()),False)
test(a,'(20,21): hash of the empty file',lambda c,D,Q:(*c,D+'|'+Q,A.OK,A.EMPTY),False)
try: test(b,'(21,21): transposed pair (square cell, allowed)',lambda c,D,Q:(*c,Q+'|'+D,A.OK,rnd()),True)
except IndexError: print('(21,21): no pair with D != R in the ledger; transposition not tested')
shutil.rmtree(TMP)
