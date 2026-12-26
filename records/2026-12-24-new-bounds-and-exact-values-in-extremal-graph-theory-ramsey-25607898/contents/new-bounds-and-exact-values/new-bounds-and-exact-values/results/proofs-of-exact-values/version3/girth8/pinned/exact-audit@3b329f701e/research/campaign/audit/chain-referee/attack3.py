#!/usr/bin/env python3
"""attack3.py CHAINDIR WORK TMP TEST : damage one file of the g8-hard folder (thread zar) and run the adapter A.g8hard on the copy, for the cell (23,32) only."""
import csv,json,os,shutil,sys
CH,W,TMP,T=os.path.abspath(sys.argv[1]),os.path.abspath(sys.argv[2]),os.path.abspath(sys.argv[3])+'/h_'+sys.argv[4],sys.argv[4]
sys.path.insert(0,CH); import adapters as A
shutil.rmtree(TMP,ignore_errors=True); shutil.copytree(W+'/claude_exact-zar',TMP); d=TMP+'/research/campaign/g8-hard/'
R=[l for l in open(d+'certified.csv')]; open(d+'certified.csv','w').writelines([R[0]]+[l for l in R[1:] if ',23,32,' in l])
def lines(f,g): L=open(d+f).read().splitlines(); M=g(L); assert M!=L; open(d+f,'w').write('\n'.join(M)+'\n')
def bump(L):
    h=L[0].split(','); k=h.index('ex_at_most'); x=L[-1].split(','); x[k]=str(int(x[k])+1); print('   ',L[-1],'->',','.join(x)); return L[:-1]+[','.join(x)]
def ad(L):
    h=L[0].split(','); i=next(i for i,l in enumerate(L) if A.OK in l); return i
if T=='assume_weaker': lines('assumes_23_32.csv',bump)
if T=='assume_dropped': lines('assumes_23_32.csv',lambda L:L[:-1])
if T=='farkas_line_dropped': lines('farkas_23_32_94.jsonl',lambda L:L[:-1])
if T=='sat_row_dropped': lines('ad_23_32_94.csv',lambda L:[l for i,l in enumerate(L) if i!=ad(L)])
if T=='sat_hash_wrong': lines('ad_23_32_94.csv',lambda L:[l if i!=ad(L) else ','.join(('ab'*32 if len(x)==64 and k==[len(y) for y in l.split(',')].index(64) else x) for k,x in enumerate(l.split(','))) for i,l in enumerate(L)])
O=A.g8hard(TMP); print('%-22s'%T,'implications accepted',[(i['m'],i['n'],i['ub'],len(i['inputs'])) for i in O],'defects',A.defects); shutil.rmtree(TMP)
