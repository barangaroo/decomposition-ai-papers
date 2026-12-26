#!/usr/bin/env python3
"""Referee 2: chain23/inputs.csv against the g10-theory cell files at the named commit, and the dependency closure of the inputs."""
import csv,json,subprocess,os
D=os.path.dirname(os.path.abspath(__file__)); C='729ac59d17f3'
def j(k):
    r=subprocess.run(['git','-C',D,'show',f'{C}:research/campaign/g10-theory/cells/{k[0]}_{k[1]}.json'],capture_output=True)
    return json.loads(r.stdout) if r.returncode==0 else None
I=list(csv.DictReader(open(D+'/../chain23/inputs.csv'))); R=[(int(r['m']),int(r['n'])) for r in I]
print(len(I),"inputs; value or commit mismatch:",[r for r in I if j((int(r['m']),int(r['n'])))['ex']!=int(r['ub']) or r['source'].split()[1]!=C])
print("complete is not true:",[k for k in R if j(k).get('complete') is not True],"; non-empty sat list:",[k for k in R if j(k).get('sat')],"; no 'sat' key:",[k for k in R if 'sat' not in j(k)],"; e != ex+1:",[k for k in R if j(k).get('e')!=j(k)['ex']+1])
for root in ((22,25),(22,27),(22,29),(22,31),(23,28)):
    seen=set();st=[root]
    while st:
        k=st.pop()
        if k in seen: continue
        seen.add(k); x=j(k)
        if x: st+=[tuple(p) for p in x.get('prior',[])]
    x=j(root); up=[k for k in seen if k!=root and sum(k)>=sum(root)]
    print(root,"mode",x.get('mode'),"by",x.get('by'),"prior",x.get('prior'),"| closure",len(seen),"not smaller m+n:",up,"chain cells inside:",[k for k in seen if k in((23,29),(23,30),(23,31))],"without cell file:",[k for k in seen if not j(k)])
# acyclic?
P={k:[tuple(p) for p in j(k).get('prior',[])] for k in R}; state={}
def visit(k,path):
    if state.get(k)==2: return
    if state.get(k)==1: print("CYCLE",path+[k]); return
    state[k]=1
    for q in P.get(k,[]): visit(q,path+[k])
    state[k]=2
for k in P: visit(k,[])
print("prior graph of the 42 inputs acyclic check done")
