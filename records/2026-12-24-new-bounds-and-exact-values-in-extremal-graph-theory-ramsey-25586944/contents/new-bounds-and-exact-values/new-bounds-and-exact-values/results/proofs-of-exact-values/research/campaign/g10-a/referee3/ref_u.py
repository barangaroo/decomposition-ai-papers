"""Referee 3: own upper-bound table and own configuration enumeration for (23,32,76). Nothing imported from the campaign."""
import csv,json,os,sys,subprocess
TH='/tmp/claude-0/s/351210180451/scratchpad/th2/research/campaign/g10-theory'
GA='/home/user/decomposition.ai/research/campaign/g10-a'
RES='/home/user/decomposition.ai/research/results/bipartite-girth10-rect'
HERE='/tmp/claude-0/s/351210180451/scratchpad/ref3'
def ledger():
    L={}
    for f in('certified_upper.csv','certify/aux_certified.csv'):
        for r in csv.DictReader(open(f'{RES}/{f}')):
            assert r['cake_lpr_verdict']=='s VERIFIED UNSAT'; L[int(r['m']),int(r['n'])]=int(r['ex'])
    return L
def star():
    return {int(a):int(b) for a,b in(l.split() for l in open(f'{RES}/../elementary-bounds/a006856.txt') if l.strip() and l[0]!='#') if int(a)<=24}
def ubounds(known,M,N):
    """U[a,b], a<=M, b<=N, both orders of the sides; only bounds from known cells, star bound, one-vertex deletion."""
    F=star();U={};k=dict(known);k.update({(b,a):v for (a,b),v in known.items()})
    X=max(M,N)
    for s in range(2,2*X+1):
        for a in range(max(1,s-X),min(X,s-1)+1):
            b=s-a;o=[a*b]
            if (a,b) in k:o.append(k[a,b])
            if a in F:o.append(b+F[a])
            if b in F:o.append(a+F[b])
            if a>1:                                # e edges: some row has degree <= e//a, so e-e//a <= U[a-1,b]
                e=U[a-1,b]
                while (e+1)-(e+1)//a<=U[a-1,b]:e+=1
                o.append(e)
            if b>1:
                e=U[a,b-1]
                while (e+1)-(e+1)//b<=U[a,b-1]:e+=1
                o.append(e)
            U[a,b]=min(o)
    return U
def known(prior,drop=()):
    k=ledger()
    for a,b in prior:
        if (a,b) in drop: continue
        r=json.load(open(f'{TH}/imp_23_32/{a}_{b}.json'));assert (r['m'],r['n'])==(a,b);k[a,b]=r['ex']
    return k
