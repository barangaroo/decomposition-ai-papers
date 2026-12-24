"""settled cells vs prior art (survey's implied.csv = closure of all published bounds)"""
import json,csv,sys
S='/tmp/claude-0/s/905588967860/scratchpad/'; tag=sys.argv[1]
UB={tuple(map(int,k.split(','))):v for k,v in json.load(open(S+f'ub{tag}.json')).items()}
LB={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb2.json')).items()}
imp={(int(r['m']),int(r['n'])):(int(r['lb']),int(r['ub'])) for r in csv.DictReader(open('base.csv'))}
for k,(l,u) in imp.items():
    if k in UB:
        if UB[k]<l: print('CONTRADICTION: our UB below published lb',k,UB[k],l)
        if LB[k]>u: print('CONTRADICTION: our LB above published ub',k,LB[k],u)
        if LB[k]<l: print('weaker LB',k,LB[k],l)
        if UB[k]>u: print('weaker UB',k,UB[k],u,end='; ')
w=[(k,LB[k],imp[k]) for k in sorted(imp) if k in UB and UB[k]==LB[k] and imp[k][0]<imp[k][1]]
o=[(k,LB[k],UB[k]) for k in sorted(imp) if k in UB and UB[k]>LB[k]]
print('\ncells seen',sum(k in UB for k in imp),'NEW exact',len(w)); print(w); print('open',len(o),o)
