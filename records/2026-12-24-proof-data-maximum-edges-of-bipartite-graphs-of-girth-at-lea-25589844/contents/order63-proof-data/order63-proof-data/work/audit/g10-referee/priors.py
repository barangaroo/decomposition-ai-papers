"""priors.py THEORYDIR m_n ... : walk down the 'prior' lists.  Every cell reached must be complete, not assumed, and lie strictly below the cell that cites it (a <= m, b <= n in some orientation or be unusable for it);
cells marked 'by bounds' are recomputed from ledger + star lemma + deletion + their own priors.  Lists the cells that rest on a certificate or on SAT steps."""
import sys,os,json
TD=os.path.abspath(sys.argv[1]); src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'cfg.py')).read(); pre=src[:src.index('class Side')]; J=lambda k:json.load(open(f'{TD}/cells/{k[0]}_{k[1]}.json'))
seen={}; todo=[tuple(map(int,x.split('_'))) for x in sys.argv[2:]]; bad=[]
while todo:
    k=todo.pop()
    if k in seen: continue
    z=J(k); seen[k]=z; assert (z['m'],z['n'])==k and z.get('by')!='assumed' and z.get('complete',True) is True,k
    for a,b in z['prior']:
        if a+b>sum(k) or (a,b)==k or a+b==sum(k) and z.get('by')!='bounds': bad.append(('order',k,(a,b)))
        todo.append((a,b))
B=[k for k,z in seen.items() if z.get('by')=='bounds']; C=[k for k in seen if k not in B]
for k in sorted(B,key=sum):
    z=seen[k]; tmp='/tmp/pr_%d.json'%os.getpid(); json.dump(dict(m=k[0],n=k[1],e=z['ex']+1,ex=z['ex'],prior=z['prior']),open(tmp,'w')); g={'__file__':os.path.abspath('cfg.py'),'__name__':'x'}; sys.argv=['cfg.py',TD,tmp]; exec(pre,g); os.remove(tmp)
    if g['U'](*k)>z['ex']: bad.append(('does not follow',k,z['ex'],g['U'](*k)))
print('cells reached',len(seen),'; by bounds, recomputed',len(B),'; with certificate',len(C)); print('  ',sorted(C)); print('with SAT steps:',{k:len(seen[k]['sat']) for k in sorted(C) if seen[k]['sat']}); print('problems',bad)
