"""gaps.py DIR m n e : degree pairs without a stored certificate, and for each the number of own root types per degree class."""
import sys,os
exec(open('lpcheck.py').read().split("if __name__=='__main__':")[0])
P=set(degree_pairs()); have={(tuple(z[0]),tuple(z[1])) for z in map(json.loads,open(f'{D}/pairfar_{t}.jsonl'))}; out=[]
co=lambda s:','.join('%dx%d'%x for x in sorted(Counter(s).items()))
for r,c in sorted(P-have):
    N=(Counter(r),Counter(c)); print('rows',co(r),'columns',co(c)); out.append([r,c])
    for side in (0,1):
        for d in sorted(N[side]):
            k=0
            for T in ntypes(d,N[side],N[1-side],side): k+=subtree_ok(d,T,side)
            print('   root',('row','column')[side],'degree',d,'x',N[side][d],':',k,'types')
json.dump(out,open(f'gaps_{t}.json','w'))
