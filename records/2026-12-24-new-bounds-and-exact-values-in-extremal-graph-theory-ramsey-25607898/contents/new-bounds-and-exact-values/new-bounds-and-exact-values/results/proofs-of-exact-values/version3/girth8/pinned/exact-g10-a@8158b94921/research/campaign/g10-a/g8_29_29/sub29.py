"""sub29.py AUDIT DIR m n e PAIR CLASS SUBSTR: does the LP close the pair once every live root type of CLASS (e.g. row5) that contains SUBSTR is refuted?  Exact certificate, only a plan."""
import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); cl,sub=sys.argv[7:9]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
for q in json.load(open(FJ))['steps']: L.discard((q[0],q[1]))
K={v for v in L if v[0]+str(size[v])==cl and sub in v[1]}; K|={({'row':'col','col':'row'}[s],f) for s,f in K} if sorted(R)==sorted(C) else set(); print('pair',PK,'types',len(K)); L-=K; k0=len(L)
y=far(row,A,[int(x) for x in h],[me[u] for u in L]); print('closed at once' if y else 'not at once')
if not y: st=[]; lp(L,st,[]); print('after LP steps', show(L), 'finished' if finished(L) or far(row,A,[int(x) for x in h],[me[u] for u in L]) else 'OPEN')
