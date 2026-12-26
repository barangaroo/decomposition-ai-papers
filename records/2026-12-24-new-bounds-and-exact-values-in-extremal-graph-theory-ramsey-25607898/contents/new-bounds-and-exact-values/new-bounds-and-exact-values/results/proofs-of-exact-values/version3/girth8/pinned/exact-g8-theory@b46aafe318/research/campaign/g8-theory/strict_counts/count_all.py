import csv,sys,json,time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.dirname(__import__('os').path.abspath(__file__))))
import implied as I,climb
from multiprocessing import Pool
H=__import__('os').path.dirname(__import__('os').path.abspath(__file__)); S=H+'/'
st={(int(r['m']),int(r['n'])):r for r in csv.DictReader(open(S+'status_732d3fb.csv'))}
B={k:int(r['strict_bound']) for k,r in st.items()}; B[22,26]=78; B[23,25]=78; B[25,34]=102; B[26,36]=109
def go(a):
    c,B=a; I.WANT=B; d=I.bounds((),*c,None)(*c); U=I.Rec(I.bounds((),*c,None))      # d = the bound to improve; not an input, so it is read outside the recorder
    tr=[]
    k=d; tgt=int(st[c]['ex']) if c in st else 0
    if k<=tgt: return c,k,None,'deletion'
    cv=climb.covers(*c,k,U,limit=12)
    if cv and cv[0][0]==0: return c,k-1,dict(m=c[0],n=c[1],ub=k-1,side=cv[0][1],mode=cv[0][2],w=cv[0][4],assumes=I.key(U.used),profiles=[]),'count'
    return c,k,None,[(x[0],x[1],x[2],x[4]) for x in cv][:3]
if __name__=='__main__':
    op=[c for c,r in st.items() if B[c]>int(r['ex'])]+[(26,33),(27,32),(26,35),(27,34),(27,35),(28,34)]
    with Pool(3) as p:
        while 1:
            ch=0
            for c,k,line,how in p.map(go,[(c,B) for c in op],chunksize=1):
                old=B.get(c,10**9)
                if how in('count','deletion') and k<old: print('NEW',c,'<=',k,how,'was',old,'table',st.get(c,{}).get('ex'),flush=True); B[c]=k; ch=1
                if line and k<old: open(S+'new_counts.jsonl','a').write(json.dumps(line)+'\n')
                if how not in('count','deletion'): last=(c,k,how); print('  open',c,'@',k,how,flush=True)
            print('--- round',flush=True)
            if not ch: break
