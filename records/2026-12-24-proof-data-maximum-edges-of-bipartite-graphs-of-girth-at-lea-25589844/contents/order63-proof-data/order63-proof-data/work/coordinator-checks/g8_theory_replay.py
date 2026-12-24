# own replay: star bound + trivial + min-degree deletion + implications, no import from the thread
import json,csv,sys
T={(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open('../results/bipartite-girth8-rect/exact_table.csv'))}
imp=[json.loads(l) for l in open(sys.argv[1])]
ext={}
for f in sys.argv[2:]:
    for r in csv.DictReader(open(f)):
        try: k=(int(r['m']),int(r['n'])); ext[min(k),max(k)]=min(ext.get((min(k),max(k)),10**9),int(r['ex']))
        except (KeyError,ValueError): pass
U={}
def g(a,b): return 0 if min(a,b)<=0 else U[min(a,b),max(a,b)]
line={}
for r in imp:
    assert all(p.get('verdict')=='s VERIFIED UNSAT' for p in r['profiles']); line.setdefault((r['m'],r['n']),[]).append(r)
fired=blocked=0; un=set()
for N in range(2,75):
    for a in range(1,N//2+1):
        b=N-a; u=min(a*b,b+a*a//4,a+b*b//4)
        while u and (u-u//a>g(a-1,b) or u-u//b>g(a,b-1)): u-=1
        if (a,b) in ext: u=min(u,ext[a,b])
        U[a,b]=u
        for r in sorted(line.get((a,b),[]),key=lambda r:-r['ub']):
            assert all(x+y<N for x,y,v in r['assumes'])
            if all(g(x,y)<=v for x,y,v in r['assumes']):
                fired+=1; U[a,b]=min(U[a,b],r['ub'])
            else: blocked+=1
bad=[c for c in T if g(*c)<T[c]]; ok=[c for c in T if g(*c)==T[c]]
print('fired',fired,'blocked',blocked,'below a witness',bad,'table cells proved',len(ok),'of',len(T))
print(sorted(ok,key=sum)[-60:])
