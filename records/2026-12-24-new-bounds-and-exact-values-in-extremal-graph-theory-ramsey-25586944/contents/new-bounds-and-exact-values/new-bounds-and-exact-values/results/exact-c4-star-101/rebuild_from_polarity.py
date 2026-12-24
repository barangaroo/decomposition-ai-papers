import sys,re,itertools,collections
# own build: ER_11 on PG(2,11); try both usual conics, match by property
q=11; P=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,a) for a in range(q)]+[(0,0,1)]
def norm(v):
    v=[x%q for x in v]; k=next(x for x in v if x); i=pow(k,-1,q); return tuple(x*i%q for x in v)
D={norm(tuple(map(int,t))) for t in re.findall(r'\(?\s*(\d+)[ ,]+(\d+)[ ,]+(\d+)\s*\)?',re.sub(r'(?m)^#.*$','',open(sys.argv[1]).read()))}
print('deleted',len(D))
forms={'xx+yy+zz':lambda u,v:sum(a*b for a,b in zip(u,v)),'x0y2+x2y0-2x1y1':lambda u,v:u[0]*v[2]+u[2]*v[0]-2*u[1]*v[1],'x0y2+x2y0-x1y1':lambda u,v:u[0]*v[2]+u[2]*v[0]-u[1]*v[1],'x0y2+x2y0+x1y1':lambda u,v:u[0]*v[2]+u[2]*v[0]+u[1]*v[1]}
for n,B in forms.items():
    V=[p for p in P if p not in D]; N={v:{w for w in V if w!=v and B(v,w)%q==0} for v in V}
    print(n,'vertices',len(V),'edges',sum(map(len,N.values()))//2,'min degree',min(map(len,N.values())),'max common',max(len(N[a]&N[b]) for a,b in itertools.combinations(V,2)))
