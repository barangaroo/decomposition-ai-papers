import sys
def dec(s):
    d=[ord(c)-63 for c in s.strip()]
    if d[0]<63: n=d[0];p=1
    else: n=(d[1]<<12)|(d[2]<<6)|d[3];p=4
    bits=[(x>>k)&1 for x in d[p:] for k in range(5,-1,-1)]; E=[];i=0
    for j in range(1,n):
        for a in range(j):
            if bits[i]: E.append((a,j))
            i+=1
    return n,E
for line in open(sys.argv[1]):
    if line.startswith('#') or not line.strip(): continue
    g,r,m,n,s=line.split(); n2,E=dec(s); deg=[0]*n2
    for a,b in E: deg[a]+=1; deg[b]+=1
    fn="%s/jl_r%s_m%s_g%s_n%s.txt"%(sys.argv[2],r,m,g,n)
    open(fn,"w").write("%d\n%s\n%d\n"%(n2," ".join(map(str,deg)),len(E))+"".join("%d %d\n"%e for e in E))
    print(fn, n2, len(E), sorted(set(deg)), sum(1 for x in deg if x==int(m)))
