import sys
rows={}
for l in open('b468parts.txt'):
    p=l.split(); N,E,tag=int(p[0]),int(p[1]),p[2]
    if N<17: continue
    parts=set(int(x) for x in p[4:] if x.isdigit())
    rows[N]=(E,tag,parts)
L,U,src={},{},{}
for N,(E,tag,parts) in rows.items():
    if tag=='maybe': continue
    for m in range(1,N//2+1):
        n=N-m
        if m in parts: L[m,n]=U[m,n]=E; src[m,n]='listed'
        else: U[m,n]=E-1 if tag=='all' else E
# propagate: L(m,n)>=L(m-1,n)+1, L(m,n-1)+1 ; U(m,n)<=U(m+1,n),U(m,n+1)
def key(a,b): return (min(a,b),max(a,b))
for it in range(50):
    ch=False
    for (m,n) in list(U):
        for a,b in ((m-1,n),(m,n-1)):
            k=key(a,b)
            if k in L and L[k]+1>L.get((m,n),-1): L[m,n]=L[k]+1; ch=True
        for a,b in ((m+1,n),(m,n+1)):
            k=key(a,b)
            if k in U and U[k]<U[m,n]: U[m,n]=U[k]; ch=True
    if not ch: break
gaps=sorted((N:=m+n,m,n,L.get((m,n)),U[m,n]) for (m,n) in U if L.get((m,n),-1)<U[m,n] and m>=6)
ex=sum(1 for k in U if L.get(k)==U[k])
print('exact cells',ex,'gaps',len(gaps))
for g in gaps:
    if g[3] is not None and g[4]-g[3]<=2: print(*g)
