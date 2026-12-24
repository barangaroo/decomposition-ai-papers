# Step-4 prep (independent): from generator matrices, compute for each code
#   S7  = supports of weight-7 codewords (15-bit masks)
#   NI  = 7-subsets T of coordinates whose generator columns are linearly dependent (non-information sets)
# Input: text file of k-row blocks (n columns, F4 = {0,1,2,3} with 2=w, 3=w^2), output: tables file.
import sys, itertools
MUL=[[0]*4 for _ in range(4)]; EX=[1,2,3]; LG={1:0,2:1,3:2}
for a in (1,2,3):
    for b in (1,2,3): MUL[a][b]=EX[(LG[a]+LG[b])%3]
INV={1:1,2:3,3:2}
def rank(vecs,k):
    M=[list(v) for v in vecs]; r=0
    for c in range(k):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=INV[M[r][c]]; M[r]=[MUL[iv][x] for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[M[i][j]^MUL[f][M[r][j]] for j in range(k)]
        r+=1
    return r
def tables(G):
    k=len(G); n=len(G[0])
    words=[[0]*n]
    for row in G:
        words=words+[[w[j]^MUL[a][row[j]] for j in range(n)] for w in words for a in (1,2,3)]
    wd={}
    for w in words:
        t=sum(1 for x in w if x); wd[t]=wd.get(t,0)+1
    d=min(t for t in wd if t)
    S={}
    for w in words:
        m=sum(1<<j for j in range(n) if w[j]); S.setdefault(bin(m).count('1'),set()).add(m)
    cols=[[G[i][j] for i in range(k)] for j in range(n)]
    NI=[sum(1<<j for j in T) for T in itertools.combinations(range(n),k) if rank([cols[j] for j in T],k)<k]
    return d,wd,S,NI
if __name__=='__main__':
    rows=[list(map(int,l.split())) for l in open(sys.argv[1]) if l.strip()]
    k=int(sys.argv[2]); out=open(sys.argv[3],'w')
    blocks=[rows[i:i+k] for i in range(0,len(rows),k)]
    n=len(rows[0])
    out.write(f"{len(blocks)} {n} {k}\n")
    for bi,G in enumerate(blocks):
        d,wd,S,NI=tables(G)
        Sd=sorted(S.get(d,()))
        print(f"code {bi}: n={n} k={k} d={d} A_d={wd[d]} |S_d|={len(Sd)} |NI|={len(NI)} wd={dict(sorted(wd.items()))}")
        out.write(f"{len(Sd)} {len(NI)}\n{' '.join(map(str,Sd))}\n{' '.join(map(str,NI))}\n")
