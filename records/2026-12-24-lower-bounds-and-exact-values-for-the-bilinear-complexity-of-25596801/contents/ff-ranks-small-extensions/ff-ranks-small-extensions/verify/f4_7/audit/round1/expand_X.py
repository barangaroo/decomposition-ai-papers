# Expand the search's double-coset representatives into full MI sets X_c (c=0,1) using the
# auditor's own PAut_semi groups, and re-verify every element is MI with the auditor's rank criterion.
import json, sys
sys.setrecursionlimit(10000)
N=15
MUL=[[0]*4 for _ in range(4)]; LG={1:0,2:1,3:2}; EX=[1,2,3]; INV={1:1,2:3,3:2}
for a in range(1,4):
    for b in range(1,4): MUL[a][b]=EX[(LG[a]+LG[b])%3]
def comp(a,b): return tuple(a[b[j]] for j in range(N))
def inv(a):
    r=[0]*N
    for j in range(N): r[a[j]]=j
    return tuple(r)
def rank(cols):
    M=[list(c) for c in cols]  # vectors of length 7
    r=0; rows=len(M)
    for piv in range(7):
        p=next((i for i in range(r,rows) if M[i][piv]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=INV[M[r][piv]]; M[r]=[MUL[iv][x] for x in M[r]]
        for i in range(rows):
            if i!=r and M[i][piv]:
                f=M[i][piv]; M[i]=[M[i][j]^MUL[f][M[r][j]] for j in range(7)]
        r+=1
    return r
cls=json.load(open(sys.argv[1]))['classes']
reps=json.load(open(sys.argv[2]))['pairs']
for c in (0,1):
    G=cls[c]['G']; cols=[[G[i][j] for i in range(7)] for j in range(N)]
    RK=[rank([cols[j] for j in range(N) if m>>j&1]) if bin(m).count('1')<=8 else 7 for m in range(1<<N)]
    # supports of weight 7/8 codewords
    words=[[0]*N]
    for row in G:
        words=words+[[w[j]^MUL[a][row[j]] for j in range(N)] for w in words for a in (1,2,3)]
    S=set()
    for w in words:
        m=sum(1<<j for j in range(N) if w[j])
        if bin(m).count('1') in (7,8): S.add(m)
    A=[tuple(p) for p in json.load(open(f"paut_semi_{cls[c]['name']}.json"))]
    R=[tuple(r) for r in reps[f'{c},{c}']['double_coset_reps']]
    X=set()
    for r in R:
        for rr in (r,inv(r)):
            for g in A:
                for h in A: X.add(comp(comp(g,rr),h))
    def is_mi(s):
        t=inv(s)
        for m in S:
            img=sum(1<<t[j] for j in range(N) if m>>j&1)
            if RK[img]<7: return False
        return True
    bad=sum(1 for s in X if not is_mi(s))
    print(f"M_{c}: reps={len(R)} expanded |X|={len(X)} non-MI elements={bad}")
    with open(f'mine_X{c}.txt','w') as f:
        for s in sorted(X): f.write(' '.join(map(str,s))+'\n')
