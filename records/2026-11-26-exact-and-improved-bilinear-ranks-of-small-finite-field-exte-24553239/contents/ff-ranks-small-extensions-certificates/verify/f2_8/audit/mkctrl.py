# Build induced codes C1=im(L1), C2=im(L2), C3=im(L3^*) from a bilinear decomposition json (U,V,W)
import json,sys
d=json.load(open(sys.argv[1])); U,V,W=d['U'],d['V'],d['W']; r=len(U); k=len(U[0])
def gen(M):  # row j = mask of terms i with M[i][j]=1
    return [sum(1<<i for i in range(r) if M[i][j]) for j in range(k)]
codes=[gen(U),gen(V),gen(W)]
print(-3, r, k)
for c in codes: print(*c)
