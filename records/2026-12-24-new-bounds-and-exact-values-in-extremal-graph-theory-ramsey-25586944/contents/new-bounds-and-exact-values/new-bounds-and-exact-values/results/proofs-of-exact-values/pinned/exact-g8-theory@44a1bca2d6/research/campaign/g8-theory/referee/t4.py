"""B4: mutation check.  Each deliberately broken copy must be caught by the B1 test (or B2 decision)."""
import time
from rlib import *
MUT={
 'W+1 (Lemma 3)':[('prof',"if W <= N: res.append((W,","W += 1\n        if W <= N: res.append((W,")],
 'W3 t-shift':[('prof',"- S * sum(t - d for d in deg if d < t)","")],
 'T without -(a-1)(b-1)K':[('prof'," - (a - 1) * (b - 1) * K, 0)",", 0)")],
 'cs+1':[('prof',"cs = lambda d: max(d * (b - 1), nc[d] - d)","cs = lambda d: max(d * (b - 1), nc[d] - d) + 1")],
 'dmax-1':[('prof',"D += 1\n    return D","D += 1\n    return D - 1")],
 'minrow+1':[('prof',"minrow = (b - 1);","minrow = b;")],
 'rem lower +1':[('prof',"if rem < max(a * R,","if rem - 1 < max(a * R,")],
 'rem upper -1':[('prof',"D * R + F * R): return False","D * R + F * R) - 1: return False")],
 'dp drops root overlap':[('prof',"(len(t) + 1 - j - z if col else 0); key = (p + j, q + col, z)","(len(t) - j - z if col else 0); key = (p + j, q + col, z)")],
 'ok_final >=':[('prof',"if (p, q) != (0, 0) and K - e > U","if (p, q) != (0, 0) and K - e >= U")],
 'lights-1':[('prof',"q += 1\n    return q","q += 1\n    return q - 1")],
 'need+1':[('prof',"- U(M - p - s, N - q - c) - e for","- U(M - p - s, N - q - c) - e + 1 for")],
 'need ignores forced overlap':[('prof',"len(t) + 1 - j - f - z","len(t) + 1 - j - f - z - 1")],
 'colmin+1':[('penc',"TS.need((parents[j],), 0, 1) + 1)","TS.need((parents[j],), 0, 1) + 2)")],
 'col star T+1':[('penc',"T = K - U(M - z, N - 1) + z","T = K - U(M - z, N - 1) + z + 1")],
 'row star T+1':[('penc',"T = K - U(M - 1, N - z) + z","T = K - U(M - 1, N - z) + z + 1")],
 'col star parent term +1':[('penc',"z, 1) + 1 + z)","z, 1) + 2 + z)")],
 'row star Q term +1':[('penc',"1, z) + z + q)","1, z) + z + q + 1)")],
 'w-1':[('penc',"w = D + lev3; kids","w = D + lev3 - 1; kids")],
 'w unconditional in d':[('penc',"if mode == 'w': le(Z, w)","if mode in 'wd': le(Z, w)")],
 'tree-row w bound -1':[('penc',"w - (D + sum(e - 1 for e in t_))","w - (D + sum(e - 1 for e in t_)) - 1")],
 'tree-row w unconditional':[('penc',"(mode == 'w' or d == D): le(Y","True: le(Y")],
 'G off by one':[('penc',"C - D + 1); cond(Z, G, w)","C - D + 2); cond(Z, G, w)")],
 'prefix reversed':[('penc',"(-RD[i][v], -RD[i + 1][v])","(RD[i][v], RD[i + 1][v])")],
 'no prefix':[('penc',", [(-RD[i][v], -RD[i + 1][v]) for v in range(a, Dm)])",")")],
 'swap across unequal sizes':[('penc',"if len(A) == len(B) and A: leader","if A and B: leader")],
 'far/level3 swap':[('penc',"for j in range(lev3, C - 1): leader","for j in range(max(lev3 - 1, 0), C - 1): leader")],
 'sibling rule for whole branch':[('penc',"if same(j, h) and parents[j] == parents[h]:","if same(j, h):")],
 'edges -1':[('penc',"bound=need, top_id","bound=need - 1, top_id")],
 'CD flag shift':[('penc',"R - (v - q) - 1)","R - (v - q) - 2)")],
 'joint: L_c range too small':[('prof',"min(g * (b + e), smax)","min((g - 1) * (b + e), smax)")],
 'joint: cost too big':[('prof',"(b + e - 1) + l * l","(b + e - 1) + l * l + l")],
 'row_splits W >= w':[('prof',"if W > w or (mode","if W >= w or (mode")],
 'compatible W >= w':[('prof',"if W > w: return False","if W >= w: return False")],
 'qr-1':[('penc',"- (D == a); qc","- (D == a) - 1; qc")],
}
if __name__=='__main__':
    sec=float(sys.argv[1]); rng=random.Random(5); names=list(MUT)
    if len(sys.argv)>2: names=names[int(sys.argv[2]):int(sys.argv[3])]
    pool=[]
    for m,n,K in ((7,12,23),(7,12,24),(8,9,20),(7,11,21),(7,11,22),(6,8,15),(8,10,21),(8,10,22),(9,9,21),(9,10,24),(9,10,23),(8,12,25),(9,12,27),(10,10,25),(7,14,26)):
        if K<=max(T(m-1,n),T(m,n-1)) or K>T(m,n): continue
        g=plain_sat(m,n,K); pool.append((g,n)); seen={inv(g,n)}
        for h in walk(g,n,rng,60,K):
            i=inv(h,n)
            if i not in seen: seen.add(i); pool.append((h,n))
            if len(seen)>12: break
    rng.shuffle(pool); print('pool',len(pool))
    for nm in names:
        P,E=load(MUT[nm]); t0=time.time(); hit=None; k=0; r=random.Random(1); C=Checker(P,E,True); C0=Checker(P,E,False)
        while time.time()-t0<sec and not hit and k<4*len(pool):
            g,n=pool[k%len(pool)]; k+=1; M=len(g); K=edges(g)
            for tag,U in (('true',T),('noise',noisy(K,M,n,r,.4,2))):
                try: f=C.check(shuffle(g,n,r),n,U,tag,2,r)
                except Exception as e: f=[('EXC',repr(e))]
                if f: hit=(f[0][0],)+tuple(f[0][1:8]); break
        print('%-32s'%nm,'CAUGHT after %d graphs %s'%(k,hit) if hit else 'NOT CAUGHT in %d graphs'%k,'%.0fs'%(time.time()-t0),flush=True)
