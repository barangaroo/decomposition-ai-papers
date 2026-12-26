"""final7.py AUDIT DIR m n e PAIR make | check : the whole proof of a pair whose last root types were refuted by subv.py.
pair_t_PAIR_final.json: k0 (the V steps start from the state after k0 steps of live_*.json), k1 >= k0 (steps of live_*.json that are used in all), V = list of [type, GR] refuted by subv.py from state k0, P = LP steps after that ([side,type,y]).
check: 1. replay of the first k1 steps of live_*.json: LP steps in integers, CNF hashes of the R steps regenerated and looked up in live_*.csv; 2. subv check of every V; 3. the P steps in integers; 4. some degree class is empty.  m = n, R = C and symmetric bounds: every removal is made on both sides."""
import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); MD=sys.argv[7]; EX=sys.argv[8:]; sys.argv=sys.argv[:7]+['x']; FF='pair_%s_%s_%s_%s_final.json'%tuple(sys.argv[3:7])
if MD=='check': os.environ['K0']=str(json.load(open(FF))['k0']) if 'json' in globals() else str(__import__('json').load(open(FF))['k0'])
exec(open(P0+'/subv.py').read().split("\nif __name__=='__main__':")[0]); assert SYM
def left(Q0,V): M=TL(Q0); [M.discard(('row',f)) for f,_ in V]; return M
if MD=='make':                                    # make 'TYPE@GR' ..
    V=[x.split('@') for x in EX]
    for f,g in V: globals()['GR']=g; r=check(('row',f)); print(f,g,r,flush=True); assert r[0]
    Q=TL(ALL); [Q.discard((q[0],q[1])) for q in base]; M=L=left(Q,V); st=[]; hm=[]; lp(M,st,hm)         # cert() and exact() of maxtwo.py read the global L; print('live',len(M),show(M),'FINISHED' if finished(M) else 'OPEN')
    json.dump(dict(R=R,C=C,k0=k0,k1=len(base),V=V,P=[[s,f,y] for s,f,_,y in st],finished=finished(M)),open(FF,'w')); sys.exit()
J=json.load(open(FF)); assert [J['R'],J['C'],J['k0']]==[R,C,k0]
Q=TL(ALL); H=[frozenset(Q)]; ld=ledger(); c=Counter()
assert k0<=J['k1']<=len(base)
for s0,f,kind,y in base[:J['k1']]:
    v=(s0,f); assert v in Q
    if kind=='P':                                 # exact() of maxtwo.py uses the global L
        L=Q; assert exact(v,y)
    else: assert kind=='R'; k,h0=y; assert 0<=k<len(H) and ld[s0,f,k][3]==h0==hashlib.sha256(cnfR(v,H[k])[0].text().encode()).hexdigest()
    c[kind]+=1; Q.discard(v); H.append(frozenset(Q))
assert H[k0]==L0; print('base',J['k1'],'steps',dict(c),'PASS',flush=True)
for f,g in J['V']: GR=g; r=check(('row',f)); print('root',f,'groups',g or 'all','PASS' if r[0] else 'OPEN',dict(r[1]),flush=True); assert r[0]
M=left(Q,J['V'])
for s0,f,y in J['P']: v=(s0,f); assert v in M; L=M; assert exact(v,y); M.discard(v)
print(t,'pair',PK,'LP steps at the end',len(J['P']),show(M),'PAIR PASS' if finished(M) else 'OPEN')
