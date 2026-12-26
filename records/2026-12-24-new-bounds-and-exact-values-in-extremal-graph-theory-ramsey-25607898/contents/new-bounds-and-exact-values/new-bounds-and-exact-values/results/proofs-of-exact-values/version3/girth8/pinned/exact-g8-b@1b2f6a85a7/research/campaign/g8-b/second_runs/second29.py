"""second29.py AUDIT DIR m n e PAIR JOBS LIMIT : second-machine run of all CNFs used by a livegen proof (run in a folder with live_m_n_e_PAIR.json and .csv).
Every CNF is built again from the state it refers to (livegen_s.py, the audit's encoder at 89c5fd8f), its sha256 is compared with proof and ledger, then cadical --lrat and cake_lpr (the audit's drive.solve), and the proof hash is compared."""
import sys,os; P0=os.environ['LIVEGEN']; AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
exec(open(P0).read().split("\nif __name__ == '__main__':")[0])
J=json.load(open(FJ)); assert [J['R'],J['C']]==[R,C]; led=ledger(); hist=[frozenset(L)]; jobs=[]
for s0,f,kind,y in J['steps']:
    v=(s0,f); assert v in L
    if kind=='R': jobs.append((v,*y))
    L.discard(v); hist.append(frozenset(L))
OUT='second_%s_%s.csv'%(t,PK); done={tuple(l.strip().split(';')[:3]) for l in open(OUT)} if os.path.exists(OUT) else set(); lk=threading.Lock(); st=Counter(); print(len(jobs),'CNFs,',len(done),'done',flush=True)
def go(q):
    v,k,h0=q; r0=led[(*v,k)]
    with lk: txt=cnfR(v,hist[k])[0].text()
    h=hashlib.sha256(txt.encode()).hexdigest()
    if not h==h0==r0[3]: print('HASH DIFFERS',v,k,flush=True); st['bad']+=1; return
    st['cnf']+=1; r=drive.solve(txt,int(AR[1])); same=r.get('proof_sha')==r0[4]
    with lk: open(OUT,'a').write(';'.join(map(str,[*v,k,h,r.get('proof_sha'),r.get('proof_bytes'),r.get('verdict'),r.get('solve_s'),'proof equal' if same else 'proof differs']))+'\n'); st[r.get('verdict') or r['status']]+=1; st['proof equal']+=same; print(*v,k,r['status'],r.get('verdict'),r['solve_s'],same,flush=True)
if __name__=='__main__':
    with ThreadPoolExecutor(int(AR[0])) as p: list(p.map(go,[q for q in jobs if (*q[0],str(q[1])) not in done]))
    print('END',dict(st))
