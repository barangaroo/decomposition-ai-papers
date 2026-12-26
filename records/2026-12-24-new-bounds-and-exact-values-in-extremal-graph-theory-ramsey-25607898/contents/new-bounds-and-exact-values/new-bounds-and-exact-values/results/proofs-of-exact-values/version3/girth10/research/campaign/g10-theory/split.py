"""Recursive case split of one root CNF (README section 4, 'Splitting'). A case fixes the column type of some distance-3 columns. The base CNF contains, for each such column j, the clause
'one of choices 0..nq-1'. The choices may overlap in a model; a model of the base CNF stays a model when, for each column, one true choice is kept and the others are set false, because enc.cpp uses the
choice variables positively only in the at-least-one clause. So every model gives a model of some case. Case = base spec plus forbidden pairs (j,z,j,z), i.e. unit clauses 'not choice z', for all z but the
chosen one. Usage: split.py reprove CELLFILE   (solve every leaf of every split root again with cake_lpr; needs G10WORK)"""
import time,hashlib,sys,os,json
import local
ALL='all leaves verified'; LINE='s VERIFIED UNSAT'
def sections(spec):
    """(lines, index of the line with the number of forbidden pairs, {column: number of choices}, forbidden pairs)"""
    ln=spec.split('\n');m=int(ln[0].split()[0]);i=1+m+6+1;i+=1+int(ln[i])+2;i+=1+int(ln[i])
    ns=int(ln[i]);cols={}
    for x in ln[i+1:i+1+ns]: a,b=x.split()[:2];cols[int(a)]=int(b)
    i+=1+ns;nf=int(ln[i]);return ln,i,cols,[tuple(map(int,x.split())) for x in ln[i+1:i+1+nf]]
def case(spec,choices):
    ln,i,cols,fb=sections(spec);ex=[f'{j} {z} {j} {z}' for j,q in choices for z in range(cols[j]) if z!=q]
    return '\n'.join(ln[:i]+[str(len(fb)+len(ex))]+ln[i+1:i+1+len(fb)]+ex+ln[i+1+len(fb):])
def certify_split(spec,leaf,budget,work,heap=1500):
    """leaf: seconds per leaf. Result dict like certify(); 'leaves' = [{choices:[[col,choice],...], cnf_sha, proof_sha, ...}]"""
    t0=time.time();_,_,cols,fb=sections(spec);bad=set(fb)|{(c,d,a,b) for a,b,c,d in fb};leaves=[]
    def left(j,ch): return sum(all((j,z,a,b) not in bad for a,b in ch) for z in range(cols[j]))
    st=[[]];rc=20
    while st:
        if time.time()-t0>budget: rc=0;break
        ch=st.pop()
        q=local.certify(case(spec,ch),leaf if ch else 1,work,heap=heap)
        if q['rc']==20 and q['verdict']=='s VERIFIED UNSAT': leaves.append(dict(choices=ch,**q));continue
        if q['rc']==10: rc=10;break
        fr=[j for j in cols if cols[j]>1 and j not in dict(ch)]
        if not fr or q['rc']==20: rc=0;break
        j=min(fr,key=lambda j:(left(j,ch)<2,left(j,ch)))
        st+=[ch+[[j,z]] for z in range(cols[j])]
    return dict(rc=rc,verdict=ALL if rc==20 else 'split unfinished',cnf_sha=hashlib.sha256(local.encode(spec)).hexdigest(),leaves=leaves,seconds=round(time.time()-t0,2))
def split_parallel(spec,pool_size,leaf,work,log=print,start=()):
    """like certify_split, cases solved in parallel, without a time budget; the leaf limit doubles when no column is left to branch on"""
    from multiprocessing import Pool
    t0=time.time();_,_,cols,fb=sections(spec);bad=set(fb)|{(c,d,a,b) for a,b,c,d in fb};leaves=[]
    left=lambda j,ch:sum(all((j,z,a,b) not in bad for a,b in ch) for z in range(cols[j]))
    def kids(ch):
        fr=[j for j in cols if cols[j]>1 and j not in dict(ch)]
        if not fr: return None
        j=min(fr,key=lambda j:(left(j,ch)<2,left(j,ch)));return [ch+[[j,z]] for z in range(cols[j])]
    todo=[(ch,leaf) for ch in kids([])];run=0
    import queue;Q=queue.Queue()
    with Pool(pool_size) as P:
        while todo or run:
            while todo and run<pool_size:
                ch,tl=todo.pop();run+=1;P.apply_async(_leaf,(spec,ch,tl,work),callback=Q.put,error_callback=Q.put)
            g=Q.get();run-=1
            if isinstance(g,BaseException): raise g
            ch,tl,q=g
            if q['rc']==20 and q['verdict']==LINE: leaves.append(dict(choices=ch,**q));log(f'  leaf {ch} {q["seconds"]}s; {len(leaves)} done, {len(todo)+run} open')
            elif q['rc']==10: return dict(rc=10,verdict='SAT',choices=ch)
            else:
                k=kids(ch);todo+=[(c,tl) for c in k] if k else [(ch,2*tl)]
    return dict(rc=20,verdict=ALL,cnf_sha=hashlib.sha256(local.encode(spec)).hexdigest(),leaves=leaves,seconds=round(time.time()-t0,2))
def _leaf(spec,ch,tl,work): return ch,tl,local.certify(case(spec,ch),tl,work,heap=1500)
def covers(leaves,cols):
    """do the leaves form a complete case tree?"""
    def go(L,d):
        if len(L)==1 and len(L[0])==d: return True
        if any(len(x)<=d for x in L): return False
        j=L[0][d][0]
        return all(x[d][0]==j for x in L) and {x[d][1] for x in L}==set(range(cols[j])) and all(go([x for x in L if x[d][1]==z],d+1) for z in range(cols[j]))
    return bool(leaves) and go([x['choices'] for x in leaves],0)
def check(entry,spec):
    """record complete and consistent: verdicts of root and leaves, base and leaf CNF hashes, full cover"""
    h=lambda s:hashlib.sha256(local.encode(s)).hexdigest()
    return (entry['verdict']==ALL and all(x.get('rc')==20 and x.get('verdict')==LINE and x.get('proof_sha') for x in entry['leaves'])
            and h(spec)==entry['cnf_sha'] and covers(entry['leaves'],sections(spec)[2]) and all(h(case(spec,x['choices']))==x['cnf_sha'] for x in entry['leaves']))
def reprove(entry,spec,tl,work):
    """rebuild, compare and solve again every leaf; True only if each is accepted by cake_lpr"""
    if not check(entry,spec): return False
    for x in entry['leaves']:
        q=local.certify(case(spec,x['choices']),tl,work,heap=1500)
        if (q['rc'],q['verdict'],q['cnf_sha'])!=(20,LINE,x['cnf_sha']): return False
    return True
if __name__=='__main__' and sys.argv[1]=='reprove':
    import chain
    r=json.load(open(sys.argv[2]))
    if 'sat' not in r: sys.exit('old batch format (sat_steps) or no refutations: not supported here')
    m,n,e=r['m'],r['n'],r['e'];cert=chain.ledger();D=os.path.dirname(sys.argv[2])
    for a,b in r['prior']: cert[a,b]=json.load(open(f'{D}/{a}_{b}.json'))['ex']
    U=chain.bounds(cert)
    if U.get((m,n))!=e: sys.exit('bounds differ')
    A=local.Cell(m,n,e,U);cells=[A,A if m==n else None]
    if r['mode']=='two-sided':
        import joint
        if m!=n: cells[1]=local.Cell(n,m,e,U)
        live=joint.Joint(*cells).live
    else:
        x0=r['side'];cells[x0]=A if x0==0 else local.Cell(n,m,e,U)
        def live(d): L=[[],[]];L[x0]=cells[x0].live({i for _,i in d});return L
    k=0
    for z in r['sat']:
        if 'leaves' not in z: continue
        d={(y['side'],y['config']) for y in r['sat'][:z['after']]};d|={(1-x,i) for x,i in d} if m==n else set()
        ok=reprove(z,cells[z['side']].spec(z['config'],live(d)[z['side']]),3600,os.environ['G10WORK']);k+=1;print(z['side'],z['config'],len(z['leaves']),'leaves','OK' if ok else 'FAILED',flush=True)
        if not ok: sys.exit(1)
    print(k,'split roots re-proved')
