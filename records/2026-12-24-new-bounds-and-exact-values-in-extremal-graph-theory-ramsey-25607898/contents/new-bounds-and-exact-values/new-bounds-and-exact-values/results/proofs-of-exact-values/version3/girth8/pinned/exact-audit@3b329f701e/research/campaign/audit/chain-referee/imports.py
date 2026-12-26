"""imports.py CHAINDIR WORK: for every implication, which local .py files are imported (transitively) by its listed code files but are NOT in its `files`, i.e. neither pinned nor in the cache key."""
import ast,os,sys
CH,W=map(os.path.abspath,sys.argv[1:3]); sys.path.insert(0,CH)
import chain as C, adapters as A
B=dict([(l,b) for b,ls in C.SRC for l in ls]); P='research/campaign/'
where={k:W+'/'+b.replace('/','_') for k,b in B.items() if os.path.isdir(W+'/'+b.replace('/','_')+'/'+P+k)}
A.g8hard=lambda root:[]; C.A.g8hard=A.g8hard
def mods(f,seen):
    f=os.path.abspath(f)
    if f in seen: return seen
    seen.add(f)
    for x in ast.walk(ast.parse(open(f).read())):
        for n in ([a.name for a in x.names] if isinstance(x,ast.Import) else [x.module] if isinstance(x,ast.ImportFrom) and x.module else []):
            q=os.path.join(os.path.dirname(f),n.split('.')[0]+'.py')
            if os.path.exists(q): mods(q,seen)
    return seen
D={}
for i in C.load(where)+C.local():
    have={os.path.abspath(f.partition('#')[0]) for f in i['files']}; need=set()
    for f in have:
        if f.endswith('.py'): mods(f,need)
    D.setdefault(i['src'],[set(),set()]); D[i['src']][0]|={C.short(f) for f in need-have}; D[i['src']][1]|={os.path.basename(f) for f in have if f.endswith('.py')}
for s,(miss,have) in sorted(D.items()): print('%-34s listed %-60s NOT LISTED %s'%(s,sorted(have),sorted(miss)))
