import json,re,sys
S='/tmp/claude-0/s/905588967860/scratchpad/'; W=json.load(open(S+'lb2.json'))
K=[tuple(map(int,x)) for x in re.findall(r'^\((\d+),(\d+)\) z=(\d+)',open(sys.argv[1]).read(),re.M)]
with open('witnesses.txt','w') as f:
    for m,n,z in K:
        e,B,s=W[f'{m},{n}']; assert e==z
        f.write(f'{m} {n} {e} {s}\n'+''.join(''.join('1' if b>>j&1 else '0' for j in range(n))+'\n' for b in B))
