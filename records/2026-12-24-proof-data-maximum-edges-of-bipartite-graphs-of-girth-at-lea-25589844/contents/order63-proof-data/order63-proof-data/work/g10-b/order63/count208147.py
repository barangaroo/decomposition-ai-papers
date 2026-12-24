"""Count the second runs of the 1018 leaves of root 208147 from second_ledgers_208147.json: [machine, branch, commit, path, leaf list]. Each ok row needs a machine other than the first solver, verdict, equal CNF hash."""
import json,subprocess
LINE='s VERIFIED UNSAT';K=lambda x:json.dumps(x['choices']);R={K(x):x for x in json.load(open('split_208147.json'))['leaves']};sec=set();bad=[];neq=0
for w,b,c,p,l in json.load(open('second_ledgers_208147.json')):
    L=[json.loads(x) for x in open(l)];n=0
    for t in subprocess.run(['git','show',f'{c}:{p}'],capture_output=True,text=True,check=True).stdout.splitlines():
        if not t[:1].isdigit(): continue
        if ';' in t: x=t.split(';');i=int(x[0]);ok=x[1]=='UNSAT' and x[2]==LINE and x[3]==L[i]['cnf_sha'];eq=x[5]=='1'
        else: x=t.split(',');i=int(x[0]);ok=x[1:4]==['1','20','1'] and x[6]==LINE;eq=x[4]=='1'
        y=L[i];ok=ok and y['first']!=w and R[K(y)]['cnf_sha']==y['cnf_sha']
        if ok: n+=1;sec.add(K(y));neq+=not eq
        else: bad.append((w,l,i))
    print(w,l,p.split('/')[-1],'ok',n)
print('leaves',len(R),'with a second machine',len(sec),'missing',len(set(R)-sec),'other proof',neq,'rows not ok',bad)
