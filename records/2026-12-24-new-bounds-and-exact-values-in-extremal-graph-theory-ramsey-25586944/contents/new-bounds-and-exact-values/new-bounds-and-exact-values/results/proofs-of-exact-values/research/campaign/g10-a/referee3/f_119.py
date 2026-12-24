"""Check 6: run119.job's CNF versus (a) the ledger hash of the 5 cubes solved earlier, (b) lines of runs119_a.csv, (c) an own semantic reading of the CNF."""
import csv,os,re; from ref_u import GA; from sv import sha,W; import sys; sys.path.insert(0,GA); import henc
P=(3,)*12
def cnf(t): f=W+'q.cnf'; henc.build(23,32,P,henc.parse(','.join(map(str,P)),t)[1])[0].write(f); h=sha(f); os.remove(f); return h
L=[r for r in csv.DictReader(open(GA+'/combo_23_32/list119.csv'))]; H={(r['pdist'],r['types']):cnf(r['types']) for r in L}; print('distinct CNFs',len(set(H.values())))
old=[r for r in csv.reader(open(GA+'/runs_23_32.csv')) if r[0]=='cube']; print('ledger cubes',len(old),'hash equal',[H.get((r[2],r[3]))==r[4] for r in old])
new=[r for r in csv.reader(open('/tmp/claude-0/s/351210180451/scratchpad/runs119_a.csv'))]; print('new runs',len(new),'in list',all((r[2],r[3]) in H for r in new),'hash equal',sum(H[r[2],r[3]]==r[4] for r in new),{r[7] for r in new})
s=open(GA+'/combo_23_32/run119.py').read(); print(re.findall(r'henc\.build.*',s))
