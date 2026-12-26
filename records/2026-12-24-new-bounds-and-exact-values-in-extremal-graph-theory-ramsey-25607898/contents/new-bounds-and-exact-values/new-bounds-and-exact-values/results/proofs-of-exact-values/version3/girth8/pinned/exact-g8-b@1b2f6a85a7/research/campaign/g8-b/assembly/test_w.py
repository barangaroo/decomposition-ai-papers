"""Tests of the Lemma D6 route (argument V: Lemma D7) in assemble.py (made-up ledgers in WORK): one complete pattern counts as closed; one case missing, one wrong hash or one SAT row does not.  Run from g8-b/ with ZAR, COL4, LEDGERS, WORK set."""
import sys,os,csv,json,subprocess
K='V' if 'V' in sys.argv[1:] else 'W'
sys.argv=['x','26','29','94','assembly/26_29','assembly/routes_26_29.json','--jobs','1']; sys.path.insert(0,'assembly')
import assemble as a
W=os.environ['WORK']; pat='01 02 13 23 45 46 57 67'
o=subprocess.run([sys.executable,'-c','''
import sys,json; sys.argv=['runW.py','x','1','1']
import run%s as q; print(json.dumps([[q.name(c),q.sha(c)] for c in q.allcases() if q.name(c).split(' |')[0]==%r]))'''%(K,pat)],cwd=os.environ['COL4'],capture_output=True,text=True); H=json.loads(o.stdout)
def w(name,rows):
    f=W+'/w.csv'; h=csv.writer(open(f,'w')); h.writerow('cell,case,cnf_sha,proof_sha,proof_bytes,verdict,seconds'.split(','))
    for n,s,v in rows: h.writerow(['26,8,92,3,1',n,s,'ab'*32,1,v,1])
    del h; r={'kind':'U','cell':'26,8,92,3,1','only':'no2','csv':[W+'/u.csv'],K.lower():[f]}; print(name,a.route(r),flush=True)
L=[x for x in csv.DictReader(open(os.environ['LEDGERS']+'/mine.csv')) if x['verdict'][0]=='s' and '2' not in x['case'].split('|')[-1]][:4]
h=csv.DictWriter(open(W+'/u.csv','w'),list(L[0])); h.writeheader(); h.writerows(L); del h
V='s VERIFIED UNSAT'; g=[(n,s,V) for n,s in H]
w('pattern complete (1 closed, INCOMPLETE):',g); w('one case missing (0 closed):',g[1:]); w('one hash wrong (0 closed):',[(g[0][0],'0'*64,V)]+g[1:]); w('one SAT row (0 closed):',g+[(g[0][0],g[0][1],'SAT')])
# rows of the other route (same case names, other CNF) put into the U ledger must not close any U case: 4 rows with good hashes, 1 more case "verified", hashes still 4
m=[(n,s) for n,s in H if n in {x['case'] for x in csv.DictReader(open(os.environ['LEDGERS']+'/run_U_26_29.csv'))}]; print('names shared with U rows:',len(m))
if K=='V': h=csv.DictWriter(open(W+'/u.csv','w'),list(L[0])); h.writeheader(); h.writerows(L+[dict(L[0],case=n,cnf_sha=s) for n,s in m[:1]]); del h; w('V row in the U ledger (0 closed):',g[1:])
