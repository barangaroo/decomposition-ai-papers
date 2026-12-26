cd /tmp/ref_ml/research/campaign/audit/lp-referee; P=/home/user/decomposition.ai/research/campaign/g8-28-30-l5/maxlive.py
cp maxlive_28_30_101_5.json /tmp/ref_ml/t/J; cp maxlive_28_30_101_5.csv /tmp/ref_ml/t/L
for k in badk_low hash verdict swap Pneg Pweak dup top forged; do cp /tmp/ref_ml/t/J maxlive_28_30_101_5.json; cp /tmp/ref_ml/t/L maxlive_28_30_101_5.csv
python3 - $k <<'X'
import json,sys
k=sys.argv[1]; f='maxlive_28_30_101_5.json'; J=json.load(open(f)); S=J['steps']; q=[i for i,x in enumerate(S) if x[2]=='Q']; p=[i for i,x in enumerate(S) if x[2]=='P']; c='maxlive_28_30_101_5.csv'
if k=='badk_low': S[q[0]][3][0]-=1
if k=='hash': S[q[0]][3][1]='0'*64
if k=='verdict':
    t=open(c).read().split('\n'); t[0]=t[0].replace('s VERIFIED UNSAT','s SATISFIABLE'); open(c,'w').write('\n'.join(t))
if k=='swap': S.insert(0,S.pop(q[0]))
if k=='Pneg':
    y=S[p[0]][3]; r=next(z for z in y if z[0][0] in('two','three')); r[1]=-r[1]
if k=='Pweak': S[p[0]][3]=[[z,0] for z,_ in S[p[0]][3]]
if k=='dup': S.insert(1,S[0])
if k=='top': S.insert(0,['row','3:3.3 3:3.3 3:3.3','S','0'*64])
if k=='forged': S[p[0]][2:]=['Q',[p[0],'0'*64]]; open(c,'a').write(';'.join([S[p[0]][0],S[p[0]][1],str(p[0]),'0'*64,'x','1','s VERIFIED UNSAT','1'])+'\n')
json.dump(J,open(f,'w'))
X
echo "== $k: $(nice python3 $P . /tmp/dir28 28 30 101 5 check 2>&1 | tail -3 | cut -c1-200)"; done
# -O with junk
python3 - <<'X'
import json; f='maxlive_28_30_101_5.json'; J=json.load(open('/tmp/ref_ml/t/J')); exec("import re")
o=json.load(open('/tmp/ref_ml/t/J')); J['steps']=[]; json.dump(J,open(f,'w'))
X
echo "== empty steps: $(nice python3 $P . /tmp/dir28 28 30 101 5 check 2>&1|tail -1)"
cp /tmp/ref_ml/t/J maxlive_28_30_101_5.json; cp /tmp/ref_ml/t/L maxlive_28_30_101_5.csv
