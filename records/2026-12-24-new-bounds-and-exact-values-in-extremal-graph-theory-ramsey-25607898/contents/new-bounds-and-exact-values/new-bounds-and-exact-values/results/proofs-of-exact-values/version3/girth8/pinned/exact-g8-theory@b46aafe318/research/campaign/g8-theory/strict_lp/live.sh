# live.sh m n e PAIR JOBS LIMITS : closes one leftover pair with the audit thread's liverun.py (types that are still possible, for all vertices, in the CNF)
D=/tmp/claude-0/s/367171328974/scratchpad/t30/research/campaign/g8-theory/order63/L_$1_$2; mkdir -p $D; cd $D; [ -f gaps_$1_$2_$3.json ] || python3 - $1 $2 $3 <<'X'
import sys,json,ast
m,n,e=map(int,sys.argv[1:]); f=lambda s:sorted(k for k,v in ast.literal_eval(s.strip()).items() for _ in range(v))
json.dump([[f(a),f(b)] for a,b in (l.split('|') for l in open('../x_%d_%d/pairs_%d_%d_%d.txt'%(m,n,m,n,e)))],open('gaps_%d_%d_%d.json'%(m,n,e),'w'))
X
(cd ../x_$1_$2; G8BOUNDS=$PWD/inputs.csv python3 -c "
import bounds
print('m,n,ex_at_most'); [print(*k,v,sep=',') for k,v in sorted(bounds.core($1,$2).items())]") > minimal_$1_$2.csv
python3 /tmp/claude-0/s/367171328974/scratchpad/audx/research/campaign/audit/lp-referee/liverun.py $D $1 $2 $3 $4 $5 $6
