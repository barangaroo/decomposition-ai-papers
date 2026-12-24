"""strong.csv: settled cells (m>=18) with one-sided verdicts. strong.py ubfile iterfile [firstfile]"""
import csv,json,sys,os
S='/tmp/claude-0/s/905588967860/scratchpad/'
rd=lambda f:{tuple(map(int,k.split(','))):v for k,v in json.load(open(f)).items()}
U=rd(sys.argv[1]); I=rd(sys.argv[2]); W={k:v[0] for k,v in rd(S+'lb2.json').items()}
B={(int(r['m']),int(r['n'])):(int(r['lb']),int(r['ub'])) for r in csv.DictReader(open('base.csv'))}
F=rd(sys.argv[3]) if len(sys.argv)>3 and os.path.exists(sys.argv[3]) else {}
O={(int(r['m']),int(r['n'])):r['onesided_from_published'] for r in csv.DictReader(open('onesided.csv'))}
w=csv.writer(open('strong.csv','w')); w.writerow('m n z base_lb base_ub one_sided iterated_one_sided_ub iterated_reaches_z verdict'.split()); T={}
leave=lambda P,L,z:P*(P-1)//2-((L-z%L)*(z//L)*(z//L-1)//2+(z%L)*(z//L+1)*(z//L)//2)
for k in sorted(B):
    if k[0]<18 or k not in U or U[k]!=W[k] or B[k][0]==B[k][1]: continue
    z=U[k]; i=I.get(k,B[k][1]); f=O.get(k,F.get(k,'?'))
    if i>z: v='COUNTS: needs two-sided system or SAT'
    elif B[k][1]==z: v='NEW MATRIX (upper bound published)'
    elif B[k][0]<z: v='elementary counting + new matrix'
    else: v='elementary (one-sided counting)'
    w.writerow([*k,z,*B[k],f or 'no',i,i<=z,v]); T.setdefault(v,[]).append(f'({k[0]},{k[1]})={z}[{B[k][0]},{B[k][1]}|it {i}] leave {leave(*k,z)}/{leave(k[1],k[0],z)}')
for v in T: print(len(T[v]),v,'\n  ','; '.join(T[v]))
