"""sub1521.py K LIMIT : last sub-case of (15,21)@54: cube (5;2,2,2,2,2), exactly one row of degree 5, and exactly K further rows of degree 4.
Complete: 54 = 5 + sum of 14 rows of degree <= 4 and >= 2 (= 54-U(14,21)), so 3K' <= ... K ranges over 7..12 (49 <= 4K+3(14-K) gives K>=7; 49 >= 4K+2(14-K) gives K<=10)."""
import sys,csv,drive,os
from aenc import *; from bounds import Table
K,lim=int(sys.argv[1]),int(sys.argv[2]); T=Table('g8')
for r in csv.DictReader(open('cert_g8.csv')):
    if r['status']=='UNSAT': T.setcert(int(r['m']),int(r['n']),int(r['E'])-1)
m,n,E=15,21,54; F,X=encode('g8',m,n,E,T.U); c=(5,2,2,2,2,2); apply_cube(F,X,c); root_choice(F,X,c)
for k,v in ((5,1),(4,K+1)):
    L=[F.rows[r].ge(k) for r in range(m)]; assert all(type(x) is int for x in L); count_bits(F,L,v,v)
r=drive.solve(F,lim); print(m,n,E,'rows of degree 4:',K,r['status'],r.get('verdict',''),r['solve_s'],flush=True)
if r['status']=='UNSAT': open('cubes_g8.csv','a').write(','.join(map(str,['g8',m,n,E,' '.join(map(str,c))+' a=1-1 b=%d'%K,'UNSAT',r['verdict'],r['cnf_sha'],r['proof_sha'],r['proof_bytes'],r['solve_s']]))+'\n')
