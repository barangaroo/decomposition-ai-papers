"""prior status per settled cell. CORE = its upper (or lower) bound does not follow by one row/column deletion from published bounds plus OTHER new cells."""
import json,csv,sys
S='/tmp/claude-0/s/905588967860/scratchpad/'
U={tuple(map(int,k.split(','))):v for k,v in json.load(open(sys.argv[1])).items()}
L={tuple(map(int,k.split(','))):v[0] for k,v in json.load(open(S+'lb2.json')).items()}
imp={(int(r['m']),int(r['n'])):(int(r['lb']),int(r['ub'])) for r in csv.DictReader(open('base.csv'))}
s=lambda a,b:(min(a,b),max(a,b))
w=[k for k in sorted(imp) if k in U and U[k]==L[k] and imp[k][0]<imp[k][1]]
rows=[]
for m,n in w:
    z=U[m,n]; pl,pu=imp[m,n]; why=[]
    b=lambda a,c:min(imp.get(s(a,c),(0,10**9))[1],U.get(s(a,c),10**9))
    if pu==z: why.append('upper published')
    elif b(m-1,n)*m//(m-1)<=z and s(m-1,n) in imp: why.append(f'upper: deletion from ({s(m-1,n)[0]},{s(m-1,n)[1]})<={b(m-1,n)}')
    elif b(m,n-1)*n//(n-1)<=z: why.append(f'upper: deletion from ({s(m,n-1)[0]},{s(m,n-1)[1]})<={b(m,n-1)}')
    else: why.append('upper: own certificate')
    why.append('lower published' if pl==z else 'lower: new matrix')
    rows.append((m,n,z,pl,pu,*why))
csv.writer(open(sys.argv[2],'w')).writerows([('m','n','z','published_lb','published_ub','upper_from','lower_from')]+rows)
for r in rows: print(*r)
