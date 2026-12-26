"""Which assumed bounds matter: for each assumed value, drop it (keep the rest), recompute U, and list the pairs of order 63 whose bound, or whose inputs read by the enumeration, change."""
import sys,json,os;sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
import chain,wide
A=json.load(open('order63/assumed.json'))
def table(assume,own=True):
    led,c,o=wide.load('order63/out',assume)
    return chain.bounds(c,63,62)
base=table(A);print('pairs with U > 90:',{(a,63-a):base[a,63-a] for a in range(1,32) if base[a,63-a]>90})
for k in range(len(A)):
    U=table(A[:k]+A[k+1:]);d=sorted((a,b,base[a,b],U[a,b]) for a,b in U if a<=b and U[a,b]!=base[a,b])
    print('without',A[k],':',len(d),'bounds weaker;',[x for x in d if x[0]+x[1]<=62][:12])
    print('     read (some entry inside) by:',[f'({a},{63-a})' for a in range(1,32) if any(x[0]<=a and x[1]<=63-a and x[0]+x[1]<63 for x in d)])
