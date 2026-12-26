import sys,os; P0=os.path.dirname(os.path.abspath(__file__)); cl=sys.argv[7]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
for q in json.load(open(FJ))['steps']: L.discard((q[0],q[1]))
for v in sorted(L,key=lambda v:-w(v)):
    if v[0]+str(size[v])==cl: print('1800',*v,'  #w',w(v))
