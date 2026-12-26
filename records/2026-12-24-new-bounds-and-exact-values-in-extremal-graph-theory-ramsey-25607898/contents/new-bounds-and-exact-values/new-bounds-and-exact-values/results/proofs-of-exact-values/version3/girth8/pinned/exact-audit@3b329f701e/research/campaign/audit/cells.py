G8={(8,11):23,(8,13):26,(8,14):28,(9,13):28,(10,12):28,(9,15):31,(10,14):31,(9,16):33,(10,15):33,(11,14):33,(11,15):35,(12,15):37,(12,16):39,(13,15):39}
import csv,os
R=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../results')
EL10={(7,11),(7,12),(8,12),(8,13),(8,14),(9,14),(9,15),(10,18),(11,17),(12,17),(12,18),(12,19),(13,21),(13,22),(14,22),(15,25),(16,26),(17,28)}
G8={k:v for k,v in G8.items() if k!=(8,14)}
G10={(int(r['m']),int(r['n'])):int(r['ex']) for r in csv.DictReader(open(R+'/bipartite-girth10-rect/certified_upper.csv'))}
EL10V={k:G10[k] for k in EL10}
G10={k:v for k,v in G10.items() if k not in EL10}
def witness(fam,m,n):
    import glob
    p='b46' if fam=='g8' else 'b468'
    d='bipartite-girth8-rect' if fam=='g8' else 'bipartite-girth10-rect'
    g=glob.glob(f'{R}/{d}/certs/{p}_m{m}_n{n}_e*.g6'); return g[0] if g else None
