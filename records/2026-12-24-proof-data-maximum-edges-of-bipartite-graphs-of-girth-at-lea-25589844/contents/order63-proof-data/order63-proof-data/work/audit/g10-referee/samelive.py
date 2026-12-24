"""samelive.py THEORYDIR CELL ALTERED : are the refuted configurations, and the live sets each CNF assumed, the same structures when a prior cell is removed?  (Theirs in both runs, plus my live set in the altered run.)"""
import sys,os,io,contextlib
TD=sys.argv[1]; src=open('cfg.py').read(); src=src[:src.index("L,_=lives(len(sat))")]; O=[]
for f in sys.argv[2:4]:
    g={'__file__':os.path.abspath('cfg.py'),'__name__':'x'}; sys.argv=['cfg.py',TD,f]
    with contextlib.redirect_stdout(io.StringIO()): exec(src,g)
    O.append(g)
a,b=O; ref=[(z['side'],a['th'][z['side']][z['config']]) for z in a['sat']]; print('refuted roots',len(ref),'; same number means same structure in the altered list:',all(b['th'][z['side']][z['config']]==r[1] for z,r in zip(b['sat'],ref)))
for k in sorted({z['after'] for z in a['sat']}):
    d={x:{r for s,r in ref[:k] if s==x} for x in (0,1)}; A=a['live2'](set(a['th'][0])-d[0],set(a['th'][1])-d[1]); B=b['live2'](b['me'][0].F-d[0],b['me'][1].F-d[1]); print('after',k,': live in the file',[len(x) for x in A],'; mine without the prior cell',[len(x) for x in B],'; contained:',B[0]<=A[0] and B[1]<=A[1])
