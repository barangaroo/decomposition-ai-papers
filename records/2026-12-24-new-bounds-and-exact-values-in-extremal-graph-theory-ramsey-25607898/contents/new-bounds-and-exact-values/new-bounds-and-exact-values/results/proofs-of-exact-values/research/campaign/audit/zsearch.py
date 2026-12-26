import subprocess,json,sys,concurrent.futures as cf,time
Q=['"girth" bipartite extremal exact','"rectangular Zarankiewicz"','"Zarankiewicz"','"ex(m,n"','"C4,C6"','"{C4,C6}"','"C4, C6"','"C_4, C_6"','"girth at least 8"','"girth at least 10"','"girth 8" bipartite','"girth 10" bipartite','"extremal graphs" girth bipartite','"forbidden even cycles"','"even cycles" bipartite Turan','"Turan numbers" bipartite cycles','"bipartite graphs" girth "exact values"','"generalized quadrangle" subgraph extremal','"Afzaly" McKay','"A006856"','"hexagon-free"','"C4-free" bipartite','"Erdos Problem 552"','"Erdős Problem 552"','"Erdos 552"','"Erdos Problem 85"','"quadrilateral" star Ramsey','"R(C4"','"R(C_4"','"C4" "star" Ramsey','"polarity graph"','"DS1" Ramsey','"ramsey-cells"','"Ramsey numbers" exact cake_lpr','"cake_lpr"','"LRAT" extremal graph','"girth" SAT certificate','"linear hypergraph" girth extremal','"incidence" "girth" "maximum number of edges"','"Zarankiewicz" 2026','"partial linear space" maximum','"LDPC girth" maximum edges small','"decomposition.ai"','"high girth bipartite"','"Turán" "SAT"','"bipartite Turán"','"extremal" "girth" OEIS']
def run(q):
    for t in range(5):
        r=subprocess.run(['curl','-s','-G','https://zenodo.org/api/records','--data-urlencode','q='+q,'-d','sort=mostrecent','-d','size=25'],capture_output=True,text=True).stdout
        try: d=json.loads(r); return q,d['hits']['total'],[(h['id'],h['created'][:10],h['metadata']['title'],[c['name'] for c in h['metadata'].get('creators',[])][:2],h['metadata'].get('description','')) for h in d['hits']['hits']]
        except Exception as e: err=r[:200]; time.sleep(8*(t+1))
    return q,'FAILED '+err,[]
seen={}
with cf.ThreadPoolExecutor(2) as ex:
    for q,t,h in ex.map(run,sys.argv[2:] or Q):
        print('##',q,t)
        for i in h:
            if i[0] not in seen: seen[i[0]]=i; print('  ',i[0],i[1],i[2][:130],i[3])
json.dump(list(seen.values()),open(sys.argv[1],'w'))
