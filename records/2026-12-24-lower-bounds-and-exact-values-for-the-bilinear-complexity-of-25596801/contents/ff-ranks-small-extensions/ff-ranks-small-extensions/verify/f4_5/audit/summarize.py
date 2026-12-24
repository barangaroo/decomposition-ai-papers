import glob,re,collections
# search REPORT.md Step 4 table: (MI cosets, MI mon orbits) for ordered pairs
SW={(0,0):(49868,12480),(0,1):(38656,9664),(0,2):(36752,9188),(0,3):(21656,5424),
    (1,0):(48320,9664),(1,1):(38328,7680),(1,2):(36196,7252),(1,3):(21860,4372),
    (2,0):(45940,9188),(2,1):(36196,7252),(2,2):(34730,6962),(2,3):(21370,4274),
    (3,0):(43312,5424),(3,1):(34976,4372),(3,2):(34192,4274),(3,3):(18920,2378)}
A={0:4,1:5,2:5,3:8}
hdr={};agg=collections.defaultdict(lambda:[0,0,0,10**9,0,0,0,0.0])
for f in sorted(glob.glob('run_q4_*_p*.log')):
    t=open(f).read()
    m=re.search(r'pair\((\d),(\d)\) .*MI_sigma=(\d+) MI_cosets=(\d+) \(=MI_sigma/\|A_b\|: (\w+)\) mon_orbits=(\d+) orbits_used=(\d+)',t)
    a,b=int(m[1]),int(m[2]); hdr[(a,b)]=(int(m[3]),int(m[4]),m[5],int(m[6]),int(m[7]))
    d=re.search(r'DONE .*orbits_searched=(\d+) total_solutions=(\d+) minI=(\d+) maxI=(\d+) sumI=(\d+) nodes=(\d+) selftest_fail=(\d+)',t)
    g=agg[(a,b)]; g[7]+=1
    if d:
        g[0]+=int(d[1]);g[1]+=int(d[2]);g[3]=min(g[3],int(d[3]));g[4]=max(g[4],int(d[4]));g[5]+=int(d[6]);g[6]+=int(d[7])
        rt=re.search(r'real ([\d.]+)',t); g[2]+= float(rt[1]) if rt else 0
        g[7]+=100
tot=[0]*4; allok=True
print('pair | MI_sigma | MI_cosets(a,b) search | mon_orbits search | MI_cosets(b,a)=MI_sigma/|A_a| search | orbits_used | parts_done | searched | solutions | minI maxI | nodes | selftest_fail | cpu_s')
for (a,b),(ms,mc,ok,mo,ou) in sorted(hdr.items()):
    g=agg[(a,b)]; ba=ms//A[a]
    c1=(mc,mo)==SW[(a,b)] and ms%A[a]==0 and ba==SW[(b,a)][0] and ok=='ok'
    allok&=c1
    print(f'({a},{b}) | {ms} | {mc} {SW[(a,b)][0]} | {mo} {SW[(a,b)][1]} | {ba} {SW[(b,a)][0]} | {ou} | {g[7]//100}/6 | {g[0]} | {g[1]} | {g[3]} {g[4]} | {g[5]} | {g[6]} | {g[2]:.0f} | match={c1}')
    tot[0]+=ou; tot[1]+=g[0]; tot[2]+=g[1]; tot[3]+=g[2]
ordered=sum(h[1] for h in hdr.values())+sum(hdr[(a,b)][0]//A[a] for (a,b) in hdr if a<b)
print('orbits_used total',tot[0],'searched',tot[1],'solutions',tot[2],'cpu_s',round(tot[3]),'ordered MI cosets total',ordered,'(search 561272)','all header counts match search:',allok)
