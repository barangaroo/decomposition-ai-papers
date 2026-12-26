import json
J=json.load(open('maxlive_28_30_101_5.json')); sat={}
for i,s in ((0,'row'),(1,'col')):
    for l in open(f'maxsat_28_30_101_5_{i}.csv'): r=l.strip().split(';'); sat[s,r[0]]=r
led={(r[0],r[1],int(r[2])):r for r in (l.strip().split(';') for l in open('maxlive_28_30_101_5.csv'))}
n=0
with open('cnf_list.csv','w') as f:
    f.write('step;kind;side;type;state k;CNF sha256;verdict;seconds\n')
    for i,(s,t,k,y) in enumerate(J['steps']):
        if k=='P': continue
        n+=1
        if k=='S': r=sat[s,t]; assert r[1]==y; f.write(f'{i};S;{s};{t};;{y};{r[4]};{r[5]}\n')
        else: r=led[s,t,y[0]]; assert r[3]==y[1]; f.write(f'{i};Q;{s};{t};{y[0]};{y[1]};{r[6]};{r[7]}\n')
print(n,'CNFs')
