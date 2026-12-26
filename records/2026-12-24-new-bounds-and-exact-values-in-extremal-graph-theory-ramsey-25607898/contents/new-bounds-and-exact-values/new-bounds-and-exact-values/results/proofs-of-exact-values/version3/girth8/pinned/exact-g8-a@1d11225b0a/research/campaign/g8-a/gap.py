import json,driver as D
U,w=D.closure(); L={tuple(map(int,k.split(','))):sum(map(len,v)) for k,v in json.load(open('lb.json')).items()}
for a in range(3,17): print(a,' '.join('%d:%s'%(b,L[a,b] if L[a,b]==U[a,b] else '%d<%d'%(L[a,b],U[a,b])) for b in range(a,29) if (a,b) in L))
