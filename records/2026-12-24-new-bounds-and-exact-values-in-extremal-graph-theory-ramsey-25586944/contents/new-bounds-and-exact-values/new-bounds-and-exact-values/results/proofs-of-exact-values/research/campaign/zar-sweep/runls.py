import json,sys,subprocess,random,time
S='/tmp/claude-0/s/905588967860/scratchpad/'
ubf,secs,seed,mode=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4]
W=json.load(open(S+'lb2.json')); U=json.load(open(S+ubf)); L=[]
for k,u in U.items():
    m,n=map(int,k.split(',')); e,B,s=W[k]
    if u>e and m>=18:
        Z=[0]*m if mode=='zero' else B
        L.append((u-e,' '.join([str(m),str(n),str(u),secs]+[''.join('1' if b>>j&1 else '0' for j in range(n)) for b in Z])))
random.seed(int(seed)); random.shuffle(L)
subprocess.run([S+'ls',seed],input='\n'.join(x[1] for x in L)+'\n',text=True,stdout=open(S+f'ls_out/{mode}{seed}.txt','w'),stderr=open(S+f'ls_out/{mode}{seed}.err','w'))
