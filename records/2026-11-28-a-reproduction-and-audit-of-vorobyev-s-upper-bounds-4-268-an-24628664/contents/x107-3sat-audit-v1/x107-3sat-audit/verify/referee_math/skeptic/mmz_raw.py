import re,zlib,sys
d=open(sys.argv[1],'rb').read()
n=0;hits=0
for m in re.finditer(rb'stream\r?\n',d):
    st=m.end(); en=d.find(b'endstream',st)
    try: t=zlib.decompressobj().decompress(d[st:en])
    except Exception: continue
    n+=1
    # concatenate literal strings in order
    lits=b''.join(re.findall(rb'\(((?:\\.|[^\\)])*)\)',t))
    for pat in [rb'26675',rb'2667',rb'00015',rb'4.267']:
        for k in re.finditer(pat,lits):
            hits+=1
            print(n,pat,lits[max(0,k.start()-150):k.end()+150])
print('streams',n,'hits',hits)
