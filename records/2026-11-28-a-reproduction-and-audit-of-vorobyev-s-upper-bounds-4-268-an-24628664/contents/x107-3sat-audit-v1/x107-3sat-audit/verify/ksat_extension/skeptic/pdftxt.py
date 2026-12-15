import re,zlib,sys
d=open(sys.argv[1],'rb').read()
out=[]
for m in re.finditer(rb'stream\r?\n(.*?)endstream',d,re.S):
    try: s=zlib.decompress(m.group(1))
    except Exception: continue
    for tj in re.finditer(rb'\[(.*?)\]\s*TJ|\((.*?)\)\s*Tj',s,re.S):
        g=tj.group(1) or tj.group(2)
        parts=re.findall(rb'\(((?:\\.|[^\\)])*)\)|(-?\d+\.?\d*)',g)
        line=b''
        for p,n in parts:
            if p: line+=p
            elif n and float(n)<-200: line+=b' '
        out.append(line)
print(b'\n'.join(out).decode('latin1'))
