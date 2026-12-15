import re,zlib,sys
data=open(sys.argv[1],'rb').read()
out=[]
pos=0
tok=re.compile(rb'\((?:\\.|[^\\)])*\)|-?\d+\.?\d*|T\*|Td|TD|TJ|Tj')
while True:
    i=data.find(b'stream',pos)
    if i<0: break
    j=i+6
    if data[j:j+2]==b'\r\n': j+=2
    elif data[j:j+1]==b'\n': j+=1
    else: pos=j; continue
    k=data.find(b'endstream',j)
    pos=k+9
    try: s=zlib.decompressobj().decompress(data[j:k])
    except Exception: continue
    if b'TJ' not in s and b'Tj' not in s: continue
    words=[]
    for t in tok.finditer(s):
        g=t.group(0)
        if g.startswith(b'('): words.append(g[1:-1].replace(b'\\(',b'(').replace(b'\\)',b')'))
        elif g in (b'Td',b'TD',b'T*'): words.append(b' ')
        elif g in (b'TJ',b'Tj'): pass
        else:
            try:
                if float(g)<-250: words.append(b' ')
            except: pass
    out.append(b''.join(words).decode('latin-1'))
print('\n'.join(out))
