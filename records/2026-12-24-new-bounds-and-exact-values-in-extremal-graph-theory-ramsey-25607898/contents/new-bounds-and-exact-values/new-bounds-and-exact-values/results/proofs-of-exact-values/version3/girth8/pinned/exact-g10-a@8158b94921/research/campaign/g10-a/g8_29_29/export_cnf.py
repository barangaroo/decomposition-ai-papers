"""export_cnf.py AUDIT DIR m n e PAIR OUT [xz] [N]: writes the CNF of every R step of live_m_n_e_PAIR.json (in the working folder) as OUT/<index>.cnf.gz (or .xz); the sha256 of the text is asserted against the ledger row before anything is written.
OUT/index.csv: file, side, type, state, cnf_sha256.  Uses livegen_s.py next to this file.  N: only the first N."""
import sys,os,gzip,lzma,hashlib,json; P0=os.path.dirname(os.path.abspath(__file__)); AR=sys.argv[7:]; sys.argv=sys.argv[:7]+['count']
exec(open(P0+'/livegen_s.py').read().split("\nif __name__ == '__main__':")[0])
out=AR[0]; xz='xz' in AR; N=next((int(a) for a in AR[1:] if a.isdigit()),10**9); os.makedirs(out,exist_ok=True); lg=ledger(); hist=[frozenset(L)]; n=0; idx=open(out+'/index.csv','w'); idx.write('file;side;type;state;cnf_sha256\n')
for s0,f,kind,y in json.load(open(FJ))['steps']:
    if kind=='R' and n<N:
        k,h0=y; txt=cnfR((s0,f),hist[k])[0].text().encode(); assert hashlib.sha256(txt).hexdigest()==h0==lg[s0,f,k][3]
        fn='%03d.cnf.%s'%(n,'xz' if xz else 'gz'); open(out+'/'+fn,'wb').write(lzma.compress(txt,preset=6) if xz else gzip.compress(txt,9,mtime=0)); idx.write(';'.join([fn,s0,f,str(k),h0])+'\n'); n+=1; print(n,len(txt),os.path.getsize(out+'/'+fn),flush=True)
    L.discard((s0,f)); hist.append(frozenset(L))
print('written',n)
