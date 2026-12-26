#!/usr/bin/env python3
"""Referee 2, check 5: write mutants/<name>/ (only the changed file is a copy, the rest are links) and run mtest.py on each.
usage: mutants.py WORK [names..]"""
import sys,os,subprocess
H=os.path.dirname(os.path.abspath(__file__)); A=os.path.join(H,".."); FILES=["rowtypes","pcubes","penc","henc","cover","certify","certify2","validate"]
M=[ # name, file, old, new, effect on the refutation
("M00_none","penc","","","control"),
("P01_ball_minus1","penc","m-1+pd[v]+sum(w)","m-2+pd[v]+sum(w)","UNSOUND"),
("P02_ball_plus1","penc","m-1+pd[v]+sum(w)","m+pd[v]+sum(w)","weaker, sound"),
("P03_c8_half","penc","E.add(body+[P[a,c]]); E.add(body+[P[b,d]])","E.add(body+[P[a,c]])","weaker, sound"),
("P04_c8_order_dropped","penc",",(q0,q2,q1,q3))","  )","weaker, sound"),
("P05_collex_reversed","penc","E.lex([B[a][i] for a in R],[B[a][i+1] for a in R])","E.lex([B[a][i+1] for a in R],[B[a][i] for a in R])","UNSOUND with the row order"),
("P06_glex_unconditional","penc","pre=[] if e is None else [-e]","pre=[] if e is None or c==(0 if a else 2) else [-e]","UNSOUND"),
("P07_pairs_minus1","penc","n-K,'eq')","n-K-1,'eq')","UNSOUND"),
("P08_pairs_plus1","penc","n-K,'eq')","n-K+1,'eq')","UNSOUND"),
("P09_max_type_forbidden","penc","mx[i]+1)))\n            if len(lits)>mx[i]: E.add([-cs[-1][mx[i]+1]] if cs[-1][mx[i]+1] else [])","mx[i]+1)))\n            if mx[i]: E.add([-cs[-1][mx[i]]])","UNSOUND"),
("P10_ball_weight","penc","(prof[i]-1)*(prof[i]-2)","(prof[i]-2)","UNSOUND"),
("P11_rowsym_ignores_p","penc","            if pd[a]!=pd[b]: continue\n","","UNSOUND"),
("P12_c6_big_dropped","penc","            for i in range(K): E.add([-B[u][i],-B[v][i],-P[u,w],-P[v,w],B[w][i]])\n","","weaker, sound"),
("P13_type_removed","penc","ok={t[0][1:] for t in T if t[2]==pd[a]}","ok=set(sorted({t[0][1:] for t in T if t[2]==pd[a]})[1:]) or {t[0][1:] for t in T if t[2]==pd[a]}","UNSOUND"),
("H01_ball_minus1","henc","m-1+sq[v],'le')","m-2+sq[v],'le')","UNSOUND"),
("H02_rowsym_by_p","henc","if rows[a]!=rows[b]: continue","if pd[a]!=pd[b]: continue","UNSOUND"),
("H03_collex_reversed","henc","E.lex([B[a][i] for a in R],[B[a][i+1] for a in R])","E.lex([B[a][i+1] for a in R],[B[a][i] for a in R])","UNSOUND with the row order"),
("C01_pdist_omitted","pcubes","    return sizes,T,out\nif","    return sizes,T,out[:-1]\nif","UNSOUND"),
("C02_cap_minus2","pcubes","cap=m*m-m-W+Q","cap=m*m-m-W+Q-2","UNSOUND"),
("C03_cauchy_wrong","pcubes",">cap*rows: return",">cap*rows-20*rows: return","UNSOUND"),
("C04_cap_minus2_both","pcubes+certify2","cap=m*m-m-W+Q|m*m-m-W+Q,[{ps","cap=m*m-m-W+Q-2|m*m-m-W+Q-2,[{ps","UNSOUND"),
("C05_cap_minus40_both","pcubes+certify2","cap=m*m-m-W+Q|m*m-m-W+Q,[{ps","cap=m*m-m-W+Q-40|m*m-m-W+Q-40,[{ps","UNSOUND"),
("S01_split_short","certify2","else range(L+1)","else range(L)","UNSOUND"),
("V01_blocks_too_much","cover","for r in range(rows)])\n    return E","for r in range(rows-1)])\n    return E","UNSOUND cover"),
("V02_total_minus1","cover","E.card(b,tot-off,'eq')","E.card(b,tot-off-1,'eq')","UNSOUND cover"),
("V03_cap_plus1","cover","E.card(b,cap-off,'le')","E.card(b,cap-off+1,'le')","stricter cover, sound"),
("V04_cap_minus5","cover","E.card(b,cap-off,'le')","E.card(b,cap-off-5,'le')","UNSOUND cover"),
("R01_star_off_by_one","rowtypes","< E+t-u: return False","< E+t-u+1: return False","UNSOUND"),
("R02_local_strict","rowtypes","for i,(c,d) in enumerate(zip(q[0],ds)))<=m]","for i,(c,d) in enumerate(zip(q[0],ds)))<m]","UNSOUND"),
("R03_type_dropped","rowtypes","    res.sort(key=lambda t:(-t[2],t[0]))\n","    res.sort(key=lambda t:(-t[2],t[0])); res=res[:-1]\n","UNSOUND"),
("R04_mindeg_step_low","rowtypes","<=kq[0]: e+=1","<kq[0]: e+=1","UNSOUND"),
]
if __name__=="__main__":
    W=sys.argv[1]
    for name,fs,old,new,eff in M:
        if len(sys.argv)>2 and not any(name.startswith(x) for x in sys.argv[2:]): continue
        d=os.path.join(H,"mutants",name); os.makedirs(d,exist_ok=True); fs=fs.split("+"); ol=old.split("|"); nl=new.split("|")
        for f in FILES:
            q=os.path.join(d,f+".py")
            if os.path.lexists(q): os.remove(q)
            s=open(os.path.join(A,f+".py")).read().replace('os.path.dirname(os.path.abspath(__file__))','"/home/user/decomposition.ai/research/campaign/g10-a"')
            if f in fs and old:
                i=fs.index(f); assert s.count(ol[i])==1,(name,s.count(ol[i])); s=s.replace(ol[i],nl[i])
            open(q,"w").write(s)
        r=subprocess.run([sys.executable,"-B",os.path.join(H,"mtest.py"),d,W],capture_output=True,text=True)
        print("###",name,"[%s]"%eff); print(r.stdout+r.stderr[-300:],flush=True)
        for f in FILES:       # keep only the mutated file
            if f not in fs or not old: os.remove(os.path.join(d,f+".py"))
        if not os.listdir(d): os.rmdir(d)
