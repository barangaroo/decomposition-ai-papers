import os, re, sys, collections
R = "<deposit>/lit/repo"
WORDS = r"axiom|axioms|sorry|admit|native_decide|ofReduceBool|ofReduceNat|implemented_by|extern|unsafe|opaque|macro|macro_rules|elab|elab_rules|syntax|notation|infix|infixl|infixr|prefix|postfix|run_cmd|run_tac|run_elab|partial|initialize|builtin_initialize|irreducible_def|csimp|local|scoped|deriving|debug|trustCompiler|instance|attribute|set_option|#eval|#exit|import Lean|Classical\.choice|Decidable|Fintype|DecidableEq|decide|omit|include|variable|private|protected"
pat = re.compile(r"(?<![A-Za-z0-9_.'])(" + WORDS + r")(?![A-Za-z0-9_'])")
def strip_comments(s):
    # remove block comments (nested) and line comments, keep line structure
    out=[];i=0;depth=0;n=len(s)
    while i<n:
        if s.startswith("/-",i): depth+=1;i+=2;continue
        if depth and s.startswith("-/",i): depth-=1;i+=2;continue
        if depth: out.append("\n" if s[i]=="\n" else " ");i+=1;continue
        if s.startswith("--",i):
            j=s.find("\n",i); j=n if j<0 else j; out.append(" "*(j-i)); i=j; continue
        out.append(s[i]);i+=1
    return "".join(out)
for tree in ["lean","bound-4266785/lean"]:
    base=os.path.join(R,tree); files=[]
    for dp,dn,fn in os.walk(base):
        if ".lake" in dp.split(os.sep): continue
        files+= [os.path.join(dp,f) for f in fn if f.endswith(".lean")]
    print("=== tree",tree,"lean files:",len(files))
    cnt=collections.Counter(); ex=collections.defaultdict(list); setopts=collections.Counter(); setfiles=set()
    for f in sorted(files):
        s=strip_comments(open(f,encoding="utf-8").read())
        for ln,line in enumerate(s.split("\n"),1):
            for m in pat.finditer(line):
                w=m.group(1); cnt[w]+=1
                if len(ex[w])<400: ex[w].append(f"{os.path.relpath(f,base)}:{ln}: {line.strip()[:140]}")
            for m in re.finditer(r"set_option\s+(\S+)\s+(\S+)",line):
                setopts[(m.group(1),m.group(2))]+=1; setfiles.add(f)
        kd = s.count("decide +kernel")
        cnt["decide +kernel"]+=kd
    print("counts:",dict(sorted(cnt.items())))
    print("set_option:",dict(setopts),"files:",len(setfiles))
    for w in ["axiom","sorry","admit","native_decide","ofReduceBool","implemented_by","extern","unsafe","opaque","macro","elab","syntax","notation","partial","instance","attribute","local","scoped","deriving","debug","#eval","import Lean","omit","private","Decidable","Fintype","DecidableEq","initialize","csimp","run_cmd","infix","prefix","postfix","irreducible_def"]:
        if ex.get(w):
            print(f"--- {w} ({cnt[w]})")
            lim = 60 if w in ("instance","attribute","local","scoped","Decidable","Fintype","DecidableEq","private","deriving","omit") else 20
            for e in ex[w][:lim]: print("   ",e)
