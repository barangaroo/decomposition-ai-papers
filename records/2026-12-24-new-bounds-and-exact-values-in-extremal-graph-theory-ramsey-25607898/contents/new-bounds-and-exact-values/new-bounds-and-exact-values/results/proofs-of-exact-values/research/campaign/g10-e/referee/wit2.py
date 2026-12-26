"""wit2.py SEED SECONDS NMAX: wit.py with blocks=True and the section 6 labelling (blocktest.label2)."""
import blocktest, os
s = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "wit.py")).read()
for a, b in (("T.label(R, C, M.root)", "blocktest.label2(R, C, M.root)[0]"), ("profile=p); ok", "profile=p, blocks=True); cnt['mixed'] += blocktest.label2(R, C, M.root)[1]; ok")):
    assert s.count(a) == 1; s = s.replace(a, b)
exec(compile(s, "wit2", "exec"))
