# Referee report: g10-plan (planner, enc10, hybrid)

## Files refereed (sha256; snapshot in snap/)
1848235b8e4d940f52cbac6453daa684f85e910b9fd54787d84dce88e9c6f585  README.md
c55822ec95593b4a2cfb378fdcd1e9fcf4d2f33f756448ebf0f199bab584b7da  cases.jsonl
0293b3bc302b64faa8e632f8639a432118aa35abf95d5d7a1a215a46fccec81a  certify.py
3410677240de93960e9b7f4da548e5cb5478bc0797d4186881f069c9086b62c3  enc10.py
2806ccd5a56032171688c89c185bce7a4590ad129095924d591ac0a680f44123  encode_col.py
bffe8fe8dd94c500a2c6fb8b1c5ae08e8b2e0409329424e5078fa916101be680  encode_multi.py
e6edd1712926092414dcd39e6250b6e6d281a6eead4fbb7f7fa83322b0f8161c  hybrid.jsonl
2095fa1f9b269b9723e8d479847755cd4bf71286ee19199ddc10a29e3e97624b  hybrid.py
582a19516f40e6b791833a233202696a01c79743e1398e2bc635c7d3c5f776d5  plan.csv
9b22455e7ba58e7c78f3d5e1af0fbe7c561da2d2615d460b4ab82f428e904b3f  plan.py
3ecbf493033ae2c1c0d8797970c00997619f24e19485ded3316326361c30aa98  plan_summary.txt
5718b65f3493ca1f5c71884e8b40c89fc6f0258fc9b85f68c236a6b826a0e674  profiles.py
0096ca27dba1f67df1f0f2c0e350fd3aa16cfcc7c26a182fc3599063611aa8ec  run.py
4fae3259eccf597af8577174539aacf0b3eb02e3afc6fd9a0df41eb45ec2a7dc  th_enc.cpp
af999d492917a829204519e79bceeb3bc07bb2cc027df6b6370b270a54ed9c19  th_local.py
0372c81ad0fe608e0615826dcbbfec1c8df2165baf35e82cc0b3ab291f42dcbf  validate10.py
c17365832ae4baa0f3c22b2c437e2e2e44c73cd94a4bc56c6bace1189d7d2db8  validate_g10c.py
35dcf6330600433974da42b8f67e4c4d89714439feb04c56e0c616195893e8a4  validate_multi_g10c.py
enc (binary, rebuilt identically): fe8ae61fa2599a62d2d8c40832f08729377ff1085e58d710dda29ff7312e9d1d
hybrid.jsonl, last version checked, 41 records: 526f745b9652adf76d74e3fb695ed734f6bc873911448e1f5149279d0d9fb646
th_local.py, th_enc.cpp = local.py, enc.cpp at 8ae0498; encode_col/encode_multi/profiles/certify = origin/claude/exact-g10-c.
Not refereed: pairs.py, pair_enc.cpp, validate_pairs.py (appeared during the work), g10-theory section 6.

## Verdict
No soundness error found in P1-P3, enc10, the Hybrid section, g10-theory sections 1-5, or the code implementing them for the cells planned.
As IMPLICATIONS from the smaller-cell bounds: ex(24,28)<=71 (11/11 profiles) and ex(24,32)<=77 (6/6 profiles) check out. ex(25,25)<=68: 29/32, open.
ex(26,29)<=76: 7/24, open.

## Gaps
1. Record 0 of hybrid.jsonl (24,32, 2^18 3^14) is from an earlier hybrid.py: configs 87 (now 84; the 3 extra are those `fits` removes), no `assumes`. Certificate and CNFs are valid under the current code. Re-run it.
2. cases.jsonl stores no assumed bounds (rowmin, colmin>=2 and the profile list depend on them). hybrid.jsonl stores only those read by Cell, not those of plan.surviving.
3. No script checks the README rule "every profile in hybrid.jsonl or cases.jsonl"; hybrid.cell ignores cases.jsonl. stored() accepts old records regardless of code version or U.
4. plan.csv calls every cell without surviving profiles "deletion". 16 of them need P2 (ball counting), among the open ones (21,31) and (21,32). So 50, not 52, open cells follow by deletion alone.
5. Cell.__init__ clamps minimum degrees to 1. If e<=U(m-1,n) or e<=U(m,n-1), isolated vertices are missed. This occurs only for (7,10),(8,9),(7,11),(7,12), never for m>=18. It should be an assertion.
6. Records do not hash enc, th_local.py or enc10.py.

## Evidence
recs.py, cmp.py, rerun.py, csv_cases.py, regen.py, rc.py, prof.py, surv.py, comp.py, rnd.py, own.py, enc10t.py; own derivation in mine.py.
