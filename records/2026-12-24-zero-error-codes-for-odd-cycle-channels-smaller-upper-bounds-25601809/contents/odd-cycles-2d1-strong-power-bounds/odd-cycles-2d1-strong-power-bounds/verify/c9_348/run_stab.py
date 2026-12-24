import sys, os, drive, stab2
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
B = stab2.branches()
W = int(os.environ.get('LAB_CORES', '8'))
for size, cap in ((79, 76), (80, 79), (78, 71)):
    drive.run('stab%d_%d' % (size, cap), len(B), lambda k, s=size, c=cap: stab2.build(s, c, B[k]), W, 'logs/stab%d_%d.jsonl' % (size, cap))
