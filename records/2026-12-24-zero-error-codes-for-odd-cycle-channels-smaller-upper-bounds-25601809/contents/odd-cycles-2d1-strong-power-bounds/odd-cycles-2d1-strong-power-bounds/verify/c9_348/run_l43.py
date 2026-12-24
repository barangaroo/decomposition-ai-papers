"""Full SAT run of Lemma 5 (all 3744 cases) with a pool of LAB_CORES worker processes."""
import os
if not __debug__:
    raise RuntimeError("Verification requires assertions. Disable Python optimization.")
import drive, l43
W = int(os.environ.get('LAB_CORES', '4'))
drive.run('l43', len(l43.BR), l43.build, W, 'logs/l43.jsonl')
