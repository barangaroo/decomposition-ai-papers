#!/usr/bin/env python3
"""Mutation test for replay_e6_dd.py: run its source with one of the 54 sites deleted
(the line 'sites = sites[1:]' is inserted right after the assertion that there are 54 sites).
The remaining 53 normal cones are larger, and one of them is obtuse, so the run must stop at the
nonobtuseness assertion ('obtuse pair in cone of ...').  Exit code 0 means exactly this happened."""
import os, sys
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'replay_e6_dd.py')).read()
a = "assert norms[0] == F(4, 3) and len(sites) == 54, (norms, len(sites))"
assert a in src
src = src.replace(a, a + "\nsites = sites[1:]")
try:
    exec(compile(src, 'replay_e6_dd_mutated', 'exec'), {'__name__': '__main__'})
except AssertionError as e:
    if 'obtuse pair' in str(e):
        print('mutation detected:', e)
        sys.exit(0)
    print('unexpected assertion:', e)
    sys.exit(1)
print('MUTATION NOT DETECTED')
sys.exit(1)
