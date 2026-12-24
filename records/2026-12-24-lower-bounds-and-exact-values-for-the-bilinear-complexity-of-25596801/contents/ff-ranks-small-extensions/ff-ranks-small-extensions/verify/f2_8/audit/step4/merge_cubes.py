#!/usr/bin/env python3
# Merge per-cube DRAT results of the C20/E lemma cube runs (several logs / output dirs per instance).
# A cube counts only if some log line reports it UNSAT with DRAT=VERIFIED; all cube files of an
# instance must be identical (same deterministic frontier from mi_lemma_cubes).
import re, glob, os, filecmp
import os
HERE = os.path.dirname(os.path.abspath(__file__))  # [package note] absolute paths of the original run replaced:
D = os.environ.get('F28_WORK', os.getcwd())         #   D = working/output dir (default: current dir)
BIN = os.environ.get('F28_BIN', os.path.join(HERE, '..', '..', 'build'))  # compiled mi_search / mi_lemma
DRAT_TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')
SCR = os.environ.get('F28_SCRATCH', os.path.join(D, 'scratch_cnf'))
for inst, tags in (('E6', ['lemma_C20_E6', 'lemma_C20_E6_rev']), ('E8', ['lemma_C20_E8', 'lemma_C20_E8_rev', 'lemma_C20_E8_mid']), ('E10', ['lemma_C20_E10'])):
    cfiles = [f for t in tags for f in glob.glob('%s/hcubes/%s/cubes_d5*.txt' % (D, t))]
    same = all(filecmp.cmp(cfiles[0], f, shallow=False) for f in cfiles)
    n = sum(1 for l in open(cfiles[0]) if l.strip())
    ok = set()
    for lf in glob.glob(D + '/hcube_lemma_*.log'):
        for l in open(lf):
            m = re.match(r'CUBE (\S+) i=(\d+) UNSAT .*DRAT=VERIFIED', l)
            if m and m[1] in tags: ok.add(int(m[2]))
            m2 = re.match(r'HCUBELEMMA (\S+) depth=5 cubes=(\d+) UNSAT=(\d+) SAT=0 DRAT_VERIFIED=(\d+).*UNSAT_ALL_VERIFIED', l)
            if m2 and m2[1] in tags and int(m2[2]) == n: ok |= set(range(n))  # E10 run (older driver, whole set)
    miss = [i for i in range(n) if i not in ok]
    print('INSTANCE C20/%s: cube files identical=%s (%d files), cubes=%d, DRAT-verified=%d, missing=%s -> %s' % (
        inst, same, len(cfiles), n, len(ok & set(range(n))), miss[:20], 'ALL CUBES VERIFIED' if same and not miss else 'INCOMPLETE'))
    if not (same and not miss):
        raise SystemExit('INCOMPLETE: C20/%s' % inst)
