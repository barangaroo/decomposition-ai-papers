#!/usr/bin/env python3
"""Mutation test helper: write a corrupted copy of a certificate.

Usage: mutate.py IN.json OUT.json
Removes the last simplex of the triangulation of the orbit with the most
simplices.  A correct verifier must reject the result (some simplex facet
becomes neither interior-paired nor supporting, or the homology check fails).
"""
import json, sys
d = json.load(open(sys.argv[1]))
orbits = d['polytope_orbits']
j = max(range(len(orbits)), key=lambda k: len(orbits[k]['triangulation_z']))
removed = orbits[j]['triangulation_z'].pop()
json.dump(d, open(sys.argv[2], 'w'))
print('removed one simplex from orbit %d (now %d simplices)' % (j, len(orbits[j]['triangulation_z'])))
