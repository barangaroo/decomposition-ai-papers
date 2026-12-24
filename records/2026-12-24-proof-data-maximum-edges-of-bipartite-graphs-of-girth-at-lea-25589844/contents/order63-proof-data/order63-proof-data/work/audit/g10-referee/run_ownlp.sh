#!/bin/sh
# all LP-only upper bounds of this audit, in dependency order, from an empty ownlp.csv
for a in "18 25 57" "19 25 59" "19 27 62" "19 28 63" "20 28 66" "20 28 65" "20 29 69" "20 29 68" "20 29 67" "20 30 69" "20 30 68"; do echo "== $a"; python3 ownlp.py $a; done; echo ALL DONE
