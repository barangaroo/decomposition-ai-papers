#!/bin/sh
# the chain that certifies the three target cells (run from this directory; G10_TMP = scratch)
set -e
python3 chain.py 60 22,23:63:61 22,24:66:63 22,25:68:64 22,26:69:66 22,27:70:67 22,28:72:69 22,29:73:71 || true
python3 cube2.py 22 24 62 --tl=200
python3 cube2.py 22 25 63 --tl=200
python3 chain.py 60 22,26:65:65
python3 cube2.py 22 27 66 --tl=200 --blocks=1 --file=certified.csv
python3 chain.py 60 22,28:68:68
python3 cube2.py 22 29 69 --tl=200 --blocks=1 --file=certified.csv
python3 chain.py 60 23,25:70:65
python3 cube2.py 23 26 66 --tl=200 --blocks=1 --file=certified.csv
