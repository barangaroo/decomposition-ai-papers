S=/tmp/claude-0/s/905588967860/scratchpad
while ! grep -q DONE $S/lvl3.log; do sleep 3; done
python3 mklb.py 57 > $S/mklb.out
python3 sweep3.py 57 lb2.json 5 6 2 1 4 ub3.json > $S/s5.out 2>&1
for i in 11 12 13 14; do python3 runls.py ub5.json 6 $i best & done; wait
python3 mklb.py 57 > $S/mklb.out; echo CHAINED > $S/chain1.done
