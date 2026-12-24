S=/tmp/claude-0/s/905588967860/scratchpad
python3 deep.py E 400 60 2 $(cat $S/dq.txt) > $S/deepE.out 2>&1
python3 mklb.py 57 > $S/mklb.out; echo ALLDONE >> $S/deepE.log
