S=/tmp/claude-0/s/905588967860/scratchpad; export TMPDIR=$S
PROCS=2 python3 certify.py G $(cat $S/recert.txt) > $S/certG.out 2>&1
python3 satproofs.py 57 300 2 > $S/pfG.out 2>&1; python3 check.py 57 > $S/checkG.out 2>&1; echo END >> $S/checkG.out
