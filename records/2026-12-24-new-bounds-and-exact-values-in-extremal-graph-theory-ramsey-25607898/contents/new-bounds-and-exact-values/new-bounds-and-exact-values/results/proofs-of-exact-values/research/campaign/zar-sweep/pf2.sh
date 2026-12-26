S=/tmp/claude-0/s/905588967860/scratchpad; export TMPDIR=$S
while pgrep -f "certify.py D all 57" >/dev/null; do sleep 2; done
python3 satproofs.py 57 300 3 > $S/pfD.out 2>&1; python3 check.py 57 > $S/check57.out 2>&1; echo END >> $S/check57.out
