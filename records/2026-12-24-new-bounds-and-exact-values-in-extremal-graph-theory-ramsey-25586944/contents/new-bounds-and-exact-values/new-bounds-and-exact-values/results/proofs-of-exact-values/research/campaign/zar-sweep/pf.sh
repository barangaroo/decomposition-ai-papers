S=/tmp/claude-0/s/905588967860/scratchpad; export TMPDIR=$S
while pgrep -f "certify.py C all 40" >/dev/null; do sleep 2; done
python3 satproofs.py 40 120 3 > $S/pf.out 2>&1; python3 check.py 40 > $S/check40.out 2>&1; echo END >> $S/check40.out
