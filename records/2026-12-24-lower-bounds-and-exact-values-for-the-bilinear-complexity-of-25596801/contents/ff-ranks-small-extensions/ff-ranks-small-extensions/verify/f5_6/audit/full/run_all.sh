#!/bin/sh
# PACKAGING NOTE: copy of the second-round auditor's run_all.sh. The original was a zsh script that
# cd'ed to the auditor's absolute working folder; this copy runs in the CURRENT directory, which must
# contain G31.txt, the compiled ./rowrun and a logs/ subdirectory. Thread count: env JOBS (orig. 8).
# Run every u-row (solve mode), largest rows first after the cheap u=30 pipeline check.
JOBS=${JOBS:-8}
mkdir -p logs
for u in 30 7 4 12 15 17 11 3 14 19 18 16 10 21 6 1 5 8 0 20 13 9 26 2 27 23 24 29 28 25 22; do
  uu=$(printf %02d "$u")
  if [ -f "logs/row$uu.done" ]; then continue; fi
  ./rowrun G31.txt "$u" "$JOBS" 1 > "logs/row$uu.log" 2>&1 && touch "logs/row$uu.done"
done
