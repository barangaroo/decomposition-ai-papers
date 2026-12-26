cd /tmp/claude-0/s/078015901243/scratchpad/w3/z2629/research/campaign/g8-hard; export SCR=/tmp/claude-0/s/078015901243/scratchpad/w3/t4 OPT=br CAKEHEAP=2500; unset G8BOUNDS
for spec in "0 300" "1 300" "2 1200" "3 1200" "0 1200" "1 1200" "2 5400" "3 5400" "0 5400" "1 5400"; do set -- $spec; p=$1; T=$2
 grep -q "\"pair\":$p," farkas_26_29_94.jsonl && continue
 python3 live.py 26 29 94 1 L_$p.txt $p > /dev/null; echo "$(date +%T) T=$T pair $p live $(wc -l < L_$p.txt)"
 J=$(cat /tmp/claude-0/s/078015901243/scratchpad/w3/jobs29); [ -s L_$p.txt ] && python3 -u bulk.py 26 29 94 $T $J L_$p.txt > /tmp/claude-0/s/078015901243/scratchpad/w3/r29_${p}_$T.log 2>/dev/null
 echo "   verified $(grep -c VERIFIED /tmp/claude-0/s/078015901243/scratchpad/w3/r29_${p}_$T.log)"; python3 -u adaptive.py 26 29 94 --jobs 1 --budgets 0 --lines $p | grep DONE
done; echo ROUNDS29 END
