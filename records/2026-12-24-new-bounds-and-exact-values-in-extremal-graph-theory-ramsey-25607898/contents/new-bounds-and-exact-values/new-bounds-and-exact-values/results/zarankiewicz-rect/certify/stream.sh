#!/bin/bash
# usage: stream.sh M N K timeout_s csv   -- UNSAT attempt, LRAT proof streamed through FIFO into cake_lpr
# (no proof on disk); sha256 and byte count of the proof stream are taken with tee. Pinned to one CPU.
M=$1; N=$2; K=$3; TMO=$4; CSV=$5
T=/tmp/claude-0/s/621433997555/scratchpad/exact/c4-star/tools
D=/tmp/claude-0/s/621433997555/scratchpad/zcert/s_${M}_${N}_${K}; rm -rf $D; mkdir -p $D; cd $D
python3 /home/user/decomposition.ai/research/results/zarankiewicz-rect/certify/encode.py $M $N $K f.cnf
CNFSHA=$(sha256sum f.cnf | cut -d' ' -f1)
mkfifo p1 p2
START=$(date +%s.%N)
( $T/cadical/build/cadical -q -t $TMO f.cnf --lrat --binary=false p1 > cad.out; echo $? > cad.rc; date +%s.%N > cad.end ) &
( tee p2 < p1 | tee >(wc -c > bytes) | sha256sum | cut -d' ' -f1 > psha ) &
$T/cake_lpr/cake_lpr f.cnf p2 > cake.out 2>&1
wait; sleep 1
RC=$(cat cad.rc); DT=$(python3 -c "print(f'{$(cat cad.end)-$START:.1f}')")
V=$(tail -1 cake.out | tr -d '\n' | tr ',' ';')
echo "$M $N $K cadical_rc=$RC wall=${DT}s cake=[$V] cnf=$CNFSHA proof=$(cat psha) bytes=$(cat bytes)"
if [ "$RC" = 20 ] && [ "$V" = "s VERIFIED UNSAT" ]; then
  echo "$M,$N,$((K-1)),$CNFSHA,$(cat psha),$(cat bytes),$V,$DT" >> $CSV
elif [ "$RC" = 0 ]; then
  echo "$M,$N,$((K-1)),$CNFSHA,TIMEOUT after ${DT}s (cadical -t $TMO),," >> /tmp/claude-0/s/621433997555/scratchpad/zcert/timeouts.log
fi
cd ..; rm -rf $D
