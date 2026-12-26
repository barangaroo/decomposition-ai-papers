cd /tmp/claude-0/s/078015901243/scratchpad/w3/g8e/research/campaign/g8-e/col4; export WORK=/tmp/claude-0/s/078015901243/scratchpad/w3/uw
CAKE_HEAP=1500 python3 passB.py run_U_26_29_b.csv 4 300 left300 > /tmp/claude-0/s/078015901243/scratchpad/w3/passL1.log 2>&1
bash /tmp/claude-0/s/078015901243/scratchpad/w3/snap.sh
CAKE_HEAP=3000 python3 passB.py run_U_26_29_b.csv 4 14400 leftlong > /tmp/claude-0/s/078015901243/scratchpad/w3/passL2.log 2>&1
