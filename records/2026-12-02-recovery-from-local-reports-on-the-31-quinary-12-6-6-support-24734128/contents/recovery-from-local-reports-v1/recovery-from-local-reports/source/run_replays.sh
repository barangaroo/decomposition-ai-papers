#!/bin/bash
# Re-runs the original lab verifiers behind the claimed statements on this source/ tree.
# Usage (from anywhere): bash source/run_replays.sh <log_dir>     needs python3 + NumPy and a C++17 compiler
S=$(cd "$(dirname "$0")" && pwd); L=$(mkdir -p "$1" && cd "$1" && pwd); C=$S/02_DISCOVERIES/campaigns
: > $L/index.txt
run() { local name=$1 dir=$2; shift 2
  echo "### $name  cmd: $*" >> $L/index.txt
  ( cd $dir && /usr/bin/time -p "$@" ) > $L/$name.out 2>&1
  echo "exit=$? $(grep '^real' $L/$name.out)" >> $L/index.txt; }
F=$C/discovery-web-20261201/formal; R=$C/research-room-20261202; D=$C/concept-links-20261202
run formal_cut_ranks $F python3 cut_ranks.py
run formal_support_replay $F python3 support_replay.py
run formal_rational_phase_replay $F python3 rational_phase_replay.py
run crosslab_replay $D/crosslab python3 replay.py
run stat_construct $R/statistics python3 construct.py
run stat_verify $R/statistics python3 verify.py
run stat_planes_build $R/statistics c++ -std=c++17 -O2 planes.cpp -o $L/round-stat-planes
run stat_plane_check $R/statistics python3 plane_check.py $L/round-stat-planes
run ref_check $R/referee python3 check.py
run ref_cover_build $R/referee c++ -O3 -std=c++17 cover_check.cpp -o $L/room-referee-planes
run ref_cover_census $R/referee bash -c "python3 cover_input.py | $L/room-referee-planes"
run phys_locality $R/physics python3 locality.py
run phys_census_replay $R/physics python3 census_replay.py
run alg_queries $R/algebra python3 queries.py
run alg_replay $R/algebra python3 replay.py
run phaseconn_check $R/phase-connectivity python3 check.py
run eng_frontier_build $R/engineering c++ -std=c++17 -O2 frontier.cpp -o $L/frontier
run eng_frontier $R/engineering $L/frontier
run eng_verify $R/engineering python3 verify.py
run eng_noise $R/engineering python3 noise.py
run eng_noise_replay $R/engineering python3 noise_replay.py
run design_verify $D/design python3 verify.py
run design_replay $D/design python3 replay.py
run control_replay $R/control python3 replay.py
rm -f $L/round-stat-planes $L/room-referee-planes $L/frontier
echo ALLDONE >> $L/index.txt
