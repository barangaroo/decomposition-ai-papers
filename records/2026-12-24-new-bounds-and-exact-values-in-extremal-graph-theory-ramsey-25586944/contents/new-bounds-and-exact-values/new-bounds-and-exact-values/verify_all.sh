#!/bin/bash
# Runs every checker (Python 3 standard library; the covering-code check also needs a C compiler).
cd "$(dirname "$0")" || exit 1; T=$(mktemp -d); export PYTHONDONTWRITEBYTECODE=1
run(){ n=$1; d=$2; shift 2; ( cd "$d" && "$@" >"$T/$n" 2>&1; r=$?; [ -s "$T/$n" ] || r=99; echo "$r $n | $(grep -v '^ *$' "$T/$n" | tail -1 | cut -c1-110)" >"$T/$n.res" ) & }
run k25_k28_lower results/exact-k25-k28 python3 witness/check_lower.py witness/circ21.txt
run k25_k28_degree_lemma results/exact-k25-k28 python3 src/lemmaC_check.py
run k25_k28_edge_lemma results/exact-k25-k28 python3 src/lemmaE_check.py
run c4_star_102 results/exact-c4-star-102 python3 check.py
run c4_star_102_stress results/exact-c4-star-102 python3 stress.py
run rectangular_tables . python3 check_rect.py
run girth5 results/girth5 python3 -I check_girth5.py --selftest certs no_literature
run higher_girth results/higher-girth python3 check.py
run pooled_graphs_and_split results/synthesis-graphs python3 -I check_synthesis.py
wait
run balanced_girth8 results/bipartite-girth8 python3 -I check_bip8.py --quick
run biregular_cages . python3 -I check_cages.py
run certified_values . python3 -I check_certified.py
run sat_regen_theorem_check results/sat-certification python3 -I regen_check.py unused-workdir --final-only
run elementary_values . python3 -I paper/elementary.py results
run crossing_number results/rectilinear-crossing bash -c 'python3 check_rcn.py certificates/*.yml points/*.txt'
run nonaveraging results/nonaveraging-3ap python3 check.py
run latin_squares results/latin-intercalates python3 check.py
run covering_code results/covering-codes bash verify.sh
run c4_star_101 results/exact-c4-star-101 bash -c 'python3 check.py && python3 check_embedding.py && python3 prior_graphs_check.py && python3 stress.py'
run z_20_37 results/zarankiewicz-rect bash -c 'python3 check_z_20_37.py && python3 stress_z_20_37.py'
wait
sort -k2 "$T"/*.res; if grep -L '^0 ' "$T"/*.res | grep -q .; then echo "SOME CHECKS FAILED"; exit 1; fi; echo "ALL CHECKS PASSED"
