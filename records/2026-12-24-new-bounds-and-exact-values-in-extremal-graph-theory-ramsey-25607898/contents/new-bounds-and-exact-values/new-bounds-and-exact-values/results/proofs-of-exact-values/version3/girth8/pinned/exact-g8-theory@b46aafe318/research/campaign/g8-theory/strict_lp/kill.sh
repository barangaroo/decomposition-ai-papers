# kill.sh m n e line LIMIT : refute the set of one line, row and column types side by side
cd ../x_$1_$2; export G8BOUNDS=$PWD/inputs.csv; grep -E '^(row|col) ' set$4.txt | sed 's/ area.*//' > s$4.txt
for sd in row col; do for d in $(grep "^$sd" s$4.txt | cut -d' ' -f2 | sort -u); do python3 rootkill.py $1 $2 $3 $4 $sd $d $5 1 s$4.txt > rk$4_${sd}$d.txt 2>&1 & done; done; wait; python3 adaptive.py $1 $2 $3 --jobs 1 --budgets 0 --lines $4 | tail -2; echo KILLEND
