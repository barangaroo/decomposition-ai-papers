# pair.sh m n e : live types and cheapest set for the pairs left; then refute (types of set, all sides)
D=../x_$1_$2; mkdir -p $D; cp *.py ../x3033/singles.py ../x3033/minset.py $D/; grep -v "^$1,$2," in_$1_$2.csv > $D/inputs.csv; grep -v DONE left_$1_$2_$3.shard_0_1.txt > $D/pairs_$1_$2_$3.txt; cd $D; export G8BOUNDS=$PWD/inputs.csv
echo 'pair,side,D,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds,opt' > ad_$1_$2_$3.csv
i=0; while read l; do python3 remain.py $1 $2 $3 $i > rem$i.txt; echo "$l"; head -2 rem$i.txt; python3 minset.py $1 $2 $3 $i rem$i.txt 1.05 25 | grep -v Highs | tee set$i.txt; i=$((i+1)); done < pairs_$1_$2_$3.txt
