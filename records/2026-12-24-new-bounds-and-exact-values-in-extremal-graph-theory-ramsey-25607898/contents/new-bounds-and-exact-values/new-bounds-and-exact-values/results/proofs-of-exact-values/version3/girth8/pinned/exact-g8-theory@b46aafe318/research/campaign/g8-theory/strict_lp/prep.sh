D=../x_$1_$2; mkdir -p $D; cp *.py $D/; grep -v "^$1,$2," in_$1_$2.csv > $D/inputs.csv; grep -v DONE left_$1_$2_$3.shard_0_1.txt > $D/pairs_$1_$2_$3.txt
