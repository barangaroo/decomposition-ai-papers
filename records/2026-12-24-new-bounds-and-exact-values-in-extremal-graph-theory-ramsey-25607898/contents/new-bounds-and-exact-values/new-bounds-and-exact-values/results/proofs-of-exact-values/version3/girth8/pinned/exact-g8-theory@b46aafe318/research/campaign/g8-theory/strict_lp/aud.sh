# aud.sh m n e : exact audit of one cell in its own folder
D=../aud_$1_$2; mkdir -p $D; cp *.py $D/; cp pairfar_$1_$2_$3.shard_0_1.jsonl.gz $D/pairfar_$1_$2_$3.jsonl.gz; grep -v "^$1,$2," in_$1_$2.csv > $D/inputs.csv; cd $D; export G8BOUNDS=$PWD/inputs.csv
python3 -c "
import bounds,csv
w=csv.writer(open('assumes_$1_$2.csv','w'),lineterminator='\n'); w.writerow(['m','n','ex_at_most']); [w.writerow([*k,v]) for k,v in sorted(bounds.core($1,$2).items())]"
python3 audit.py $1 $2 $3 2 > audit_log.txt 2>&1; cat audit_log.txt
