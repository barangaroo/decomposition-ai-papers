# audg.sh m n e : exact audit of the LP part; the pairs left are named gaps (closed by liverun)
D=../aud_$1_$2; mkdir -p $D; cp *.py $D/; gzip -cd pairfar_$1_$2_$3.shard_0_1.jsonl.gz > $D/pairfar_$1_$2_$3.jsonl; grep -v "^$1,$2," in_$1_$2.csv > $D/inputs.csv; grep -v DONE left_$1_$2_$3.shard_0_1.txt > $D/pairs_$1_$2_$3.txt; cd $D; : > farkas_$1_$2_$3.jsonl; echo 'pair,side,D,type,cnf_sha,proof_sha,proof_bytes,verdict,seconds,opt' > ad_$1_$2_$3.csv; export G8BOUNDS=$PWD/inputs.csv
python3 -c "
import bounds,csv
w=csv.writer(open('assumes_$1_$2.csv','w'),lineterminator='\n'); w.writerow(['m','n','ex_at_most']); [w.writerow([*k,v]) for k,v in sorted(bounds.core($1,$2).items())]"
python3 audit_gaps.py $1 $2 $3 2 > audit_log.txt 2>&1; tail -9 audit_log.txt | cut -c1-200
