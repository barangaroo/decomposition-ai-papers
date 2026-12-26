#!/bin/bash
# run_parts.sh T PARTS.json OUTDIR NPAR : branch.py on every start list of PARTS.json, NPAR at a time with one process each; one file OUT5_<index>.jsonl per part
T=$1; P=$2; O=$3; N=$4; mkdir -p "$O"; export ANPKL=${ANPKL:-cell.pkl}
python3 -c "import json,sys;[print(i,json.dumps(p,separators=(',',':'))) for i,p in enumerate(json.load(open(sys.argv[1])))]" "$P" |
xargs -P "$N" -L 1 bash -c 'python3 -u branch.py "$0" cells ${CUR:-current.json} 38002 "$3" 1 60 "$1/OUT5_$2.jsonl" > "$1/$2.log" 2>&1' "$T" "$O"
