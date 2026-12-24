#!/bin/bash
# production queue; resumable (verified cases are skipped).  WK = workers per run
cd "$(dirname "$0")"; WK=${WK:-2}; TO=14400
python3 run_cert.py S17_25_16 17 25 16 $WK $TO
python3 run_cert.py S19_22_21 19 22 21 $WK $TO --amin 3:5
python3 run_cert.py S18_23_18 18 23 18 $WK $TO --amin 2:6
python3 run_cert.py S19_25_20 19 25 20 $WK $TO --amin 3:3+2:8
