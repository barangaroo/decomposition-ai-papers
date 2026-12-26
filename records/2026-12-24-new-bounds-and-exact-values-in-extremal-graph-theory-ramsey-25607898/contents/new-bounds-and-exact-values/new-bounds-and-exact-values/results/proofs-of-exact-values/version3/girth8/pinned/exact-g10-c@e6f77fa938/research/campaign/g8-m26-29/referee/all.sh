for s in 2 3 4 5 6 7; do nice python3 graphs.py $s 60; done > graphs.log 2>&1
bash mutate.sh > mutate.log 2>&1
nice python3 simple.py > simple.log 2>&1
