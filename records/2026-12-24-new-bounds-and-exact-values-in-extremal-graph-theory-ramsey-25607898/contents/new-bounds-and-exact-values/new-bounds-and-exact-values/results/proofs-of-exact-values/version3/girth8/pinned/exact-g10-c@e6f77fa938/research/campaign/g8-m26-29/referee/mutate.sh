#!/bin/bash
# each mutation = one sed on a scratch copy; graphs.py must report failures
G=/home/user/decomposition.ai/research/campaign/g8-m26-29; W=$PWD/mut
mut() { mkdir -p $W/$1; cp $G/encode_root.py $G/shapes.py $W/$1/; sed -i "$3" $W/$1/$2; cmp -s $G/$2 $W/$1/$2 && echo "NOT APPLIED $1"; echo "== $1: $(nice python3 graphs.py 101 40 $1 $W/$1 2>&1 | grep FAIL)"; }
mut cap_all encode_root.py 's/w0 if size\[c\] >= k0 else w0 - 1/w0 - 1/'
mut cap_ball encode_root.py 's/min(m - size\[c\],/min(m - size[c] - 1,/'
mut rowball encode_root.py 's/weighted(enc, lits, n)/weighted(enc, lits, n - 1)/'
mut nospare encode_root.py 's/^    spare = r2 - .*/    spare = 0/'
mut kr encode_root.py 's/kr = (n + 2 \* c2 + r2) \/\/ 5/kr = n \/\/ 5/'
mut lexcols encode_root.py 's/enc.lex(\[x\[a\]\[j\] for a in range(m)\], \[x\[a\]\[j + 1\] for a in range(m)\])/enc.lex([x[a][j + 1] for a in range(m)], [x[a][j] for a in range(m)])/'
mut lexrows encode_root.py 's/enc.lex(part(\[a\]), part(\[b\]))/enc.lex(part([b]), part([a]))/'
mut lexchild encode_root.py 's/if t\[p\] == t\[p + 1\]/if True/'
mut lexblock encode_root.py 's/if shape\[i\] == shape\[i + 1\]/if len(shape[i]) == len(shape[i + 1])/'
mut tiebreak shapes.py 's/w0 if k >= k0 else w0 - 1/w0 - 1/'
mut loss_a shapes.py 's/4 \* (k - 1) - 2 \* r2 - c2/4 * (k - 1) + 1/'
mut loss_b shapes.py 's/+ 2 \* inner - r2 > N/+ 2 * inner + 1 > N/'
mut loss_c_row shapes.py 's/- 2 \* z \* (kc - 3)$/+ 4 * z/'
mut loss_c_col shapes.py 's/- 2 \* z2 \* (kr - 3)/+ 4 * z2/'
mut maxdeg shapes.py 's/return (M + 2 \* r2 + c2) \/\/ 5/return M \/\/ 5/'
