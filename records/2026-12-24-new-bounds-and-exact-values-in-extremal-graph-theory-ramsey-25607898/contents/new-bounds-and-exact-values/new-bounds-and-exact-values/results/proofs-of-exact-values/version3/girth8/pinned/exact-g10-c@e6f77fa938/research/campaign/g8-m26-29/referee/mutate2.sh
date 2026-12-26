source <(sed -n '/^G=/p;/^mut()/p' mutate.sh)
mut lexchild_rev encode_root.py 's/enc.lex(part(bl\[p\]), part(bl\[p + 1\]))/enc.lex(part(bl[p + 1]), part(bl[p]))/'
mut lexblock_rev encode_root.py 's/enc.lex(part(sum(blocks\[i\], \[\])), part(sum(blocks\[i + 1\], \[\])))/enc.lex(part(sum(blocks[i + 1], [])), part(sum(blocks[i], [])))/'
