import aut, sys
aut.n=21
for c in ([21],[7,7,7],[3]*7,[7]):
    print(c, aut.run(c,60,degs=(7,11)),flush=True)
