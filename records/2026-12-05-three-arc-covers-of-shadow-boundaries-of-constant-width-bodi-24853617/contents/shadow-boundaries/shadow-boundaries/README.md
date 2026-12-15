# Three-arc covers of shadow boundaries of constant-width bodies in three dimensions

Aditya Reddy Pullagurla (decomposition.ai), 2026.

- `paper/shadow-boundaries.pdf`, `paper/shadow-boundaries.tex`: the paper (6 pages). The proof in the paper is by hand and does not depend on the programs below.
- `checks/`: two independently written programs that enumerate the finite circular configurations excluded in Section 3 of the paper (seven arcs, and ten arcs with every end at a start). They are optional cross-checks, not part of the proof.
- `logs/`: output of both programs.

## Running the checks

From the `checks/` folder:

    c++ -std=c++17 -O3 order_kernel.cpp -o order_kernel
    ./order_kernel
    ./order_kernel 10 3 all
    python3 replay_order.py

Each program enumerates every cyclic order of the arc endpoints and their antipodes, including ties. For each order it tests whether the signed chords can be chosen without proper crossings, and then applies the height conditions. Both programs exit with an error unless they reproduce these counts:

| Case | Orders | Orders with every span at most π | Orders admitting noncrossing chords | Orders surviving the height conditions |
|---|---:|---:|---:|---:|
| 7 arcs | 282772 | 268612 | 0 | 0 |
| 10 arcs, every end at a start | 3363 | 2403 | 1 | 0 |

The C++ program uses only the standard library. The Python program uses only the standard library and runs in about 2 seconds.

## Licence

See `LICENSE`: CC BY 4.0 for the text, MIT for the code.
