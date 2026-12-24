# Components and border ranks of the fourteenth cactus variety (computer-assisted)

Aditya Reddy Pullagurla (decomposition.ai). 13 December 2026. DOI 10.5281/zenodo.25544782. Preprint, not peer reviewed.

Read the PDF or Markdown in paper/. Over the complex numbers, the paper gives a smoothable cover of length 15 for nonsmoothable Gorenstein schemes of length 14 in smooth projective varieties. It classifies the irreducible components of the fourteenth cactus variety of every Veronese embedding. For the Veronese embedding of projective n-space with n at least six and degree at least 4, it computes both border ranks on the fourteenth cactus variety outside the fourteenth secant variety. For cubic forms in at least nine variables it determines both components and both border ranks at a general point of the second component. Section 9 gives a degree-414 equation on the quintic and sextic examples and the cubic in eleven variables. The ten-variable calculation uses a separate obstruction.

## Exact checks

From this directory, with Python 3.9 or later and no third-party Python packages, run the commands below. The final two use a GCC- or Clang-compatible C++17 compiler (c++ by default or set CXX).

    shasum -a 256 -c SHA256SUMS
    python3 verify/check.py
    python3 verify/stress.py
    python3 verify/net.py
    python3 verify/stress_net.py
    python3 verify/nine.py
    python3 verify/stress_nine.py
    python3 verify/ordinary.py
    python3 verify/stress_ordinary.py

The checks include the determinant 2304, products of apolar quadrics, the finite triangle calculation, the commuting equations and the earlier three-minor construction. The second pair checks two fixed 414-minors for the grouped quintic and the eleven-variable cubic. For the ten-variable cubic these programs certify the spans of 703 cofactors modulo 101 and 741 cofactors modulo 103. The third pair checks the symmetric nine-variable calculation by two different methods and the determinant 127401984 for the construction in eight variables. The final pair checks that the ordinary border rank of F9 exceeds fourteen by excluding solutions of (26) over algebraic closures in characteristics 103 and 101. The C++ support search checks all 13991544 pivot choices, while the other search considers exact supports from the start. Both check the two surviving spaces through order two. The tests include mutations and refusal of optimized Python. See logs/ for output. The general arguments are on paper.

The dated search record lists sources and limitations. No priority is asserted.

Each program took under 30 seconds on an Apple M5 Max with a single verification process. The logs give individual timings.

## Expected output

    The 35 by 35 moment minor has determinant 2304.
    The 15 apolar quadrics give 120 independent products modulo 101.
    All 31 missing-constant patterns give dimension at most 13.
    The three-minor comparison gives rank 372 modulo 101.
    Matrix ranks modulo 101 are 2094 and 1009. The selected minors have sizes 2087 and 1002.
    Over Q the affine moment Jacobian has rank 84 and the product map rank 120.
    The three-minor comparison gives rank 372 over Q. Independent row and column shears preserve the smaller test.
    Checked 117 labelled patterns. Over Q both matrix ranks exceed the diagonal values by 8 for sizes 14 and 15.
    Rejected 11 mutations and checked optimized execution and import refusal.
    The grouped quintic and the eleven-variable cubic give 421 and 417 modulo 101. Both chosen minors have size 414.
    The ten-variable cubic gives 411. The 37 by 37 net gives 703 independent cofactors modulo 101.
    Over Q the three exterior ranks are 421, 417 and 411. Both fixed 414-minors are nonzero.
    A different 38 by 38 net gives 741 independent cofactors modulo 103.
    The projections, degenerate test net, singular inverse and optimized execution were checked.
    Seven variables. The five additional tangent spaces give determinant 127401984.
    Nine variables. Of 289200 assignments, 351 pass the binary filter. Four cases remain after the weight test and two after rank checks.
    The rational systems at order one have full column ranks 12 and 11. At order two both ranks rise from 10 to 11 on augmentation.
    Twelve tangent spaces in seven variables give rank 84 and normalized determinant 127401984.
    Intermediate ranks [(151, 369), (151, 369), (151, 377), (152, 384)]
    The signed graph gives four cases. Dual cubic lifting modulo 103 excludes both remaining cases.
    Tested the zero perturbation, three tangent mutations and refusal of optimized Python.
    In characteristic 103, all 13991544 pivot choices give 429 after triples, 391 after all five rows and three supports after splitting. All coefficients on each support agree. Two spaces remain.
    Characteristic 103. The two ordinary second-order systems have ranks 8 and 9, augmented ranks 9 and 10.
    In characteristic 101 the independent enumeration gives 695 after pair tests, three supports and two spaces.
    Characteristic 101. The dual systems have 28 independent variables at order one. Both order-two systems are inconsistent only with the perturbation.
    Checked refusal of disabled assertions in Python and C++.

SHA256SUMS covers every other file in this archive, including the replay logs. Use it for the integrity check. The transcript in logs/checksums.log comes from the extraction used to produce the logs. The text is licensed CC BY 4.0 and the original code is MIT licensed. Text and code were produced with substantial help from AI systems. The author directed the work.
