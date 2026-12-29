# Fourth moments of Pauli coefficients

For any complex contraction on $n$ qubits, fix the sum $r$ of its singular values. Fill a diagonal with $\lfloor r\rfloor$ ones, the fractional part of $r$ if needed, and zeros. This matrix maximizes $2^{-n}$ times the sum of the fourth powers of the absolute Pauli traces. All maximizers follow by Clifford conjugation, Pauli multiplication and a common phase. [The proof](PROOF.md) gives the value by a binary recurrence and a dimension-independent stability estimate for projections of fixed rank.

For two equal qubit registers with $d$ labels each, take $r$ Schmidt amplitudes proportional to $1+t$ and the remaining $d-r$ proportional to one, with $1\le r<d$ integral and $t\ge-1$. When $10^7r^4t^2(1+|t|)^2\le d$, all minimizers of second stabilizer Rényi entropy under local changes of basis are the decreasing paired state up to local Clifford operations and common phase.

Yu’s [Round 7, Section 1](https://doi.org/10.5281/zenodo.24658459) gives the rank-two formula at fixed singular values and the positive reduction in general. The [checks](REPLAY.md) include an exact rank-five example showing why separate sharp bounds on the compressed matrices do not establish [Conjecture 1 in Sierant](https://arxiv.org/abs/2609.13106v2). The general conjecture remains open.
