# Search for earlier work, 23 December 2026

Searched: arXiv, OpenAlex, TheoremSearch, zbMATH Open, Zenodo, GitHub (repositories, forks and code), hexagonmath.org and the web, on 23 December 2026, for qudit or qutrit versions of the Barnes–Wall norm, lattice norms on qudit states, the lattice spanned by odd-prime stabilizer states, and exact values of magic measures on |CCZ_p⟩^{⊗m}, |N⟩^{⊗n} and |S⟩^{⊗n}.

## Queries

Automated search (all channels): "Wall lattice qudit stabilizer states minimal vectors"; "qudit Barnes-Wall magic monotone"; "Barnes-Wall norm qudit odd prime"; "CCZ qudit magic monotone lower bound controlled-Clifford gates"; "qutrit strange state Norrell state magic monotone"; "cyclotomic lattice norm magic state qutrit"; "lattice of stabilizer states Z[zeta_p] magic". Citing works and later works of the first author were requested for Kalra–Sinha (arXiv:2503.04101) and Wall (doi:10.1017/S0027763000023837).

By hand (arXiv API): "Barnes-Wall" with qudit; "Barnes-Wall" with qutrit; "Barnes Wall" with magic; qudit, lattice, stabilizer and magic in the abstract; qutrit with "magic monotone"; CCZ, qudit and "lower bound"; "Norrell"; qutrit with "strange state". Zenodo by hand: Barnes Wall with qudit, qutrit, stabilizer or magic; stabilizer cyclotomic lattice; qudit stabilizer extent; approximate stabilizer rank qudit. GitHub by hand: repository searches for qutrit or qudit Barnes–Wall lattices, stabilizer lattices and stabilizer rank. Hexagon: Barnes-Wall; qutrit; qudit stabilizer; stabilizer lattice; magic monotone. Web: qudit stabilizer nullity and CCZ counts; Barnes–Wall norm generalisations.

## Failed channels

- The arXiv channel of the automated search was rate-limited (HTTP 429) on all seven queries; the eight arXiv queries listed above were run by hand instead.
- zbMATH Open returned a server error (HTTP 502) on one of seven queries.
- The automated lists of works citing arXiv:2503.04101 returned unrelated records, and the OpenAlex and Semantic Scholar citation services were rate-limited when retried by hand. The journal page of Kalra–Sinha (Quantum 10, 2179) lists four citing works, which were checked by title: Arunachalam–Dutt (arXiv:2510.05890, arXiv:2606.07425), Dutt (arXiv:2610.03658), Sinha–Lovitz (arXiv:2610.06819); none concerns qudits.

## Relevant hits and verdicts

- G. E. Wall, Nagoya Math. J. 21 (1962) 199–222, doi:10.1017/S0027763000023837. Constructs the odd-prime lattice spanned by the Gauss-normalised stabilizer vectors, describes it by digits (4.1.4)–(4.1.5), and determines its minimal vectors (Theorem 4.3.1). These are used, with credit, and not claimed.
- J. Prajapati, github.com/infinityscroll/strange-stabilizer-rank, version 0.2.0 (16 August 2026). Identifies Wall's lattice at p = 3 with the span of phase-adjusted qutrit stabilizer states and derives a stabilizer-fidelity bound and an Ω(t/log t) rank bound for the Strange state. Used, with credit; no lattice norm or gate count.
- V. Kliuchnikov and S. Schönnenbeck, arXiv:2404.17677v2. Qubit Barnes–Wall lattices; small qutrit and ququint cases computed; remark that the qutrit analogue lacks a tensor-product structure. Credited.
- A. R. Kalra and P. Sinha, Quantum 10 (2026) 2179, arXiv:2503.04101v3. The qubit Barnes–Wall norm; no qudit version (no mention of qudits or odd primes). The definition here follows theirs.
- Y. Ma and B. Liu, doi:10.5281/zenodo.25472746 (20 December 2026); X. Z. Zhong, doi:10.5281/zenodo.25335759 (17 December 2026); P. Sinha and B. Lovitz, arXiv:2610.06819. Extent-versus-rank and approximate-rank bounds stronger than those the lattice gives; those bounds are therefore not claimed.
- F. Labib and V. Russo, arXiv:2605.28586. Stabilizer-rank bounds for qutrit magic-state orbits (Norrell, Strange); no lattice norm.
- M. Ohta and K. Sakurai, arXiv:2506.11725. Magic states read off from the E₆ and other lattices; no lattice norm on states and no values for the Strange, Norrell or CCZ states (abstract).
- M. Beverland, E. Campbell, M. Howard and V. Kliuchnikov, arXiv:1904.01124 (stabilizer nullity, qubits); V. Veitch et al., New J. Phys. 16 (2014) 013009 (mana). Other monotones; not compared.
- No other hit (Zenodo, GitHub, Hexagon, TheoremSearch, OpenAlex keyword results) concerns a lattice norm on qudit states.

Verdict: no earlier statement of the results of Section 3 of the paper was found. This is not a claim of priority.
