# Removing extra qubits at fixed Schmidt spectrum

If $r=2^m-2^j$ with integers $m>j\ge0$, a flat Schmidt spectrum of rank $r$ has the same minimum second stabilizer Rényi entropy on every admissible qubit cut. Write $x=r/2^m$. For $x\ge3/4$ the minimum is
\[
   -\log_2\bigl(21-42/x+28/x^2-6/x^3\bigr).
\]
For $x=1/2$ it is zero. All minimizing states are local Clifford images of the equal superposition of the first $r$ matching binary labels, up to common phase.

For a general spectrum, increasing the register sizes preserves the optimum if the mean of the Schmidt amplitudes on the smallest possible qubit register is at least $(5/9)^{1/4}$ times the largest amplitude. The [proof](PROOF.md) gives a more general criterion in (3). For example, the result gives the minimum and all minimizing states for step spectra of length $a=2^m$ with any simultaneous drops at $a-2^j\ge7a/8$.

The [QICLean note](https://github.com/LionSR/QICLean/blob/4f290e52d87ca963643343968adb8a103172a38a/docs/conjectures/nonlocal_magic.md) asks about complementary steps on unequal registers. The flat case follows here, as do the indicated families with several drops. [Yu's Round 5](https://doi.org/10.5281/zenodo.24658459) supplies the inverse theorem and earlier transfer results. The remaining complementary staircases and [Sierant's general conjecture](https://arxiv.org/abs/2609.13106v2) remain open here.

The [replay instructions](REPLAY.md) include two exact polynomial certificates. The flat theorem and the criterion are independent of the companion proof used for the mixed-step corollary.
