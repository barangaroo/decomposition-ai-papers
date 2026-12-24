# Pinned dependency on the openai/math Lean library

Repository: https://github.com/openai/math
Commit: d8a83e95f2784780115951f4e26343f0de305676 (directory `lean/`)
Licence: Apache License 2.0 (copy in `LICENSE-APACHE-2.0`)
Toolchain of that commit: Lean 4.34.1, mathlib d13f23b723b8a846827a245b89c10fc7d3f11612

The proof imports compiled modules of this library directly. It does not state any
upstream theorem as a hypothesis, so no statement of the library is assumed: every
upstream declaration used is itself checked by Lean when the library is built. The
`#print axioms` reports in `axioms.log` include the whole import closure.

## Upstream modules imported by files of this archive

    OAI.NumberTheory.Beal.Cyclic.Bridge
    OAI.NumberTheory.Beal.Cyclic.FiberGlobal
    OAI.NumberTheory.Beal.Cyclic.LocalEstimate
    OAI.NumberTheory.Beal.Cyclic.LocalRoot
    OAI.NumberTheory.Beal.Edwards.Bounds
    OAI.NumberTheory.Beal.Edwards.Form
    OAI.NumberTheory.Beal.Edwards.Lift
    OAI.NumberTheory.Beal.IntegerDifference
    OAI.NumberTheory.Beal.Jets.Peel
    OAI.NumberTheory.Beal.Numerics
    OAI.NumberTheory.Beal.Pair.Sieve
    OAI.NumberTheory.Beal.Pair.SieveProof
    OAI.NumberTheory.Beal.PrimitiveSum
    OAI.NumberTheory.Beal.SpectralBound.Inequality
    OAI.NumberTheory.Beal.Tactic.PackedRing

## Upstream declarations that carry the argument

| Declaration | File under `lean/OAI/NumberTheory/Beal/` | SHA-256 of the file |
|---|---|---|
| `OAI.NumberTheory.Beal.Spectral.inequality` | `SpectralBound/Inequality.lean` | `1b61249edb4c22b53671e18d9f3c4f6a41be45abd30b55984f9c20c57824eacc` |
| `global_of_spectral` | `Cyclic/Bridge.lean` | `0711bb405a23a76fc8b58c60377a511a5db2a8374d571bec3e6ca1ce8025dc59` |
| `localBridge` | `Cyclic/LocalEstimate.lean` | `d3440bbc1b7228a2282b3f5087388c44140d484077395831ac21ecffa8b312f9` |
| `lift_real` | `Edwards/Lift.lean` | `8a1ad42ee31f83fced055c5fe5c769c22fe0253f22c25a44080174b9067a6a4e` |
| `size_low` | `Edwards/Bounds.lean` | `3137f3251aae0a8619f7f1a2ae9a7190aa4a37e22051a74f5fd786ae2e18c2b3` |
| `Full`, `Full.mono`, `Full.pow` | `PrimitiveSum.lean` | `6e1f14cfe47d4f39559c082e9ce43fb33a0e259b55eb0e79bdd0fb02f442b3bf` |

`Ed9Height.lean` combines the first three into the global comparison
(`lemma compare : Global Shape.Local := global_of_spectral @Spectral.inequality localBridge`).
`HxDescent.lean` uses `lift_real` and `size_low`. The primality certificates in
`HxPrattOk.lean` use `lucas_primality` from mathlib.

## Upstream files copied with changes

`adapt.py` regenerates `HxSpec.lean`, `HxSearch.lean`, `HxVerify.lean`, `HxDescent.lean`,
`HxSound.lean`, `HxBatch.lean`, `HxZero.lean` and `HxSlice0.lean` to `HxSlice20.lean` from
the following upstream files, after checking their SHA-256 values (also in `upstream.json`).
`replay.py` compares the regenerated files byte for byte with the archived ones.

| Upstream file under `lean/OAI/NumberTheory/Beal/` | SHA-256 |
|---|---|
| `Edwards/Spec.lean` | `573b49ad47008f14a81451588e8326ee9ea089e923e16bf623a816bd0f6bbafc` |
| `Edwards/Search.lean` | `00e577aa7abfcd73dcf1b5f70643376d02cdcd2078bd7a3a35d738baae44125a` |
| `Edwards/Verify.lean` | `547f244386f8e402801a3379ace4867e2281d7904f821da7207447b28e718e9d` |
| `Edwards/Descent.lean` | `db16b0dbe5c4a9a991a0a738a7d89b9bf908036c2ef4c15d5f2c18e12ffc09b7` |
| `Edwards/Sound.lean` | `bc703203c5380bd440561e3851384b4f7cab3a8ddd7bd6a095bde13cbb5b2411` |
| `Edwards/Bounds.lean` | `3137f3251aae0a8619f7f1a2ae9a7190aa4a37e22051a74f5fd786ae2e18c2b3` |

`Ed9Orbit.lean` and `HxOrbit.lean` adapt the envelope and summation argument of
`Cyclic/FiberGlobal.lean` (SHA-256
`35edf82b66e2c65347b07ca2f481e61b23d75e749353d12431763bae80368beb`). These 30 files say so
in their first lines and remain under the Apache License 2.0. The other Lean files of this
archive are the author's, written against the upstream definitions and lemmas.

`replay.py` checks the SHA-256 values of the six files used by `adapt.py` (via `upstream.json`).
It does not check `Cyclic/FiberGlobal.lean`, which is adapted by hand; its SHA-256 value is
given above and its git blob identifier below.

On 23 December 2026 the git blob identifiers of all twelve upstream files named above were
compared with those served by the GitHub API for this commit. All twelve agree:

| File under `lean/OAI/NumberTheory/Beal/` | git blob id |
|---|---|
| `Edwards/Spec.lean` | `021a3f4cc8176b9c69336a31c1c07a89bbc2bd82` |
| `Edwards/Search.lean` | `219a272ee84e8970c8e1fb712622887324f2424f` |
| `Edwards/Verify.lean` | `41e8fb0ce813823e49e6e6359d9311ffb00c8909` |
| `Edwards/Descent.lean` | `073d93358ec32b36e7819352bcd2758c592453cc` |
| `Edwards/Sound.lean` | `d68f883cd71aadcc782601ec53768ad87cf797fd` |
| `Edwards/Bounds.lean` | `88961149ce5fb4fcd20217f9014f17c2cb32fb5a` |
| `Edwards/Lift.lean` | `1dc373d3312a7ac48026df53ad9093bf654a6607` |
| `SpectralBound/Inequality.lean` | `6b39621421c66bd7a48102343fef360bbff5030d` |
| `Cyclic/Bridge.lean` | `8452c52db591208d807124c834b0e4bfbc20a3e2` |
| `Cyclic/LocalEstimate.lean` | `0d368e1438137d1330990c389b04e92df4babf2f` |
| `Cyclic/FiberGlobal.lean` | `a3431210a807c035e11bc554f331e4e69c495eac` |
| `PrimitiveSum.lean` | `a1fc22c43eb6db614b599fac5e75f1d79f0135ce` |

## Relation to the OpenAI preprints

The Lean guide of the library (`lean/docs/385.md` at this commit) lists the unrefereed OpenAI
preprints of 14 December 2026 that this development accompanies: "Beal's conjecture and primes
of order three", "The Erdős–Mollin–Walsh conjecture and gaps in powerful progressions",
"Simultaneous adelic comparison and arithmetic tensor geometry" and "Absolute spectral height
inequalities on the projective line". It states that the Lean proof of Beal's conjecture differs
from the proof in the first paper and that the formalization does not cover the main results of
the other papers. This archive uses only Lean theorems of the library and assumes no statement
of these preprints.
