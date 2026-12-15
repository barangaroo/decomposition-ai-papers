# The Anthropic and OpenAI Lean statements of VP ≠ VNP are equivalent

- `paper/`: the 3-page note (tex + pdf).
- `package/`: the bridge (Lean 4.33.1, Mathlib `0df444a`). Start with `package/README.md`; run `package/reproduce.sh`.
- `compose/`: Anthropic's unmodified `vp-vnp` development (Apache-2.0, `compose/LICENSE`, `compose/NOTICE-anthropic`) plus the bridge, proving OpenAI's headline statement from Anthropic's proof. Run `lake build` there.
- `kernel2/`: the Lean 4.35.0-rc2 port used for the con-ron and NanoDa runs, with diffs and logs.

A fresh checkout needs Mathlib: in `package/` and `compose/`, `lake exe cache get` before `lake build` (the logs here were produced with Mathlib already built).

Licence: Apache-2.0 (`LICENSE`). `package/Upstream/AnthropicStatement.lean` and `compose/` contain Anthropic's code; `package/Upstream/OpenAIVPVNP.lean` and the copies elsewhere are OpenAI's (Apache-2.0).
