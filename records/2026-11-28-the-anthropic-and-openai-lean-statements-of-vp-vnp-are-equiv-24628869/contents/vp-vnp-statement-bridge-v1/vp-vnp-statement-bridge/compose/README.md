# Compose: OpenAI's statement from Anthropic's proof

Anthropic's `vp-vnp` sources (byte-identical to `anthropics/formal-math` commit `11b6c7e`) plus the bridge from `../package/`, on Lean 4.33.1 / Mathlib `0df444a`. `Composed.lean` proves `openai_statement_from_anthropic`, whose type equals OpenAI's `vp_ne_vnp` type. Only change: `VPVNPBridge/Gates.lean` imports `Statement` (Anthropic's module) instead of `Upstream.AnthropicStatement`.

```bash
lake build   # about 6 min with Mathlib built; prints the axioms
```

See `../package/README.md` for scope and limits.
