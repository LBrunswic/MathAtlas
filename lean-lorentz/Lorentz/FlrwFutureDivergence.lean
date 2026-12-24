import Lorentz.FlrwFutureDivergence.Fibres

/-!
# FLRW spacetimes with `∫^∞ a/√(1 + a²) dt = ∞`: the distance diverges to the future

Programme target T-loc-flrw-future-divergence (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked.**

| file | what |
|---|---|
| `FlrwFutureDivergence.Delay` | the change of time that lengthens the curves |
| `FlrwFutureDivergence.Theorem` | `d(γ(r), γ(s)) → ∞`, for a complete fibre |
| `FlrwFutureDivergence.Fibres` | `K = 1, 0, -1`; no future boundary point; instances |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
