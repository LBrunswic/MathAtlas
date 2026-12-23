import Lorentz.SecondBianchi.Tensor
import Lorentz.SecondBianchi.Contraction
import Lorentz.SecondBianchi.Frame
import Lorentz.SecondBianchi.Manifold
import Lorentz.SecondBianchi.Examples

/-!
# The second Bianchi identity

Target T-lor-second-bianchi (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), for T-loc-vacuum-reduced-system. No label is marked.

| module | content |
|---|---|
| `SecondBianchi/Tensor` | `∇R` for a Christoffel map; the second Bianchi identity; the pair symmetry of `R` and of `∇R`; the intertwining lemma |
| `SecondBianchi/Contraction` | the trace of a vector-valued bilinear map; `∇Ric`; the divergence of `R` on its first pair is the antisymmetrised `∇Ric`, and `0` for `Ric = 0` |
| `SecondBianchi/Frame` | the same along a frame field; the equations of evolution of the curvature in a frame parallel along `e₀`; bounds of their right sides |
| `SecondBianchi/Manifold` | the tensor `∇R` on `T_x M`, independent of the chart, natural; the identities on the manifold |
| `SecondBianchi/Examples` | Kasner's metrics: both sides computed apart and not `0`; the Ricci-flat ones; a frame that satisfies every hypothesis |

## Hypothesis checklist

In each module.

## SCOPE (disclosed)

In each module. Not here: the twice contracted identity, parallel frames, and the equations for the frame and its connection.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
