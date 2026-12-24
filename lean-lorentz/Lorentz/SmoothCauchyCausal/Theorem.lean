import Lorentz.SmoothCauchyCausal.Detour
import Lorentz.SmoothGeroch
import Lorentz.LipschitzPushUp

/-!
# A Lorentzian manifold of dimension at least 2 with a Cauchy surface is causal

Programme target T-loc-smooth-cauchy-causal (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`, one step of (ii) ⇒ (i).
**No label is marked.**

> Let $M$ be a Lorentzian manifold. The following are equivalent: (i) $M$ is globally hyperbolic; (ii) $M$ admits a Cauchy hypersurface.
> Moreover, if these properties hold, then $M$ is homeomorphic to $\Sigma\times \RR$.

* **`TimeOrientation.isCausal_of_isCauchySurface`**: a time-oriented Lorentzian manifold of dimension at least 2, with a locally Lipschitz metric, which has a Cauchy surface is causal.
  `TimeOrientation.isCausal_of_isCauchySurface_of_pushUp`: for a continuous metric with push-up.
* **`TimeOrientation.splitting_of_isCauchySurface`**: the last sentence of the theorem under (ii) alone: in dimension at least 2, for a locally Lipschitz metric, a manifold with a Cauchy surface `S` is
  causal and homeomorphic to `S × ℝ`, no global hyperbolicity assumed. The circle, of dimension 1, is not homeomorphic to `{0} × ℝ`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `M` smooth, finite-dimensional, Hausdorff, second countable | ⚠ weakened: C² and T1 for causality; ✓ carried for the splitting |
| `g` smooth | ⚠ weakened: locally Lipschitz, or continuous with push-up |
| a time orientation (implicit in the paper) | ✓ carried |
| dimension: `n ∈ ℕ*` in the paper (`:166–167`) | ⚠ strengthened: at least 2, `2 ≤ finrank ℝ E`; needed, see `SmoothCauchyCausal.Circle` |
| `S` a Cauchy surface | ✓ `IsCauchySurface` (DEC-14): every inextensible causal curve meets `S` in exactly one **point**; a curve may pass through it at several parameters |
| connected | ⚠ weakened: not used |

## SCOPE (disclosed)

* (ii) ⇒ (i) is not proved: strong causality and compact diamonds are not here.
* The regularity: only push-up asks more than a continuous metric. Whether push-up is needed is not settled.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M}

namespace TimeOrientation

/-- **A Cauchy surface makes a spacetime causal**, for a continuous metric with push-up, in dimension at least 2. -/
theorem isCausal_of_isCauchySurface_of_pushUp [T1Space M] [SecondCountableTopology M] (τ : TimeOrientation g) (hP : τ.causality.PushUp) (hE : 2 ≤ finrank ℝ E) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : τ.causality.IsCausal :=
  hS.isCausal_of_chronalDetour τ.causality_causallyArcConnected hP τ.causality_nonemptyChronalCones fun s _ ↦ τ.causality_hasChronalDetourAt hE s

/-- **A time-oriented Lorentzian manifold of dimension at least 2 with a Cauchy surface is causal**, for a locally Lipschitz metric on a C² manifold. In dimension 1 this is false, the points of the image
being counted (`exists_circle_isCauchySurface_not_isCausal`). -/
theorem isCausal_of_isCauchySurface [IsManifold 𝓘(ℝ, E) 2 M] [T1Space M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (hE : 2 ≤ finrank ℝ E) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : τ.causality.IsCausal :=
  τ.isCausal_of_isCauchySurface_of_pushUp (τ.causality_pushUp hg) hE hS

/-- **The splitting from a Cauchy surface alone** (`ETT.tex:1007`, under (ii)): a smooth time-oriented manifold of dimension at least 2, with a locally Lipschitz metric, which has a Cauchy surface `S` is causal, and there is
a homeomorphism `ψ : S × ℝ → M` with `ψ(x, 0) = x` and causal lines. Global hyperbolicity is not assumed. -/
theorem splitting_of_isCauchySurface [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (hE : 2 ≤ finrank ℝ E) {S : Set M}
    (hS : τ.causality.IsCauchySurface S) : τ.causality.IsCausal ∧ ∃ ψ : S × ℝ ≃ₜ M, τ.causality.IsCauchySplitting S ψ :=
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hc := τ.isCausal_of_isCauchySurface hg hE hS
  ⟨hc, τ.exists_isCauchySplitting hc hS⟩

end TimeOrientation

end Lorentz
