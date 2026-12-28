import Lorentz.SmoothGeroch.Hypersurface
import Lorentz.AdmissibleMeasures.Theorem
import Lorentz.NoUGHDFlat.Product
import Lorentz.SecondCountable
import Causal.Geroch

/-!
# Geroch's theorem for Lorentzian manifolds: (i) ⇒ (ii) and the splitting

Programme target T-loc-smooth-geroch-splitting (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). Source: ETT, `papers/ett/legacy/labeled/ETT.tex`, `theo:geroch_mr`, `:1002–1008`.
**No label is marked**: (ii) ⇒ (i) is not here.

> Let $M$ be a Lorentzian manifold. The following are equivalent: (i) $M$ is globally hyperbolic; (ii) $M$ admits a Cauchy hypersurface.
> Moreover, if these properties hold, then $M$ is homeomorphic to $\Sigma\times \RR$.

* **`TimeOrientation.geroch_mr_i_imp_ii`**: (i) ⇒ (ii) and the last sentence, for a smooth metric. A globally hyperbolic `M` has a Cauchy surface, and is homeomorphic to `Σ × ℝ` for **every** Cauchy surface `Σ`.
* `TimeOrientation.geroch_mr_of_isLocallyLipschitz`: the same for a locally Lipschitz metric, with all that the proof gives: a Cauchy time function strictly increasing along `≤`, Cauchy surfaces that are closed
  topological hypersurfaces, and a homeomorphism `Σ × ℝ → M` which is the inclusion on `Σ × {0}` and has causal lines.
* `TimeOrientation.exists_isCauchyTimeFunction`, `TimeOrientation.exists_isCauchySurface`: the first half, on a C² manifold.
* `TimeOrientation.geroch_mr_i_imp_ii_of_connected`: for `M` connected the second countability is not asked.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `M` a Lorentzian manifold (`:166–168`) | ✓ smooth manifold, of finite dimension, Hausdorff, second countable (`:255`), smooth metric; ⚠ weakened: locally Lipschitz metric in the general forms; orientable (`:166`) not used |
| dimension `n ∈ ℕ*` | ✓ carried by the metric: its signature needs a timelike vector |
| a time orientation: the paper has none in the statement; it is what makes `J^±` defined | ✓ carried |
| (i) globally hyperbolic (`:995–997`): causal and `J(p, q)` compact | ✓ `Causal.Causality.GloballyHyperbolic` |
| connected: not in the paper | ✓ not asked |

| paper conclusion | here |
|---|---|
| (ii) `M` admits a Cauchy hypersurface (`:999–1001`) | ✓ `IsCauchySurface`, as ruled in DEC-14: met exactly once by every **inextensible** causal curve; and a closed, locally flat topological hypersurface |
| `M` is homeomorphic to `Σ × ℝ`; the statement does not say what `Σ` is | ✓ for every Cauchy surface `Σ`, as `theo:geroch_sing` says it (`:1778`) |
| (ii) ⇒ (i) | ✗ **not here** |

## SCOPE (disclosed)

* **(ii) ⇒ (i) is not treated**, so the equivalence of the paper is not proved: only (i) ⇒ (ii) and the splitting under (i).
* « Every causal curve meets `S` exactly once », as printed, admits no Cauchy surface: constant curves are causal (`Causal.Causality.not_isCauchySurfaceLiteral`). DEC-14 rules « inextensible ».
* The causal curves of `IsCauchySurface` are ETT's, continuous; those of the metric are piecewise C¹. The surfaces met once by the inextendible timelike curves (Sbierski, O'Neill) are not treated.
  For a smooth embedded spacelike hypersurface, `g` smooth and globally hyperbolic, dimension at least two, the two notions agree: `TimeOrientation.isCauchyHypersurface_iff_isCauchySurface` (`Lorentz.C0Extension.Cauchy`).
* Existence is by Geroch's volume functions, `T = log (μ(J⁻(x)) / μ(J⁺(x)))`, with the measure of `Lorentz.AdmissibleMeasures.*`, and `Σ = {T = 0}`. Neither `T` nor `Σ` is smooth: a smooth
  Cauchy time function with timelike gradient, and smooth spacelike Cauchy hypersurfaces, are in `Lorentz.SmoothCauchyTime` (`geroch_mr_smooth`). No smooth splitting (Bernal–Sánchez) is claimed. The homeomorphism is by the flow of a complete timelike field, not by a gradient of `T`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]
  {g : Metric E M}

namespace TimeOrientation

/-- **A globally hyperbolic Lorentzian manifold has a Cauchy time function**, strictly increasing along `≤` (DEC-15), and its zero set is a Cauchy surface; for a locally Lipschitz metric on a C² manifold. -/
theorem exists_isCauchyTimeFunction [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (hG : τ.causality.GloballyHyperbolic) :
    ∃ T : M → ℝ, τ.causality.IsCauchyTimeFunction T ∧ (∀ x y, τ.causality.le ⊤ x y → x ≠ y → T x < T y) ∧ τ.causality.IsCauchySurface (T ⁻¹' {0}) := by
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  have hSC := stronglyCausal_of_globallyHyperbolic hG
  obtain ⟨μ, h1, h2⟩ := τ.mesure_dieckmann_Lorentz_of_isLocallyLipschitz hg hSC
  have hJm : ∀ p, τ.causality.Jminus ⊤ {p} ≠ {p} := fun p ↦ (Jplus_Jminus_ne_singleton hG.1 p).2
  have hJp : ∀ p, τ.causality.Jplus ⊤ {p} ≠ {p} := fun p ↦ (Jplus_Jminus_ne_singleton hG.1 p).1
  obtain ⟨T, hT, hlt⟩ := Causal.Causality.geroch_i_imp_ii h2 h1 τ.causality_tarentin τ.causality_causallyArcConnected hJm hJp hG
  exact ⟨T, hT, hlt, hT.isCauchySurface τ.causality_causallyArcConnected hSC hJm hJp hlt⟩

/-- **ETT, `theo:geroch_mr`, (i) ⇒ (ii)**: a globally hyperbolic Lorentzian manifold admits a Cauchy surface; for a locally Lipschitz metric on a C² manifold. -/
theorem exists_isCauchySurface [IsManifold 𝓘(ℝ, E) 2 M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) (hG : τ.causality.GloballyHyperbolic) :
    ∃ S : Set M, τ.causality.IsCauchySurface S := by
  obtain ⟨T, -, -, h⟩ := τ.exists_isCauchyTimeFunction hg hG
  exact ⟨_, h⟩

/-- **ETT, `theo:geroch_mr`, (i) ⇒ (ii) and the splitting, the full form**, for a locally Lipschitz metric on a smooth manifold of dimension `d + 1`. If `M` is globally hyperbolic then

1. it has a Cauchy time function `T`, strictly increasing along `≤`, and `{T = 0}` is a Cauchy surface;
2. every Cauchy surface `S` is closed, acausal, and a locally flat topological hypersurface of dimension `d`;
3. for every Cauchy surface `S` there is a homeomorphism `ψ : S × ℝ → M` with `ψ(x, 0) = x` and causal lines. -/
theorem geroch_mr_of_isLocallyLipschitz [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsLocallyLipschitz) {d : ℕ} (hd : finrank ℝ E = d + 1)
    (hG : τ.causality.GloballyHyperbolic) :
    (∃ T : M → ℝ, τ.causality.IsCauchyTimeFunction T ∧ (∀ x y, τ.causality.le ⊤ x y → x ≠ y → T x < T y) ∧ τ.causality.IsCauchySurface (T ⁻¹' {0})) ∧
      ∀ S : Set M, τ.causality.IsCauchySurface S →
        (IsClosed S ∧ τ.causality.IsAcausal S ∧ ∀ p ∈ S, ∃ e : OpenPartialHomeomorph M (ℝ × EuclideanSpace ℝ (Fin d)), p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ S ↔ (e x).1 = 0) ∧
          ∃ ψ : S × ℝ ≃ₜ M, τ.causality.IsCauchySplitting S ψ :=
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  ⟨τ.exists_isCauchyTimeFunction hg hG, fun _ hS ↦
    ⟨⟨τ.isClosed_of_isCauchySurface hG.1 hS, isAcausal_of_isCauchySurface hS, fun p _ ↦ τ.exists_chart_isCauchySurface hG.1 hS hd p⟩, τ.exists_isCauchySplitting hG.1 hS⟩⟩

/-- **ETT, `theo:geroch_mr`** (`ETT.tex:1002–1008`), **(i) ⇒ (ii) and the last sentence**: a globally hyperbolic Lorentzian manifold `(M, g)`, smooth, Hausdorff, second countable, time-oriented, admits a Cauchy
surface, and is homeomorphic to `Σ × ℝ` for every Cauchy surface `Σ`. The implication (ii) ⇒ (i) is not proved here. -/
theorem geroch_mr_i_imp_ii [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) (hG : τ.causality.GloballyHyperbolic) :
    (∃ S : Set M, τ.causality.IsCauchySurface S) ∧ ∀ S : Set M, τ.causality.IsCauchySurface S → Nonempty (M ≃ₜ S × ℝ) :=
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  ⟨τ.exists_isCauchySurface (hg.isLocallyLipschitz_of_one_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) hG, fun _ hS ↦ by
    obtain ⟨ψ, -⟩ := τ.exists_isCauchySplitting hG.1 hS
    exact ⟨ψ.symm⟩⟩

/-- **The same for `M` connected, with no countability hypothesis**: a connected Hausdorff manifold with a C² Lorentzian metric is second countable (Geroch 1968, `Metric.secondCountableTopology`). -/
theorem geroch_mr_i_imp_ii_of_connected [IsManifold 𝓘(ℝ, E) ∞ M] [PreconnectedSpace M] (τ : TimeOrientation g) (hg : g.IsCkMetric ∞) (hG : τ.causality.GloballyHyperbolic) :
    (∃ S : Set M, τ.causality.IsCauchySurface S) ∧ ∀ S : Set M, τ.causality.IsCauchySurface S → Nonempty (M ≃ₜ S × ℝ) :=
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))
  haveI : SecondCountableTopology M := Metric.secondCountableTopology (hg.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)))
  τ.geroch_mr_i_imp_ii hg hG

end TimeOrientation

end Lorentz
