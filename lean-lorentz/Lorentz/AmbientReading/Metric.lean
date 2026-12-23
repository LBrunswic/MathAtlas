import Lorentz.SmoothCausal.Facts
import Lorentz.QuasilinearNesting
import Lorentz.AmbientReading.Abstract

/-!
# A metric on an open `W`, read in the ambient space: the properties the ERS theorems ask

Programme target T-loc-quasilinear-reading (`programme/roadmap.toml`; layer 3, model `quasilinear`; provides
`causally_arc_connected`, `tarentin`, `absolutely_minimal`). **No label is marked.**

`σ` is a time orientation of a metric `k` on an open `W ⊆ M`, and `σ.ambientCausality`
(`Lorentz.QuasilinearNesting`) its causality read in `M`. The dictionary is `Lorentz.AmbientReading.Abstract`;
the properties of the spacetime `W` are the package's.

| property, for `σ.ambientCausality` | metric |
|---|---|
| `CausallyArcConnected`, `AbsolutelyMinimalOn V` for every open `V ⊆ M` | continuous |
| `TarentinOn W`, `ChronalNeighboursOn W` | continuous |
| `GloballyHyperbolicOn W`, `IsCauchySurfaceOn W S`: iff the spacetime `W` | continuous |
| `PushUp`, `CausallyOpen` | locally Lipschitz |
| `CompactSlabs W S`, `W` globally hyperbolic, `S` a Cauchy surface of it (ETT's) | locally Lipschitz |
| `CompactSlabs W S`, `W` globally hyperbolic and connected, `S` met once by the inextendible timelike curves | C² |
| `IsCauchyLocalDevelopment W S`: iff `W` is globally hyperbolic and `S` a Cauchy surface of it | locally Lipschitz |

§ 2 states them for `g(u, du)` on `U`: locally Lipschitz for `g` of class C¹ and `u` of class C² on `U`.

## Hypothesis checklist

| target | here |
|---|---|
| `U` open in `ℝ^{d+1}` | ⚠ weakened: in a manifold `M` (§ 1), in a normed space (§ 2) |
| continuous field | ✓ for the first three rows; ⚠ strengthened as in the table for the others |
| finite dimension | not used in the first three rows; ✓ carried in the others |
| Hausdorff, second countable | asked of `M` for the compact slabs and for `IsCauchyLocalDevelopment`; with a C² metric second countability is derived. True in § 2 |
| `S ⊆ U` | ⚠ weakened: not used |

## SCOPE (disclosed)

* `ChronalNeighbours` on `M` is false for `W ≠ M` (`not_chronalNeighbours_of_notMem`), and so is `Tarentin` when a
  point outside `W` is not isolated in `M` (`not_tarentin_of_notMem`), always the case for `E ≠ 0`: a point outside `W`
  is related to itself only.
* Global hyperbolicity and the Cauchy property of `S` are not proved: they are what a development is.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. A metric on an open subset of a manifold -/

section Manifold

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {W : Opens M} {k : Metric E W} {S : Set M}

namespace TimeOrientation

variable (σ : TimeOrientation k)

/-- The spacetime `W` is found back in the ambient reading. -/
theorem ambientCausality_restrict_toSubtype :
    (σ.ambientCausality.restrict W).toSubtype = σ.causality :=
  Causal.LocalCausality.extend_ofOpens_restrict_toSubtype _

/-! ### A continuous metric -/

/-- **Causally arc-connected**, on `M` hence on every open set. -/
theorem ambientCausality_causallyArcConnected : σ.ambientCausality.CausallyArcConnected :=
  (Causal.LocalCausality.extend_ofOpens_causallyArcConnected_iff _).2 σ.causality_causallyArcConnected

theorem ambientCausality_causallyArcConnectedOn (V : Opens M) :
    σ.ambientCausality.CausallyArcConnectedOn V :=
  Causal.Causality.CausallyArcConnectedOn.mono σ.ambientCausality_causallyArcConnected le_top

/-- **Absolutely minimal on every open set of `M`.** -/
theorem ambientCausality_absolutelyMinimalOn (V : Opens M) :
    σ.ambientCausality.AbsolutelyMinimalOn V :=
  (σ.ambientCausality_causallyArcConnectedOn V).absolutelyMinimalOn

theorem ambientCausality_tarentinOn : σ.ambientCausality.TarentinOn W :=
  (Causal.LocalCausality.extend_ofOpens_tarentinOn_iff _).2 σ.causality_tarentin

theorem ambientCausality_chronalNeighboursOn : σ.ambientCausality.ChronalNeighboursOn W :=
  (Causal.LocalCausality.extend_ofOpens_chronalNeighboursOn_iff _).2 σ.causality_chronalNeighbours

/-- **`W` is globally hyperbolic in the ambient reading exactly when the spacetime `W` is.** -/
theorem ambientCausality_globallyHyperbolicOn_iff :
    σ.ambientCausality.GloballyHyperbolicOn W ↔ σ.causality.GloballyHyperbolic :=
  Causal.LocalCausality.extend_ofOpens_globallyHyperbolicOn_iff _

/-- **`S` is a Cauchy surface of `W` in the ambient reading exactly when its trace is one of the spacetime
`W`.** -/
theorem ambientCausality_isCauchySurfaceOn_iff :
    σ.ambientCausality.IsCauchySurfaceOn W S ↔ σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) :=
  Causal.LocalCausality.extend_ofOpens_isCauchySurfaceOn_iff _

theorem not_chronalNeighbours_of_notMem {x : M} (hx : x ∉ W) :
    ¬ σ.ambientCausality.ChronalNeighbours := fun h ↦
  hx (((Causal.LocalCausality.extend_ofOpens_chronalNeighbours_iff _).1 h).2 ▸ trivial)

theorem not_tarentin_of_notMem {x : M} [(𝓝[≠] x).NeBot] (hx : x ∉ W) :
    ¬ σ.ambientCausality.Tarentin := fun h ↦
  not_isOpen_singleton x (Causal.LocalCausality.isOpen_singleton_of_extend_tarentin h hx)

/-! ### A locally Lipschitz metric -/

section Lipschitz

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) 2 M] (hk : k.IsLocallyLipschitz)
include hk

/-- **Push-up**, on `M` hence on every open set. -/
theorem ambientCausality_pushUp : σ.ambientCausality.PushUp :=
  (Causal.LocalCausality.extend_ofOpens_pushUp_iff _).2 (σ.causality_pushUp hk)

theorem ambientCausality_pushUpOn (V : Opens M) : σ.ambientCausality.PushUpOn V :=
  (Causal.Causality.pushUpOn_top.2 (σ.ambientCausality_pushUp hk)).mono le_top

/-- **Causally open**, on `M`. -/
theorem ambientCausality_causallyOpen : σ.ambientCausality.CausallyOpen :=
  (Causal.LocalCausality.extend_ofOpens_causallyOpen_iff _).2 (σ.causality_causallyOpen hk)

/-- **`W` with its Cauchy surface `S` is a development in the sense of lean-causal's ERS theorems** (globally
hyperbolic, tarentin, compact slabs, `S` Cauchy, all read in `M`) exactly when the spacetime `W` is globally
hyperbolic with Cauchy surface `S`. -/
theorem ambientCausality_isCauchyLocalDevelopment_iff [T2Space M] [SecondCountableTopology M] :
    σ.ambientCausality.IsCauchyLocalDevelopment W S ↔
      σ.causality.GloballyHyperbolic ∧ σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) :=
  Causal.LocalCausality.extend_ofOpens_isCauchyLocalDevelopment_iff _ σ.causality_causallyArcConnected
    (σ.causality_pushUp hk) σ.causality_chronalNeighbours

/-- **Compact slabs.** -/
theorem ambientCausality_compactSlabs [T2Space M] [SecondCountableTopology M]
    (hG : σ.causality.GloballyHyperbolic) (hS : σ.causality.IsCauchySurface (Subtype.val ⁻¹' S)) :
    σ.ambientCausality.CompactSlabs W S :=
  ((σ.ambientCausality_isCauchyLocalDevelopment_iff hk).2 ⟨hG, hS⟩).slabs

end Lipschitz

variable {σ} in
/-- **Compact slabs for a Cauchy surface of the timelike curves**, O'Neill's notion, on a connected `W` with a C²
metric. -/
theorem IsTimelikeCauchyOn.ambientCausality_compactSlabs [FiniteDimensional ℝ E] [T2Space M]
    (hW : IsPreconnected (W : Set M)) {m : ℕ∞} (hm : m ≠ 0) {n r : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n)
    (hr : n + 1 ≤ r) [IsManifold 𝓘(ℝ, E) r M] (hk : k.IsCkMetric n) (hG : σ.causality.GloballyHyperbolic)
    (hS : σ.IsTimelikeCauchyOn m ⊤ (Subtype.val ⁻¹' S)) : σ.ambientCausality.CompactSlabs W S := by
  haveI : PreconnectedSpace W := Subtype.preconnectedSpace hW
  haveI := secondCountableTopology_of_succ_le hm hmn hr hk
  exact (Causal.LocalCausality.extend_ofOpens_compactSlabs_iff _).2 (hS.compactSlabs hm hmn hr hk hG)

end TimeOrientation

end Manifold

/-! ## 2. The metric `g(u, du)` of a quasilinear wave equation -/

namespace Quasilinear

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u : V → ℝ} {U : Opens V} {S : Set V}

/-- `g(u, du)` is locally Lipschitz for `g` of class C¹ and `u` of class C² on `U`. -/
theorem metric_isLocallyLipschitz [FiniteDimensional ℝ V] (h : IsHyperbolicOn g u U)
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 2 u U) :
    (metric h).IsLocallyLipschitz :=
  (metric_isCkMetric h (n := 1) hg (by rw [one_add_one_eq_two]; exact hu)).isLocallyLipschitz

/-- **The causality of `g(u, du)` on `U`, read in `V = ℝ^{d+1}`, `g(u, du)` only continuous.** -/
theorem ambient_facts {h : IsHyperbolicOn g u U} (σ : TimeOrientation (metric h)) :
    σ.ambientCausality.CausallyArcConnected ∧ (∀ O : Opens V, σ.ambientCausality.AbsolutelyMinimalOn O) ∧
      σ.ambientCausality.TarentinOn U ∧ σ.ambientCausality.ChronalNeighboursOn U ∧
      (σ.ambientCausality.GloballyHyperbolicOn U ↔ σ.causality.GloballyHyperbolic) ∧
      ∀ S : Set V, σ.ambientCausality.IsCauchySurfaceOn U S ↔
        σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) :=
  ⟨σ.ambientCausality_causallyArcConnected, σ.ambientCausality_absolutelyMinimalOn,
    σ.ambientCausality_tarentinOn, σ.ambientCausality_chronalNeighboursOn,
    σ.ambientCausality_globallyHyperbolicOn_iff, fun _ ↦ σ.ambientCausality_isCauchySurfaceOn_iff⟩

/-- **The same for `g` of class C¹ and `u` of class C² on `U`**: push-up, causally open, and the development `(U, u)`
of the ERS theorems. -/
theorem ambient_facts_of_contDiffOn [FiniteDimensional ℝ V] {h : IsHyperbolicOn g u U}
    (σ : TimeOrientation (metric h)) (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hu : ContDiffOn ℝ 2 u U) :
    σ.ambientCausality.PushUp ∧ σ.ambientCausality.CausallyOpen ∧
      ∀ S : Set V, σ.ambientCausality.IsCauchyLocalDevelopment U S ↔
        σ.causality.GloballyHyperbolic ∧ σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) :=
  have hk := metric_isLocallyLipschitz h hg hu
  haveI := FiniteDimensional.proper ℝ V
  ⟨σ.ambientCausality_pushUp hk, σ.ambientCausality_causallyOpen hk,
    fun _ ↦ σ.ambientCausality_isCauchyLocalDevelopment_iff hk⟩

end Quasilinear

end Lorentz
