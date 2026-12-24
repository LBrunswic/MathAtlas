import Lorentz.FlrwHyperbolicModel
import Lorentz.MinkowskiComparison
import Lorentz.NullGeodesic
import Causal.ChartReentry

/-!
# The null cones of an open set lie in those of the spacetime: Minkowski space, FLRW with `K = -1`

Programme target T-loc-flrw-hyperbolic-null (`programme/roadmap.toml`; layer 3, model `flrw`), part 1. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

* `HasLocalNullCones C`: for **every** open `U`, `x ≤_U y` and `x ≪ y` give `x ≪_U y`. It is the hypothesis `hnull` of `Causal.ChartReentry`, for all `U`, `x`, `y`, so in both time orientations (`dual`).
  `disjoint_null`, `disjoint_null_past`: the form on disjoint null cones.
* **`minkowskiTime_hasLocalNullCones`**: Minkowski space of finite dimension. A causal curve of `U` from `x` to `y` without `x ≪_U y` is a geodesic (`Lorentz.NullGeodesic`), so the segment from `x` to `y` is in `U`; as
  `x ≪ y`, it is timelike.
* **`flrw_hyp_hasLocalNullCones`**: `J × ℍ^d` with `-dt² + a(t)² h`, `J` an open interval, `a > 0` continuous, every `d`, by the map to the light cone. `flrw_hyp_pushUp`: push-up.
* **`flrw_hyp_reentry`**: (4.10) of the paper for this spacetime; what is left to give is on the chart.

## Hypothesis checklist

| in the application (`:1276–1300`) | here |
|---|---|
| `V = ι⁻¹(Ũ_>)` | ⚠ weakened: every open set, not connected nor causally convex |
| `d ≥ 2`, no particle horizons, `a` of class C² | ⚠ weakened: every finite `d`, `a` continuous |
| `x ≤_V s`, `x ≪ s` | ✓ and `s ≤_V x`, `s ≪ x` |
| causal curves piecewise C¹, timelike curves piecewise smooth (`:311–314`) | `≤_U` is ETT's, by continuous causal curves, which include the printed ones; `≪_U` is the same for both (`Lorentz.C0Curves`) |

## SCOPE (disclosed)

* `hagree`, `hfr`, `hnest`, `hcl` in `flrw_hyp_reentry` are facts of a past boundary chart, not proved here (`Lorentz.PastBoundaryChart`, T-loc-c0-chart-two-ends).
  No instance of all of them is given for `K = -1`; `Causal.Model.ChartReentry` has one for a half-space of Minkowski space.
* The property is not one of every spacetime: it fails on the static closed cylinder (`Causal.Model.ChartReentryCylinder`).
* Finite dimension is used by the theorem on null geodesics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-! ### The property -/

/-- **The null cones of every open set lie in those of the whole spacetime**: `x ≤_U y` and `x ≪ y` give `x ≪_U y`; that is, `J⁺_U(x) ∖ I⁺_U(x) ⊆ J⁺(x) ∖ I⁺(x)`. The two are not equal in `U` in general: a null segment
from `x` to `y` can leave `U`. -/
def HasLocalNullCones {M : Type u} [TopologicalSpace M] (C : Causal.Causality M) : Prop :=
  ∀ (U : Opens M) (x y : M), C.le U x y → C.lt ⊤ x y → C.lt U x y

namespace HasLocalNullCones

variable {M : Type u} [TopologicalSpace M] {C : Causal.Causality M} (h : HasLocalNullCones C)
include h

theorem dual : HasLocalNullCones C.dual := fun U x y ↦ h U y x

/-- The null cone of `s` in `V` does not meet that of `r ≫ s`: the hypothesis `hnull` of `Causal.Causality.GloballyHyperbolicOn.Jplus_inter_subset_of_disjoint_null`. -/
theorem disjoint_null (hpu : C.PushUp) {r s : M} (hsr : C.lt ⊤ s r) (V : Opens M) : Disjoint (C.Jplus V {s} \ C.Iplus V {s}) (C.Jplus ⊤ {r} \ C.Iplus ⊤ {r}) :=
  Causal.Causality.disjoint_null_of_lt_imp (Causal.Causality.pushUpOn_top.2 hpu) hsr fun x ↦ h V s x

/-- The past form, for `r ≪ s`. -/
theorem disjoint_null_past (hpu : C.PushUp) {r s : M} (hrs : C.lt ⊤ r s) (V : Opens M) : Disjoint (C.Jminus V {s} \ C.Iminus V {s}) (C.Jminus ⊤ {r} \ C.Iminus ⊤ {r}) :=
  h.dual.disjoint_null (Causal.Causality.dual_pushUp.2 hpu) hrs V

end HasLocalNullCones

/-! ### Minkowski space -/

/-- **Minkowski space**: for every open `U`, `x ≤_U y` and `x ≪ y` give `x ≪_U y`. If not, a causal curve of `U` from `x` to `y` is a geodesic, so the segment from `x` to `y` is in `U`, and it is timelike. -/
theorem minkowskiTime_hasLocalNullCones (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] : HasLocalNullCones (minkowskiTime F).causality := fun U x y hU hxy ↦ by
  by_contra hn
  have h1 := minkowskiTime_lt_iff.1 hxy
  have hne : x ≠ y := by rintro rfl; simp at h1
  obtain ⟨γ, hγ, hγU, h0, h2⟩ := TimeOrientation.exists_isNullGeodesicOn_of_le_of_not_lt (minkowski_isCkMetric F 2) hU hne hn
  obtain ⟨a, b, hab⟩ := (minkowski_isGeodesicOn_iff ordConnected_Icc).1 hγ.1
  have ha : a = x := by rw [← h0, hab 0 (by simp)]; simp
  have hb : b = y - x := by rw [← h2, hab 1 (by simp), ha]; simp
  exact hn (minkowskiTime_lt_of_norm_lt h1 fun t ht ↦ by have := hγU ht; rwa [hab t ht, ha, hb] at this)

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : Opens ℝ} {a : ℝ → ℝ}

/-! ### The FLRW spacetimes with `K = -1` -/

section Flrw

variable (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}
include hJ

/-- **Every open set `U` of an FLRW spacetime with `K = -1`**: `x ≤_U y` and `x ≪ y` give `x ≪_U y`. -/
theorem flrw_hyp_hasLocalNullCones [FiniteDimensional ℝ V] : HasLocalNullCones (flrwTime J (hypMetric V) ha ha0).causality := fun U x y hU hxy ↦ by
  obtain ⟨W, hW⟩ := exists_opens_image (V := V) hJ x.1.2 ha ha0 U
  rw [flrw_hyp_lt_iff_image hJ x.1.2 hW]
  exact minkowskiTime_hasLocalNullCones V W _ _ ((flrw_hyp_le_iff_image hJ x.1.2 hW x y).1 hU) ((flrw_hyp_lt_iff_minkowski hJ x.1.2 x y).1 hxy)

/-- Push-up on every open set, `a` continuous. -/
theorem flrw_hyp_pushUp : (flrwTime J (hypMetric V) ha ha0).causality.PushUp := by
  have key := fun U : Opens (ℝ × V) ↦ Causal.Causality.pushUp_iff.1 (minkowskiTime_pushUp V) U
  refine Causal.Causality.pushUp_iff.2 fun U x y z ↦ ?_
  obtain ⟨W, hW⟩ := exists_opens_image (V := V) hJ x.1.2 ha ha0 U
  simp only [flrw_hyp_lt_iff_image hJ x.1.2 hW, flrw_hyp_le_iff_image hJ x.1.2 hW]
  exact key W (x := coneMap a x.1 x) (y := coneMap a x.1 y) (z := coneMap a x.1 z)

/-- **(4.10) for an FLRW spacetime with `K = -1`**: `Causal.Causality.image_Jminus_inter_subset_of_pastBoundaryChartData` for `N = J × ℍ`, its hypotheses on `N` proved. What is left is on the chart: `d` is a past
boundary chart, `C₀` the causality of `g̃` on `Ũ`, `C'` that of the wide cones; `hagree`, `hfr`, `hnest`, `hcl` are facts of the chart, and `r ≪ s` in it. -/
theorem flrw_hyp_reentry [FiniteDimensional ℝ V] {M : Type u} [TopologicalSpace M] {ι : J × V → M} (hι : IsOpenEmbedding ι) {C₀ C' : Causal.Causality M} {Ũ : Opens M} {p t : M} {r s : J × V}
    (d : C₀.PastBoundaryChartData ⟨range ι, hι.isOpen_range⟩ Ũ p)
    (hagree : ∀ U : Opens M, U ≤ d.inside → ∀ x y : J × V,
      (flrwTime J (hypMetric V) ha ha0).causality.lt (Causal.preimageOpens hι.continuous U) x y ↔ C₀.lt U (ι x) (ι y))
    (hfr : ∀ x : J × V, ι x ∈ Ũ → ι x ∉ frontier (d.inside : Set M))
    (hnest : ∀ x y : J × V, (flrwTime J (hypMetric V) ha ha0).causality.le (Causal.preimageOpens hι.continuous d.inside) x y → C'.le Ũ (ι x) (ι y))
    (hr : ι r ∈ d.inside) (hrs : C₀.lt Ũ (ι r) (ι s)) (hcl : closure (C'.diamond Ũ t (ι s)) ⊆ Ũ) :
    ι '' (flrwTime J (hypMetric V) ha ha0).causality.Jminus ⊤ {r} ∩ ι '' (flrwTime J (hypMetric V) ha ha0).causality.Jminus (Causal.preimageOpens hι.continuous d.inside) {s} ∩ C'.Jplus Ũ {t} ⊆
      ι '' (flrwTime J (hypMetric V) ha ha0).causality.Jminus (Causal.preimageOpens hι.continuous d.inside) {r} :=
  Causal.image_Jminus_inter_subset_of_pastBoundaryChartData hι (flrw_hyp_globallyHyperbolic hJ) (flrwTime J (hypMetric V) ha ha0).causality_tarentin
    (flrwTime J (hypMetric V) ha ha0).causality_causallyArcConnected (flrw_hyp_pushUp hJ) d hagree hfr hnest hr hrs hcl fun x ↦ flrw_hyp_hasLocalNullCones hJ _ x s

end Flrw

end WarpedProduct

end Lorentz
