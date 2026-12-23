import Lorentz.QuasilinearLocal.Theorems

/-!
# Proposition 4.63: instances with a metric that depends on `u`

Programme target T-loc-quasilinear-local-development (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**

The equation is `g^{μν}(u, du) ∂_μ ∂_ν u = 0` on `ℝ × X`, `X` a Euclidean space of any finite dimension, with
`g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²` (`exG`); the data are those of `u = t` on `S = {t = 0}` (`exData`).

* `exData_common`: Prop 4.63 for `u₁ = t` on `U₁ = {-1 < t < 2}` and `cutU` on `U₂ = {-2 < t < 1}`: two domains, neither contained in the other, two
  functions that differ outside the overlap.
* `exData_eqOn_of_solves`: any solution on a band `{a < t < b}` with these data is `u = t`; nothing is asked of its metric.
* `exData_localUniqueness_cone`: `Causal.Causality.LocalUniqueness` in the region `L = {|t| + |x| < 2}`, which does not contain `S`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X]

open Classical in
/-- `t` for `t < 1`, and `0` elsewhere: a solution on `{-2 < t < 1}`. -/
def cutU (x : ℝ × X) : ℝ := if x.1 < 1 then x.1 else 0

omit [InnerProductSpace ℝ X] in
theorem exU_eqOn_cutU : EqOn (exU X) (cutU X) (band X (-2) 1) := fun _ hx ↦ (if_pos hx.2).symm

omit [InnerProductSpace ℝ X] in
theorem exU_ne_cutU : exU X ((3 / 2 : ℝ), 0) ≠ cutU X ((3 / 2 : ℝ), 0) := by
  rw [cutU, if_neg (by norm_num)]
  change (3 / 2 : ℝ) ≠ 0
  norm_num

variable [FiniteDimensional ℝ X]

/-- **Prop 4.63 applied, every hypothesis proved**, the metric depending on `u`, on two different domains. -/
theorem exData_common :
    (exData X).IsGHD (fun _ _ ↦ 0) (band X (-1) 2) (exU X) ∧ (exData X).IsGHD (fun _ _ ↦ 0) (band X (-2) 1) (cutU X) ∧
      ¬ band X (-1) 2 ≤ band X (-2) 1 ∧ ¬ band X (-2) 1 ≤ band X (-1) 2 ∧
      ∃ O ≤ band X (-1) 2 ⊓ band X (-2) 1, (exData X).IsGHD (fun _ _ ↦ 0) O (exU X) ∧ EqOn (exU X) (cutU X) O := by
  have h₁ := exData_isGHD X (a := -1) (b := 2) (by norm_num) (by norm_num)
  have h₂ := (exData_isGHD X (a := -2) (b := 1) (by norm_num) (by norm_num)).congr (exU_eqOn_cutU X)
  refine ⟨h₁, h₂, fun h ↦ ?_, fun h ↦ ?_, WaveData.ers_prop_4_63_printed (contDiff_exG X ∞) contDiff_const h₁ h₂⟩
  · have := (h (show ((3 / 2 : ℝ), (0 : X)) ∈ band X (-1) 2 by constructor <;> norm_num)).2
    norm_num at this
  · have := (h (show ((-3 / 2 : ℝ), (0 : X)) ∈ band X (-2) 1 by constructor <;> norm_num)).1
    norm_num at this

/-- **A solution on a band with the data of `u = t` is `t`.** -/
theorem exData_eqOn_of_solves {a b : ℝ} (ha : a < 0) (hb : 0 < b) {u : ℝ × X → ℝ}
    (h : (exData X).Solves (fun _ _ ↦ 0) (band X a b) u) : EqOn (exU X) u (band X a b) := by
  haveI := FiniteDimensional.proper ℝ X
  have h₁ := exData_isGHD X ha hb
  refine WaveData.eqOn_of_solves (smoothUniqueNear _ _ _ (contDiff_exG X ∞) contDiff_const) (contDiff_exG X ∞) (bandTime X a b)
    h₁.1 h ((bandTime X a b).ambientCausality_globallyHyperbolicOn_iff.2 (bandTime_globallyHyperbolic X a b)) ?_ (isPreconnected_band X a b)
  rw [inter_eq_left.2 h₁.2.1, exData_surface]
  exact (bandTime X a b).ambientCausality_isCauchySurfaceOn_iff.2 (bandTime_isCauchySurface X ha hb)

/-- **Local uniqueness in a region that does not contain `S`**: `L = {|t| + |x| < 2}`, `u` any solution on `L` with the data on `S ∩ L`. -/
theorem exData_localUniqueness_cone [Nontrivial X] {u : ℝ × X → ℝ} (h : (exData X).Solves (fun _ _ ↦ 0) (coneTwo X) u) :
    ¬ (exData X).surface ⊆ coneTwo X ∧ (bandTime X (-2) 2).ambientCausality.LocalUniqueness ((exData X).surface ∩ coneTwo X) (coneTwo X)
      (fun O : Opens (ℝ × X) ↦ EqOn (exU X) u O) := by
  have hle : coneTwo X ≤ band X (-2) 2 := fun z hz ↦ by
    have hz : |z.1| + ‖z.2‖ < 2 := hz
    have := abs_lt.1 ((le_add_of_nonneg_right (norm_nonneg z.2)).trans_lt hz)
    exact ⟨this.1, this.2⟩
  refine ⟨fun hS ↦ ?_, (exData X).localUniqueness (smoothUniqueNear _ _ _ (contDiff_exG X ∞) contDiff_const) (contDiff_exG X 2)
    (bandTime X (-2) 2) (exU_isSolution X _) hle (fun _ _ ↦ ⟨rfl, rfl⟩) h⟩
  obtain ⟨v, hv⟩ := exists_norm_eq X (zero_le_two (α := ℝ))
  have h1 : ((0, v) : ℝ × X) ∈ (exData X).surface := by rw [exData_surface]; rfl
  have h2 : |(0 : ℝ)| + ‖v‖ < 2 := hS h1
  rw [hv] at h2
  simp at h2

end Quasilinear

end Lorentz
