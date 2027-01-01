import Lorentz.QuasilinearCones.Equation
import Lorentz.QuasilinearEquation.Equation

/-!
# The unknown is the metric itself; the scalar equation `g(u, du) ∂∂u = F(u, du)`

Target `T-lor-metric-own-causality` (`programme/roadmap.toml`, DEC-387). **No label is marked**: no label of `ETT.tex`. Two instances of
`Lorentz.WaveSystem.dominates` (`QuasilinearCones.Equation`).

1. **The unknown is the metric.** `Z` is the space `symForms V` of the symmetric bilinear forms on `V`, and `G` is the inverse.
   * `metricEquation F k O`: the equation `∑ g^{αβ} ∂_α ∂_β g_{μν} = F_{μν}(x, g, ∂g)` on the open set `O` of `V`, for the maps with values in `symForms V`, of any signature;
     `metricEquation_isSolution_iff`: for the components of `g` in a basis.
   * **`metric_dominates`**: if the Lorentzian metric `g` is a solution, the causality of its light cones dominates the equation at `g`. `metric_dominates_causality`: the same for `≤`
     by piecewise `C¹` curves, with no other hypothesis, since `g` is of class `C²`.
   * **`metric_eventuallyEq_of_mem_domain`**: two Lorentzian solutions, equal near a closed `S`, are equal near each point of `D⁺(S) ∪ D⁻(S)`, for the light cones of one of them.
2. **The scalar equation (4.61) of ERS** `g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)`.
   * `scalarEquation g F k O`; `scalarSolvesAt_iff`; `isSolution_scalarEquation`: a solution in the sense of `Quasilinear.IsSolution` is a solution.
   * **`Quasilinear.dominates`**: for `g` of class `C¹`, `F` locally Lipschitz and `u` of class `C²`, the causality of the metric `g(u, du)` dominates the equation at `u`.
     `Quasilinear.eventuallyEq_of_mem_domain`: on the domains `D^±(S)` of `u`, for two smooth solutions in the sense of `Quasilinear.IsSolution`; for solutions of class `C²` it is
     `WaveSystem.eventuallyEq_of_mem_domain`.

## The link with the vacuum equations (a remark, not a theorem here)

In coordinates `x^μ` with `□_g x^μ = 0`, `Ric(g)_{μν} = -½ ∑ g^{αβ} ∂_α ∂_β g_{μν} + Q_{μν}(g, ∂g)`, so that `Ric(g) = 0` is `metricEquation` with `F = 2Q`, which is a smooth function of
`(g, ∂g)` where `g` is non-degenerate. It is Example `ex:ricci` of the lecture notes, `lectures/ett/18-two-causalities.tex`, which quotes it from Y. Choquet-Bruhat and R. Geroch, *Global
aspects of the Cauchy problem in general relativity* (1969). This formula is not in the package: its reduced vacuum system (`Lorentz.VacuumReduced`) is another one, a first order system in a frame which is parallel
along the normal geodesics of a hypersurface.

## Comparison with `Lorentz.QuasilinearLocal` and `Lorentz.WaveUniqueness`

There the scalar equation has local uniqueness: two smooth solutions with the same data on a spacelike hypersurface are equal near it (`Quasilinear.uniqueNear`, ERS Prop. 4.63). Here `u`
is of class `C²` only, `v` is any solution, with `g(v, dv)` perhaps not Lorentzian, and the conclusion is the domination, hence the equality on the whole of `D^±(S)`.

## Hypothesis checklist

| the text | here |
|---|---|
| the unknown `g`, of class `C²`, Lorentzian, with a time orientation | ✓ carried, `C^k` with `k ≥ 2` |
| `F_{μν}(x, g, ∂g)` of class `C¹` | ⚠ weakened: Lipschitz in `(g, ∂g)` near the jet of the solution, locally uniformly in `x` |
| the other solution | nothing is asked of its signature |
| (4.61): `u`, `g`, `F` smooth | ⚠ weakened: `u` of class `C²`, `g` of class `C¹`, `F` locally Lipschitz |

## SCOPE (disclosed)

* On an open set of a vector space: `∂_α ∂_β g_{μν}` is not a tensor.
* Where a form is degenerate, its inverse is `0` by convention, and the equation there is `0 = F`. So `metricEquation` has more solutions than that of the text, and the theorems are
  stronger.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Module WaveUniqueness
open scoped Manifold ContDiff
open Causal (Equation zeroExt zeroExt_of_mem)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.WaveSystem

universe u

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The unknown is the metric -/

variable (V) in
/-- **The symmetric bilinear forms on `V`.** -/
def symForms : Submodule ℝ (V →L[ℝ] V →L[ℝ] ℝ) where
  carrier := {b | ∀ v w, b v w = b w v}
  add_mem' ha hb v w := by simp only [add_apply, ha v w, hb v w]
  zero_mem' _ _ := rfl
  smul_mem' c b hb v w := by simp only [smul_apply, hb v w]

/-- Shortcuts for the instances of the space of the unknown. -/
instance : NormedAddCommGroup (symForms V) := Submodule.normedAddCommGroup (symForms V)
instance : NormedSpace ℝ (symForms V) := Submodule.normedSpace (symForms V)
instance : NormedAddCommGroup (V →L[ℝ] symForms V) := ContinuousLinearMap.toNormedAddCommGroup
instance : NormedSpace ℝ (V →L[ℝ] symForms V) := ContinuousLinearMap.toNormedSpace
instance [FiniteDimensional ℝ V] : FiniteDimensional ℝ (symForms V) := FiniteDimensional.finiteDimensional_submodule _

variable (V) in
/-- The form which is the value of the unknown, as a linear map. -/
def formL : symForms V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ := (symForms V).subtypeL

theorem formL_apply (b : symForms V) : formL V b = b.1 := rfl

/-- The component `b ↦ b(v, w)`. -/
def evalL (v w : V) : symForms V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ w ∘L ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) v) ∘L formL V

theorem evalL_apply (v w : V) (b : symForms V) : evalL v w b = b.1 v w := rfl

/-- **A metric as an unknown**: the map `x ↦ g_x` with values in `symForms V`. -/
def unknown {O : Opens V} (g : Metric V O) (x : O) : symForms V := ⟨g.form x, g.symm x⟩

variable [FiniteDimensional ℝ V]

variable (V) in
/-- `g^{αβ}`, the inverse of the value of the unknown. -/
def inverseCoeff (_ : V) (j : symForms V × (V →L[ℝ] symForms V)) : (V →L[ℝ] ℝ) →L[ℝ] V := j.1.1.inverse

/-- **The equation `∑ g^{αβ} ∂_α ∂_β g_{μν} = F_{μν}(x, g, ∂g)`** on the open set `O` of `V`. On an open `U ⊆ O`, the solutions are the maps of class `C^k` from `U` to the symmetric
bilinear forms, which satisfy it at each point. -/
def metricEquation (F : V → symForms V × (V →L[ℝ] symForms V) → symForms V) (k : ℕ∞ω) (O : Opens V) : Equation O (symForms V) :=
  equation (inverseCoeff V) F k O

variable {F : V → symForms V × (V →L[ℝ] symForms V) → symForms V} {k : ℕ∞ω} {O : Opens V}

/-- The values of the contraction. -/
theorem contract_symForms_apply (G : (V →L[ℝ] ℝ) →L[ℝ] V) {h : V → symForms V} {x : V} (hh : ContDiffAt ℝ 2 h x) (v w : V) :
    (contract G (fderiv ℝ (fderiv ℝ h) x)).1 v w =
      traceL V (G ∘L fderiv ℝ (fderiv ℝ fun y ↦ (h y).1 v w) x) :=
  apply_contract_fderiv (evalL v w) G hh

/-- **The equation in coordinates**, in a basis `b` of `V`: for a map `h` with Lorentzian values on `O`, with the components `g_{μν} = h(b_μ, b_ν)` and `g^{αβ}` the inverse matrix,
`∑ g^{αβ} ∂_α (∂_β g_{μν}) = F_{μν}(x, g, ∂g)` for all `μ`, `ν`. -/
theorem metricEquation_isSolution_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) (hk : 2 ≤ k) {h : V → symForms V}
    (hL : ∀ x ∈ O, IsLorentzForm (h x).1) : (metricEquation F k O).IsSolution (fun x : O ↦ h x) ↔
      ∀ x ∈ O, ContDiffAt ℝ k h x ∧ ∀ μ ν, ∑ α, ∑ β, (Matrix.of fun α β ↦ (h x).1 (b α) (b β))⁻¹ α β *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (h z).1 (b μ) (b ν)) y (b β)) x (b α) = (F x (jet h x)).1 (b μ) (b ν) := by
  refine isSolution_restrict_iff.trans (forall₂_congr fun x hx ↦ and_congr_right fun hh ↦ ?_)
  have hh2 := hh.of_le hk
  have hB := hL x hx
  have h1 : ∀ v w, (contract (inverseCoeff V x (jet h x)) (fderiv ℝ (fderiv ℝ h) x)).1 v w =
      ∑ α, ∑ β, (Matrix.of fun α β ↦ (h x).1 (b α) (b β))⁻¹ α β *
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ (h z).1 v w) y (b β)) x (b α) := fun v w ↦ by
    rw [contract_symForms_apply _ hh2]
    change formTrace (h x).1 _ = _
    rw [formTrace_eq_sum hB.isInvertible hB.symm _ b]
    have h3 : ContDiffAt ℝ 2 (fun z ↦ (h z).1 v w) x :=
      (evalL v w).contDiff.contDiffAt.comp x hh2
    have h2 : DifferentiableAt ℝ (fderiv ℝ fun z ↦ (h z).1 v w) x :=
      (h3.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [fderiv_clm_apply h2 (differentiableAt_const _)]
    simp
  simp only [← h1]
  refine ⟨fun h μ ν ↦ by rw [h], fun h ↦ Subtype.ext (ContinuousLinearMap.coe_injective (b.ext fun μ ↦ ContinuousLinearMap.coe_injective (b.ext fun ν ↦ h μ ν)))⟩

variable {g : Metric V O}

/-- A metric which is a solution is of class `C^k`. -/
theorem isCkMetric_of_isSolution (hg : (metricEquation F k O).IsSolution (unknown g)) : g.IsCkMetric k := by
  refine (g.isCkMetric_iff_contMDiff_form k).2 fun x ↦ ?_
  have h1 : ContDiffAt ℝ k (fun y ↦ (zeroExt O (unknown g) y).1) x :=
    (formL V).contDiff.contDiffAt.comp (x : V) (isSolution_iff.1 hg x).1
  have h2 : g.form = fun x : O ↦ (zeroExt O (unknown g) x).1 := funext fun x ↦ by rw [zeroExt_of_mem x.2]; rfl
  rw [h2]
  exact contMDiffAt_subtype_iff.2 (contMDiffAt_iff_contDiffAt.2 h1)

/-- **The light cones of a metric are those of its equation.** Let the Lorentzian metric `g` on `O` be a solution of `∑ g^{αβ} ∂_α ∂_β g_{μν} = F_{μν}(x, g, ∂g)`, of class `C^k`, `k ≥ 2`, with a
time orientation. `F` is Lipschitz in `(g, ∂g)` near the jets of `g`, locally uniformly in `x`. Then the causality of the light cones of `g` dominates the equation at `g`. -/
theorem metric_dominates (hk : 2 ≤ k) (hg : (metricEquation F k O).IsSolution (unknown g)) (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O (unknown g)) x))
    (τ : TimeOrientation g) : τ.coneCausality.Dominates (metricEquation F k O) (unknown g) := by
  have h1 : ∀ x : O, (jet (zeroExt O (unknown g)) x).1.1 = g.form x := fun x ↦ congrArg Subtype.val (zeroExt_of_mem x.2)
  refine dominates hk ((isCkMetric_of_isSolution hg).of_le ((by norm_num : (1 : ℕ∞ω) ≤ 2).trans hk)) τ (fun x ↦ congrArg ContinuousLinearMap.inverse (h1 x))
    (fun x ↦ lipschitzNear_of_contDiffAt ?_) hF hg
  have h2 : (jet (zeroExt O (unknown g)) x).1.1.IsInvertible := by rw [h1]; exact (g.isLorentzForm_form x).isInvertible
  exact ContDiffAt.comp ((x : V), jet (zeroExt O (unknown g)) x) (g := ContinuousLinearMap.inverse)
    (f := fun q : V × (symForms V × (V →L[ℝ] symForms V)) ↦ q.2.1.1) (h2.contDiffAt_map_inverse (n := 1))
    ((formL V).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt

/-- The same for the causality with `≤` by piecewise `C¹` curves: `g` is of class `C²`. -/
theorem metric_dominates_causality (hk : 2 ≤ k) (hg : (metricEquation F k O).IsSolution (unknown g))
    (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O (unknown g)) x)) (τ : TimeOrientation g) :
    τ.causality.Dominates (metricEquation F k O) (unknown g) :=
  τ.causality_eq_coneCausality ((isCkMetric_of_isSolution hg).of_le hk) ▸ metric_dominates hk hg hF τ

/-- **Two metrics, and the light cones of one of them.** `g` and `g'` are two Lorentzian solutions on `O`, equal near each point of a closed `S`. Then they are equal near each point of
`D⁺(S)` and of `D⁻(S)`, for the light cones of `g`. -/
theorem metric_eventuallyEq_of_mem_domain (hk : 2 ≤ k) (hg : (metricEquation F k O).IsSolution (unknown g))
    (hF : ∀ x : O, LipschitzNear F x (jet (zeroExt O (unknown g)) x)) (τ : TimeOrientation g) {g' : Metric V O}
    (hg' : (metricEquation F k O).IsSolution (unknown g')) {S : Set O} (hS : IsClosed S) (h : ∀ x ∈ S, g'.form =ᶠ[𝓝 x] g.form) {p : O}
    (hp : p ∈ τ.coneCausality.futureDomain ⊤ S ∪ τ.coneCausality.pastDomain ⊤ S) : g'.form =ᶠ[𝓝 p] g.form :=
  ((metric_dominates hk hg hF τ).eventuallyEq_of_mem_union τ.conePair.causality_causallyArcConnected hS hg'
    (fun x hx ↦ (h x hx).mono fun _ hy ↦ Subtype.ext hy) hp).mono fun _ hy ↦ congrArg Subtype.val hy

/-! ### The scalar equation -/

section Scalar

open Quasilinear (field IsHyperbolicOn metric)

variable (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (F : ℝ → (V →L[ℝ] ℝ) → ℝ) (k : ℕ∞ω)

/-- **The scalar equation (4.61) of ERS** `g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)` on `O`, for the functions of class `C^k`; `g` is given by its covariant components. -/
def scalarEquation (O : Opens V) : Equation O ℝ := equation (fun _ j ↦ (g j.1 j.2).inverse) (fun _ j ↦ F j.1 j.2) k O

variable {g F k}

theorem scalarSolvesAt_iff {u : V → ℝ} {x : V} : SolvesAt (fun _ j ↦ (g j.1 j.2).inverse) (fun _ j ↦ F j.1 j.2) k u x ↔
    ContDiffAt ℝ k u x ∧ formTrace (field g u x) (fderiv ℝ (fderiv ℝ u) x) = F (u x) (fderiv ℝ u x) := by
  rw [SolvesAt, contract_real]; rfl

/-- A solution of (4.61) in the sense of `Quasilinear.IsSolution`, which is smooth, is a solution. -/
theorem isSolution_scalarEquation {u : V → ℝ} (hk : k ≤ ∞) (hu : Quasilinear.IsSolution g F O u) : (scalarEquation g F k O).IsSolution (fun x : O ↦ u x) := by
  refine isSolution_restrict_iff.2 fun x hx ↦ scalarSolvesAt_iff.2 ⟨(hu.contDiffOn.contDiffAt (O.isOpen.mem_nhds hx)).of_le hk, hu.equation x hx⟩

/-- **The light cones of `g(u, du)` dominate the equation `g^{μν}(u, du) ∂_μ ∂_ν u = F(u, du)` at `u`.** `g` is of class `C¹`, `F` is locally Lipschitz, and `u` is a solution of class
`C²` with `g(u, du)` Lorentzian. -/
theorem _root_.Lorentz.Quasilinear.dominates {u : V → ℝ} (hk : 2 ≤ k) (h : IsHyperbolicOn g u O) (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : LocallyLipschitz (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2)) (hu : (scalarEquation g F k O).IsSolution (fun x : O ↦ u x)) (τ : TimeOrientation (metric h)) :
    τ.coneCausality.Dominates (scalarEquation g F k O) (fun x : O ↦ u x) := by
  have hu' := isSolution_restrict_iff.1 hu
  have hu2 : ContDiffOn ℝ (1 + 1) u O := fun x hx ↦ ((hu' x hx).1.of_le (by rw [one_add_one_eq_two]; exact hk)).contDiffWithinAt
  refine WaveSystem.dominates hk (Quasilinear.metric_isCkMetric h hg hu2) τ (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) hu
  · simp only [jet_restrict]; rfl
  · rw [jet_restrict]
    refine lipschitzNear_of_contDiffAt ?_
    have h2 : (g (jet u x).1 (jet u x).2).IsInvertible := (h.lorentz x x.2).isInvertible
    exact ContDiffAt.comp ((x : V), jet u x) (g := ContinuousLinearMap.inverse) (f := fun q : V × (ℝ × (V →L[ℝ] ℝ)) ↦ g q.2.1 q.2.2)
      (h2.contDiffAt_map_inverse (n := 1)) (hg.comp contDiff_snd).contDiffAt
  · rw [jet_restrict]
    obtain ⟨K, t, ht, hK⟩ := hF (jet u x)
    exact ⟨K, t, ht, Eventually.of_forall fun _ ↦ hK⟩

/-- **For the smooth solutions of ERS**: two solutions on `O`, equal near each point of `S`, closed in `O`, are equal near each point of `D⁺(S)` and `D⁻(S)`, for the light cones
of `g(u, du)`. -/
theorem _root_.Lorentz.Quasilinear.eventuallyEq_of_mem_domain {u v : V → ℝ} (hu : Quasilinear.IsSolution g F O u) (hv : Quasilinear.IsSolution g F O v)
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : LocallyLipschitz (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
    (τ : TimeOrientation (metric (hu.isHyperbolicOn hg.continuous))) {S : Set O} (hS : IsClosed S) (h : ∀ x ∈ S, v =ᶠ[𝓝 (x : V)] u) {p : O}
    (hp : p ∈ τ.coneCausality.futureDomain ⊤ S ∪ τ.coneCausality.pastDomain ⊤ S) : v =ᶠ[𝓝 (p : V)] u :=
  eventually_opens_iff.2 ((Quasilinear.dominates (k := 2) le_rfl _ hg hF (isSolution_scalarEquation (by norm_cast) hu) τ).eventuallyEq_of_mem_union
    τ.conePair.causality_causallyArcConnected hS (isSolution_scalarEquation (by norm_cast) hv) (fun x hx ↦ eventually_opens_iff.1 (h x hx)) hp)

end Scalar

end Lorentz.WaveSystem
