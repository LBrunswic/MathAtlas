import Causal.Remarks.MisnerCone.Regular
import Causal.Remarks.SingularCone.Flat

/-!
# At a Misner point, in the coordinates `(x, T e^{2πiφ/β})`, the closed hull is the whole tangent space

Target `T-loc-singular-cone-hull`, part (4). No label of ETT is certified; cited: `cexemple:misner_tarentin` — `ETT.tex:1368`.

The Misner cone is `ℝ × ℂ` with the coordinates `(x, T e^{2πiφ/β})`, `-dT² + T²dφ² + dx²` off the line `T = 0`
(`Causal.Remarks.MisnerCone`). `misnerVec β` is the set of the causal vectors of its regular part, read in its flat charts.

* **`hull_misner_eq_univ`**: at every point of the line the closed hull of `misnerVec β` is the whole tangent space. The radial vector `(0, e)`, `|e| = 1`, is causal at
  `(x, s e)` for every `s > 0`; as `s → 0`, `e` and `-e` are both limits at `(x, 0)`.

So in these coordinates the hull is singular there, in the sense of Bernard–Suhr, and does not tell the order near a Misner point.

## SCOPE (disclosed)

* **The result depends on the coordinates**, that is on the smooth structure chosen at the line. By hand: in `(x + 2T, z)`, `z = T e^{2πiφ/β}`, a causal vector has
  `ds = dx + 2 dT ≥ dT` and `|dz| ≤ (1 + (2π/β)²)^{1/2} dT`, since `dT² ≥ dx² + T²dφ²`; so the hull at the line lies in a cone `|dz| ≤ Λ ds` and is regular. It contains `∂_s`: its curves run
  along the line, and their `≤` is that of another causality, `Misner.slideCausality`, which is tarentin, not the one of `cexemple:misner_tarentin`. So « the hull is not the whole tangent space in some smooth
  structure » does not exclude a Misner point.
* The coordinates used are those of `Causal.Remarks.MisnerCone`, the analogue of the cylindrical coordinates of the models `E_κ`. The gluing of the thesis is not treated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex
open scoped Manifold ContDiff

noncomputable section

namespace Causal

namespace SingularCone

attribute [local instance] Misner.singularGX

variable {β : ℝ} [Fact (0 < β)]

variable (β) in
/-- **The causal vectors of the regular part of the Misner cone**: those which a flat chart sends to future causal vectors of `E^{1,2}`. -/
def misnerVec : Set (TangentBundle 𝓘(ℝ, V) V) :=
  {p | ∃ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Misner.MisnerCone β), (p.1 : V) ∈ e.source ∧
    ∃ L : V →L[ℝ] Minkowski 2, HasFDerivAt (e : V → Minkowski 2) L p.1 ∧ L (p.2 : V) ∈ slopeClosed (EuclideanSpace ℝ (Fin 2)) 1}

omit [Fact (0 < β)] in
/-- The sector chart at `y` is differentiable at `y`. -/
theorem differentiableAt_misner_chart {y : V} (hy : y.2 ≠ 0) : DifferentiableAt ℝ (Misner.chartMap β y) y := by
  have hang : ContDiffAt ℝ 1 (fun w : V ↦ arg y.2 + arg (w.2 / y.2)) y := by
    have h1 : ContDiffAt ℝ 1 (fun w : V ↦ log (w.2 / y.2)) y := by
      refine ContDiffAt.comp (g := log) y ?_ (contDiffAt_snd.div_const y.2)
      exact (contDiffAt_log (by rw [div_self hy]; exact one_mem_slitPlane)).restrict_scalars ℝ
    have h2 : (fun w : V ↦ arg y.2 + arg (w.2 / y.2)) = fun w : V ↦ arg y.2 + imCLM (log (w.2 / y.2)) := by
      funext w; simp [log_im]
    rw [h2]
    exact contDiffAt_const.add (imCLM.contDiff.contDiffAt.comp y h1)
  have hrad : ContDiffAt ℝ 1 (fun w : V ↦ ‖w.2‖) y := (contDiffAt_norm ℝ hy).comp y contDiffAt_snd
  have h3 : ContDiffAt ℝ 1 (fun w : V ↦ ((‖w.2‖ * Real.exp (Misner.rate β * (arg y.2 + arg (w.2 / y.2))),
      ‖w.2‖ * Real.exp (-(Misner.rate β * (arg y.2 + arg (w.2 / y.2)))), w.1) : ℝ × ℝ × ℝ)) y :=
    (hrad.mul (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hang))).prodMk
      ((hrad.mul (Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.mul hang).neg)).prodMk contDiffAt_fst)
  exact (E0.nullToMink.toContinuousLinearEquiv.contDiff.contDiffAt.comp y h3).differentiableAt one_ne_zero

/-- **The radial vector is causal**: `(0, e)` at `(x, s e)`, `s > 0`, `|e| = 1`. -/
theorem radial_mem_misnerVec (x : ℝ) {e : ℂ} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) :
    (⟨((x, s • e) : V), ((0, e) : V)⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ misnerVec β := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  set y : V := (x, s • e) with hy
  have hy0 : y.2 ≠ 0 := smul_ne_zero hs.ne' he0
  set k := Misner.rate β * arg y.2 with hk
  have hL := (differentiableAt_misner_chart (β := β) hy0).hasFDerivAt
  refine ⟨_, Misner.sectorAtlas_subset_aeAtlas (Misner.sectorChart_mem_sectorAtlas hy0), E0.mem_sector_self hy0, _, hL, ?_⟩
  -- the chart along the radius
  have h1 : HasDerivAt (fun r : ℝ ↦ Misner.chartMap β y (y + r • ((0, e) : V))) (fderiv ℝ (Misner.chartMap β y) y (0, e)) 0 := by
    have h0 : HasFDerivAt (Misner.chartMap β y) (fderiv ℝ (Misner.chartMap β y) y) (y + (0 : ℝ) • ((0, e) : V)) := by simpa using hL
    exact h0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y _)
  set W : ℝ × ℝ × ℝ := (Real.exp k, Real.exp (-k), 0) with hW
  have h2 : HasDerivAt (fun r : ℝ ↦ Misner.chartMap β y (y + r • ((0, e) : V))) (E0.nullToMink W) 0 := by
    have h3 : HasDerivAt (fun r : ℝ ↦ (((s + r) * Real.exp k, (s + r) * Real.exp (-k), x) : ℝ × ℝ × ℝ)) W 0 := by
      have h4 : HasDerivAt (fun r : ℝ ↦ s + r) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add s
      simpa [hW] using (h4.mul_const (Real.exp k)).prodMk ((h4.mul_const (Real.exp (-k))).prodMk (hasDerivAt_const (0 : ℝ) x))
    refine (E0.nullToMink.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show -s < (0 : ℝ) by linarith)] with r hr
    have hr' : 0 < s + r := by have : -s < r := hr; linarith
    have e1 : (y + r • ((0, e) : V)) = (x, (s + r) • e) := by
      rw [hy, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, add_smul]
    have e2 : ((s + r) • e) / (s • e) = (((s + r) / s : ℝ) : ℂ) := by
      rw [real_smul, real_smul, mul_div_mul_right _ _ he0]; push_cast; rfl
    have e3 : arg (((s + r) • e) / y.2) = 0 := by
      rw [show y.2 = s • e from rfl, e2]; exact arg_ofReal_of_nonneg (by positivity)
    have e4 : ‖(s + r) • e‖ = s + r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr'.le]
    rw [e1]
    change E0.nullToMink (Misner.lift β (x, (s + r) • e) (arg y.2 + arg (((s + r) • e) / y.2))) = E0.nullToMink _
    rw [e3, add_zero]
    change E0.nullToMink (‖(s + r) • e‖ * Real.exp k, ‖(s + r) • e‖ * Real.exp (-k), x) = _
    rw [e4]
  change fderiv ℝ (Misner.chartMap β y) y (0, e) ∈ _
  rw [h1.unique h2, mem_slopeClosed_one_iff, ← E0.nullCone_iff_isFutureCausal]
  refine ⟨⟨(Real.exp_pos k).le, (Real.exp_pos (-k)).le, ?_⟩, fun h ↦ ?_⟩
  · simp only [hW]
    rw [zero_pow two_ne_zero]
    positivity
  · have h5 : W = 0 := E0.nullToMink.injective (h.trans (map_zero _).symm)
    exact (Real.exp_pos k).ne' (congrArg Prod.fst h5)

/-- **At a Misner point the closed hull of the causal cones is the whole tangent space.** -/
theorem hull_misner_eq_univ {p : V} (hp : p.2 = 0) : coneAt (ClosedConeField.hull (misnerVec β)).carrier p = univ := by
  have key : ∀ e : ℂ, ‖e‖ = 1 → (⟨p, ((0, e) : V)⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ closure (misnerVec β) := by
    intro e he
    have hc : Continuous fun s : ℝ ↦ (⟨((p.1, s • e) : V), ((0, e) : V)⟩ : TangentBundle 𝓘(ℝ, V) V) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (((p.1, s • e) : V), ((0, e) : V)))
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [zero_smul, show ((p.1, 0) : V) = p from Prod.ext rfl hp.symm] at ht
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using radial_mem_misnerVec p.1 he hs
  have hne : ((0, 1) : V) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  refine ClosedConeField.hull_fibre_eq_univ (w := ((0, 1) : V)) hne (key 1 norm_one) ?_
  have h1 := key (-1) (by simp)
  rwa [show ((0, -1) : V) = -((0, 1) : V) by simp] at h1

end SingularCone

end Causal
