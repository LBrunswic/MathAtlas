import Causal.Model.HeatHorizontal.Analytic
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The equation of heat on `ℝ × F`, `F` Euclidean

Target `T-loc-heat-cones` (`programme/roadmap.toml`); layer 3: a model. **No label is marked**: there is no label. The claim is that of
`programme/pde/atlas.toml`, entry `heat`.

`F` is a Euclidean space of finite dimension; the coordinates of `ℝ × F` are `(t, x)`.

* `HeatSolAt f p`: `f` is of class `C^∞` at `p`, and `∂ₜf = Δf` at `p`, with the Laplacian of mathlib in `x`.
* **`heatEq F`**: the equation of heat, as an `Equation (ℝ × F) ℝ`; `mem_heatEq_iff`, `heatEq_isSolution_iff`.
* **`heatEq_real`**: `heatEq ℝ` is `heatEquation` (`Causal.Model.Dominating`), the equation of heat with one variable of space.
* `dir v f`: the derivative of `f` along the vector `v` of `ℝ × F`.
* `heatSolAt_iff`: in an orthonormal basis `b`, the equation is `dir (1, 0) f = ∑ i, dir (0, b i) (dir (0, b i) f)`.
* `eventually_heatSolAt_dir`: `dir v f` is a solution near the points near which `f` is one.
* `heatSolAt_planeWave`: if `h` is a solution with one variable of space, and `|e| = 1`, then `h(t - t₀, ⟨e, x - x₀⟩)` is a solution.
* **`exists_planeTychonoff`**: for each `p` and each unit vector `e`, a solution on `ℝ × F` which is `0` for `t ≤ t(p)` and is not `0` near `p`.

## Hypothesis checklist

| the claim | here |
|---|---|
| solutions of class `C^∞` on the open sets of `ℝ × ℝⁿ` | ✓ `heatEq F`, `F` any Euclidean space of finite dimension; `0` is allowed here |

## SCOPE (disclosed)

* No other class of solutions. The values are in `ℝ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.HeatCones

open Set TopologicalSpace Topology Filter Metric InnerProductSpace
open scoped ContDiff

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### The equation -/

/-- `f` is of class `C^∞` at `p = (t, x)`, and `∂ₜf = Δf` at `p`, where `Δ` is the Laplacian in `x`. -/
def HeatSolAt (f : ℝ × F → ℝ) (p : ℝ × F) : Prop :=
  ContDiffAt ℝ ∞ f p ∧ deriv (fun s => f (s, p.2)) p.1 = Laplacian.laplacian (fun y => f (p.1, y)) p.2

theorem HeatSolAt.congr (f g : ℝ × F → ℝ) (p : ℝ × F) (h : f =ᶠ[𝓝 p] g) (hf : HeatSolAt f p) : HeatSolAt g p := by
  have h1 : (fun s => f (s, p.2)) =ᶠ[𝓝 p.1] fun s => g (s, p.2) :=
    (by fun_prop : Continuous fun s : ℝ => (s, p.2)).continuousAt.eventually h
  have h2 : (fun y => f (p.1, y)) =ᶠ[𝓝 p.2] fun y => g (p.1, y) :=
    (by fun_prop : Continuous fun y : F => (p.1, y)).continuousAt.eventually h
  refine ⟨hf.1.congr_of_eventuallyEq h.symm, ?_⟩
  rw [← h1.deriv_eq, ← (laplacian_congr_nhds h2).self_of_nhds]
  exact hf.2

variable (F) in
/-- **The equation of heat** `∂ₜu = Δu` on `ℝ × F`, with the solutions of class `C^∞`. -/
noncomputable def heatEq : Equation (ℝ × F) ℝ := localEquation HeatSolAt HeatSolAt.congr

theorem mem_heatEq_iff {U : Opens (ℝ × F)} {f : ℝ × F → ℝ} : (fun x : U => f x) ∈ (heatEq F).Sol U ↔ ∀ p ∈ U, HeatSolAt f p :=
  mem_localEquation_iff

theorem heatEq_isSolution_iff {f : ℝ × F → ℝ} : (heatEq F).IsSolution f ↔ ContDiff ℝ ∞ f ∧
    ∀ t x, deriv (fun s => f (s, x)) t = Laplacian.laplacian (fun y => f (t, y)) x :=
  localEquation_isSolution_iff.trans ⟨fun h => ⟨contDiff_iff_contDiffAt.2 fun p => (h p).1, fun t x => (h (t, x)).2⟩,
    fun h p => ⟨h.1.contDiffAt, h.2 p.1 p.2⟩⟩

theorem heatEq_isSolution_zero : (heatEq F).IsSolution fun _ => 0 :=
  heatEq_isSolution_iff.2 ⟨contDiff_const, by simp⟩

/-- With one variable of space, the condition at a point is that of `heatEquation`. -/
theorem heatSolAt_real_iff {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} : HeatSolAt f p ↔ HeatAt f p := by
  refine and_congr_right fun _ => ?_
  rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]

/-- **For `F = ℝ`, this is the equation of heat of `Causal.Model.Dominating`.** -/
theorem heatEq_real : heatEq ℝ = heatEquation := by
  have h : (HeatSolAt : (ℝ × ℝ → ℝ) → ℝ × ℝ → Prop) = HeatAt := funext fun _ => funext fun _ => propext heatSolAt_real_iff
  unfold heatEq heatEquation
  congr

/-- The sum of two solutions is a solution. -/
theorem HeatSolAt.add {f g : ℝ × F → ℝ} {p : ℝ × F} (hf : HeatSolAt f p) (hg : HeatSolAt g p) : HeatSolAt (fun q => f q + g q) p := by
  have c1 : ∀ {f : ℝ × F → ℝ}, ContDiffAt ℝ ∞ f p → DifferentiableAt ℝ (fun s => f (s, p.2)) p.1 := fun hf =>
    (hf.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have c2 : ∀ {f : ℝ × F → ℝ}, ContDiffAt ℝ ∞ f p → ContDiffAt ℝ 2 (fun y => f (p.1, y)) p.2 := fun hf =>
    (hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)).of_le (WithTop.coe_le_coe.2 le_top)
  refine ⟨hf.1.add hg.1, ?_⟩
  rw [deriv_fun_add (c1 hf.1) (c1 hg.1), hf.2, hg.2]
  exact ((c2 hf.1).laplacian_add (c2 hg.1)).symm

/-! ### The derivative along a vector -/

section Dir

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ} {p : V}

/-- The derivative of `f` at `p` along the vector `v`. -/
noncomputable def dir (v : V) (f : V → ℝ) (p : V) : ℝ := fderiv ℝ f p v

theorem contDiffAt_dir (v : V) (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (dir v f) p :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dir_congr {g : V → ℝ} (v : V) (h : f =ᶠ[𝓝 p] g) : dir v f p = dir v g p := by rw [dir, dir, h.fderiv_eq]

/-- Two derivatives commute. -/
theorem dir_dir_comm (v w : V) (hf : ContDiffAt ℝ ∞ f p) : dir v (dir w f) p = dir w (dir v f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have e : ∀ v w : V, dir w (dir v f) p = fderiv ℝ (fderiv ℝ f) p w v := fun v w => by
    change fderiv ℝ (fun r => fderiv ℝ f r v) p w = _
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hs := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [e, e]
  exact hs _ _

theorem dir_sum {ι : Type*} [Fintype ι] {g : ι → V → ℝ} (v : V) (hg : ∀ i, DifferentiableAt ℝ (g i) p) :
    dir v (fun q => ∑ i, g i q) p = ∑ i, dir v (g i) p := by
  unfold dir
  rw [fderiv_fun_sum fun i _ => hg i, _root_.sum_apply]

end Dir

variable {ι : Type*} [Fintype ι] {f : ℝ × F → ℝ} {p : ℝ × F}

omit [FiniteDimensional ℝ F] in
theorem hasDerivAt_line {t : ℝ} {x e : F} {s : ℝ} (hf : DifferentiableAt ℝ f (t, x + s • e)) :
    HasDerivAt (fun z => f (t, x + z • e)) (dir (0, e) f (t, x + s • e)) s := by
  have h := hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (((hasDerivAt_id s).smul_const e).const_add x))
  rw [one_smul] at h
  exact h

omit [FiniteDimensional ℝ F] in
theorem hasDerivAt_time {t : ℝ} {x : F} (hf : DifferentiableAt ℝ f (t, x)) :
    HasDerivAt (fun s => f (s, x)) (dir (1, 0) f (t, x)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

/-- The Laplacian in `x`, in an orthonormal basis, with the derivatives on `ℝ × F`. -/
theorem laplacian_slice (b : OrthonormalBasis ι ℝ F) (hf : ContDiffAt ℝ ∞ f p) :
    Laplacian.laplacian (fun y => f (p.1, y)) p.2 = ∑ i, dir (0, b i) (dir (0, b i) f) p := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsl : ∀ {g : ℝ × F → ℝ} {y : F}, DifferentiableAt ℝ g (p.1, y) → ∀ w,
      fderiv ℝ (fun y => g (p.1, y)) y w = dir (0, w) g (p.1, y) := fun {g y} hg w => by
    have h : HasFDerivAt (fun y : F => (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ F) y := hasFDerivAt_prodMk_right p.1 y
    rw [HasFDerivAt.fderiv (f := fun y => g (p.1, y)) (hg.hasFDerivAt.comp y h)]
    simp [dir]
  have hc : ContDiffAt ℝ ∞ (fun y => f (p.1, y)) p.2 := hf.comp p.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : DifferentiableAt ℝ (fderiv ℝ fun y => f (p.1, y)) p.2 := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h1 : fderiv ℝ (fderiv ℝ fun y => f (p.1, y)) p.2 (b i) (b i) =
      fderiv ℝ (fun z => fderiv ℝ (fun y => f (p.1, y)) z (b i)) p.2 (b i) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : (fun z => fderiv ℝ (fun y => f (p.1, y)) z (b i)) =ᶠ[𝓝 p.2] fun z => dir (0, b i) f (p.1, z) := by
    have h3 : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 1 f q := (hf.of_le (by simp)).eventually (by simp)
    filter_upwards [(by fun_prop : Continuous fun y : F => (p.1, y)).continuousAt.eventually h3] with y hy
    exact hsl (hy.differentiableAt (by simp)) _
  rw [h1, h2.fderiv_eq]
  exact hsl ((contDiffAt_dir _ hf).differentiableAt (by simp)) _

/-- **The equation in an orthonormal basis.** -/
theorem heatSolAt_iff (b : OrthonormalBasis ι ℝ F) :
    HeatSolAt f p ↔ ContDiffAt ℝ ∞ f p ∧ dir (1, 0) f p = ∑ i, dir (0, b i) (dir (0, b i) f) p := by
  refine and_congr_right fun hf => ?_
  rw [laplacian_slice b hf, (hasDerivAt_time (hf.differentiableAt (by simp))).deriv]

/-- **The derivatives of a solution are solutions**, near the points near which it is one. -/
theorem eventually_heatSolAt_dir (v : ℝ × F) (hf : ∀ᶠ q in 𝓝 p, HeatSolAt f q) : ∀ᶠ q in 𝓝 p, HeatSolAt (dir v f) q := by
  set b := stdOrthonormalBasis ℝ F
  filter_upwards [hf.eventually_nhds] with q hq
  have h1 := hq.self_of_nhds.1
  have h2 : dir (1, 0) f =ᶠ[𝓝 q] fun r => ∑ i, dir (0, b i) (dir (0, b i) f) r := hq.mono fun r hr => ((heatSolAt_iff b).1 hr).2
  refine (heatSolAt_iff b).2 ⟨contDiffAt_dir v h1, ?_⟩
  rw [dir_dir_comm _ _ h1, dir_congr v h2,
    dir_sum v fun i => (contDiffAt_dir _ (contDiffAt_dir _ h1)).differentiableAt (by simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dir_dir_comm _ _ (contDiffAt_dir _ h1)]
  refine dir_congr _ ?_
  filter_upwards [hq] with r hr using dir_dir_comm _ _ hr.1

/-! ### The solutions with one variable of space -/

/-- **A solution with one variable of space gives one on `ℝ × F`**, constant in the directions normal to the unit vector `e`. -/
theorem heatSolAt_planeWave {h : ℝ × ℝ → ℝ} (hh : ∀ q, HeatAt h q) {e : F} (he : ‖e‖ = 1) (t₀ : ℝ) (x₀ : F) (p : ℝ × F) :
    HeatSolAt (fun q : ℝ × F => h (q.1 - t₀, inner ℝ e (q.2 - x₀))) p := by
  set A : ℝ × F → ℝ × ℝ := fun q => (q.1 - t₀, inner ℝ e (q.2 - x₀)) with hA
  set L : ℝ × F →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ F).prod ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ F)) with hL
  have hAL : ∀ q, HasFDerivAt A L q := fun q => by
    have h1 : HasFDerivAt (fun q : ℝ × F => q.1 - t₀) (ContinuousLinearMap.fst ℝ ℝ F) q := hasFDerivAt_fst.sub_const _
    have h2 : HasFDerivAt (fun q : ℝ × F => innerSL ℝ e (q.2 - x₀)) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ F)) q :=
      (innerSL ℝ e).hasFDerivAt.comp q (hasFDerivAt_snd.sub_const _)
    exact h1.prodMk h2
  have hAc : ContDiff ℝ ∞ A := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × F => innerSL ℝ e (q.2 - x₀) := (innerSL ℝ e).contDiff.comp (contDiff_snd.sub contDiff_const)
    exact (contDiff_fst.sub contDiff_const).prodMk h2
  have hcomp : ∀ {g : ℝ × ℝ → ℝ} (_ : ∀ q, DifferentiableAt ℝ g q) (w : F), dir (0, w) (g ∘ A) = fun q => inner ℝ e w * HeatHorizontal.dx g (A q) :=
    fun {g} hg w => funext fun q => by
      rw [dir, ((hg _).hasFDerivAt.comp q (hAL q)).fderiv, HeatHorizontal.dx, ← smul_eq_mul, ← map_smul]
      simp [hL]
  have hd : ∀ {g : ℝ × ℝ → ℝ}, (∀ q, ContDiffAt ℝ ∞ g q) → ∀ q, DifferentiableAt ℝ g q := fun hg q => (hg q).differentiableAt (by simp)
  have hx : ∀ q, ContDiffAt ℝ ∞ (HeatHorizontal.dx h) q := fun q => HeatHorizontal.contDiffAt_dx (hh q).1
  refine (heatSolAt_iff (stdOrthonormalBasis ℝ F)).2 ⟨(hh _).1.comp p hAc.contDiffAt, ?_⟩
  change dir (1, 0) (h ∘ A) p = ∑ i, dir (0, _) (dir (0, _) (h ∘ A)) p
  have h1 : dir (1, 0) (h ∘ A) p = HeatHorizontal.dt h (A p) := by
    rw [dir, ((hd (fun q => (hh q).1) _).hasFDerivAt.comp p (hAL p)).fderiv, HeatHorizontal.dt]
    simp [hL]
  have h2 : ∀ w : F, dir (0, w) (dir (0, w) (h ∘ A)) p = inner ℝ e w ^ 2 * HeatHorizontal.dx (HeatHorizontal.dx h) (A p) := fun w => by
    rw [hcomp (hd fun q => (hh q).1) w]
    have h3 := congrFun (hcomp (hd hx) w) p
    have h4 : DifferentiableAt ℝ (HeatHorizontal.dx h ∘ A) p := (hd hx _).comp p (hAL p).differentiableAt
    change fderiv ℝ (fun q => inner ℝ e w * (HeatHorizontal.dx h ∘ A) q) p (0, w) = _
    rw [fderiv_const_mul h4, _root_.smul_apply, smul_eq_mul]
    change inner ℝ e w * dir (0, w) (HeatHorizontal.dx h ∘ A) p = _
    rw [h3]; ring
  simp only [h2]
  rw [h1, ← Finset.sum_mul, (stdOrthonormalBasis ℝ F).sum_sq_inner_left e, he, one_pow, one_mul]
  exact ((HeatHorizontal.heatAt_iff).1 (hh _)).2

/-- **The solution of Tychonoff on `ℝ × F`**: for each point `p` and each unit vector `e`, a solution on `ℝ × F` which is `0` for
`t ≤ t(p)`, and is not `0` near `p`. -/
theorem exists_planeTychonoff {e : F} (he : ‖e‖ = 1) (p : ℝ × F) : ∃ h : ℝ × F → ℝ, (∀ q, HeatSolAt h q) ∧
    (∀ q : ℝ × F, q.1 ≤ p.1 → h q = 0) ∧ ¬ ∀ᶠ q in 𝓝 p, h q = 0 := by
  obtain ⟨h, h1, h2, h3, h4⟩ := exists_tychonoff
  have hh : ∀ q, HeatAt h q := localEquation_isSolution_iff.1 (heatEquation_isSolution_iff.2 ⟨h1, h2⟩)
  refine ⟨_, heatSolAt_planeWave hh he p.1 p.2, fun q hq => h3 _ _ (by linarith), fun hp => ?_⟩
  have h6 : Tendsto (fun s : ℝ => (p.1 + s, p.2)) (𝓝[>] 0) (𝓝 p) := by
    have h7 := (by fun_prop : Continuous fun s : ℝ => (p.1 + s, p.2)).tendsto 0
    rw [add_zero] at h7
    exact h7.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h6.eventually hp).and self_mem_nhdsWithin).exists
  simp only [add_sub_cancel_left, sub_self, inner_zero_right, h4 s hs0] at hs
  exact (Real.exp_pos _).ne' hs

end Causal.HeatCones
