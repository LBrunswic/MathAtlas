import Lorentz.InteriorDiameter.Region
import Lorentz.SpacelikeDiameter

/-!
# Step 2 of Theorem 4.11: `diam_s(N) = ∞`

Programme target T-loc-schw-interior-infinite-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 2, `:1864–1921`. **No label is marked.**

> We construct a connected and globally hyperbolic subset $N \subseteq \Mint$ with $\diam_s(N) = \infty$. (`:1864`)

* `radGraph`, **`intMetric_graph`**: the metric induced on `{r = f(t)}` is `(-D(f) + D(f)⁻¹ f′²) dt² + f² γ̊`; for `f = r₁` constant `|D(r₁)| dt² + r₁² γ̊`, and where `f = 1/n` the one printed at
  `:1892–1895`. `intMetric_graph_pos_iff`: it is positive if and only if `|f′| < |D(f)|`.
* `StepData.IsProfile.surface`: `Σ_f = {r = f(t)} ∩ {|t - t₀| < λ}` as a smooth embedded hypersurface of `N`. **`isCauchyHypersurface_surface`**: a Cauchy hypersurface of `N` in the sense of
  Definition 2.12; for `f = r₁` this is `Σ`, for `f = f_n` it is `Σ_n`. So `hasCauchyHypersurface_region`.
* **`pathEDist_eq`**: `d_{Σ_n}(p_n, q_n) = L(γ_n) = (λ/2) √|D(1/n)|`, as printed (`:1897–1913`).
* **`spacelikeDiam_region`**: `diam_s(N) = ∞`. **`sbierski_theorem_4_11_step_2`**: the whole step, with (BlockContained).

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `γ(-μ) ≪ γ(-μ/2) = (t₀, r₀, ω₀)` | ✓ two points `y ≪ x` |
| `n > 1/r₁` | ⚠ weakened: `n ≥ 1/r₁` |

## SCOPE (disclosed)

* Both notions of Cauchy hypersurface: `Σ` and the `Σ_n` are Cauchy hypersurfaces of `N` for Definition 2.12 (`isCauchyHypersurface_surface`) and Cauchy surfaces for ETT (`isCauchySurface_region`). So the
  supremum of the diameters is `∞` for either answer to OQ-114, `spacelikeDiam_eq_top_of_isCauchySurface`.
* Step 3, the regular flow charts, is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (R : StepData d m)

/-- The model space of the hypersurfaces, `ℝ × ℝ^{d-1}`. -/
abbrev HypModel (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin (d - 1))

/-! ### The graph `{r = f(t)}` as a hypersurface of `M_int` -/

section Graph

/-- The map `(t, θ) ↦ (t, f(t), θ)` to `M_int`. -/
def radGraph {f : ℝ → ℝ} (hf : ∀ t, 0 < f t ∧ f t < rPlus d m) (q : ℝ × Sph d) : Interior d m := (⟨(q.1, f q.1), hf q.1⟩, q.2)

variable {f : ℝ → ℝ} (hf : ∀ t, 0 < f t ∧ f t < rPlus d m)

omit hm in
theorem contMDiff_radGraph (hs : ContDiff ℝ ∞ f) : ContMDiff 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) ∞ (radGraph hf) := by
  refine WarpedProduct.contMDiff_prodMk (f := fun q : ℝ × Sph d ↦ (⟨(q.1, f q.1), hf q.1⟩ : intPlane d m)) (fun q ↦ ?_) WarpedProduct.contMDiff_snd
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..).1 (((contDiff_id.prodMk hs).contMDiff.comp WarpedProduct.contMDiff_fst) q)

omit hm in
theorem mfderiv_radGraph (hs : ContDiff ℝ ∞ f) (q : ℝ × Sph d) (v : HypModel d) :
    (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v : Model d) = ((v.1, deriv f q.1 * v.1), v.2) := by
  have hd1 := (contMDiff_radGraph hf hs).mdifferentiable (by simp) q
  have a1 := (WarpedProduct.hasMFDerivAt_fst (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (radGraph hf q)).comp q hd1.hasMFDerivAt
  have a2 := (WarpedProduct.hasMFDerivAt_snd (E := ℝ × ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) (radGraph hf q)).comp q hd1.hasMFDerivAt
  have hv : MDifferentiable 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (Subtype.val : intPlane d m → ℝ × ℝ) := (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero
  have a3 := (hv (radGraph hf q).1).hasMFDerivAt.comp q a1
  have b1 : HasFDerivAt (fun t : ℝ ↦ ((t, f t) : ℝ × ℝ)) ((ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.toSpanSingleton ℝ (deriv f q.1))) q.1 :=
    (hasFDerivAt_id q.1).prodMk (hs.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt
  have a4 := b1.hasMFDerivAt.comp q (WarpedProduct.hasMFDerivAt_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) q)
  have e1 := congrArg (fun L : HypModel d →L[ℝ] ℝ × ℝ ↦ L v) (hasMFDerivAt_unique a3 a4)
  have e2 := congrArg (fun L : HypModel d →L[ℝ] EuclideanSpace ℝ (Fin (d - 1)) ↦ L v)
    (hasMFDerivAt_unique a2 (WarpedProduct.hasMFDerivAt_snd (E := ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) q))
  set w : Model d := mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v with hw
  have e3 := mfderiv_opens_val (E' := ℝ × ℝ) (intPlane d m) (radGraph hf q).1 w.1
  have e4 : (ContinuousLinearMap.toSpanSingleton ℝ (deriv f q.1)) v.1 = deriv f q.1 * v.1 := by simp [mul_comm]
  exact Prod.ext ((e3.symm.trans e1).trans (Prod.ext rfl e4)) e2

/-- **The induced metric of `{r = f(t)}`**: `(-D(f) + D(f)⁻¹ f′²) dt² + f² γ̊`. For `f = r₁` it is `|D(r₁)| dt² + r₁² γ̊`. -/
theorem intMetric_graph (hs : ContDiff ℝ ∞ f) (q : ℝ × Sph d) (v : HypModel d) :
    (intMetric d m).form (radGraph hf q) (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v : Model d)
      (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v : Model d) =
      (-D d m (f q.1) + (D d m (f q.1))⁻¹ * deriv f q.1 ^ 2) * v.1 ^ 2 + f q.1 ^ 2 * sphForm d q.2 v.2 v.2 := by
  rw [mfderiv_radGraph hf hs, intMetric_form]
  change -(D d m (f q.1) * (v.1 * v.1)) + (D d m (f q.1))⁻¹ * (deriv f q.1 * v.1 * (deriv f q.1 * v.1)) + f q.1 ^ 2 * sphForm d q.2 v.2 v.2 = _
  ring

/-- **`{r = f(t)}` is spacelike if and only if `|f′| < |D(f)|`.** -/
theorem intMetric_graph_pos_iff (hs : ContDiff ℝ ∞ f) : (∀ (q : ℝ × Sph d) (v : HypModel d), v ≠ 0 →
    0 < (intMetric d m).form (radGraph hf q) (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v : Model d)
      (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf) q v : Model d)) ↔ ∀ t, |deriv f t| < -D d m (f t) := by
  have key : ∀ t, 0 < -D d m (f t) + (D d m (f t))⁻¹ * deriv f t ^ 2 ↔ |deriv f t| < -D d m (f t) := fun t ↦ by
    have hD := D_neg (d := d) (m := m) (hf t).1 (hf t).2
    have hD' := neg_pos.2 hD
    have e : -D d m (f t) + (D d m (f t))⁻¹ * deriv f t ^ 2 = ((-D d m (f t)) ^ 2 - |deriv f t| ^ 2) / -D d m (f t) := by
      have := hD.ne
      rw [sq_abs]; field_simp; ring
    rw [e, div_pos_iff_of_pos_right hD', sub_pos, sq_lt_sq₀ (abs_nonneg _) hD'.le]
  obtain ⟨θ₀⟩ : Nonempty (Sph d) := inferInstance
  constructor
  · intro h t
    have h1 := h (t, θ₀) (1, 0) (fun h ↦ one_ne_zero (congrArg Prod.fst h))
    rw [intMetric_graph hf hs] at h1
    refine (key t).1 ?_
    simpa using h1
  · intro h q v hv
    rw [intMetric_graph hf hs]
    have h1 := (key q.1).2 (h q.1)
    have h2 := sphForm_nonneg q.2 v.2
    have h3 : 0 < f q.1 ^ 2 := pow_pos (hf q.1).1 2
    by_cases h4 : v.2 = 0
    · have h5 : v.1 ≠ 0 := fun h5 ↦ hv (Prod.ext h5 h4)
      exact add_pos_of_pos_of_nonneg (mul_pos h1 (by positivity)) (mul_nonneg h3.le h2)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1.le (sq_nonneg _)) (mul_pos h3 (sphForm_pos q.2 h4))

end Graph

/-! ### The Cauchy hypersurfaces `Σ`, `Σ_n` of `N` -/

namespace StepData

/-- `]t₀ - λ, t₀ + λ[ × S^{d-1}`. -/
def slab : Opens (ℝ × Sph d) := ⟨{q | |q.1 - R.t₀| < R.lam}, isOpen_lt (by fun_prop) continuous_const⟩

namespace IsProfile

variable {R} {f : ℝ → ℝ} (hf : R.IsProfile f)

/-- **`Σ_f = {r = f(t)} ∩ {|t - t₀| < λ}`**, as a map `]t₀ - λ, t₀ + λ[ × S^{d-1} → N`, `(t, θ) ↦ (t, f(t), θ)`. -/
def surface (q : R.slab) : R.region := ⟨radGraph hf.mem q.1, (hf.mem_region_iff (x := radGraph hf.mem q.1) rfl).2 q.2⟩

include hf

/-- Its image is `{r = f(t)} ∩ {t₀ - λ < t < t₀ + λ}` (`:1887`), and it is `{r = f(t)} ∩ N`. -/
theorem range_surface : range hf.surface = {x : R.region | x.1.1.1.2 = f x.1.1.1.1} := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨(x.1.1.1.1, x.1.2), (R.abs_lt_of_mem_region x.2).1⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl hx.symm)) rfl)⟩⟩
  rintro ⟨q, rfl⟩; rfl

theorem image_range_surface : Subtype.val '' range hf.surface = {x : Interior d m | x.1.1.2 = f x.1.1.1 ∧ |x.1.1.1 - R.t₀| < R.lam} := by
  rw [hf.range_surface]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨hy, (R.abs_lt_of_mem_region y.2).1⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, (hf.mem_region_iff h1).2 h2⟩, h1, rfl⟩

theorem contMDiff_surface : ContMDiff 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) ∞ hf.surface := fun q ↦
  contMDiffAt_opens_val_comp_iff.1 (((contMDiff_radGraph hf.mem hf.contDiff).comp contMDiff_subtype_val) q)

theorem mfderiv_surface (q : R.slab) (v : HypModel d) :
    (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) hf.surface q v : Model d) = mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf.mem) q.1 v := by
  have h1 := mfderiv_opens_val_comp ((hf.contMDiff_surface q).mdifferentiableAt (by simp)) v
  have h2 := (contMDiff_radGraph hf.mem hf.contDiff).mdifferentiable (by simp) q.1
  have h3 := mfderiv_comp q h2 (((contMDiff_subtype_val (I := 𝓘(ℝ, HypModel d)) (n := 1) (U := R.slab))).mdifferentiable one_ne_zero q)
  have h4 := congrArg (fun L : HypModel d →L[ℝ] Model d ↦ L v) h3
  have h5 := mfderiv_opens_val R.slab q v
  let A : HypModel d →L[ℝ] Model d := mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, Model d) (radGraph hf.mem) q.1
  exact h1.symm.trans (h4.trans (congrArg A h5))

theorem isEmbeddedHypersurface_surface : IsEmbeddedHypersurface (Model d) (HypModel d) hf.surface where
  smooth := inferInstance
  contMDiff := hf.contMDiff_surface
  isEmbedding := by
    have h1 : Continuous hf.surface := hf.contMDiff_surface.continuous
    refine .of_comp h1 (g := fun x : R.region ↦ (x.1.1.1.1, x.1.2)) (by fun_prop) ?_
    exact IsEmbedding.subtypeVal
  mfderiv_injective q v w hvw := by
    have h1 := (hf.mfderiv_surface q v).trans (mfderiv_radGraph hf.mem hf.contDiff q.1 v)
    have h2 := (hf.mfderiv_surface q w).trans (mfderiv_radGraph hf.mem hf.contDiff q.1 w)
    have h3 := h1.symm.trans (Eq.trans hvw h2)
    have h4 := congrArg (fun z : Model d ↦ (z.1.1, z.2)) h3
    exact h4
  finrank_add_one := by
    have := hd.out
    simp only [Model, HypModel, finrank_prod, finrank_self, finrank_euclideanSpace_fin]; omega

/-- **`Σ_f` is a Cauchy hypersurface of `N` in the sense of Definition 2.12** (`:1879`, `:1887`): a smooth embedded hypersurface met exactly once by every inextendible timelike
curve of `(N, g)`. For ETT's notion: `isCauchySurface_region`. -/
theorem isCauchyHypersurface_surface : ((intTime d m).restrict R.region).IsCauchyHypersurface (HypModel d) hf.surface := by
  refine TimeOrientation.isCauchyHypersurface_of_isCauchySurface ?_ hf.isEmbeddedHypersurface_surface ?_
  · rw [finrank_model]; have := hd.out; omega
  · rw [hf.range_surface]; exact hf.isCauchySurface_region

/-- The speed of the induced metric of `Σ_f`. -/
theorem inducedSpeed_surface (q : R.slab) (v : HypModel d) : ((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface q v =
    √((-D d m (f q.1.1) + (D d m (f q.1.1))⁻¹ * deriv f q.1.1 ^ 2) * v.1 ^ 2 + f q.1.1 ^ 2 * sphForm d q.1.2 v.2 v.2) := by
  refine congrArg Real.sqrt (Eq.trans ?_ (intMetric_graph hf.mem hf.contDiff q.1 v))
  exact congrArg (fun w : Model d ↦ (intMetric d m).form (radGraph hf.mem q.1) w w) (hf.mfderiv_surface q v)

/-- `Σ_f` is spacelike: its induced metric is Riemannian. -/
theorem inducedSpeed_surface_pos (q : R.slab) {v : HypModel d} (hv : v ≠ 0) : 0 < ((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface q v := by
  rw [hf.inducedSpeed_surface]
  refine Real.sqrt_pos.2 ?_
  have h := (intMetric_graph_pos_iff hf.mem hf.contDiff).2 hf.spacelike q.1 v hv
  rwa [intMetric_graph hf.mem hf.contDiff] at h

end IsProfile

/-- **`N` is globally hyperbolic in the sense of Definition 2.12, with Cauchy hypersurface `Σ = ]t₀ - λ, t₀ + λ[ × {r₁} × S^{d-1}`** (`:1879`). -/
theorem hasCauchyHypersurface_region : ((intTime d m).restrict R.region).HasCauchyHypersurface :=
  ⟨HypModel d, inferInstance, inferInstance, R.slab, inferInstance, inferInstance, R.isProfile_const.surface, R.isProfile_const.isCauchyHypersurface_surface⟩

end StepData

/-! ### A crossing lemma for continuous functions -/

/-- A continuous function that goes from `≤ A` to `≥ B > A` stays in `[A, B]` on some segment on which it goes from `A` to `B`. -/
theorem exists_segment_crossing {g : ℝ → ℝ} {A B : ℝ} (hg : ContinuousOn g (Icc 0 1)) (h0 : g 0 ≤ A) (h1 : B ≤ g 1) (hAB : A < B) :
    ∃ a b, a < b ∧ Icc a b ⊆ Icc 0 1 ∧ g a = A ∧ g b = B ∧ ∀ s ∈ Icc a b, g s ∈ Icc A B := by
  -- the first time `b` with `g(b) = B`
  let S : Set ℝ := Icc 0 1 ∩ g ⁻¹' Ici B
  have hS : IsClosed S := hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨1, by simp, h1⟩
  have hSb : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  set b := sInf S with hb
  have hbS : b ∈ S := hS.csInf_mem hSne hSb
  have hlt : ∀ s ∈ Icc 0 1, s < b → g s < B := fun s hs hsb ↦ not_le.1 fun h ↦ not_lt.2 (csInf_le hSb ⟨hs, h⟩) hsb
  have hb0 : 0 < b := lt_of_le_of_ne hbS.1.1 fun h ↦ by
    have h2 : B ≤ g b := hbS.2
    rw [← h] at h2; linarith
  have hgb : g b = B := by
    refine le_antisymm (not_lt.1 fun h ↦ ?_) hbS.2
    obtain ⟨s, hs, hsB⟩ := intermediate_value_Ioo hb0.le (hg.mono (Icc_subset_Icc le_rfl hbS.1.2)) (show B ∈ Ioo (g 0) (g b) from ⟨by linarith, h⟩)
    exact absurd hsB (hlt s ⟨hs.1.le, hs.2.le.trans hbS.1.2⟩ hs.2).ne
  -- the last time `a < b` with `g(a) = A`
  let T : Set ℝ := Icc 0 b ∩ g ⁻¹' Iic A
  have hgb' : ContinuousOn g (Icc 0 b) := hg.mono (Icc_subset_Icc le_rfl hbS.1.2)
  have hT : IsClosed T := hgb'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hTne : T.Nonempty := ⟨0, ⟨le_rfl, hb0.le⟩, h0⟩
  have hTb : BddAbove T := ⟨b, fun s hs ↦ hs.1.2⟩
  set a := sSup T with ha
  have haT : a ∈ T := hT.csSup_mem hTne hTb
  have hgt : ∀ s ∈ Icc 0 b, a < s → A < g s := fun s hs has ↦ not_le.1 fun h ↦ not_lt.2 (le_csSup hTb ⟨hs, h⟩) has
  have hab : a < b := lt_of_le_of_ne haT.1.2 fun h ↦ by
    have h2 : g a ≤ A := haT.2
    rw [h, hgb] at h2; linarith
  have hga : g a = A := by
    refine le_antisymm haT.2 (not_lt.1 fun h ↦ ?_)
    obtain ⟨s, hs, hsA⟩ := intermediate_value_Ioo hab.le (hgb'.mono (Icc_subset_Icc haT.1.1 le_rfl)) (show A ∈ Ioo (g a) (g b) from ⟨h, by rw [hgb]; exact hAB⟩)
    exact absurd hsA.symm (hgt s ⟨haT.1.1.trans hs.1.le, hs.2.le⟩ hs.1).ne
  refine ⟨a, b, hab, Icc_subset_Icc haT.1.1 hbS.1.2, hga, hgb, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rcases hs.1.eq_or_lt with h | h
    · rw [← h, hga]
    · exact (hgt s ⟨haT.1.1.trans hs.1, hs.2⟩ h).le
  · rcases hs.2.eq_or_lt with h | h
    · rw [h, hgb]
    · exact (hlt s ⟨haT.1.1.trans hs.1, hs.2.trans hbS.1.2⟩ h).le

/-! ### The distance of `p_n` and `q_n` -/

namespace StepData

/-- The point `(t, f(t), θ)` of `Σ_f`, `|t - t₀| < λ`, in the coordinates `(t, θ)`. -/
def slabPoint (θ : Sph d) (t : ℝ) (ht : |t - R.t₀| < R.lam) : R.slab := ⟨(t, θ), ht⟩

namespace IsProfile

variable {R} {f : ℝ → ℝ} (hf : R.IsProfile f)
include hf

/-- **Every curve of `Σ_f` from `t = t₀ - λ/4` to `t = t₀ + λ/4` has length at least `(λ/2) √|D(ε)|`**, if `f = ε` for `|t - t₀| ≤ λ/4`. -/
theorem le_arcLength {ε : ℝ} (hε : ∀ t, |t - R.t₀| ≤ R.lam / 4 → f t = ε) {c : ℝ → R.slab} (hc : IsPiecewiseContMDiff (HypModel d) ∞ (Icc 0 1) c)
    (h0 : (c 0).1.1 = R.t₀ - R.lam / 4) (h1 : (c 1).1.1 = R.t₀ + R.lam / 4) :
    ENNReal.ofReal (R.lam / 2 * √(-D d m ε)) ≤ arcLength (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface) c 0 1 := by
  have hl := R.lam_pos
  set K := √(-D d m ε) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  have hcc := hc.continuousOn_Icc zero_lt_one
  -- the open part of `Σ_f` where `r = ε`
  let O : Set R.slab := {q | |q.1.1 - R.t₀| < R.lam / 4}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hh : ContMDiff 𝓘(ℝ, HypModel d) 𝓘(ℝ, ℝ) ∞ fun q : R.slab ↦ K * q.1.1 :=
    (contMDiff_iff_contDiff.2 (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ ↦ K * t)).comp (WarpedProduct.contMDiff_fst.comp contMDiff_subtype_val)
  have hdh : ∀ (q : R.slab) (v : HypModel d), (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, ℝ) (fun q : R.slab ↦ K * q.1.1) q v : ℝ) = K * v.1 := by
    intro q v
    have e1 : HasFDerivAt (fun t : ℝ ↦ K * t) (K • ContinuousLinearMap.id ℝ ℝ) q.1.1 := (hasFDerivAt_id q.1.1).const_mul K
    have e2 := (contMDiff_subtype_val (I := 𝓘(ℝ, HypModel d)) (n := 1) (U := R.slab)).mdifferentiable one_ne_zero q
    have e3 := e1.hasMFDerivAt.comp q ((WarpedProduct.hasMFDerivAt_fst (E := ℝ) (E' := EuclideanSpace ℝ (Fin (d - 1))) q.1).comp q e2.hasMFDerivAt)
    refine (congrArg (fun L : HypModel d →L[ℝ] ℝ ↦ L v) e3.mfderiv).trans ?_
    exact congrArg (fun w : HypModel d ↦ K * w.1) (mfderiv_opens_val R.slab q v)
  have hbound : ∀ q ∈ O, ∀ v : HypModel d, normSpeed ℝ (K * q.1.1) (mfderiv 𝓘(ℝ, HypModel d) 𝓘(ℝ, ℝ) (fun q : R.slab ↦ K * q.1.1) q v) ≤
      ((1 : NNReal) : ℝ) * ((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface q v := by
    intro q hq v
    have hder : deriv f q.1.1 = 0 := by
      have e : f =ᶠ[𝓝 q.1.1] fun _ ↦ ε := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun t : ℝ ↦ |t - R.t₀|) continuous_const).mem_nhds hq] with t ht using hε t (le_of_lt ht)
      rw [e.deriv_eq, deriv_const]
    have hfe : f q.1.1 = ε := hε _ (le_of_lt hq)
    have h2 : 0 ≤ f q.1.1 ^ 2 * sphForm d q.1.2 v.2 v.2 := mul_nonneg (sq_nonneg _) (sphForm_nonneg _ _)
    have hD : 0 ≤ -D d m ε := by rw [← hfe]; exact (neg_pos.2 (D_neg (hf.mem _).1 (hf.mem _).2)).le
    rw [hf.inducedSpeed_surface, NNReal.coe_one, one_mul, hder]
    refine (congrArg (fun x : ℝ ↦ ‖x‖) (hdh q v)).trans_le ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, mul_pow, hK, Real.sq_sqrt hD, hfe]
    rw [hfe] at h2
    linarith
  -- a little less than the whole segment
  have key : ∀ δ, 0 < δ → δ < R.lam / 4 → ENNReal.ofReal (K * (R.lam / 2 - 2 * δ)) ≤ arcLength (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface) c 0 1 := by
    intro δ hδ hδ'
    have hg : ContinuousOn (fun s ↦ (c s).1.1) (Icc 0 1) := (by fun_prop : Continuous fun q : R.slab ↦ q.1.1).comp_continuousOn hcc
    obtain ⟨a, b, hab, hsub, ha, hb, hmem⟩ := exists_segment_crossing (A := R.t₀ - (R.lam / 4 - δ)) (B := R.t₀ + (R.lam / 4 - δ)) hg (by rw [h0]; linarith) (by rw [h1]; linarith) (by linarith)
    have hcO : MapsTo c (Icc a b) O := fun s hs ↦ by
      obtain ⟨m1, m2⟩ := hmem s hs
      change |(c s).1.1 - R.t₀| < R.lam / 4
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have hc' := hc.mono hsub
    have e1 := arcLength_comp_le (ℓ' := normSpeed ℝ) hO hh.contMDiffOn hbound hab hc' hcO
    have e2 := enorm_sub_le_arcLength hab (hc'.comp_contMDiffOn ordConnected_Icc (O := univ) hh.contMDiffOn (mapsTo_univ _ _))
    have h01 := hsub (left_mem_Icc.2 hab.le)
    have h02 := hsub (right_mem_Icc.2 hab.le)
    have e3 : arcLength (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface) c a b ≤
        arcLength (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface) c 0 1 := by
      rw [← arcLength_add h01.1 (hab.le.trans h02.2), ← arcLength_add (m := b) hab.le h02.2]
      exact le_add_self.trans' le_self_add
    refine le_trans ?_ (e2.trans (e1.trans (by rw [ENNReal.coe_one, one_mul]; exact e3)))
    rw [ha, hb, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (Real.le_norm_self _))
    ring
  have hlim : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (K * (R.lam / 2 - 2 * δ))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (K * (R.lam / 2 - 2 * 0)))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun δ : ℝ ↦ K * (R.lam / 2 - 2 * δ))).tendsto 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim (by filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R.lam / 4 by linarith)] with δ hδ using key δ hδ.1 hδ.2)
  rwa [mul_zero, sub_zero, mul_comm] at this

/-- **`d_{Σ_n}(p_n, q_n) = L(γ_n) = (λ/2) √|D(ε)|`** (`:1897–1913`), for `f = ε` on `|t - t₀| ≤ λ/4`, `p_n = (t₀ - λ/4, ε, ω₀)`, `q_n = (t₀ + λ/4, ε, ω₀)`. The curve `γ_n`, `t ↦ (t, ε, ω₀)`, is a shortest one. -/
theorem pathEDist_eq {ε : ℝ} (hε : ∀ t, |t - R.t₀| ≤ R.lam / 4 → f t = ε) (θ : Sph d) :
    pathEDist (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface) univ
      (R.slabPoint θ (R.t₀ - R.lam / 4) (by rw [abs_lt]; constructor <;> linarith [R.lam_pos]))
      (R.slabPoint θ (R.t₀ + R.lam / 4) (by rw [abs_lt]; constructor <;> linarith [R.lam_pos])) = ENNReal.ofReal (R.lam / 2 * √(-D d m ε)) := by
  have hl := R.lam_pos
  refine le_antisymm ?_ (le_pathEDist fun c hc ↦ hf.le_arcLength hε hc.piecewise (by rw [hc.source]; rfl) (by rw [hc.target]; rfl))
  -- the curve `γ_n`
  let γ₀ : ℝ → ℝ × Sph d := fun s ↦ (R.lam / 2 * s + (R.t₀ - R.lam / 4), θ)
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, |(γ₀ s).1 - R.t₀| ≤ R.lam / 4 := fun s hs ↦ by
    have e : (γ₀ s).1 - R.t₀ = R.lam / 2 * s - R.lam / 4 := by simp only [γ₀]; ring
    rw [e, abs_le]; constructor <;> nlinarith [hs.1, hs.2]
  have hin' : ∀ s ∈ Icc (0 : ℝ) 1, γ₀ s ∈ R.slab := fun s hs ↦ by
    change |(γ₀ s).1 - R.t₀| < R.lam
    linarith [hin s hs]
  classical
  let c : ℝ → R.slab := fun s ↦ if h : γ₀ s ∈ R.slab then ⟨γ₀ s, h⟩ else ⟨γ₀ 0, hin' 0 (by simp)⟩
  have hc : ∀ s ∈ Icc (0 : ℝ) 1, (c s).1 = γ₀ s := fun s hs ↦ by simp only [c, dif_pos (hin' s hs)]
  have hγs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, HypModel d) ∞ γ₀ :=
    WarpedProduct.contMDiff_prodMk (f := fun s : ℝ ↦ R.lam / 2 * s + (R.t₀ - R.lam / 4))
      (contMDiff_iff_contDiff.2 ((contDiff_const.mul contDiff_id).add contDiff_const)) contMDiff_const
  have hcs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, HypModel d) ∞ c (Icc 0 1) :=
    contMDiffOn_curve_opens_iff.1 (hγs.contMDiffOn.congr hc)
  have hpath : IsPathIn (HypModel d) univ (R.slabPoint θ (R.t₀ - R.lam / 4) (by rw [abs_lt]; constructor <;> linarith [R.lam_pos]))
      (R.slabPoint θ (R.t₀ + R.lam / 4) (by rw [abs_lt]; constructor <;> linarith [R.lam_pos])) c := by
    refine ⟨isPiecewiseContMDiff_of_contMDiffOn ordConnected_Icc hcs, mapsTo_univ _ _, Subtype.ext ((hc 0 (by simp)).trans ?_), Subtype.ext ((hc 1 (by simp)).trans ?_)⟩
    · exact Prod.ext (by simp only [γ₀, slabPoint]; ring) rfl
    · exact Prod.ext (by simp only [γ₀, slabPoint]; ring) rfl
  refine (pathEDist_le hpath).trans (le_of_eq ?_)
  have hspeed : ∀ s ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface (c s)
      (Metric.velocityOn (E := HypModel d) c univ s)) = ENNReal.ofReal (R.lam / 2 * √(-D d m ε)) := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    -- the velocity is `(λ/2, 0)`
    have hvel : (Metric.velocityOn (E := HypModel d) c univ s : HypModel d) = (R.lam / 2, 0) := by
      rw [← Metric.velocityOn_opens]
      have e1 : (fun s ↦ (c s).1) =ᶠ[𝓝 s] γ₀ := by filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr using hc r (Ioo_subset_Icc_self hr)
      have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, HypModel d) γ₀ s ((ContinuousLinearMap.toSpanSingleton ℝ (R.lam / 2)).prod 0) :=
        WarpedProduct.hasMFDerivAt_prodMk (hasDerivAt_mul_add (R.lam / 2) (R.t₀ - R.lam / 4) s).hasFDerivAt.hasMFDerivAt (hasMFDerivAt_const θ s)
      have e3 := e2.congr_of_eventuallyEq e1
      have e4 : (ContinuousLinearMap.toSpanSingleton ℝ (R.lam / 2)).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (d - 1))) =
          ContinuousLinearMap.toSpanSingleton ℝ ((R.lam / 2, 0) : HypModel d) := ContinuousLinearMap.ext_ring (Prod.ext (by simp) (by simp))
      refine Metric.velocityOn_of_hasMFDerivWithinAt uniqueDiffWithinAt_univ (e3.hasMFDerivWithinAt.congr_mfderiv e4)
    have hf1 : f (c s).1.1 = ε := hε _ (by rw [hc s hs']; exact hin s hs')
    have hder : deriv f (c s).1.1 = 0 := by
      have e0 : |(c s).1.1 - R.t₀| < R.lam / 4 := by
        have e : (γ₀ s).1 - R.t₀ = R.lam / 2 * s - R.lam / 4 := by simp only [γ₀]; ring
        rw [hc s hs', e, abs_lt]; constructor <;> nlinarith [hs.1, hs.2]
      have e : f =ᶠ[𝓝 (c s).1.1] fun _ ↦ ε := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun t : ℝ ↦ |t - R.t₀|) continuous_const).mem_nhds e0] with t ht using hε t (le_of_lt ht)
      rw [e.deriv_eq, deriv_const]
    refine congrArg ENNReal.ofReal ((congrArg (((intMetric d m).restrict R.region).inducedSpeed (F := HypModel d) hf.surface (c s)) hvel).trans ?_)
    rw [hf.inducedSpeed_surface, hf1, hder]
    simp only [map_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by linarith), mul_comm]
  rw [arcLength, MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hspeed]
  simp

end IsProfile

/-! ### The infinite spacelike diameter -/

/-- **`diam(Σ_n) ≥ (λ/2) √(2m n^{d-2} - 1)`** (`:1910–1913`), for every `n ≥ 1/r₁` and a hypersurface `Σ_n` as printed. -/
theorem exists_isProfile_le_hypersurfaceDiam {n : ℕ} (hn : 1 / R.r₁ ≤ n) : ∃ (f : ℝ → ℝ) (hf : R.IsProfile f),
    ENNReal.ofReal (R.lam / 2 * √(2 * m * (n : ℝ) ^ (d - 2) - 1)) ≤ ((intMetric d m).restrict R.region).hypersurfaceDiam (HypModel d) hf.surface := by
  have hr := R.r₁_pos
  have hn0 : (0 : ℝ) < n := (one_div_pos.2 hr).trans_le hn
  obtain ⟨f, hf, h1, -⟩ := R.exists_isProfile (ε := 1 / (n : ℝ)) (one_div_pos.2 hn0) (by rwa [one_div_le hn0 hr])
  obtain ⟨θ⟩ : Nonempty (Sph d) := inferInstance
  have h2 := hf.pathEDist_eq h1 θ
  have h3 : -D d m (1 / (n : ℝ)) = 2 * m * (n : ℝ) ^ (d - 2) - 1 := by rw [D, one_div, inv_pow, div_inv_eq_mul]; ring
  rw [h3] at h2
  exact ⟨f, hf, h2 ▸ pathEDist_le_pathDiam (mem_univ _) (mem_univ _)⟩

/-- The lengths `L(γ_n)` tend to `∞`, since `d ≥ 3` (`:1910`). -/
theorem tendsto_length : Tendsto (fun n : ℕ ↦ R.lam / 2 * √(2 * m * (n : ℝ) ^ (d - 2) - 1)) atTop atTop := by
  have hm0 := hm.out
  have hl := R.lam_pos
  refine Tendsto.const_mul_atTop (by linarith) (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _ ?_))
  exact Tendsto.const_mul_atTop (by linarith) ((tendsto_pow_atTop sub_two_ne_zero).comp tendsto_natCast_atTop_atTop)

/-- **Step 2 of the proof of Theorem 4.11** (`:1864`): **`diam_s(N) = ∞`**. -/
theorem spacelikeDiam_region : ((intTime d m).restrict R.region).spacelikeDiam = ⊤ := by
  refine top_le_iff.1 (le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp R.tendsto_length) ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / R.r₁)] with n hn
  obtain ⟨f, hf, h1⟩ := R.exists_isProfile_le_hypersurfaceDiam hn
  exact h1.trans hf.isCauchyHypersurface_surface.hypersurfaceDiam_le_spacelikeDiam

/-- **The same over the Cauchy surfaces of ETT** (OQ-114): the diameters of the smooth embedded hypersurfaces of `N` that are Cauchy surfaces of ETT have no finite bound. -/
theorem spacelikeDiam_eq_top_of_isCauchySurface {K : ENNReal} (hK : ∀ (Sig : Type) [TopologicalSpace Sig] [ChartedSpace (HypModel d) Sig] (ι : Sig → R.region),
    IsEmbeddedHypersurface (Model d) (HypModel d) ι → ((intTime d m).restrict R.region).causality.IsCauchySurface (range ι) →
      ((intMetric d m).restrict R.region).hypersurfaceDiam (HypModel d) ι ≤ K) : K = ⊤ := by
  refine top_le_iff.1 (le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp R.tendsto_length) ?_)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / R.r₁)] with n hn
  obtain ⟨f, hf, h1⟩ := R.exists_isProfile_le_hypersurfaceDiam hn
  exact h1.trans (hK _ _ hf.isEmbeddedHypersurface_surface (by rw [hf.range_surface]; exact hf.isCauchySurface_region))

end StepData

/-! ### The choice of the parameters -/

/-- **(BlockContained)** (`:1867–1871`): if `y ≪ x = (t₀, r₀, ω₀)`, there are `λ, κ > 0` with `[t₀ - λ, t₀ + λ] × ]0, r₀] × B_κ(ω₀) ⊆ I⁺(y)`. The balls of the sphere are for its distance, the angle. -/
theorem int_exists_block {y x : Interior d m} (h : (intTime d m).causality.lt ⊤ y x) : ∃ lam > 0, ∃ κ > 0, ∀ z : Interior d m,
    |z.1.1.1 - x.1.1.1| ≤ lam → z.1.1.2 ≤ x.1.1.2 → angle (x.2 : EuclideanSpace ℝ (Fin d)) z.2 < κ → (intTime d m).causality.lt ⊤ y z := by
  let P : ℝ × Sph d → Interior d m := fun q ↦ (⟨(q.1, x.1.1.2), x.1.2⟩, q.2)
  have hP : Continuous P := by fun_prop
  have h1 : P ⁻¹' {z | (intTime d m).causality.lt ⊤ y z} ∈ 𝓝 ((x.1.1.1, x.2) : ℝ × Sph d) :=
    (((intTime d m).causality.isOpen_lt_right ⊤ y).preimage hP).mem_nhds h
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨κ, hκ, hκV⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨δ / 2, by linarith, κ, hκ, fun z hz1 hz2 hz3 ↦ ?_⟩
  have h2 : (intTime d m).causality.lt ⊤ y (P (z.1.1.1, z.2)) := hUV ⟨hδU (by rw [Metric.mem_ball, Real.dist_eq]; linarith), hκV (by
    rw [Metric.mem_ball, Subtype.dist_eq, dist_comm, dist_eq_norm]
    exact (norm_sub_le_angle (norm_eq_of_mem_sphere x.2) (norm_eq_of_mem_sphere z.2)).trans_lt hz3)⟩
  rcases hz2.eq_or_lt with h3 | h3
  · have : P (z.1.1.1, z.2) = z := Prod.ext (Subtype.ext (Prod.ext rfl h3.symm)) rfl
    rwa [this] at h2
  · exact (intTime d m).causality.lt_trans h2 ((int_lt_radial_iff z.2 x.1.2 z.1.2).2 h3)

/-- **The parameters exist** (`:1872`): for every `t₀`, `λ > 0` and `0 < r₀ < r₊` there is `r₁` with `0 < r₁ < r₀` and `0 > r^*_int(r₁) > -λ/2`. -/
theorem exists_stepData (t₀ : ℝ) {lam r₀ : ℝ} (hl : 0 < lam) (h₀ : 0 < r₀) (h₀' : r₀ < rPlus d m) :
    ∃ R : StepData d m, R.t₀ = t₀ ∧ R.lam = lam ∧ R.r₀ = r₀ := by
  have h1 : ContinuousWithinAt (rStarInt d m) (Ico 0 (rPlus d m)) 0 := continuousOn_rStarInt 0 ⟨le_rfl, rPlus_pos⟩
  have h2 : Tendsto (rStarInt d m) (𝓝[>] 0) (𝓝 0) := by
    have := h1.tendsto
    rw [rStarInt_zero] at this
    refine this.mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT (rPlus_pos (d := d) (m := m))] with r hr using ⟨hr.1.le, hr.2⟩
  have h3 := (h2.eventually (lt_mem_nhds (show -(lam / 2) < 0 by linarith))).and (Ioo_mem_nhdsGT h₀)
  obtain ⟨r₁, h4, h5⟩ := h3.exists
  exact ⟨⟨t₀, lam, r₀, r₁, hl, h5.1, h5.2, h₀', h4⟩, rfl, rfl, rfl⟩

/-- **Sbierski 1507.00601, proof of Theorem 4.11, Step 2** (`:1864–1921`): for `y ≪ x` in `M_int`, `x = (t₀, r₀, ω₀)`, there are `λ, κ > 0` and `r₁` such that the set `N` with
these parameters is a connected open subset of `M_int`, globally hyperbolic both in the sense of Definition 2.12 and in ETT's, with `diam_s(N) = ∞`, and the part of `N` over the
ball `B_κ(ω₀)` of the sphere lies in `I⁺(y)`. In the paper `y = γ(-μ)` and `x = γ(-μ/2)`. -/
theorem sbierski_theorem_4_11_step_2 {y x : Interior d m} (h : (intTime d m).causality.lt ⊤ y x) :
    ∃ R : StepData d m, R.t₀ = x.1.1.1 ∧ R.r₀ = x.1.1.2 ∧ ConnectedSpace R.region ∧ ((intTime d m).restrict R.region).HasCauchyHypersurface ∧
      ((intTime d m).restrict R.region).causality.GloballyHyperbolic ∧ ((intTime d m).restrict R.region).spacelikeDiam = ⊤ ∧
      ∃ κ > 0, ∀ z ∈ R.region, angle (x.2 : EuclideanSpace ℝ (Fin d)) z.2 < κ → (intTime d m).causality.lt ⊤ y z := by
  obtain ⟨lam, hl, κ, hκ, hb⟩ := int_exists_block h
  obtain ⟨R, h1, h2, h3⟩ := exists_stepData x.1.1.1 hl x.1.2.1 x.1.2.2
  refine ⟨R, h1, h3, inferInstance, R.hasCauchyHypersurface_region, R.globallyHyperbolic_region, R.spacelikeDiam_region, κ, hκ, fun z hz hzκ ↦ ?_⟩
  obtain ⟨h4, h5⟩ := R.abs_lt_of_mem_region hz
  exact hb z (by rw [← h1, ← h2]; exact h4.le) (by rw [← h3]; exact h5.le) hzκ

/-- **Instance**, `d = 3`, `m = 1/2`, `r₊ = 1`: with `t₀ = 0`, `λ = 1`, `r₀ = 1/2` there is an `N`, connected, globally hyperbolic, with `diam_s(N) = ∞`. -/
theorem step_2_instance_four : haveI : Fact (3 ≤ 3) := ⟨le_rfl⟩; haveI : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
    ∃ R : StepData 3 (1 / 2), R.t₀ = 0 ∧ R.lam = 1 ∧ R.r₀ = 1 / 2 ∧ ((intTime 3 (1 / 2)).restrict R.region).spacelikeDiam = ⊤ := by
  haveI : Fact (3 ≤ 3) := ⟨le_rfl⟩
  haveI : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
  obtain ⟨R, h1, h2, h3⟩ := exists_stepData (d := 3) (m := 1 / 2) 0 one_pos (r₀ := 1 / 2) (by norm_num) (by rw [rPlus_three]; norm_num)
  exact ⟨R, h1, h2, h3, R.spacelikeDiam_region⟩

end Schwarzschild

end Lorentz
