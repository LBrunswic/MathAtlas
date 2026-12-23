import Lorentz.C0Extension.Extension
import Lorentz.C0Extension.Cauchy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Instances: a non-time-orientable extension, and Cauchy hypersurfaces with a null piece

Target T-loc-c0-extension (`programme/roadmap.toml`; layer 3, model C0), part 3. Instances of Definitions 2.15 and 2.12 of Sbierski, arXiv
1507.00601 (`InexSchwarzschild2.tex:403–411`, `:369–377`). No label is marked in this file.

* `Metric.isCkExtension_opens`: a connected Lorentzian manifold `M` with a metric of class C^k is a C^k-extension of each connected open subset `W ≠ M` on
  which the metric is smooth, with any time orientation of `W`.
* `minkowskiSlab_isCkExtension`: Minkowski space is one of its slab `0 < t < 1`, which is C^k-extendible for every `k`.
* `kinkMetric_isCkExtension`: the plane with `-(1 + |x|) dt² + dx²` is a C⁰-extension of its half-plane `x > 0`, and not a C¹-extension.
* `twistedMetric`: on the plane without the origin, `g_p(v, v) = -Re(p̄ v²)` in complex notation. `twistedMetric_not_timeOrientable`: **it has no time
  orientation**. `twistedMetric_isCkExtension`: it is an extension of its half-plane `x > 0`, which is time-oriented by `∂_x`. So an extension of
  Definition 2.15 need not be time-orientable, and Lemma 2.17 applies to this one (`twistedMetric_exists_leaving`).
* `graph_isCauchyHypersurface`: in Minkowski space `ℝ × F`, the graph `t = f(x)` of a smooth, bounded, 1-Lipschitz `f` is a Cauchy hypersurface of
  Definition 2.12. `minkowski_slice_isCauchyHypersurface`: the slice `t = 0`; `minkowski_hasCauchyHypersurface`.
* `sbierski_def_2_12_not_ett`: in the Minkowski plane a **smooth** Cauchy hypersurface of Definition 2.12 that is not a Cauchy surface of ETT: the graph
  of `smoothStep`, which contains the null segment from `(0, 0)` to `(1, 1)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| those of Definitions 2.15 and 2.12 | ✓ all proved for the instances |

## SCOPE (disclosed)

* The metric of `kinkMetric_isCkExtension` is locally Lipschitz; no extension with a worse metric is given. The half-plane itself is not claimed to be
  C¹-inextendible; by hand, it is not, `-(1 + x) dt² + dx²` on `x > -1` being a smooth extension.
* That the half-plane has a time-orientable extension too (Remark 2.16 (2)) is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

/-! ## 1. Open subsets -/

/-- **A connected Lorentzian manifold `(M, g)` with a metric of class C^k is a C^k-extension of each of its connected open subsets `W ≠ M` on which `g` is
smooth**, for any time orientation of `W`. -/
theorem Metric.isCkExtension_opens {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [ConnectedSpace M] {g : Metric E M} (hM : IsSettingManifold E M) {k : ℕ∞} (hg : g.IsCkMetric k)
    {W : Opens M} [ConnectedSpace W] (hgW : (g.restrict W).IsCkMetric ∞) (hW : (W : Set M) ≠ univ) (τ : TimeOrientation (g.restrict W)) :
    τ.IsCkExtension g k (Subtype.val : W → M) := by
  haveI := hM.smooth
  haveI := hM.t2
  haveI := hM.secondCountable
  exact
    { setting_source := ⟨inferInstance, inferInstance, inferInstance, hM.two_le_finrank⟩
      connected_source := inferInstance
      isCkMetric_source := hgW
      setting := hM
      connected := inferInstance
      contMDiff := contMDiff_subtype_val
      isEmbedding := IsEmbedding.subtypeVal
      val_mfderiv := (g.restrict_isIsometricMap W).val_mfderiv
      range_ne_univ := by rw [Subtype.range_coe]; exact hW
      finrank_eq := rfl
      isCkMetric := hg }

/-! ## 2. The slab of Minkowski space -/

section Slab

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] in
theorem two_le_finrank_prod [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F] : 2 ≤ finrank ℝ (ℝ × F) := by
  rw [finrank_prod, finrank_self]
  have : 0 < finrank ℝ F := finrank_pos
  omega

theorem isSettingManifold_minkowski : IsSettingManifold (ℝ × F) (ℝ × F) :=
  haveI : ProperSpace F := FiniteDimensional.proper ℝ F
  ⟨inferInstance, inferInstance, inferInstance, two_le_finrank_prod F⟩

omit [FiniteDimensional ℝ F] [Nontrivial F] in
theorem connectedSpace_minkowskiSlab : ConnectedSpace (minkowskiSlab F) := by
  refine isConnected_iff_connectedSpace.1 ⟨nonempty_coe_sort.1 (inferInstanceAs (Nonempty (minkowskiSlab F))), ?_⟩
  have : (minkowskiSlab F : Set (ℝ × F)) = Ioo 0 1 ×ˢ univ := by ext z; simp [minkowskiSlab]
  rw [this]
  exact ((convex_Ioo 0 1).prod convex_univ).isPreconnected

/-- **Instance of Definition 2.15**: Minkowski space `ℝ × F`, `dim F ≥ 1`, is a C^k-extension of its slab `0 < t < 1`. -/
theorem minkowskiSlab_isCkExtension (k : ℕ∞) :
    ((minkowskiTime F).restrict (minkowskiSlab F)).IsCkExtension (minkowski F) k (Subtype.val : minkowskiSlab F → ℝ × F) :=
  haveI := connectedSpace_minkowskiSlab F
  Metric.isCkExtension_opens (isSettingManifold_minkowski F) (minkowski_isCkMetric F k) ((minkowski_isCkMetric F ∞).restrict _)
    (minkowskiSlab_ne_univ F) _

theorem minkowskiSlab_isCkExtendible (k : ℕ∞) : ((minkowskiTime F).restrict (minkowskiSlab F)).IsCkExtendible k :=
  ⟨{ model := ℝ × F, carrier := ℝ × F, metric := minkowski F, emb := Subtype.val, isCkExtension := minkowskiSlab_isCkExtension F k }⟩

end Slab

/-! ## 3. A C⁰-extension that is not a C¹-extension -/

section KinkExtension

/-- The half-plane `x > 0` of the plane `(t, x)`. -/
def kinkHalf : Opens (ℝ × ℝ) := ⟨{p | 0 < p.2}, isOpen_lt continuous_const continuous_snd⟩

theorem connectedSpace_kinkHalf : ConnectedSpace kinkHalf := by
  refine isConnected_iff_connectedSpace.1 ⟨⟨(0, 1), show (0 : ℝ) < 1 from one_pos⟩, ?_⟩
  exact (convex_halfSpace_gt (f := fun p : ℝ × ℝ ↦ p.2) (IsLinearMap.mk (fun _ _ ↦ rfl) fun _ _ ↦ rfl) 0).isPreconnected

/-- On the half-plane `x > 0` the metric is smooth. -/
theorem kinkMetric_restrict_isCkMetric (n : ℕ∞ω) : (kinkMetric.restrict kinkHalf).IsCkMetric n := by
  refine (kinkMetric.restrict_isCkMetric_iff kinkHalf n).2 fun x hx ↦ (contMDiffAt_formSection_model kinkField n x).2 ?_
  have h1 : ContDiff ℝ n fun p : ℝ × ℝ ↦ diagForm (1 + p.2) 1 :=
    contDiffOn_univ.1 (contDiffOn_diagForm (contDiff_const.add contDiff_snd).contDiffOn contDiffOn_const)
  refine h1.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [kinkHalf.isOpen.mem_nhds hx] with p hp
  have hp' : 0 < p.2 := hp
  simp only [kinkField, abs_of_pos hp']

/-- **An instance of Definition 2.15 for `k = 0` and not for `k = 1`**: the inclusion of the half-plane `x > 0` in the plane with the metric
`-(1 + |x|) dt² + dx²`. -/
theorem kinkMetric_isCkExtension :
    (kinkTime.restrict kinkHalf).IsCkExtension kinkMetric 0 (Subtype.val : kinkHalf → ℝ × ℝ) ∧
      ¬ (kinkTime.restrict kinkHalf).IsCkExtension kinkMetric 1 (Subtype.val : kinkHalf → ℝ × ℝ) := by
  haveI := connectedSpace_kinkHalf
  refine ⟨Metric.isCkExtension_opens (isSettingManifold_minkowski ℝ) kinkMetric.isCkMetric_zero (kinkMetric_restrict_isCkMetric ∞) (fun h ↦ ?_) _,
    fun h ↦ kinkMetric_isLocallyLipschitz_not_isCkMetric.2 h.isCkMetric⟩
  have h1 : ((0, 0) : ℝ × ℝ) ∈ (kinkHalf : Set (ℝ × ℝ)) := h ▸ mem_univ _
  exact lt_irrefl (0 : ℝ) h1

end KinkExtension

/-! ## 4. An extension that is not time-orientable -/

section Twisted

/-- The plane without the origin. -/
def puncturedPlaneOpens : Opens (ℝ × ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The form `g_p(v, w) = -p₁ (v₁ w₁ - v₂ w₂) - p₂ (v₁ w₂ + v₂ w₁)`, that is `-Re(p̄ v w)` in complex notation. -/
def twistedForm (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  p.1 • diagForm 1 1 - p.2 • ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (fst ℝ ℝ ℝ) (snd ℝ ℝ ℝ) +
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (snd ℝ ℝ ℝ) (fst ℝ ℝ ℝ))

theorem twistedForm_apply (p v w : ℝ × ℝ) :
    twistedForm p v w = -(p.1 * (v.1 * w.1 - v.2 * w.2)) - p.2 * (v.1 * w.2 + v.2 * w.1) := by
  simp [twistedForm]; ring

set_option maxSynthPendingDepth 3 in
theorem contDiff_twistedForm {n : ℕ∞ω} : ContDiff ℝ n twistedForm :=
  (contDiff_fst.smul contDiff_const).sub (contDiff_snd.smul contDiff_const)

/-- For `p ≠ 0` the form is Lorentzian; the square root `t` of `p`, in complex notation, is timelike. -/
theorem isLorentzForm_twistedForm {p : ℝ × ℝ} (hp : p ≠ 0) : IsLorentzForm (twistedForm p) := by
  refine ⟨fun v w ↦ by rw [twistedForm_apply, twistedForm_apply]; ring, ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨p.1, p.2⟩ : ℂ) two_pos
  have h1 : z.re ^ 2 - z.im ^ 2 = p.1 := by
    have := congrArg Complex.re hz; simp [pow_two] at this; linarith
  have h2 : 2 * z.re * z.im = p.2 := by
    have := congrArg Complex.im hz; simp [pow_two] at this; linarith
  have hR : 0 < z.re ^ 2 + z.im ^ 2 := by
    refine lt_of_le_of_ne (by positivity) fun h ↦ hp ?_
    have h3 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have h4 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    rw [h3, h4] at h1 h2
    exact Prod.ext (by simpa using h1.symm) (by simpa using h2.symm)
  refine ⟨(z.re, z.im), ?_, fun v hv hv0 ↦ ?_⟩
  · rw [twistedForm_apply, ← h1, ← h2]
    have : -((z.re ^ 2 - z.im ^ 2) * (z.re * z.re - z.im * z.im)) - 2 * z.re * z.im * (z.re * z.im + z.im * z.re) =
        -(z.re ^ 2 + z.im ^ 2) ^ 2 := by ring
    simp only
    rw [this]
    exact neg_neg_of_pos (by positivity)
  · rw [twistedForm_apply, ← h1, ← h2] at hv
    have h3 : (z.re ^ 2 + z.im ^ 2) * (z.re * v.1 + z.im * v.2) = 0 := by simp only at hv; linarith
    have h4 : z.re * v.1 + z.im * v.2 = 0 := (mul_eq_zero.1 h3).resolve_left hR.ne'
    have h5 : 0 < v.1 ^ 2 + v.2 ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun h ↦ hv0 ?_
      exact Prod.ext (by simp only [Prod.fst_zero]; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
        (by simp only [Prod.snd_zero]; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
    have h6 : twistedForm p v v = (z.re ^ 2 + z.im ^ 2) * (v.1 ^ 2 + v.2 ^ 2) - 2 * (z.re * v.1 + z.im * v.2) ^ 2 := by
      rw [twistedForm_apply, ← h1, ← h2]; ring
    rw [h6, h4]
    have := mul_pos hR h5
    linarith

/-- **The twisted metric** `-Re(p̄ v²)` on the plane without the origin: its timelike cone at `p = r e^{iθ}` has the axis `e^{iθ/2}`, and turns by half a
turn around the origin. -/
def twistedMetric : Metric (ℝ × ℝ) puncturedPlaneOpens :=
  .ofFormOn puncturedPlaneOpens twistedForm (fun _ h ↦ isLorentzForm_twistedForm h) (contDiff_twistedForm (n := 0)).continuous.continuousOn

theorem twistedMetric_isCkMetric (n : ℕ∞ω) : twistedMetric.IsCkMetric n :=
  (Metric.ofFormOn_isCkMetric_iff twistedForm _ _ n).2 contDiff_twistedForm.contDiffOn

/-- **The twisted metric has no time orientation.** -/
theorem twistedMetric_not_timeOrientable : IsEmpty (TimeOrientation twistedMetric) := by
  refine ⟨fun τ ↦ ?_⟩
  let p : ℝ → puncturedPlaneOpens := fun θ ↦ ⟨(Real.cos θ, Real.sin θ), fun h ↦ by
    have h1 : Real.cos θ = 0 := congrArg Prod.fst h
    have h2 : Real.sin θ = 0 := congrArg Prod.snd h
    have := Real.sin_sq_add_cos_sq θ
    rw [h1, h2] at this
    norm_num at this⟩
  have hp : Continuous p := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let Y : puncturedPlaneOpens → ℝ × ℝ := τ.field
  let X : ℝ → ℝ × ℝ := fun θ ↦ Y (p θ)
  have hX : Continuous X := τ.continuous_field_opens_model.comp hp
  let f : ℝ → ℝ := fun θ ↦ (X θ).1 * Real.cos (θ / 2) + (X θ).2 * Real.sin (θ / 2)
  have hf : Continuous f := by fun_prop
  have hne : ∀ θ, f θ ≠ 0 := fun θ h0 ↦ by
    have h1 : twistedForm (Real.cos θ, Real.sin θ) (X θ) (X θ) < 0 := τ.timelike (p θ)
    rw [twistedForm_apply] at h1
    have h2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      rw [← Real.cos_two_mul']; ring_nf
    have h3 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    simp only [h2, h3] at h1
    have h4 : f θ ^ 2 = 0 := by rw [h0]; ring
    simp only [f] at h4
    nlinarith [sq_nonneg ((X θ).2 * Real.cos (θ / 2) - (X θ).1 * Real.sin (θ / 2))]
  have hper : X (2 * Real.pi) = X 0 := by
    have : p (2 * Real.pi) = p 0 := Subtype.ext (by simp [p])
    exact congrArg Y this
  have h2π : f (2 * Real.pi) = -f 0 := by
    simp only [f, hper]
    rw [show 2 * Real.pi / 2 = Real.pi by ring]
    simp
  rcases lt_or_gt_of_ne (hne 0) with h | h
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨0, h.le⟩ ⟨2 * Real.pi, by rw [h2π]; linarith⟩
    exact hne θ hθ
  · obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨2 * Real.pi, by rw [h2π]; linarith⟩ ⟨0, h.le⟩
    exact hne θ hθ

/-- The half-plane `x > 0` in the plane without the origin. -/
def twistedHalf : Opens puncturedPlaneOpens := ⟨{p | 0 < p.1.1}, isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)⟩

/-- The time orientation `∂_x` of the half-plane. -/
def twistedHalfTime : TimeOrientation (twistedMetric.restrict twistedHalf) where
  field _ := ((1, 0) : ℝ × ℝ)
  continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ).tangent)).1 fun x ↦
    (contMDiffAt_field_opens (W := twistedHalf) (fun _ ↦ ((1, 0) : ℝ × ℝ)) 0 x).2
      ((contMDiffAt_field_opens_model (fun _ ↦ ((1, 0) : ℝ × ℝ)) 0 x.1).2 contMDiffAt_const)
  timelike x := by
    change twistedForm x.1.1 (1, 0) (1, 0) < 0
    rw [twistedForm_apply]
    have : 0 < x.1.1.1 := x.2
    simpa using this

theorem connectedSpace_puncturedPlane : ConnectedSpace puncturedPlaneOpens :=
  isConnected_iff_connectedSpace.1 (isConnected_compl_singleton_of_one_lt_rank (by
    rw [← Module.finrank_eq_rank, finrank_prod, finrank_self]; norm_num) 0)

theorem connectedSpace_twistedHalf : ConnectedSpace twistedHalf := by
  refine isConnected_iff_connectedSpace.1 ⟨⟨⟨(1, 0), by simp [puncturedPlaneOpens]⟩, show (0 : ℝ) < 1 from one_pos⟩, ?_⟩
  refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1 ?_
  have : Subtype.val '' (twistedHalf : Set puncturedPlaneOpens) = {p : ℝ × ℝ | 0 < p.1} := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq
    · intro hp
      exact ⟨⟨p, fun h ↦ by rw [mem_singleton_iff.1 h] at hp; exact lt_irrefl (0 : ℝ) hp⟩, hp, rfl⟩
  rw [this]
  exact (convex_halfSpace_gt (IsLinearMap.mk (fun _ _ ↦ rfl) fun _ _ ↦ rfl) 0).isPreconnected

/-- **An extension in the sense of Definition 2.15 that is not time-orientable**: the plane without the origin, with the twisted metric, is a
C^k-extension of its half-plane `x > 0`, time-oriented by `∂_x`. -/
theorem twistedMetric_isCkExtension (k : ℕ∞) :
    twistedHalfTime.IsCkExtension twistedMetric k (Subtype.val : twistedHalf → puncturedPlaneOpens) ∧
      IsEmpty (TimeOrientation twistedMetric) := by
  haveI := connectedSpace_puncturedPlane
  haveI := connectedSpace_twistedHalf
  refine ⟨Metric.isCkExtension_opens ⟨inferInstance, inferInstance, inferInstance, ?_⟩ (twistedMetric_isCkMetric k)
    ((twistedMetric_isCkMetric ∞).restrict _) (fun h ↦ ?_) _,
    twistedMetric_not_timeOrientable⟩
  · rw [finrank_prod, finrank_self]
  · have h1 : (⟨(-1, 0), by simp [puncturedPlaneOpens]⟩ : puncturedPlaneOpens) ∈ (twistedHalf : Set puncturedPlaneOpens) := h ▸ mem_univ _
    have h2 : (0 : ℝ) < -1 := h1
    linarith

/-- **Lemma 2.17 on this extension.** -/
theorem twistedMetric_exists_leaving : ∃ γ : ℝ → puncturedPlaneOpens, twistedMetric.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) γ ∧
    (∀ s ∈ Ico (0 : ℝ) 1, 0 < (γ s).1.1) ∧ (γ 1).1.1 ≤ 0 := by
  obtain ⟨γ, h1, h2, h3⟩ := (twistedMetric_isCkExtension 0).1.exists_timelikeCurve_leaving
  rw [Subtype.range_coe] at h2 h3
  exact ⟨γ, h1, fun s hs ↦ h2 (mem_image_of_mem γ hs), not_lt.1 h3⟩

end Twisted

/-! ## 5. Cauchy hypersurfaces of Minkowski space -/

section Graph

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
theorem range_graph (f : F → ℝ) : range (fun x ↦ (f x, x)) = {z : ℝ × F | z.1 = f z.2} := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    simp only at h1 h2
    rw [← h1, ← h2]; rfl
  · intro h; exact ⟨x, Prod.ext (Eq.symm h) rfl⟩

/-- The graph of a smooth function is a smooth embedded hypersurface. -/
theorem isEmbeddedHypersurface_graph {f : F → ℝ} (hf : ContDiff ℝ ∞ f) : IsEmbeddedHypersurface (ℝ × F) F fun x ↦ (f x, x) where
  smooth := inferInstance
  contMDiff := (hf.prodMk contDiff_id).contMDiff
  isEmbedding := .of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (hf.continuous.prodMk continuous_id)
  mfderiv_injective x := by
    have h : HasFDerivAt (fun x ↦ (f x, x)) ((fderiv ℝ f x).prod (.id ℝ F)) x :=
      ((hf.differentiable (by simp) x).hasFDerivAt).prodMk (hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv, h.fderiv]
    exact fun v w hvw ↦ congrArg Prod.snd hvw
  finrank_add_one := by rw [finrank_prod, finrank_self, add_comm]

/-- **The graph `t = f(x)` of a bounded 1-Lipschitz function** meets every inextendible timelike curve of Minkowski space in exactly one point. -/
theorem isTimelikeCauchyOn_graph {f : F → ℝ} (hf : LipschitzWith 1 f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) {n : ℕ∞ω} (hn : n ≠ 0) :
    (minkowskiTime F).IsTimelikeCauchyOn n ⊤ (range fun x ↦ (f x, x)) := by
  have key : ∀ {f : F → ℝ}, LipschitzWith 1 f → (∀ x, |f x| ≤ B) → ∀ {I : Set ℝ} {c : ℝ → ℝ × F},
      (minkowskiTime F).IsInextendibleTimelike n ⊤ I c → ∃ t ∈ I, f (c t).2 ≤ (c t).1 := by
    intro f hf hB I c hc
    by_contra hcon
    push Not at hcon
    have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun s hs t ht h ↦ by
      rcases h.eq_or_lt with rfl | h
      · simp
      · exact (minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)).le
    obtain ⟨y, -, hend⟩ := exists_isFutureEnd_of_bddAbove hc.nonempty hle (B := B)
      fun t ht ↦ (hcon t ht).le.trans ((le_abs_self _).trans (hB _))
    exact hc.not_isFutureEnd y trivial hend
  rw [range_graph]
  intro I c hc
  have hinc : ∀ s ∈ I, ∀ t ∈ I, s < t → (c s).1 - f (c s).2 < (c t).1 - f (c t).2 := fun s hs t ht h ↦ by
    have h1 := minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)
    have h2 := hf.dist_le_mul (c t).2 (c s).2
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at h2
    linarith [(abs_le.1 h2).2]
  obtain ⟨t₂, ht₂, h2⟩ := key hf hB hc
  -- the time-reversed curve and the function `-f`
  obtain ⟨t₁, ht₁, h1⟩ : ∃ t ∈ I, (c t).1 ≤ f (c t).2 := by
    by_contra hcon
    push Not at hcon
    have hle : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 := fun s hs t ht h ↦ by
      rcases h.eq_or_lt with rfl | h
      · simp
      · exact (minkowskiTime_norm_lt_of_lt (hc.lt_of_lt hn hc.mapsTo hs ht h)).le
    obtain ⟨y, -, hend⟩ := exists_isFutureEnd_of_bddAbove (I := -I) (B := B)
      (c := fun t ↦ (-(c (-t)).1, (c (-t)).2)) hc.nonempty.neg
      (fun s hs t ht hst ↦ by
        have h1 := hle (-t) ht (-s) hs (by linarith)
        rw [norm_sub_rev] at h1
        change ‖(c (-t)).2 - (c (-s)).2‖ ≤ -(c (-t)).1 - -(c (-s)).1
        linarith) (fun t ht ↦ by
        have h1 := hcon (-t) ht
        have h2 := (abs_le.1 (hB (c (-t)).2)).1
        change -(c (-t)).1 ≤ B
        linarith)
    refine hc.not_isPastEnd (-y.1, y.2) trivial ?_
    rw [← isFutureEnd_neg]
    intro O hO
    have hcont : Continuous fun z : ℝ × F ↦ (-z.1, z.2) := by fun_prop
    obtain ⟨t, ht, h1⟩ := hend _ (hcont.continuousAt.preimage_mem_nhds hO)
    exact ⟨t, ht, fun s hs hts ↦ by simpa using h1 s hs hts⟩
  have hcf : ContinuousOn (fun t ↦ (c t).1 - f (c t).2) I := (continuous_fst.comp_continuousOn (hc.continuousOn hn)).sub
    ((hf.continuous.comp continuous_snd).comp_continuousOn (hc.continuousOn hn))
  obtain ⟨t, ht, ht0⟩ := hc.ordConnected.isPreconnected.intermediate_value ht₁ ht₂ hcf ⟨sub_nonpos.2 h1, sub_nonneg.2 h2⟩
  refine ⟨c t, ⟨mem_image_of_mem c ht, sub_eq_zero.1 ht0⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  have hs0 : (c s).1 - f (c s).2 = 0 := sub_eq_zero.2 hs0
  have ht0 : (c t).1 - f (c t).2 = 0 := ht0
  rcases lt_trichotomy s t with h | h | h
  · have := hinc s hs t ht h; linarith
  · rw [h]
  · have := hinc t ht s hs h; linarith

variable [Nontrivial F]

/-- **The graph `t = f(x)` of a smooth, bounded, 1-Lipschitz function is a Cauchy hypersurface of Minkowski space** `ℝ × F`, `dim F ≥ 1`, in the sense of
Definition 2.12. It may have null tangent vectors. -/
theorem graph_isCauchyHypersurface {f : F → ℝ} (hf : ContDiff ℝ ∞ f) (hf1 : LipschitzWith 1 f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    (minkowskiTime F).IsCauchyHypersurface F fun x ↦ (f x, x) :=
  (TimeOrientation.isCauchyHypersurface_iff (two_le_finrank_prod F)).2
    ⟨isEmbeddedHypersurface_graph hf, isTimelikeCauchyOn_graph hf1 hB (by simp)⟩

variable (F) in
/-- **Instance of Definition 2.12 (1)**: the slice `t = 0` is a Cauchy hypersurface of Minkowski space. -/
theorem minkowski_slice_isCauchyHypersurface : (minkowskiTime F).IsCauchyHypersurface F fun x : F ↦ ((0 : ℝ), x) :=
  graph_isCauchyHypersurface (f := fun _ ↦ 0) contDiff_const (LipschitzWith.const' 0) (B := 0) (by simp)

variable (F) in
/-- **Instance of Definition 2.12 (2)**: Minkowski space has a Cauchy hypersurface. -/
theorem minkowski_hasCauchyHypersurface : (minkowskiTime F).HasCauchyHypersurface :=
  ⟨F, _, _, F, _, _, _, minkowski_slice_isCauchyHypersurface F⟩

end Graph

/-! ## 6. A smooth Cauchy hypersurface with a null piece -/

section Null

/-- A smooth function equal to 1 on `[-1, 1]` and to 0 outside `(-2, 2)`, with values in `[0, 1]`. -/
def plateau : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The primitive of `plateau`: smooth, bounded, with slope in `[0, 1]`, equal to `x` on `[-1, 1]`. -/
def smoothStep (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, plateau s

theorem hasDerivAt_smoothStep (x : ℝ) : HasDerivAt smoothStep (plateau x) x :=
  plateau.continuous.integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem contDiff_smoothStep : ContDiff ℝ ∞ smoothStep := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x ↦ (hasDerivAt_smoothStep x).differentiableAt, ?_⟩
  rw [show deriv smoothStep = plateau from funext fun x ↦ (hasDerivAt_smoothStep x).deriv]
  exact plateau.contDiff

theorem lipschitzWith_smoothStep : LipschitzWith 1 smoothStep :=
  lipschitzWith_of_nnnorm_deriv_le (fun x ↦ (hasDerivAt_smoothStep x).differentiableAt) fun x ↦ by
    rw [(hasDerivAt_smoothStep x).deriv, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg plateau.nonneg]
    exact plateau.le_one

theorem abs_smoothStep_le (x : ℝ) : |smoothStep x| ≤ ∫ s, ‖plateau s‖ := by
  have hi : MeasureTheory.Integrable (fun s ↦ ‖plateau s‖) :=
    (plateau.continuous.integrable_of_hasCompactSupport plateau.hasCompactSupport).norm
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := plateau)).trans ?_
  exact MeasureTheory.setIntegral_le_integral hi (Eventually.of_forall fun _ ↦ norm_nonneg _)

theorem smoothStep_zero : smoothStep 0 = 0 := by simp [smoothStep]

theorem smoothStep_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : smoothStep x = x := by
  have h : ∀ s ∈ uIcc 0 x, plateau s = 1 := fun s hs ↦ by
    rw [uIcc_of_le hx.1] at hs
    refine plateau.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_of_nonneg hs.1]
    exact hs.2.trans hx.2
  unfold smoothStep
  rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) h]
  simp

/-- **Definition 2.12 is not ETT's notion, for a smooth hypersurface**: in the Minkowski plane the graph `t = smoothStep(x)` is a Cauchy hypersurface in the
sense of Definition 2.12. It contains the null segment from `(0, 0)` to `(1, 1)`, so it is not a Cauchy surface of ETT, which every inextensible causal curve
meets exactly once. The plane is globally hyperbolic in ETT's sense. -/
theorem sbierski_def_2_12_not_ett :
    (minkowskiTime ℝ).IsCauchyHypersurface ℝ (fun x ↦ (smoothStep x, x)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, (x, x) ∈ range fun x ↦ (smoothStep x, x)) ∧
      ¬ (minkowskiTime ℝ).causality.IsCauchySurface (range fun x ↦ (smoothStep x, x)) ∧
      (minkowskiTime ℝ).causality.GloballyHyperbolic := by
  have hseg : ∀ x ∈ Icc (0 : ℝ) 1, (x, x) ∈ range fun x ↦ (smoothStep x, x) := fun x hx ↦
    ⟨x, Prod.ext (smoothStep_of_mem hx) rfl⟩
  refine ⟨graph_isCauchyHypersurface contDiff_smoothStep lipschitzWith_smoothStep abs_smoothStep_le, hseg, fun h ↦ ?_,
    minkowskiTime_globallyHyperbolic⟩
  have h1 := TimeOrientation.isAcausal_of_isCauchySurface h (0, 0) (hseg 0 (by simp)) (1, 1) (hseg 1 (by simp))
    (minkowskiTime_le_iff.2 (by simp))
  simpa using congrArg Prod.fst h1

end Null

end Lorentz
