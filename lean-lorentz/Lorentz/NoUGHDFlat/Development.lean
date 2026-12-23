import Lorentz.NoUGHDFlat.Equation
import Lorentz.NoUGHDFlat.Product

/-!
# Data on a flat hypersurface: the developments, and no UGHD

Programme target T-loc-quasilinear-no-ughd-flat (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1088`.

The equation is that of `Lorentz.NoUGHDFlat.Equation`, on `V ≃ ℂ × X`. `θ : K ≃ ℝ × X` is a parametrisation of the hypersurface `S = {Im z = 0} = {y = 0} × X`.

* `flatLineData L θ`: the data on `S`, at the point `(x, w)`: `u = 0`, `du = x / (1 + x²) dy`. `flatLineData_surface`: `S` is the whole of `{Im z = 0}`, a closed hyperplane.
* `flatLineTime_facts`: `(lineDom × X, g(u))` is globally hyperbolic with Cauchy surface `S`. It is the product of the plane example, `Lorentz.Quasilinear.lineTime_facts`, with
  `X`; the general lemma is in `Lorentz.NoUGHDFlat.Product`. The product is not mapped conformally to
  Minkowski space, as it is in `Lorentz.NoUGHD.Dimension`; only its plane factor is, in `lineTime_facts`.
* **`flatLineData_isGHD`: for every `δ` in `]0, π/2[`, `flatLineU δ` on `lineDom × X` is a GHD of the data.**
* **`flatLineData_exists_ne`: every GHD of the data differs from one of these**, at points above `S` as near as one likes to `(-sinh s, w)`, for every `s > π/2` and every `w`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Type v} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  (L : V ≃L[ℝ] ℂ × X)

/-! ### The spacetime `lineDom × X` -/

section Spacetime

variable [FiniteDimensional ℝ V] {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2)

/-- The field that orients `lineDom`. -/
def lineField (δ : ℝ) (z : ℂ) : ℂ := Complex.cosh (lineInv δ z) * lineLog (1, 0)

/-- The time orientation of `lineDom × X` by that of `lineDom`. -/
def flatLineTime : TimeOrientation (metric (flatLine_isHyperbolicOn L h0 h1)) :=
  TimeOrientation.ofFieldOn (fun v ↦ L.symm (lineField δ (coilP L v), 0))
    (fun v hv ↦ by
      have h2 : ContinuousAt (lineField δ) (coilP L v) :=
        (Complex.continuous_cosh.continuousAt.comp (hasDerivAt_lineInv h0 h1 hv).continuousAt).mul continuousAt_const
      exact (L.symm.continuous.continuousAt.comp ((h2.comp (coilP L).continuous.continuousAt).prodMk continuousAt_const)).continuousWithinAt)
    fun ⟨v, hv⟩ ↦ by
      change flatLineG L (flatLineU L δ v) 0 (L.symm (lineField δ (coilP L v), 0)) (L.symm (lineField δ (coilP L v), 0)) < 0
      rw [flatLineG_apply, coilP_symm, coilY_symm, inner_zero_left, add_zero]
      exact (lineTime h0 h1).timelike ⟨coilP L v, hv⟩

/-- The projection on `lineDom`. -/
def flatLineProj (v : flatLineDom L h0 h1) : lineDom h0 h1 := ⟨coilP L v, v.2⟩

omit [FiniteDimensional ℝ V] in
theorem contMDiff_flatLineProj : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) 1 (flatLineProj L h0 h1) := fun p ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 ((coilP L).contDiff.contMDiff.contMDiffAt (x := p.1)))

omit [FiniteDimensional ℝ V] in
theorem mfderiv_flatLineProj (p : flatLineDom L h0 h1) (v : V) :
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (flatLineProj L h0 h1) p v : ℂ) = coilP L v := by
  refine (mfderiv_opens_val_comp ((contMDiff_flatLineProj L h0 h1).mdifferentiable one_ne_zero p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := flatLineDom L h0 h1) (f := coilP L) (coilP L).differentiableAt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv, (coilP L).fderiv]
  rfl

omit [FiniteDimensional ℝ V] in
theorem dval_flatLine (p : flatLineDom L h0 h1) (v : V) : dval (E := V) (fun p : flatLineDom L h0 h1 ↦ coilY L p) p v = coilY L v := by
  refine (mfderiv_comp_opens_val (W := flatLineDom L h0 h1) (f := coilY L) (coilY L).differentiableAt.mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv, (coilY L).fderiv]
  rfl

/-- **The spacetime is the product of that of the plane example with `X`.** -/
theorem flatLineTime_isProductWith :
    (flatLineTime L h0 h1).IsProductWith (lineTime h0 h1) (flatLineProj L h0 h1) (fun p ↦ coilY L p) := by
  refine ⟨?_, contMDiff_flatLineProj L h0 h1, fun p ↦ contMDiffAt_subtype_iff.2 ((coilY L).contDiff.contMDiff.contMDiffAt (x := p.1)),
    fun p v w ↦ ?_, fun p ↦ ?_, fun p ↦ ?_⟩
  · let e : flatLineDom L h0 h1 ≃ₜ lineDom h0 h1 × X :=
      { toFun := fun p ↦ (flatLineProj L h0 h1 p, coilY L p)
        invFun := fun q ↦ ⟨L.symm (q.1.1, q.2), by rw [mem_flatLineDom, coilP_symm]; exact q.1.2⟩
        left_inv := fun p ↦ Subtype.ext (coil_ext L (by rw [coilP_symm]; rfl) (by rw [coilY_symm]))
        right_inv := fun q ↦ Prod.ext (Subtype.ext (coilP_symm L _ _)) (coilY_symm L _ _)
        continuous_toFun := (contMDiff_flatLineProj L h0 h1).continuous.prodMk ((coilY L).continuous.comp continuous_subtype_val)
        continuous_invFun := by fun_prop }
    exact e.isHomeomorph
  · rw [dval_flatLine, dval_flatLine]
    change flatLineG L (flatLineU L δ p) 0 v w = lineG (lineU δ (coilP L p)) 0 (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (flatLineProj L h0 h1) p v : ℂ)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (flatLineProj L h0 h1) p w : ℂ) + _
    rw [mfderiv_flatLineProj, mfderiv_flatLineProj]
    rfl
  · exact (dval_flatLine L h0 h1 p _).trans (coilY_symm L _ _)
  · change lineG (lineU δ (coilP L p)) 0 (lineField δ (coilP L p)) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℂ) (flatLineProj L h0 h1) p
      (L.symm (lineField δ (coilP L p), 0) : V) : ℂ) < 0
    rw [mfderiv_flatLineProj, coilP_symm]
    exact (lineTime h0 h1).timelike (flatLineProj L h0 h1 p)

/-- **The domain is globally hyperbolic, and `{Im z = 0}` is a Cauchy surface of it**, for the continuous causal curves and for the timelike curves, piecewise smooth. -/
theorem flatLineTime_facts : (flatLineTime L h0 h1).causality.GloballyHyperbolic ∧
    (flatLineTime L h0 h1).causality.IsCauchySurface (Subtype.val ⁻¹' {v : V | (coilP L v).im = 0}) ∧
      (flatLineTime L h0 h1).IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' {v : V | (coilP L v).im = 0}) := by
  haveI : FiniteDimensional ℝ (ℂ × X) := L.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ X := .of_surjective (LinearMap.snd ℝ ℂ X) LinearMap.snd_surjective
  haveI := FiniteDimensional.proper ℝ V
  have h := flatLineTime_isProductWith L h0 h1
  obtain ⟨hG, hS⟩ := lineTime_facts h0 h1
  have hg : (metric (flatLine_isHyperbolicOn L h0 h1)).IsCkMetric 2 :=
    (metric_isCkMetric _ (contDiff_flatLineG L) ((flatLineU_contDiffOn L h0 h1).of_le (by rfl)) : Metric.IsCkMetric _ ∞).of_le (by norm_cast)
  have e : flatLineProj L h0 h1 ⁻¹' (Subtype.val ⁻¹' range fun x : ℝ ↦ (x : ℂ)) = Subtype.val ⁻¹' {v : V | (coilP L v).im = 0} := by
    ext p
    exact ⟨fun ⟨x, hx⟩ ↦ (congrArg Complex.im hx).symm.trans (Complex.ofReal_im x), fun hp ↦ ⟨(coilP L p).re, Complex.ext rfl (Eq.symm hp)⟩⟩
  rw [← e]
  exact ⟨h.globallyHyperbolic hg hG, h.isCauchySurface hg hG hS, h.isTimelikeCauchyOn hg hG hS (by simp)⟩

end Spacetime

/-! ### The data -/

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] (θ : K ≃L[ℝ] ℝ × X)

/-- The parametrisation `(x, w) ↦ (x + 0 i, w)` of `S`, as a linear map. -/
def flatLineEmb : K →L[ℝ] V :=
  (L.symm : ℂ × X →L[ℝ] V) ∘L (Complex.ofRealCLM.prodMap (.id ℝ X)) ∘L (θ : K →L[ℝ] ℝ × X)

theorem flatLineEmb_apply (k : K) : flatLineEmb L θ k = L.symm (((θ k).1 : ℂ), (θ k).2) := rfl

theorem coilP_flatLineEmb (k : K) : coilP L (flatLineEmb L θ k) = ((θ k).1 : ℂ) := coilP_symm L _ _

theorem coilY_flatLineEmb (k : K) : coilY L (flatLineEmb L θ k) = (θ k).2 := coilY_symm L _ _

theorem flatLineEmb_isEmbedding : IsEmbedding (flatLineEmb L θ) := by
  refine IsEmbedding.of_leftInverse (f := fun v ↦ θ.symm ((coilP L v).re, coilY L v)) (fun k ↦ ?_) ?_ (flatLineEmb L θ).continuous
  · change θ.symm ((coilP L (flatLineEmb L θ k)).re, coilY L (flatLineEmb L θ k)) = k
    rw [coilP_flatLineEmb, coilY_flatLineEmb, Complex.ofReal_re]
    exact θ.symm_apply_apply k
  · exact θ.symm.continuous.comp ((Complex.continuous_re.comp (coilP L).continuous).prodMk (coilY L).continuous)

variable [FiniteDimensional ℝ V]

/-- **The data on `S = {Im z = 0}`**: at the point `(x, w)`, `u = 0` and `du = x / (1 + x²) dy`, `y = Im z`. -/
def flatLineData : WaveData (flatLineG L) K K where
  emb := flatLineEmb L θ
  val _ := 0
  form k := ((θ k).1 / (1 + (θ k).1 ^ 2)) • (Complex.imCLM ∘L coilP L)
  isEmbedding := flatLineEmb_isEmbedding L θ
  contMDiff_emb := (flatLineEmb L θ).contDiff.contMDiff
  contMDiff_val := contMDiff_const
  contMDiff_form := by
    have h : ContDiff ℝ ∞ fun x : ℝ ↦ x / (1 + x ^ 2) :=
      contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) fun x ↦ by positivity
    exact ((h.comp (contDiff_fst.comp θ.contDiff)).smul (contDiff_const (c := Complex.imCLM ∘L coilP L))).contMDiff
  finrank_add_one := by
    haveI : FiniteDimensional ℝ (ℂ × X) := L.toLinearEquiv.finiteDimensional
    haveI : FiniteDimensional ℝ X := .of_surjective (LinearMap.snd ℝ ℂ X) LinearMap.snd_surjective
    rw [θ.toLinearEquiv.finrank_eq, L.toLinearEquiv.finrank_eq, finrank_prod, finrank_prod, finrank_self, Complex.finrank_real_complex]; ring
  compatible k v := by
    rw [mfderiv_const, mfderiv_eq_fderiv, (flatLineEmb L θ).fderiv]
    change (0 : ℝ) = (θ k).1 / (1 + (θ k).1 ^ 2) * (coilP L (flatLineEmb L θ v)).im
    rw [coilP_flatLineEmb]; simp
  lorentz _ := flatLineG_isLorentzForm L _ _
  spacelike k v hv := by
    rw [mfderiv_eq_fderiv, (flatLineEmb L θ).fderiv]
    change 0 < flatLineG L 0 _ (flatLineEmb L θ v) (flatLineEmb L θ v)
    rw [flatLineG_apply, coilP_flatLineEmb, coilY_flatLineEmb, lineG_apply]
    have e : (Complex.exp (-(2 * ((0 : ℝ) : ℂ) * Complex.I)) * ((θ v).1 : ℂ) * ((θ v).1 : ℂ)).re = (θ v).1 * (θ v).1 := by simp
    rw [e]
    by_cases h : (θ v).1 = 0
    · have h2 : (θ v).2 ≠ 0 := fun h2 ↦ hv (θ.injective ((Prod.ext h h2 : θ v = 0).trans (map_zero θ).symm))
      rw [h, zero_mul, zero_add]; exact real_inner_self_pos.2 h2
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h) real_inner_self_nonneg

/-- **`S` is the whole hyperplane `{Im z = 0}`.** -/
theorem flatLineData_surface : (flatLineData L θ).surface = {v : V | (coilP L v).im = 0} := by
  ext v
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hv ↦ ⟨θ.symm ((coilP L v).re, coilY L v), ?_⟩⟩
  · rw [← hk]; exact (congrArg Complex.im (coilP_flatLineEmb L θ k)).trans (Complex.ofReal_im _)
  · refine coil_ext L ((coilP_flatLineEmb L θ _).trans ?_) ((coilY_flatLineEmb L θ _).trans ?_)
    · rw [θ.apply_symm_apply]; exact Complex.ext rfl (Eq.symm hv)
    · rw [θ.apply_symm_apply]

theorem flatLineData_surface_isClosed : IsClosed (flatLineData L θ).surface := by
  rw [flatLineData_surface]; exact isClosed_eq (Complex.continuous_im.comp (coilP L).continuous) continuous_const

/-! ### The developments -/

/-- **For every `δ`, `0 < δ < π/2`, the function `flatLineU δ` on `lineDom × X` is a GHD of these data.** -/
theorem flatLineData_isGHD {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi / 2) :
    (flatLineData L θ).IsGHD (flatLineF L) (flatLineDom L h0 h1) (flatLineU L δ) := by
  have hmem : ∀ k, flatLineEmb L θ k ∈ flatLineDom L h0 h1 := fun k ↦ by
    rw [mem_flatLineDom, coilP_flatLineEmb]; exact ofReal_mem_lineDom h0 h1 _
  have hline := (lineData_isGHD h0 h1).1.2
  have hs : (flatLineData L θ).Solves (flatLineF L) (flatLineDom L h0 h1) (flatLineU L δ) := by
    refine ⟨flatLineU_isSolution L h0 h1, fun k _ ↦ ?_⟩
    obtain ⟨h2, h3⟩ := hline (θ k).1 (ofReal_mem_lineDom h0 h1 _)
    have h2 : lineU δ ((θ k).1 : ℂ) = 0 := h2
    have h3 : fderiv ℝ (lineU δ) ((θ k).1 : ℂ) = ((θ k).1 / (1 + (θ k).1 ^ 2)) • Complex.imCLM := h3
    constructor
    · change lineU δ (coilP L (flatLineEmb L θ k)) = 0
      rw [coilP_flatLineEmb, h2]
    · change fderiv ℝ (flatLineU L δ) (flatLineEmb L θ k) = ((θ k).1 / (1 + (θ k).1 ^ 2)) • (Complex.imCLM ∘L coilP L)
      rw [(hasFDerivAt_flatLineU L h0 h1 (hmem k)).fderiv, coilP_flatLineEmb, h3]
      rfl
  obtain ⟨hG, -, hC⟩ := flatLineTime_facts L h0 h1
  refine ⟨hs, by rintro _ ⟨k, rfl⟩; exact hmem k, flatLine_isHyperbolicOn L h0 h1, flatLineTime L h0 h1, hG, ?_⟩
  rw [flatLineData_surface]
  exact hC

/-- **Every GHD of these data differs from one of the GHDs `flatLineU δ`, at points of its domain above `S` and arbitrarily near `(-sinh s, w)`, for every `s > π/2` and every
`w`.** -/
theorem flatLineData_exists_ne {U : Opens V} {u : V → ℝ} (hu : (flatLineData L θ).IsGHD (flatLineF L) U u) {s : ℝ} (hs : Real.pi / 2 < s) (w : X) {N : Set V}
    (hN : N ∈ 𝓝 (L.symm (((-Real.sinh s : ℝ) : ℂ), w))) :
    ∃ (δ : ℝ) (h0 : 0 < δ) (h1 : δ < Real.pi / 2), (flatLineData L θ).IsGHD (flatLineF L) (flatLineDom L h0 h1) (flatLineU L δ) ∧
      ∃ v ∈ N, 0 < (coilP L v).im ∧ v ∈ U ⊓ flatLineDom L h0 h1 ∧ u v < 1 ∧ 1 < flatLineU L δ v := by
  have hpi := Real.pi_gt_three
  set v₀ : V := L.symm (((-Real.sinh s : ℝ) : ℂ), w) with hv₀
  have he : flatLineEmb L θ (θ.symm (-Real.sinh s, w)) = v₀ := by rw [flatLineEmb_apply, θ.apply_symm_apply]
  have hxU : v₀ ∈ U := hu.2.1 ⟨_, he⟩
  have hv : u v₀ = 0 := by rw [← he] at hxU ⊢; exact (hu.1.2 _ hxU).1
  have hc : ContinuousAt u v₀ := hu.1.1.contDiffOn.continuousOn.continuousAt (U.isOpen.mem_nhds hxU)
  have a1 : ∀ᶠ z in 𝓝 v₀, z ∈ N ∧ z ∈ U ∧ u z < 1 :=
    Filter.Eventually.and hN (Filter.Eventually.and (U.isOpen.mem_nhds hxU) (hc.eventually (gt_mem_nhds (by rw [hv]; exact one_pos))))
  have hm : Tendsto (fun η : ℝ ↦ L.symm (lineMap (Real.pi - η, s), w)) (𝓝[>] 0) (𝓝 v₀) := by
    have : Continuous fun η : ℝ ↦ L.symm (lineMap (Real.pi - η, s), w) :=
      L.symm.continuous.comp ((contDiff_lineMap.continuous.comp (by fun_prop)).prodMk continuous_const)
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [lineMap_pi_sub, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h
  obtain ⟨η, ⟨hzN, hzU, hz⟩, hη⟩ := ((hm.eventually a1).and (Ioo_mem_nhdsGT one_pos)).exists
  have h0 : 0 < η / 2 := by linarith [hη.1]
  have h1 : η / 2 < Real.pi / 2 := by linarith [hη.2]
  have hs0 : 0 < s := by linarith
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2])
  have hcos : 0 < Real.cos η := Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1], by linarith [hη.2]⟩
  have hb : ((Real.pi - η, s) : ℝ × ℝ) ∈ lineBand (η / 2) := by
    refine ⟨by change -(Real.pi / 2) < Real.pi - η; linarith [hη.2], ?_⟩
    change Real.pi - η < lineHeight (η / 2) s
    rw [lineHeight_of_le h1 (by linarith)]; linarith [hη.1]
  refine ⟨η / 2, h0, h1, flatLineData_isGHD L θ h0 h1, _, hzN, ?_, ⟨hzU, ?_⟩, hz, ?_⟩
  · rw [coilP_symm, lineMap_pi_sub]; exact mul_pos (Real.cosh_pos _) hsin
  · change coilP L _ ∈ lineDom h0 h1
    rw [coilP_symm]; exact ⟨_, hb, rfl⟩
  · rw [flatLineU, coilP_symm, lineU_map h0 h1 hb, cosh_lineLog]
    have h2 : ¬ (Complex.arg ⟨Real.cosh s * Real.cos (Real.pi - η), Real.sinh s * Real.sin (Real.pi - η)⟩ < Real.pi / 2) := by
      have e1 : Real.cosh s * Real.cos (Real.pi - η) < 0 := by
        rw [Real.cos_pi_sub, mul_neg]; exact neg_neg_of_pos (mul_pos (Real.cosh_pos _) hcos)
      have e2 : 0 < Real.sinh s * Real.sin (Real.pi - η) := by
        rw [Real.sin_pi_sub]; exact mul_pos (Real.sinh_pos_iff.2 hs0) hsin
      rw [Complex.arg_lt_pi_div_two_iff]
      rintro (h | h | h)
      · exact absurd h (not_lt.2 e1.le)
      · exact absurd h (not_lt.2 e2.le)
      · exact e2.ne' (congrArg Complex.im h)
    linarith [not_lt.1 h2]

end Quasilinear

end Lorentz
