import Lorentz.NoUGHD.Coil

/-!
# ERS, Conjecture 4.81 in every dimension: the developments, and no UGHD

Programme target T-loc-quasilinear-no-ughd (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1053`, `:1077–1082`.

`V` is a normed space with an isomorphism `L : V ≃ ℂ × X`, `E` an inner product space with an isometry `θ : E ≃ ℝ × X` (`WithLp 2`); `X` is an inner product
space, of any finite dimension, also 0. The equation is that of `Lorentz.NoUGHD.Coil`.

* `coilMap L θ`: the map `(t, (x, y)) ↦ (exp ((π/6) ((2t + x) + i (2x + t))), y)` of `ℝ × E` in `V`; injective on `{a < t < b}`, `b ≤ a + 4`; conformal from
  Minkowski space to the metric of the solution (`field_coilU_coilD`). `coilMap_turn`: `(t + 4, x - 8, y)` and `(t, x, y)` have the same image.
* `coilData L θ O`, `O` open in `E`: the data of the angle on `S`, the image of `{0} × O`. **`coilData_isGHD`: the angle on the image of `depSlab O a b` is a
  GHD of them**, `a < 0 < b ≤ a + 4`.
* **`coilData_exists_ne`, `coilData_not_isUniqueGHD`: no GHD is a UGHD**, if `O` contains a point and the ball of radius 4 about the point one turn further
  in. So `O` can be bounded.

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
  {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (L : V ≃L[ℝ] ℂ × X) (θ : E ≃ₗᵢ[ℝ] WithLp 2 (ℝ × X))

/-! ### The map -/

/-- `(t, (x, y)) ↦ ((t, x), y)`. -/
def coilSplit : (ℝ × E) ≃L[ℝ] (ℝ × ℝ) × X :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (θ.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ X))).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ X).symm

theorem coilSplit_fst (p : ℝ × E) : (coilSplit θ p).1 = (p.1, (θ p.2).fst) := rfl

theorem coilSplit_snd (p : ℝ × E) : (coilSplit θ p).2 = (θ p.2).snd := rfl

theorem minkowskiForm_coilSplit (v w : ℝ × E) : minkowskiForm E v w =
    minkowskiForm ℝ (coilSplit θ v).1 (coilSplit θ w).1 + inner ℝ (coilSplit θ v).2 (coilSplit θ w).2 := by
  rw [minkowskiForm_apply, minkowskiForm_apply, ← θ.inner_map_map, WithLp.prod_inner_apply]
  exact (add_assoc _ _ _).symm

/-- **The map** `(t, (x, y)) ↦ (exp (spiralLog (t, x)), y)`. -/
def coilMap (p : ℝ × E) : V := L.symm (spiralMap (coilSplit θ p).1, (coilSplit θ p).2)

theorem coilP_coilMap (p : ℝ × E) : coilP L (coilMap L θ p) = spiralMap (coilSplit θ p).1 := by
  rw [coilP_apply, coilMap, L.apply_symm_apply]

theorem coilY_coilMap (p : ℝ × E) : (L (coilMap L θ p)).2 = (coilSplit θ p).2 := by rw [coilMap, L.apply_symm_apply]

theorem contDiff_coilMap : ContDiff ℝ ∞ (coilMap L θ) :=
  L.symm.contDiff.comp ((contDiff_spiralMap.comp (contDiff_fst.comp (coilSplit θ).contDiff)).prodMk (contDiff_snd.comp (coilSplit θ).contDiff))

/-- The derivative of `coilMap`. -/
def coilD (p : ℝ × E) : (ℝ × E) ≃L[ℝ] V :=
  ((coilSplit θ).trans ((spiralLogL.trans (LinearEquiv.toContinuousLinearEquiv
    ((LinearEquiv.smulOfNeZero ℂ ℂ (spiralMap (coilSplit θ p).1) (Complex.exp_ne_zero _)).restrictScalars ℝ))).prodCongr
      (ContinuousLinearEquiv.refl ℝ X))).trans L.symm

theorem coilD_apply (p v : ℝ × E) :
    coilD L θ p v = L.symm (spiralMap (coilSplit θ p).1 * spiralLog (coilSplit θ v).1, (coilSplit θ v).2) := rfl

theorem hasFDerivAt_coilMap (p : ℝ × E) : HasFDerivAt (coilMap L θ) (coilD L θ p : (ℝ × E) →L[ℝ] V) p := by
  have h0 := (coilSplit θ).hasFDerivAt (x := p)
  have h1 := (hasFDerivAt_spiralMap (coilSplit θ p).1).comp p (hasFDerivAt_fst.comp p h0)
  have h2 := h1.prodMk (hasFDerivAt_snd.comp p h0)
  exact (L.symm.hasFDerivAt.comp p h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

theorem map_nhds_coilMap [CompleteSpace E] (p : ℝ × E) : map (coilMap L θ) (𝓝 p) = 𝓝 (coilMap L θ p) :=
  ((contDiff_coilMap L θ).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_coilMap L θ p) (by simp)).map_nhds_eq_of_equiv

include L θ in
theorem finrank_coil [FiniteDimensional ℝ E] : finrank ℝ E + 1 = finrank ℝ V := by
  rw [← (coilD L θ 0).toLinearEquiv.finrank_eq, finrank_prod, finrank_self, add_comm]

theorem injOn_coilMap {a b : ℝ} (h : b ≤ a + 4) : InjOn (coilMap L θ) (band E a b) := fun p hp q hq hpq ↦ by
  have h1 := congrArg L hpq
  rw [coilMap, coilMap, L.apply_symm_apply, L.apply_symm_apply] at h1
  have h2 := injOn_spiralMap h (x₁ := (coilSplit θ p).1) hp (x₂ := (coilSplit θ q).1) hq (congrArg Prod.fst h1)
  exact (coilSplit θ).injective (Prod.ext h2 ((Prod.ext_iff.1 h1).2 :))

/-- The vector of `E` of coordinates `x = 8`, `y = 0`. -/
def coilTurn : E := θ.symm (WithLp.toLp 2 (8, 0))

/-- One turn further in, after the time 4. -/
theorem coilMap_turn (t : ℝ) (y : E) : coilMap L θ (t + 4, y - coilTurn θ) = coilMap L θ (t, y) := by
  have e1 : (coilSplit θ (t + 4, y - coilTurn θ)).1 = (t + 4, (θ y).fst - 8) := by
    rw [coilSplit_fst]; simp [coilTurn]
  have e2 : (coilSplit θ (t + 4, y - coilTurn θ)).2 = (θ y).snd := by
    rw [coilSplit_snd]; simp [coilTurn]
  rw [coilMap, coilMap, e1, e2, spiralMap_turn]
  rfl

theorem coilLog_turn_im (t : ℝ) (y : E) : (spiralLog (coilSplit θ (t + 4, y - coilTurn θ)).1).im =
    (spiralLog (coilSplit θ (t, y)).1).im - 2 * Real.pi := by
  have e1 : (coilSplit θ (t + 4, y - coilTurn θ)).1 = (t + 4, (θ y).fst - 8) := by
    rw [coilSplit_fst]; simp [coilTurn]
  rw [e1, spiralLog_turn_im]
  rfl

theorem coilTime_field (p : ℝ × E) : L.symm (coilP L (coilMap L θ p) * spiralLog (1, 0), 0) = coilD L θ p (1, 0) := by
  have e : coilSplit θ (1, 0) = ((1, 0), 0) := Prod.ext (by rw [coilSplit_fst]; simp) (by rw [coilSplit_snd]; simp)
  rw [coilD_apply, coilP_coilMap, e]

/-! ### The developments -/

section Development

variable [FiniteDimensional ℝ E] (O : Opens E) (a b : ℝ)

/-- The image of the slab. -/
def coilDom : Opens V := ⟨coilMap L θ '' depSlab O a b, isOpen_iff_mem_nhds.2 (by
  haveI := FiniteDimensional.complete ℝ E
  rintro _ ⟨p, hp, rfl⟩
  rw [← map_nhds_coilMap]
  exact image_mem_map ((depSlab O a b).isOpen.mem_nhds hp))⟩

/-- The conformal factor `3 (π/6)² e^u`. -/
def coilFactor (p : ℝ × E) : ℝ := 3 * (Real.pi / 6) ^ 2 * Real.exp (spiralLog (coilSplit θ p).1).im

omit [FiniteDimensional ℝ E] in
theorem coilFactor_pos (p : ℝ × E) : 0 < coilFactor θ p := by unfold coilFactor; positivity

omit [FiniteDimensional ℝ E] in
theorem continuous_coilFactor : Continuous (coilFactor θ) := by
  have h : Continuous fun p : ℝ × E ↦ (spiralLogL (coilSplit θ p).1).im :=
    Complex.continuous_im.comp (spiralLogL.continuous.comp (continuous_fst.comp (coilSplit θ).continuous))
  exact continuous_const.mul (Real.continuous_exp.comp h)

variable {O a b} (h : b ≤ a + 4)

include h in
theorem coilU_coilMap {p : ℝ × E} (hp : p ∈ depSlab O a b) : coilU L a b (coilMap L θ p) = (spiralLog (coilSplit θ p).1).im :=
  coilU_apply L h (q := (coilSplit θ p).1) hp.1 (coilP_coilMap L θ p)

include h in
theorem field_coilU_coilD (hb4 : b ≤ 4) {p : ℝ × E} (hp : p ∈ depSlab O a b) (v w : ℝ × E) :
    field (coilG L) (coilU L a b) (coilMap L θ p) (coilD L θ p v) (coilD L θ p w) = coilFactor θ p * minkowskiForm E v w := by
  have e : ∀ v, coilP L (coilD L θ p v) = spiralMap (coilSplit θ p).1 * spiralLog (coilSplit θ v).1 := fun v ↦ by
    rw [coilP_apply, coilD_apply, L.apply_symm_apply]
  rw [field_coilU L h (q := (coilSplit θ p).1) hp.1 (coilP_coilMap L θ p) hb4 (e v) (e w), minkowskiForm_coilSplit θ v w, coilD_apply, coilD_apply,
    L.apply_symm_apply, L.apply_symm_apply]
  rfl

variable [FiniteDimensional ℝ V]

include h in
theorem coilU_isSolution : IsSolution (coilG L) (fun _ _ ↦ 0) (coilDom L θ O a b) (coilU L a b) := by
  refine ⟨?_, fun _ _ ↦ coilG_isLorentzForm L _ _, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (coilU_contDiffAt L h (q := (coilSplit θ p).1) hp.1 (coilP_coilMap L θ p)).contDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    exact coilU_equation L h (q := (coilSplit θ p).1) hp.1 (coilP_coilMap L θ p)

include h in
theorem coil_isHyperbolicOn : IsHyperbolicOn (coilG L) (coilU L a b) (coilDom L θ O a b) :=
  (coilU_isSolution L θ h).isHyperbolicOn (contDiff_coilG L).continuous

/-- The time orientation of the domain by the image of `∂_t`. -/
def coilTime (hb4 : b ≤ 4) : TimeOrientation (metric (coil_isHyperbolicOn L θ (O := O) h)) :=
  TimeOrientation.ofFieldOn (fun z ↦ L.symm (coilP L z * spiralLog (1, 0), 0)) (by fun_prop) fun ⟨z, hz⟩ ↦ by
    obtain ⟨p, hp, rfl⟩ := hz
    change field (coilG L) (coilU L a b) (coilMap L θ p) _ _ < 0
    rw [coilTime_field, field_coilU_coilD L θ h hb4 hp]
    exact mul_neg_of_pos_of_neg (coilFactor_pos θ p) (by simp)

/-- The map of the slab onto the domain. -/
def coilIso (O : Opens E) (a b : ℝ) (p : depSlab O a b) : coilDom L θ O a b := ⟨coilMap L θ p, p, p.2, rfl⟩

omit [FiniteDimensional ℝ V] in
theorem contMDiff_coilIso : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) ∞ (coilIso L θ O a b) := fun q ↦ contMDiffAt_opens_val_comp_iff.1
  (contMDiffAt_subtype_iff.2 ((contDiff_coilMap L θ).contMDiff.contMDiffAt (x := q.1)))

omit [FiniteDimensional ℝ V] in
theorem mfderiv_coilIso (p : depSlab O a b) (v : ℝ × E) :
    (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) (coilIso L θ O a b) p v : V) = coilD L θ p v := by
  refine (mfderiv_opens_val_comp ((contMDiff_coilIso L θ).mdifferentiable (by simp) p) v).symm.trans ?_
  refine (mfderiv_comp_opens_val (W := depSlab O a b) (f := coilMap L θ)
    ((contDiff_coilMap L θ).contMDiff.mdifferentiable (by simp) p.1) v).trans ?_
  rw [mfderiv_eq_fderiv, (hasFDerivAt_coilMap L θ p.1).fderiv]
  rfl

theorem coilIso_isMorOn (hb4 : b ≤ 4) :
    (confTime (coilFactor_pos θ) (continuous_coilFactor θ) (depSlab O a b)).IsMorOn (coilTime L θ h hb4) ∞ ⊤ (coilIso L θ O a b) := by
  refine ⟨⟨(contMDiff_coilIso L θ).contMDiffOn, fun p _ v w ↦ ?_⟩, fun p _ ↦ ?_⟩
  · change field (coilG L) (coilU L a b) (coilMap L θ p) (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) (coilIso L θ O a b) p v : V)
      (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) (coilIso L θ O a b) p w : V) = coilFactor θ p * minkowskiForm E v w
    rw [mfderiv_coilIso, mfderiv_coilIso]
    exact field_coilU_coilD L θ h hb4 p.2 v w
  · change field (coilG L) (coilU L a b) (coilMap L θ p) (L.symm (coilP L (coilMap L θ p) * spiralLog (1, 0), 0))
      (mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, V) (coilIso L θ O a b) p ((1, 0) : ℝ × E) : V) < 0
    rw [mfderiv_coilIso, coilTime_field, field_coilU_coilD L θ h hb4 p.2]
    exact mul_neg_of_pos_of_neg (coilFactor_pos θ p) (by simp)

/-- **The domain is globally hyperbolic, and the image of `{0} × O` is a Cauchy surface of it.** -/
theorem coilTime_facts (hb4 : b ≤ 4) (ha : a < 0) (hb : 0 < b) : (coilTime L θ (O := O) h hb4).causality.GloballyHyperbolic ∧
    (coilTime L θ (O := O) h hb4).causality.IsCauchySurface (Subtype.val ⁻¹' range fun y : O ↦ coilMap L θ (0, (y : E))) := by
  have hE := (coilIso_isMorOn L θ (O := O) h hb4).isEMorphismOn (by rw [finrank_prod, finrank_self, add_comm, finrank_coil L θ]) (by simp)
  have hinj : InjOn (coilIso L θ O a b) (⊤ : Opens (depSlab O a b)) := fun p _ q _ hpq ↦
    Subtype.ext (injOn_coilMap L θ h p.2.1 q.2.1 (congrArg Subtype.val hpq))
  have hU : ((⊤ : Opens (coilDom L θ O a b)) : Set (coilDom L θ O a b)) = coilIso L θ O a b '' (⊤ : Opens (depSlab O a b)) := by
    refine Eq.symm (eq_univ_of_forall ?_)
    rintro ⟨_, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, trivial, rfl⟩
  obtain ⟨h1, h2⟩ := confTime_depSlab (coilFactor_pos θ) (continuous_coilFactor θ) (O := O) ha hb
  refine ⟨Causal.Causality.globallyHyperbolicOn_top.1 (hE.globallyHyperbolicOn_image hinj hU
    ((coilTime L θ h hb4).causality_absolutelyMinimalOn ⊤) (Causal.Causality.globallyHyperbolicOn_top.2 h1)), ?_⟩
  have hS : Subtype.val ⁻¹' (range fun y : O ↦ coilMap L θ (0, (y : E))) =
      coilIso L θ O a b '' (Subtype.val ⁻¹' {z : ℝ × E | z.1 = 0 ∧ z.2 ∈ O}) := by
    ext z
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨(0, y), zero_mem_depSlab ha hb y.2⟩, ⟨rfl, y.2⟩, Subtype.ext hy⟩
    · rintro ⟨⟨⟨t, y⟩, hp⟩, ⟨ht, hy⟩, rfl⟩
      have ht : t = 0 := ht
      subst ht
      exact ⟨⟨y, hy⟩, rfl⟩
  rw [hS]
  exact (hE.isCauchySurfaceOn_image_iff hinj le_rfl hU (subset_univ _)).1 h2

/-! ### The data -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem coil_isEmbedding : IsEmbedding fun y : E ↦ coilMap L θ (0, y) := by
  have hc : Continuous fun y : E ↦ coilMap L θ (0, y) := (contDiff_coilMap L θ).continuous.comp (by fun_prop)
  let f : E → {z : V // coilP L z ≠ 0} := fun y ↦ ⟨coilMap L θ (0, y), by rw [coilP_coilMap]; exact Complex.exp_ne_zero _⟩
  have hf : IsEmbedding f := by
    refine IsEmbedding.of_leftInverse (f := fun z : {z : V // coilP L z ≠ 0} ↦
      θ.symm (WithLp.toLp 2 (Real.log ‖coilP L z.1‖ * (6 / Real.pi), (L z.1).2))) (fun y ↦ ?_) ?_ (hc.subtype_mk _)
    · have h1 : Real.log ‖coilP L (coilMap L θ (0, y))‖ * (6 / Real.pi) = (θ y).fst := by
        have := Real.pi_ne_zero
        rw [coilP_coilMap, coilSplit_fst]
        simp only [spiralMap, Complex.norm_exp, Real.log_exp, spiralLog]
        field_simp
        ring
      simp only [f]
      rw [h1, coilY_coilMap, coilSplit_snd]
      exact θ.symm_apply_apply y
    · refine θ.symm.continuous.comp ((WithLp.prod_continuous_toLp 2 ℝ X).comp (Continuous.prodMk ?_ ?_))
      · exact ((continuous_norm.comp ((coilP L).continuous.comp continuous_subtype_val)).log fun z ↦ norm_ne_zero_iff.2 z.2).mul continuous_const
      · exact continuous_snd.comp (L.continuous.comp continuous_subtype_val)
  exact IsEmbedding.subtypeVal.comp hf

/-- **The data on the image of `{0} × O`**: the angle and its differential. -/
def coilData (O : Opens E) : WaveData (coilG L) E O :=
  WaveData.ofSolution (coilU_isSolution L θ (O := O) (a := -1) (b := 3) (by norm_num)) (ι := fun y : O ↦ coilMap L θ (0, (y : E)))
    ((coil_isEmbedding L θ).comp IsEmbedding.subtypeVal)
    ((((contDiff_coilMap L θ).comp (contDiff_const.prodMk contDiff_id)).contMDiff (n := ∞)).comp contMDiff_subtype_val)
    (finrank_coil L θ) (fun y ↦ ⟨(0, y), zero_mem_depSlab (by norm_num) (by norm_num) y.2, rfl⟩) fun y v hv ↦ by
      have hd : HasFDerivAt (fun y : E ↦ coilMap L θ (0, y)) ((coilD L θ (0, (y : E)) : (ℝ × E) →L[ℝ] V) ∘L ContinuousLinearMap.inr ℝ ℝ E) (y : E) :=
        (hasFDerivAt_coilMap L θ (0, (y : E))).comp (y : E) (ContinuousLinearMap.inr ℝ ℝ E).hasFDerivAt
      have e : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) (fun y : O ↦ coilMap L θ (0, (y : E))) y v : V) = coilD L θ (0, (y : E)) (0, v) := by
        refine (mfderiv_comp_opens_val (W := O) (f := fun y : E ↦ coilMap L θ (0, y)) hd.differentiableAt.mdifferentiableAt v).trans ?_
        rw [mfderiv_eq_fderiv, hd.fderiv]; rfl
      have hv0 : ∀ w : E, w ≠ 0 → 0 < minkowskiForm E (0, w) (0, w) := fun w hw ↦ by simpa using pow_pos (norm_pos_iff.2 hw) 2
      rw [e, field_coilU_coilD L θ (O := O) (by norm_num) (by norm_num) (zero_mem_depSlab (by norm_num) (by norm_num) y.2)]
      exact mul_pos (coilFactor_pos θ _) (hv0 v hv)

theorem coilData_emb (y : O) : (coilData L θ O).emb y = coilMap L θ (0, (y : E)) := rfl

theorem coilData_val (y : O) : (coilData L θ O).val y = (spiralLog (coilSplit θ (0, (y : E))).1).im :=
  coilU_coilMap L θ (O := O) (a := -1) (b := 3) (by norm_num) (zero_mem_depSlab (by norm_num) (by norm_num) y.2)

/-- **The angle on every slab is a GHD of these data.** -/
theorem coilData_isGHD (h : b ≤ a + 4) (ha : a < 0) (hb : 0 < b) :
    (coilData L θ O).IsGHD (fun _ _ ↦ 0) (coilDom L θ O a b) (coilU L a b) := by
  have hb4 : b ≤ 4 := by linarith
  have hS : (coilData L θ O).surface ⊆ coilDom L θ O a b := by rintro _ ⟨y, rfl⟩; exact ⟨(0, y), zero_mem_depSlab ha hb y.2, rfl⟩
  have hs : (coilData L θ O).Solves (fun _ _ ↦ 0) (coilDom L θ O a b) (coilU L a b) := by
    refine ⟨coilU_isSolution L θ h, fun y _ ↦ ?_⟩
    have h0 : ((0, (y : E)) : ℝ × E) ∈ depSlab O a b := zero_mem_depSlab ha hb y.2
    have h1 : ((0, (y : E)) : ℝ × E) ∈ depSlab O (-1) 3 := zero_mem_depSlab (by norm_num) (by norm_num) y.2
    have hz := coilP_coilMap L θ (0, (y : E))
    constructor
    · exact (coilU_coilMap L θ h h0).trans (coilData_val L θ y).symm
    · change fderiv ℝ (coilU L a b) (coilMap L θ (0, (y : E))) = fderiv ℝ (coilU L (-1) 3) (coilMap L θ (0, (y : E)))
      rw [(coilU_fderiv_eventuallyEq L h (q := (coilSplit θ (0, (y : E))).1) h0.1 hz).self_of_nhds,
        (coilU_fderiv_eventuallyEq L (by norm_num) (q := (coilSplit θ (0, (y : E))).1) h1.1 hz).self_of_nhds]
      beta_reduce
      rw [hz, (spiralU_fderiv_eventuallyEq h (p := (coilSplit θ (0, (y : E))).1) h0.1).self_of_nhds,
        (spiralU_fderiv_eventuallyEq (by norm_num) (p := (coilSplit θ (0, (y : E))).1) h1.1).self_of_nhds]
  obtain ⟨hG, hC⟩ := coilTime_facts L θ (O := O) h hb4 ha hb
  exact ⟨hs, hS, coil_isHyperbolicOn L θ h, coilTime L θ h hb4, hG,
    ((coilData L θ O).isTimelikeCauchyOn_iff (contDiff_coilG L) hs hS (coilTime L θ h hb4) hG).2
      ((coilTime L θ h hb4).ambientCausality_isCauchySurfaceOn_iff.2 hC)⟩

/-! ### No UGHD -/

/-- **Every GHD of these data differs from another one, at points of its domain arbitrarily near the point of `S` of parameter `y`**, if `O` contains the
ball of radius 4 about the parameter one turn further in. -/
theorem coilData_exists_ne {U : Opens V} {u : V → ℝ} (hu : (coilData L θ O).IsGHD (fun _ _ ↦ 0) U u) (y : O)
    (hy : Metric.closedBall ((y : E) - coilTurn θ) 4 ⊆ O) {N : Set V} (hN : N ∈ 𝓝 ((coilData L θ O).emb y)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, (coilData L θ O).IsGHD (fun _ _ ↦ 0) (coilDom L θ O (-δ) (4 - δ)) (coilU L (-δ) (4 - δ)) ∧
      ∃ z ∈ N, z ∈ U ⊓ coilDom L θ O (-δ) (4 - δ) ∧ u z ≠ coilU L (-δ) (4 - δ) z := by
  set x := (θ (y : E)).fst with hx
  have hlog : ∀ t : ℝ, (spiralLog (coilSplit θ (t, (y : E))).1).im = Real.pi / 6 * (2 * x + t) := fun t ↦ rfl
  have hyU : coilMap L θ (0, (y : E)) ∈ U := hu.2.1 ⟨y, rfl⟩
  have h0 : u (coilMap L θ (0, (y : E))) = Real.pi / 6 * (2 * x + 0) := (hu.1.2 y hyU).1.trans (coilData_val L θ y)
  have hc : ContinuousAt u (coilMap L θ (0, (y : E))) := hu.1.1.contDiffOn.continuousOn.continuousAt (U.isOpen.mem_nhds hyU)
  have h1 : ∀ᶠ z in 𝓝 (coilMap L θ (0, (y : E))), z ∈ N ∧ z ∈ U ∧ Real.pi / 6 * (2 * x + 0) - 1 < u z :=
    (show ∀ᶠ z in 𝓝 (coilMap L θ (0, (y : E))), z ∈ N from hN).and
      ((show ∀ᶠ z in 𝓝 (coilMap L θ (0, (y : E))), z ∈ U from U.isOpen.mem_nhds hyU).and (hc.eventually (lt_mem_nhds (by rw [h0]; linarith))))
  have hm : Tendsto (fun η : ℝ ↦ coilMap L θ (-η, (y : E))) (𝓝[>] 0) (𝓝 (coilMap L θ (0, (y : E)))) := by
    have : Continuous fun η : ℝ ↦ coilMap L θ (-η, (y : E)) := (contDiff_coilMap L θ).continuous.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, ⟨hzN, hzU, hz⟩, hη⟩ := ((hm.eventually h1).and (Ioo_mem_nhdsGT one_pos)).exists
  have e : coilMap L θ (-η + 4, (y : E) - coilTurn θ) = coilMap L θ (-η, (y : E)) := coilMap_turn L θ _ _
  have hb : ((-η + 4, (y : E) - coilTurn θ) : ℝ × E) ∈ depSlab O (-(η / 2)) (4 - η / 2) := by
    refine ⟨⟨?_, ?_⟩, (Metric.closedBall_subset_closedBall ?_).trans hy⟩
    · change -(η / 2) < -η + 4; linarith [hη.1, hη.2]
    · change -η + 4 < 4 - η / 2; linarith [hη.1]
    · change |-η + 4| ≤ 4; rw [abs_le]; constructor <;> linarith [hη.1, hη.2]
  refine ⟨η / 2, ⟨by linarith [hη.1], by linarith [hη.2]⟩, coilData_isGHD L θ (by linarith) (by linarith [hη.1]) (by linarith [hη.2]),
    coilMap L θ (-η, (y : E)), hzN, ⟨hzU, _, hb, e⟩, fun H ↦ ?_⟩
  rw [← e, coilU_coilMap L θ (by linarith) hb, e, coilLog_turn_im, hlog] at H
  have := Real.two_le_pi
  nlinarith [hη.1]

/-- **No globally hyperbolic development of these data is a UGHD**, if `O` contains a point and the ball of radius 4 about the point one turn further
in. -/
theorem coilData_not_isUniqueGHD {y : E} (hyO : y ∈ O) (hy : Metric.closedBall (y - coilTurn θ) 4 ⊆ O) (U : Opens V) (u : V → ℝ) :
    ¬ (coilData L θ O).IsUniqueGHD (fun _ _ ↦ 0) U u := fun h ↦ by
  obtain ⟨δ, -, h', z, -, hz, hne⟩ := coilData_exists_ne L θ h.1 ⟨y, hyO⟩ hy univ_mem
  exact hne (h.2 _ _ h' hz)

end Development

end Quasilinear

end Lorentz
