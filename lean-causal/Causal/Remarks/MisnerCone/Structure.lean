import Causal.Remarks.MisnerCone.Thesis

/-!
# The flat structure of the glued polytope

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

* `IsGluedStructure`: the singular `(Isom(𝔼), 𝔼)`-structure of `P/∼` (these.tex:4480–4499): it
  reads the interior of `P` as itself, crosses the face by `γ`, and is regular exactly off `Δ`.
* `Presents.isGluedStructure`: the structure of the Misner cone is that one; `Presents.unique`:
  there is only one.
* `thesis_misner`: the spacetime of the thesis, every sentence of the counter-example.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Complex
open scoped Real Pointwise

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg nullToMink
  nullToMinkHomeomorph sector angle)

/-! ### The flat structure of a gluing -/

/-- **The singular `(Isom(𝔼), 𝔼)`-structure of the glued polytope** (these.tex:4480–4499, the
developing map `ψ'` of a gluing): the structure `S` on `P/∼`
* reads the interior of the polytope as itself: near an interior point, a chart of `S` composed
  with the projection is an isometry;
* crosses the face by `γ`: near a point `q ∈ Π ∖ Δ` a chart of `S` is an isometry `a` on the side
  of `Π` and `a γ⁻¹` on the side of `γΠ`;
* is regular exactly off the edge `Δ`. -/
structure IsGluedStructure (F D : Set (Minkowski 2)) (γ : Flat.isom 2)
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) (Glued F γ)] : Prop where
  interior : ∀ p : polytope F γ, (p : Minkowski 2) ∈ interior (polytope F γ) →
    ∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Glued F γ), Quot.mk _ p ∈ e.source →
      ∃ a : Flat.isom 2, ∀ᶠ q : polytope F γ in 𝓝 p, e (Quot.mk _ q) = a • (q : Minkowski 2)
  faces : ∀ p q : polytope F γ, glueRel F γ p q → (q : Minkowski 2) ∉ D →
    ∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Glued F γ), Quot.mk _ q ∈ e.source →
      ∃ a : Flat.isom 2, (∀ᶠ q' : polytope F γ in 𝓝 q, e (Quot.mk _ q') = a • (q' : Minkowski 2)) ∧
        ∀ᶠ p' : polytope F γ in 𝓝 p, e (Quot.mk _ p') = a • γ⁻¹ • (p' : Minkowski 2)
  reg : ∀ p : polytope F γ, Quot.mk _ p ∈ Reg (Flat.isom 2) (Minkowski 2) (Glued F γ) ↔
    (p : Minkowski 2) ∉ D

section Charts

variable {β : ℝ} [Fact (0 < β)] {R R₀ : ℝ × ℝ × ℝ}

theorem one_ne : ((0 : ℝ), (1 : ℂ)).2 ≠ 0 := one_ne_zero
theorem neg_one_ne : ((0 : ℝ), (-1 : ℂ)).2 ≠ 0 := neg_ne_zero.2 one_ne_zero

theorem chart_of_mem_Img {y : ℝ × ℂ} (hy : y.2 ≠ 0) (hR : R ∈ Img β y) :
    unlift β R ∈ (sectorChart β y hy).source ∧
      sectorChart β y hy (unlift β R) = nullToMink R := by
  have h1 := locLift_unlift hy hR
  refine ⟨?_, congrArg nullToMink h1⟩
  have hrad : 0 < rad (unlift β R) := by
    rw [rad_unlift]; exact Real.sqrt_pos.2 (mul_pos hR.1.1 hR.1.2)
  -- the angle read from `y` is the angle of `R`, so its distance to `arg y` is less than `π`
  have h2 := congrArg (fun S : ℝ × ℝ × ℝ => Real.log (S.1 / S.2.1) / (2 * rate β)) h1
  have hk := rate_ne_zero β
  have h3 : Real.log ((locLift β y (unlift β R)).1 / (locLift β y (unlift β R)).2.1) /
      (2 * rate β) = angle y (unlift β R) := by
    show Real.log (rad (unlift β R) * Real.exp (rate β * angle y (unlift β R)) /
      (rad (unlift β R) * Real.exp (-(rate β * angle y (unlift β R))))) / (2 * rate β) = _
    rw [mul_div_mul_left _ _ hrad.ne', ← Real.exp_sub, Real.log_exp]
    field_simp; ring
  rw [h3] at h2
  have h4 := hR.2
  rw [← h2, angle, add_sub_cancel_left] at h4
  show (unlift β R).2 / y.2 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff_arg]
  exact ⟨fun h => by rw [h, abs_of_pos Real.pi_pos] at h4; exact h4.false,
    div_ne_zero (norm_pos_iff.1 hrad) hy⟩

theorem interior_mem_Img (hR : R ∈ interior (wedge β)) : R ∈ Img β ((0 : ℝ), (-1 : ℂ)) := by
  have hw := interior_subset hR
  rw [interior_wedge] at hR
  obtain ⟨h1, h2⟩ := hR
  have hb : 0 < R.2.1 := by
    rcases (wedge_nonneg hw).1.eq_or_lt with h | h
    · rw [← h, mul_zero] at h2; rw [← h] at h1; linarith
    · exact h
  have ha : 0 < R.1 := hb.trans h1
  have hr := rate_pos (β := β)
  have h2π := rate_mul_two_pi β
  refine ⟨⟨ha, hb⟩, ?_⟩
  rw [Complex.arg_neg_one, abs_lt]
  have hl0 : 0 < Real.log (R.1 / R.2.1) := Real.log_pos ((one_lt_div hb).2 h1)
  have hl1 : Real.log (R.1 / R.2.1) < 2 * β := by
    rw [← Real.log_exp (2 * β)]
    exact Real.log_lt_log (by positivity) ((div_lt_iff₀ hb).2 h2)
  have h3 : 0 < Real.log (R.1 / R.2.1) / (2 * rate β) := by positivity
  have h4 : Real.log (R.1 / R.2.1) / (2 * rate β) < 2 * π := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> linarith

omit [Fact (0 < β)] in
/-- Near a regular point of the face, the chart at angle `0` is the identity of the wedge. -/
theorem face_mem_Img (hR : R₀ ∈ face) (h0 : 0 < R₀.2.1) : R₀ ∈ Img β ((0 : ℝ), (1 : ℂ)) := by
  refine ⟨⟨hR.1 ▸ h0, h0⟩, ?_⟩
  rw [hR.1, div_self h0.ne', Real.log_one, zero_div, Complex.arg_one, sub_zero, abs_zero]
  exact Real.pi_pos

omit [Fact (0 < β)] in
theorem isOpen_Img (y : ℝ × ℂ) : IsOpen (Img β y) := by
  have := isOpen_image_aux (β := β) y (V := univ) isOpen_univ
  simpa using this

theorem continuous_nullBoost (s : ℝ) : Continuous (nullBoost s) := by
  unfold nullBoost; fun_prop

/-- Turning once around the line does not change the point. -/
theorem unlift_nullBoost_neg (hR : R ∈ Img β ((0 : ℝ), (1 : ℂ))) :
    unlift β (nullBoost β R) = unlift β R := by
  have hadm : Adm R := Or.inl hR.1
  have h1 : lift β (unlift β R) (wAngle β R) = R := lift_unlift hadm
  have hp : Polar (unlift β R) (wAngle β R) := polar_wAngle R
  have hp' : Polar (unlift β R) (wAngle β R + 2 * π) := by
    have := hp.add_int 1; simpa using this
  have h2 : nullBoost β R = lift β (unlift β R) (wAngle β R + 2 * π) := by
    conv_lhs => rw [← h1]
    simp only [lift, nullBoost]
    have h3 := rate_mul_two_pi β
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp only; rw [mul_add, h3, Real.exp_add]; ring
    · simp only; rw [mul_add, h3, neg_add, Real.exp_add]; ring
  rw [h2, unlift_lift hp']

end Charts

section Existence

attribute [local instance] singularGX

variable {β : ℝ} [Fact (0 < β)] {N : Type} [TopologicalSpace N]

/-- The structure of the Misner cone, carried by a homeomorphism. -/
theorem exists_pullback (φ : N ≃ₜ MisnerCone β) :
    ∃ S : SingularGXStructure (Flat.isom 2) (Minkowski 2) N,
      letI := S
      IsAEMorphismOf (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) N)
        (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) φ := by
  haveI : LocallyConnectedSpace N := φ.isOpenEmbedding.locallyConnectedSpace
  have hB := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)
  have h := aePullback_spec_of_isAELocalHomeomorph hB.1 φ.continuous
    ⟨φ ⁻¹' support (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)),
      support (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)),
      hB.1.2.preimage_of_isLocalHomeomorph φ.isLocalHomeomorph, hB.1.2, subset_rfl,
      fun _ h => h, φ.isLocalHomeomorph.isLocalHomeomorphOn⟩
  exact ⟨⟨_, h.1⟩, h.2⟩

/-- A homeomorphism which is an a.e. morphism is an a.e. isomorphism chart. -/
theorem isAEChart_of_homeomorph [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]
    (φ : N ≃ₜ MisnerCone β)
    (hφ : IsAEMorphismOf (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) N)
      (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) φ) :
    IsAEChart (Flat.isom 2) (Minkowski 2) φ.toOpenPartialHomeomorph := by
  haveI : LocallyConnectedSpace N := φ.isOpenEmbedding.locallyConnectedSpace
  have hA := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) N
  have hB := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)
  have hpre := (hφ.preimage_support_eq hA hB φ.isLocalHomeomorph).1
  have hφ' := hφ.symm_of_homeomorph hA hB
  have hpre' := (hφ'.preimage_support_eq hB hA φ.symm.isLocalHomeomorph).1
  constructor
  · have h := isRegularOn_regLocusOf (G := Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) N)
      (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) φ
    rw [hφ.regLocusOf_eq hA.1 hB.1, hpre, inter_self] at h
    simpa [Reg] using h
  · have h := isRegularOn_regLocusOf (G := Flat.isom 2)
      (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β))
      (aeAtlas (Flat.isom 2) (Minkowski 2) N) φ.symm
    rw [hφ'.regLocusOf_eq hB.1 hA.1, hpre', inter_self] at h
    simpa [Reg] using h

end Existence

section Glued

attribute [local instance] singularGX

variable {F D : Set (Minkowski 2)} {γ g : Flat.isom 2} {β : ℝ} [Fact (0 < β)]

theorem frame_one (R : ℝ × ℝ × ℝ) : frame g 1 R = g • nullToMink R := by
  rw [frame_apply, Units.val_one, one_smul]

/-- **The structure of the Misner cone, carried to the glued polytope, is the flat structure of the
gluing.** -/
theorem Presents.isGluedStructure (h : Presents g 1 β F D γ)
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) (Glued F γ)]
    {φ : Glued F γ ≃ₜ MisnerCone β}
    (hφ : ∀ p : polytope F γ, φ (Quot.mk _ p) = unlift β ((frame g 1).symm p))
    (hax : ∀ p : polytope F γ, (p : Minkowski 2) ∈ D ↔ φ (Quot.mk _ p) ∈ axis)
    (hmor : IsAEMorphismOf (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) (Glued F γ))
      (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) φ) : IsGluedStructure F D γ := by
  haveI : LocallyConnectedSpace (Glued F γ) := φ.isOpenEmbedding.locallyConnectedSpace
  have hA := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (Glued F γ)
  have hB := isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)
  have hpre := (hmor.preimage_support_eq hA hB φ.isLocalHomeomorph).1
  have hreg : ∀ x : Glued F γ, x ∈ Reg (Flat.isom 2) (Minkowski 2) (Glued F γ) ↔ φ x ∉ axis :=
    fun x => by
      have h1 : support (aeAtlas (Flat.isom 2) (Minkowski 2) (MisnerCone β)) = axisᶜ := reg_eq
      rw [Reg, ← hpre, mem_preimage, h1]; rfl
  -- a chart of the glued polytope, compared with a sector chart
  have hcmp : ∀ (p : polytope F γ) (y : ℝ × ℂ) (hy : y.2 ≠ 0),
      φ (Quot.mk _ p) ∈ (sectorChart β y hy).source →
      ∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Glued F γ), Quot.mk _ p ∈ e.source →
        ∃ a : Flat.isom 2, ∀ᶠ q : Glued F γ in 𝓝 (Quot.mk _ p),
          e q = a • sectorChart β y hy (φ q) := by
    intro p y hy hpy e he hpe
    have he' := (hmor.mem_iff_of_homeomorph hA hB e).1 he
    have hc := sectorAtlas_subset_aeAtlas (β := β) (sectorChart_mem_sectorAtlas hy)
    obtain ⟨a, ha⟩ := hB.1.1.eventually_smul_eq hc he' hpy
      (show φ (Quot.mk _ p) ∈ (φ.symm.toOpenPartialHomeomorph.trans e).source from
        ⟨mem_univ _, by show φ.symm (φ _) ∈ e.source; rw [φ.symm_apply_apply]; exact hpe⟩)
    refine ⟨a, ?_⟩
    filter_upwards [φ.continuous.continuousAt.eventually ha] with q hq
    have : (φ.symm.toOpenPartialHomeomorph.trans e) (φ q) = e q := by
      show e (φ.symm (φ q)) = e q
      rw [φ.symm_apply_apply]
    rw [← this, hq]
  have hmk : Continuous (Quot.mk (glueRel F γ)) := continuous_quot_mk
  have hsymm : Continuous fun p : polytope F γ => (frame g 1).symm p :=
    (frame g 1).symm.continuous.comp continuous_subtype_val
  have hback : ∀ m : Minkowski 2, nullToMink ((frame g 1).symm m) = g⁻¹ • m := fun m => by
    rw [eq_inv_smul_iff, ← frame_one, (frame g 1).apply_symm_apply]
  refine ⟨fun p hp e he hpe => ?_, fun p q hpq hqD e he hqe => ?_, fun p => ?_⟩
  · -- interior points: the chart at angle `π`
    have hint : (frame g 1).symm p ∈ interior (wedge β) := by
      have hP : interior (polytope F γ) = frame g 1 '' interior (wedge β) := by
        rw [h.polytope_eq.2.1, (frame g 1).image_interior]
      obtain ⟨R, hR, hRp⟩ := hP.subset hp
      rw [← hRp, (frame g 1).symm_apply_apply]; exact hR
    have himg := interior_mem_Img hint
    obtain ⟨a, ha⟩ := hcmp p _ neg_one_ne (by rw [hφ]; exact (chart_of_mem_Img _ himg).1) e he hpe
    refine ⟨a * g⁻¹, ?_⟩
    filter_upwards [hmk.continuousAt.eventually ha,
      hsymm.continuousAt.eventually ((isOpen_Img _).mem_nhds himg)] with q h1 h2
    rw [h1, hφ, (chart_of_mem_Img neg_one_ne h2).2, hback, mul_smul]
  · -- the faces: the chart at angle `0`
    have hpq' : Quot.mk (glueRel F γ) p = Quot.mk _ q := Quot.sound hpq
    have hqb : φ (Quot.mk _ q) ∉ axis := fun h' => hqD ((hax q).2 h')
    -- `R₀` on the face, `R₁` its image: the two sides
    have key : ∀ p₀ p₁ : polytope F γ, Quot.mk (glueRel F γ) p₀ = Quot.mk _ q →
        (frame g 1).symm p₀ ∈ face → (frame g 1).symm p₁ = nullBoost β ((frame g 1).symm p₀) →
        ∃ a : Flat.isom 2,
          (∀ᶠ q' : polytope F γ in 𝓝 p₀, e (Quot.mk _ q') = a • g⁻¹ • (q' : Minkowski 2)) ∧
          ∀ᶠ q' : polytope F γ in 𝓝 p₁, e (Quot.mk _ q') =
            a • nullToMink (nullBoost (-β) ((frame g 1).symm q')) := by
      intro p₀ p₁ h0q hf h01
      have hb : 0 < ((frame g 1).symm p₀).2.1 := by
        refine lt_of_le_of_ne hf.2 fun h0 => hqb ?_
        rw [← h0q, hφ, ← rad_eq_zero, rad_unlift, ← h0, mul_zero, Real.sqrt_zero]
      have himg := face_mem_Img (β := β) hf hb
      have h1q : Quot.mk (glueRel F γ) p₁ = Quot.mk _ p₀ := by
        apply φ.injective
        rw [hφ, hφ, h01, unlift_nullBoost hf]
      obtain ⟨a, ha⟩ := hcmp p₀ _ one_ne (by rw [hφ]; exact (chart_of_mem_Img _ himg).1) e he
        (by rw [h0q]; exact hqe)
      refine ⟨a, ?_, ?_⟩
      · filter_upwards [hmk.continuousAt.eventually ha,
          hsymm.continuousAt.eventually ((isOpen_Img _).mem_nhds himg)] with q' h1 h2
        rw [h1, hφ, (chart_of_mem_Img one_ne h2).2, hback]
      · have hc : Continuous fun q' : polytope F γ => nullBoost (-β) ((frame g 1).symm q') :=
          (continuous_nullBoost _).comp hsymm
        have himg' : nullBoost (-β) ((frame g 1).symm p₁) ∈ Img β ((0 : ℝ), (1 : ℂ)) := by
          rw [h01, nullBoost_nullBoost, neg_add_cancel, nullBoost_zero]; exact himg
        rw [← h1q] at ha
        filter_upwards [hmk.continuousAt.eventually ha,
          hc.continuousAt.eventually ((isOpen_Img _).mem_nhds himg')] with q' h1 h2
        have h3 := unlift_nullBoost_neg h2
        rw [nullBoost_nullBoost, add_neg_cancel, nullBoost_zero] at h3
        rw [h1, hφ, h3, (chart_of_mem_Img one_ne h2).2]
    rcases h.2 with ⟨hF, hγ⟩ | ⟨hF, hγ⟩
    · -- `q` on the face, `p` on its image
      obtain ⟨R, hR, hRq⟩ := hF.subset hpq.1
      have e1 := frame_symm_eq (g := g) (ε := 1) hRq.symm
      have e2 : (frame g 1).symm p = nullBoost β R :=
        frame_symm_eq (by rw [hpq.2, ← hRq, hγ])
      obtain ⟨a, h1, h2⟩ := key q p rfl (by rw [e1]; exact hR) (by rw [e1, e2])
      refine ⟨a * g⁻¹, ?_, ?_⟩
      · filter_upwards [h1] with q' hq'; rw [hq', mul_smul]
      · filter_upwards [h2] with q' hq'
        rw [hq', mul_smul]
        congr 1
        rw [eq_inv_smul_iff, ← frame_one, eq_inv_smul_iff, hγ, nullBoost_nullBoost,
          add_neg_cancel, nullBoost_zero, (frame g 1).apply_symm_apply]
    · -- `p` on the face, `q` on its image
      obtain ⟨_, ⟨R, hR, rfl⟩, hRq⟩ := hF.subset hpq.1
      have e1 := frame_symm_eq (g := g) (ε := 1) hRq.symm
      have e2 : (frame g 1).symm p = R := frame_symm_eq (by
        rw [hpq.2, ← hRq, hγ, nullBoost_nullBoost, neg_add_cancel, nullBoost_zero])
      obtain ⟨a, h1, h2⟩ := key p q hpq' (by rw [e2]; exact hR) (by rw [e1, e2])
      refine ⟨a * g⁻¹ * γ, ?_, ?_⟩
      · filter_upwards [h2] with q' hq'
        rw [hq', mul_assoc, mul_smul]
        congr 1
        rw [mul_smul, eq_inv_smul_iff, ← frame_one, ← hγ, (frame g 1).apply_symm_apply]
      · filter_upwards [h1] with q' hq'
        rw [hq', mul_smul, mul_smul, smul_inv_smul]
  · rw [hreg, hax]

omit [Fact (0 < β)] in
/-- A point of the image of the open edge-free face which is also on the face lies on the edge. -/
theorem face_inter (hβ : β ≠ 0) {R R' : ℝ × ℝ × ℝ} (hR : R ∈ face) (hR' : R' ∈ face)
    (h : R = nullBoost β R') : R'.1 = 0 ∧ R'.2.1 = 0 := by
  have h1 : Real.exp β * R'.1 = Real.exp (-β) * R'.2.1 := by
    have := hR.1; rw [h] at this; exact this
  rw [hR'.1] at h1
  have h2 : (Real.exp β - Real.exp (-β)) * R'.2.1 = 0 := by linear_combination h1
  have h3 : Real.exp β - Real.exp (-β) ≠ 0 := fun h0 => hβ (by
    have := Real.exp_injective (sub_eq_zero.1 h0); linarith)
  have h4 := (mul_eq_zero.1 h2).resolve_left h3
  exact ⟨hR'.1.trans h4, h4⟩

/-- **The flat structure of the gluing is unique.** -/
theorem Presents.unique (h : Presents g 1 β F D γ)
    {φ : Glued F γ ≃ₜ MisnerCone β}
    (hφ : ∀ p : polytope F γ, φ (Quot.mk _ p) = unlift β ((frame g 1).symm p))
    (hcl : IsClosedMap (Quot.mk (glueRel F γ)))
    {S S' : SingularGXStructure (Flat.isom 2) (Minkowski 2) (Glued F γ)}
    (hS : @IsGluedStructure F D γ S) (hS' : @IsGluedStructure F D γ S') : S = S' := by
  haveI : LocallyConnectedSpace (Glued F γ) := φ.isOpenEmbedding.locallyConnectedSpace
  -- the fibres of the projection
  have hfib : ∀ p q : polytope F γ, Quot.mk (glueRel F γ) p = Quot.mk _ q →
      p = q ∨ glueRel F γ p q ∨ glueRel F γ q p := fun p q hpq => by
    have h1 : unlift β ((frame g 1).symm p) = unlift β ((frame g 1).symm q) := by
      rw [← hφ, ← hφ, hpq]
    rcases wedge_fibre (h.symm_mem p) (h.symm_mem q) h1 with h2 | h2 | h2
    · exact Or.inl (Subtype.ext ((frame g 1).symm.injective h2))
    · rcases h.glueRel_iff with h3 | h3
      · exact Or.inr (Or.inl ((h3 p q).2 h2))
      · exact Or.inr (Or.inr ((h3 q p).2 h2))
    · rcases h.glueRel_iff with h3 | h3
      · exact Or.inr (Or.inr ((h3 q p).2 h2))
      · exact Or.inr (Or.inl ((h3 p q).2 h2))
  -- no point off the edge is on both faces
  have hnot : ∀ p q r : polytope F γ, glueRel F γ p q → glueRel F γ q r → (q : Minkowski 2) ∈ D :=
    fun p q r h1 h2 => by
      have hβ : β ≠ 0 := (Fact.out : 0 < β).ne'
      have hD : ∀ m : polytope F γ, (frame g 1).symm m ∈ {R : ℝ × ℝ × ℝ | R.1 = 0 ∧ R.2.1 = 0} →
          (m : Minkowski 2) ∈ D := fun m hm =>
        h.1.symm.subset ⟨_, hm, (frame g 1).apply_symm_apply _⟩
      rcases h.glueRel_iff with h3 | h3
      · obtain ⟨a1, a2⟩ := (h3 p q).1 h1
        obtain ⟨b1, -⟩ := (h3 q r).1 h2
        have h4 := face_inter hβ b1 a1 a2
        refine hD q ?_
        rw [a2]; exact ⟨by simp [nullBoost, h4.1], by simp [nullBoost, h4.2]⟩
      · obtain ⟨a1, -⟩ := (h3 p q).1 h1
        obtain ⟨b1, b2⟩ := (h3 q r).1 h2
        have h4 := face_inter hβ a1 b1 b2
        refine hD q ?_
        rw [b2]; exact ⟨by simp [nullBoost, h4.1], by simp [nullBoost, h4.2]⟩
  -- one inclusion of the atlases
  have key : ∀ S S' : SingularGXStructure (Flat.isom 2) (Minkowski 2) (Glued F γ),
      @IsGluedStructure F D γ S → @IsGluedStructure F D γ S' → S.aeAtlas ⊆ S'.aeAtlas := by
    intro S S' hS hS' e he
    refine S'.isMaximalAEAtlas_aeAtlas.mem_of_compatible fun c hc y hy => ?_
    obtain ⟨p, rfl⟩ := Quot.exists_rep y
    -- it is enough to find one isometry along the fibre
    suffices hs : ∃ b : Flat.isom 2, ∀ q : polytope F γ, Quot.mk (glueRel F γ) q = Quot.mk _ p →
        ∀ᶠ q' : polytope F γ in 𝓝 q, c (Quot.mk _ q') = b • e (Quot.mk _ q') by
      obtain ⟨b, hb⟩ := hs
      refine ⟨b, ?_⟩
      have := hcl.eventually_nhds_fiber
        (p := fun q' : polytope F γ => c (Quot.mk _ q') = b • e (Quot.mk _ q'))
        (Quot.mk _ p) fun q hq => hb q hq
      filter_upwards [this] with z hz
      obtain ⟨q', rfl⟩ := Quot.exists_rep z
      exact hz q' rfl
    have hpD : (p : Minkowski 2) ∉ D := (@IsGluedStructure.reg F D γ S hS p).1 (mem_support.2 ⟨e,
        he, hy.1⟩)
    -- the fibre through a pair of identified points
    have hpair : ∀ p₁ q₁ : polytope F γ, glueRel F γ p₁ q₁ → (q₁ : Minkowski 2) ∉ D →
        (p₁ : Minkowski 2) ∉ D → Quot.mk (glueRel F γ) q₁ = Quot.mk _ p →
        ∃ b : Flat.isom 2, ∀ q : polytope F γ, Quot.mk (glueRel F γ) q = Quot.mk _ p →
          ∀ᶠ q' : polytope F γ in 𝓝 q, c (Quot.mk _ q') = b • e (Quot.mk _ q') := by
      intro p₁ q₁ h1 hq1 hp1 hqp
      obtain ⟨a, ha, ha'⟩ := @IsGluedStructure.faces F D γ S hS p₁ q₁ h1 hq1 e he
        (by rw [hqp]; exact hy.1)
      obtain ⟨a', hc1, hc2⟩ := @IsGluedStructure.faces F D γ S' hS' p₁ q₁ h1 hq1 c hc
        (by rw [hqp]; exact hy.2)
      refine ⟨a' * a⁻¹, fun q hq => ?_⟩
      rcases hfib q q₁ (hq.trans hqp.symm) with h2 | h2 | h2
      · rw [h2]
        filter_upwards [ha, hc1] with q' h3 h4
        rw [h3, h4, mul_smul, inv_smul_smul]
      · have : q = p₁ := Subtype.ext (h2.2.trans h1.2.symm)
        rw [this]
        filter_upwards [ha', hc2] with q' h3 h4
        rw [h3, h4, mul_smul, inv_smul_smul]
      · exact absurd (hnot p₁ q₁ q h1 h2) hq1
    by_cases hint : (p : Minkowski 2) ∈ interior (polytope F γ)
    · obtain ⟨a, ha⟩ := @IsGluedStructure.interior F D γ S hS p hint e he hy.1
      obtain ⟨a', ha'⟩ := @IsGluedStructure.interior F D γ S' hS' p hint c hc hy.2
      have hfr : (p : Minkowski 2) ∉ F ∪ (fun m => γ • m) '' F := by
        rw [← h.polytope_eq.2.2.2]
        exact fun hf => hf.2 hint
      refine ⟨a' * a⁻¹, fun q hq => ?_⟩
      rcases hfib q p hq with h2 | h2 | h2
      · rw [h2]
        filter_upwards [ha, ha'] with q' h3 h4
        rw [h3, h4, mul_smul, inv_smul_smul]
      · exact absurd (Or.inl h2.1) hfr
      · exact absurd (Or.inr ⟨_, h2.1, h2.2.symm⟩) hfr
    · have hfr : (p : Minkowski 2) ∈ F ∪ (fun m => γ • m) '' F := by
        rw [← h.polytope_eq.2.2.2]
        exact ⟨subset_closure p.2, hint⟩
      have hDγ : ∀ m, γ • m ∈ D ↔ m ∈ D := by
        have h0 : ∀ m ∈ D, γ • m = m := fun m hm => by
          obtain ⟨R, ⟨h1, h2⟩, hRm⟩ := h.1.subset hm
          have h3 : ∀ s, nullBoost s R = R := fun s =>
            Prod.ext (by simp [nullBoost, h1]) (Prod.ext (by simp [nullBoost, h2]) rfl)
          rcases h.2 with ⟨-, hγ⟩ | ⟨-, hγ⟩
          · rw [← hRm, hγ, h3]
          · rw [← hRm, hγ, h3]
        refine fun m => ⟨fun hm => ?_, fun hm => by rw [h0 m hm]; exact hm⟩
        have h4 := smul_left_cancel γ (h0 _ hm)
        rw [← h4]; exact hm
      rcases hfr with hf | ⟨m, hm, hmp⟩
      · have hγp : γ • (p : Minkowski 2) ∈ polytope F γ :=
          subset_convexHull _ _ (Or.inr ⟨_, hf, rfl⟩)
        exact hpair ⟨_, hγp⟩ p ⟨hf, rfl⟩ hpD (fun h' => hpD ((hDγ _).1 h')) rfl
      · have hmP : m ∈ polytope F γ := subset_convexHull _ _ (Or.inl hm)
        have hr : glueRel F γ p ⟨m, hmP⟩ := ⟨hm, hmp.symm⟩
        exact hpair p ⟨m, hmP⟩ hr (fun h' => hpD (by
          have := (hDγ m).2 h'
          have hmp' : γ • m = p := hmp
          rwa [hmp'] at this)) hpD (Quot.sound hr).symm
  have hEq : S.aeAtlas = S'.aeAtlas := (key S S' hS hS').antisymm (key S' S hS' hS)
  cases S; cases S'; cases hEq; rfl

end Glued

section Final

/-- **The Misner spacetime of the thesis, with its causality** (`cexemple:misner_tarentin`,
`ETT.tex:1368`; these.tex:4571, 5185). Let `Π` be a half-plane of type `(1,1)` whose edge `Δ` is
spacelike, in the future of `Δ`, and `γ ≠ id` an isometry fixing `Δ` pointwise. Then:
* the polytope `P`, the convex hull of `Π` and `γΠ`, is closed, and its boundary is `Π ∪ γΠ`;
* `P/∼` is Hausdorff, second countable, and carries exactly one flat structure of the gluing
  (`IsGluedStructure`); its singular locus is `Δ`, and every point of `Δ` is a Misner singularity
  (`IsMisnerPoint`: not a point of an `E_{≥0}`-manifold, `IsMisnerPoint.not_isAEChart`);
* the causality extends to all of `P/∼`: some causality makes every chart of the flat structure,
  and every chart into a model space, an isomorphism, and it is the only one with an isomorphic
  chart at every point;
* every causal curve issued from a singular point is future directed: a past causal curve issued
  from it is constant, and a future causal curve through it is constant before it; a singular point
  `x` has no past, `J⁻(x) = {x}`; and `J⁺(x)` is not a neighbourhood of `x`;
* the spacetime is not tarentin. -/
theorem thesis_misner {p₀ v u : Minkowski 2} (hv : 0 < Flat.minkQ v) (hu : Flat.minkQ u < 0)
    (hu0 : 0 < u.1) {γ : Flat.isom 2} (hγ : ∀ m ∈ edge p₀ v, γ • m = m) (hγ1 : γ ≠ 1) :
    (IsClosed (polytope (halfPlane p₀ v u) γ) ∧ frontier (polytope (halfPlane p₀ v u) γ) =
      halfPlane p₀ v u ∪ (fun m => γ • m) '' halfPlane p₀ v u) ∧
    (T2Space (Glued (halfPlane p₀ v u) γ) ∧ SecondCountableTopology (Glued (halfPlane p₀ v u) γ)) ∧
    ∃ S : SingularGXStructure (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ),
      IsGluedStructure (halfPlane p₀ v u) (edge p₀ v) γ ∧
      (∀ S', @IsGluedStructure (halfPlane p₀ v u) (edge p₀ v) γ S' → S' = S) ∧
      Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ) =
        Quot.mk (glueRel (halfPlane p₀ v u) γ) ''
          {p : polytope (halfPlane p₀ v u) γ | (p : Minkowski 2) ∈ edge p₀ v} ∧
      (Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ)).Nonempty ∧
      (∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ), IsMisnerPoint x) ∧
      ∃ C : Causality (Glued (halfPlane p₀ v u) γ),
        IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) modelCausality ∧
        (∀ C' : Causality (Glued (halfPlane p₀ v u) γ),
          IsoChartsCoverDEC25 (Flat.isom 2) C' (minkowski 2) modelCausality → C' = C) ∧
        (∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ),
          C.Jminus ⊤ {x} = {x} ∧ C.Jplus ⊤ {x} ∉ 𝓝 x ∧
          (∀ (c : ℝ → Glued (halfPlane p₀ v u) γ) (a b : ℝ), C.CausalCurveOn ⊤ c a b →
            ∀ t ∈ Icc a b, c t = x → ∀ s ∈ Icc a t, c s = x) ∧
          (∀ (c : ℝ → Glued (halfPlane p₀ v u) γ) (a b : ℝ), C.dual.CausalCurveOn ⊤ c a b →
            c a = x → ∀ s ∈ Icc a b, c s = x)) ∧
        ¬ C.Tarentin := by
  obtain ⟨g, ε, β, hβ, hε, h⟩ := exists_presents hv hu hγ hγ1
  haveI : Fact (0 < β) := ⟨hβ⟩
  obtain rfl : ε = 1 := by
    rcases hε with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exact absurd hu0 (not_lt.2 h1.le)
  obtain ⟨φ, hφ, -, hax, hcl⟩ := h.exists_homeomorph
  haveI hT2 : T2Space (Glued (halfPlane p₀ v u) γ) := φ.symm.t2Space
  have hSC : SecondCountableTopology (Glued (halfPlane p₀ v u) γ) := φ.secondCountableTopology
  letI := singularGX β
  obtain ⟨S, hmor⟩ := exists_pullback φ
  letI := S
  have hglue := h.isGluedStructure hφ hax hmor
  have hsing : Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ) =
      Quot.mk (glueRel (halfPlane p₀ v u) γ) ''
          {p : polytope (halfPlane p₀ v u) γ | (p : Minkowski 2) ∈ edge p₀ v} := by
    ext x
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    constructor
    · intro hx
      by_contra hp
      exact hx ((hglue.reg p).2 fun hpD => hp ⟨p, hpD, rfl⟩)
    · rintro ⟨q, hq, hqp⟩
      rw [← hqp]
      exact fun hr => (hglue.reg q).1 hr hq
  have hmisner : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ),
      IsMisnerPoint x := by
    rw [hsing]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨β, hβ⟩, φ.toOpenPartialHomeomorph, isAEChart_of_homeomorph φ hmor, mem_univ _,
      (hax p).1 hp⟩
  have hne : (Sing (Flat.isom 2) (Minkowski 2) (Glued (halfPlane p₀ v u) γ)).Nonempty := by
    rw [hsing]
    have h0 : p₀ ∈ halfPlane p₀ v u := ⟨0, 0, le_rfl, by simp⟩
    exact ⟨_, ⟨p₀, subset_convexHull _ _ (Or.inl h0)⟩, ⟨0, by simp⟩, rfl⟩
  obtain ⟨C, hC, huniq, hpt, hnt⟩ := misner_tarentin fun x hx => Or.inl (hmisner x hx)
  exact ⟨⟨h.polytope_eq.2.2.1, h.polytope_eq.2.2.2⟩, ⟨hT2, hSC⟩, S, hglue,
    fun S' hS' => h.unique hφ hcl hS' hglue, hsing, hne, hmisner, C, hC, huniq,
    fun x hx => hpt x (hmisner x hx), hnt ⟨_, hmisner _ hne.some_mem⟩⟩

end Final

end Misner

end Causal
