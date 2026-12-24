import Causal.Remarks.MisnerCone.Frame
import Causal.Remarks.MisnerCone.Manifolds

/-!
# The Misner singularity of the thesis: a wedge glued along its two faces

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`.

In null coordinates `(a, b, y) = (t + x₁, t - x₁, x₂)` the half-plane is `face = {a = b ≥ 0}`, its
image by the boost of rapidity `β` is `nullBoost β '' face`, and

* their convex hull is `wedge β = {b ≤ a ≤ e^{2β} b}` (`convexHull_faces`), with frontier the
  union of the two faces (`frontier_wedge`);
* the gluing map `unlift β` is proper and surjective onto the cone (`isProperMap_wedgeMap`,
  `surjective_wedgeMap`), and identifies exactly a point of the face with its image
  (`wedge_fibre`);
* so the quotient of the wedge, with the quotient topology, is the Misner cone
  (`exists_homeomorph_of_wedge`).

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Complex
open scoped Real Pointwise

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis Polar polar_arg nullToMink
  nullToMinkHomeomorph)

variable {β : ℝ} [Fact (0 < β)] {R R' : ℝ × ℝ × ℝ}

/-! ### The wedge in null coordinates -/

variable (β) in
/-- The wedge between the half-plane `{a = b ≥ 0}` and its image by the boost of rapidity `β`, in
null coordinates: `0 ≤ b ≤ a ≤ e^{2β} b`. -/
def wedge : Set (ℝ × ℝ × ℝ) := {R | R.2.1 ≤ R.1 ∧ R.1 ≤ Real.exp (2 * β) * R.2.1}

/-- The half-plane `{a = b ≥ 0}`, that is `{x₁ = 0, t ≥ 0}`. -/
def face : Set (ℝ × ℝ × ℝ) := {R | R.1 = R.2.1 ∧ 0 ≤ R.2.1}

/-- The boost of rapidity `s` in null coordinates. -/
noncomputable def nullBoost (s : ℝ) (R : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.exp s * R.1, Real.exp (-s) * R.2.1, R.2.2)

variable (β) in
theorem one_lt_exp : 1 < Real.exp (2 * β) := by
  rw [Real.one_lt_exp_iff]; linarith [(Fact.out : 0 < β)]

theorem wedge_nonneg (h : R ∈ wedge β) : 0 ≤ R.2.1 ∧ 0 ≤ R.1 := by
  obtain ⟨h1, h2⟩ := h
  have := one_lt_exp β
  have h0 : 0 ≤ R.2.1 := by
    by_contra hc
    nlinarith [not_le.1 hc]
  exact ⟨h0, h0.trans h1⟩

theorem adm_of_wedge (h : R ∈ wedge β) : Adm R := by
  obtain ⟨hb, ha⟩ := wedge_nonneg h
  rcases hb.eq_or_lt with h0 | h0
  · right
    refine ⟨le_antisymm ?_ ha, h0.symm⟩
    have := h.2; rw [← h0, mul_zero] at this; exact this
  · exact Or.inl ⟨h0.trans_le h.1, h0⟩

theorem exp_rel (s : ℝ) : Real.exp s = Real.exp (2 * s) * Real.exp (-s) := by
  rw [← Real.exp_add]; ring_nf

theorem face_subset_wedge : face ⊆ wedge β := fun R h =>
  ⟨h.1.ge, by have := one_lt_exp β; nlinarith [h.1, h.2]⟩

theorem nullBoost_mem_wedge (h : R ∈ face) : nullBoost β R ∈ wedge β := by
  have hβ : 0 < β := Fact.out
  constructor
  · show Real.exp (-β) * R.2.1 ≤ Real.exp β * R.1
    rw [h.1]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) h.2
  · show Real.exp β * R.1 ≤ Real.exp (2 * β) * (Real.exp (-β) * R.2.1)
    rw [← mul_assoc, ← exp_rel, h.1]

omit [Fact (0 < β)] in
theorem convex_wedge : Convex ℝ (wedge β) := by
  rintro R ⟨h1, h2⟩ R' ⟨h3, h4⟩ s t hs ht -
  constructor
  · show s * R.2.1 + t * R'.2.1 ≤ s * R.1 + t * R'.1
    nlinarith
  · show s * R.1 + t * R'.1 ≤ Real.exp (2 * β) * (s * R.2.1 + t * R'.2.1)
    nlinarith

variable (β) in
/-- **The convex hull of the two half-planes is the wedge.** -/
theorem convexHull_faces : convexHull ℝ (face ∪ nullBoost β '' face) = wedge β := by
  refine Subset.antisymm (convexHull_min ?_ convex_wedge) fun R hR => ?_
  · rintro R (h | ⟨R, h, rfl⟩)
    · exact face_subset_wedge h
    · exact nullBoost_mem_wedge h
  · have hβ : 0 < β := Fact.out
    set E := Real.exp β with hE
    set E' := Real.exp (-β) with hE'
    have hEE : E * E' = 1 := by rw [hE, hE', ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hd : 0 < E - E' := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
    have hE0 : 0 < E := Real.exp_pos _
    have hE0' : 0 < E' := Real.exp_pos _
    have h2 : R.1 * E' ≤ R.2.1 * E := by
      have h := mul_le_mul_of_nonneg_right hR.2 hE0'.le
      have h' : Real.exp (2 * β) * E' = E := (exp_rel β).symm
      calc R.1 * E' ≤ Real.exp (2 * β) * R.2.1 * E' := h
        _ = R.2.1 * E := by rw [← h']; ring
    set s := 2 * (R.1 - R.2.1) / (E - E') with hs
    set r := 2 * (R.2.1 * E - R.1 * E') / (E - E') with hr
    have hs0 : 0 ≤ s := div_nonneg (by linarith [hR.1]) hd.le
    have hr0 : 0 ≤ r := div_nonneg (by linarith) hd.le
    have h1 : ((r, r, R.2.2) : ℝ × ℝ × ℝ) ∈ convexHull ℝ (face ∪ nullBoost β '' face) :=
      subset_convexHull _ _ (Or.inl ⟨rfl, hr0⟩)
    have h3 : nullBoost β (s, s, R.2.2) ∈ convexHull ℝ (face ∪ nullBoost β '' face) :=
      subset_convexHull _ _ (Or.inr ⟨_, ⟨rfl, hs0⟩, rfl⟩)
    have hmid := (convex_convexHull ℝ (face ∪ nullBoost β '' face)) h1 h3
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hmid using 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show R.1 = 1 / 2 * r + 1 / 2 * (E * s)
      rw [hr, hs]; field_simp; ring
    · show R.2.1 = 1 / 2 * r + 1 / 2 * (E' * s)
      rw [hr, hs]; field_simp; ring
    · show R.2.2 = 1 / 2 * R.2.2 + 1 / 2 * R.2.2
      ring

omit [Fact (0 < β)] in
theorem isClosed_wedge : IsClosed (wedge β) :=
  (isClosed_le continuous_snd.fst continuous_fst).inter
    (isClosed_le continuous_fst (continuous_const.mul continuous_snd.fst))

theorem isClosed_face : IsClosed face :=
  (isClosed_eq continuous_fst continuous_snd.fst).inter
    (isClosed_le continuous_const continuous_snd.fst)

omit [Fact (0 < β)] in
/-- The interior of the wedge: strict inequalities. -/
theorem interior_wedge :
    interior (wedge β) = {R | R.2.1 < R.1 ∧ R.1 < Real.exp (2 * β) * R.2.1} := by
  refine Subset.antisymm (fun R hR => ?_) (interior_maximal (fun R h => ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt continuous_snd.fst continuous_fst).inter
      (isOpen_lt continuous_fst (continuous_const.mul continuous_snd.fst))))
  have hN : interior (wedge β) ∈ 𝓝 R := isOpen_interior.mem_nhds hR
  have key : ∀ σ : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ((R.1 + t * σ, R.2) : ℝ × ℝ × ℝ) ∈ wedge β :=
    fun σ => by
      have hc : Continuous fun t : ℝ => ((R.1 + t * σ, R.2) : ℝ × ℝ × ℝ) := by fun_prop
      have ht := hc.tendsto 0
      simp only [zero_mul, add_zero] at ht
      exact ((ht.mono_left nhdsWithin_le_nhds).eventually hN).mono fun t h => interior_subset h
  constructor
  · obtain ⟨t, h, ht⟩ := ((key (-1)).and self_mem_nhdsWithin).exists
    have h1 : R.2.1 ≤ R.1 + t * -1 := h.1
    have ht : 0 < t := ht
    linarith
  · obtain ⟨t, h, ht⟩ := ((key 1).and self_mem_nhdsWithin).exists
    have h1 : R.1 + t * 1 ≤ Real.exp (2 * β) * R.2.1 := h.2
    have ht : 0 < t := ht
    linarith

variable (β) in
/-- **The two 2-cells of the wedge are exactly the two half-planes.** -/
theorem frontier_wedge : frontier (wedge β) = face ∪ nullBoost β '' face := by
  rw [isClosed_wedge.frontier_eq, interior_wedge]
  ext R
  constructor
  · rintro ⟨hR, hn⟩
    obtain ⟨hb, ha⟩ := wedge_nonneg hR
    rcases hR.1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨h1.symm, hb⟩
    · have h2 : R.1 = Real.exp (2 * β) * R.2.1 :=
        le_antisymm hR.2 (not_lt.1 fun h => hn ⟨h1, h⟩)
      refine Or.inr ⟨(Real.exp β * R.2.1, Real.exp β * R.2.1, R.2.2),
        ⟨rfl, mul_nonneg (Real.exp_pos _).le hb⟩, ?_⟩
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show Real.exp β * (Real.exp β * R.2.1) = R.1
        rw [h2, ← mul_assoc, ← Real.exp_add]; ring_nf
      · show Real.exp (-β) * (Real.exp β * R.2.1) = R.2.1
        rw [← mul_assoc, ← Real.exp_add]; simp
  · rintro (h | ⟨R, h, rfl⟩)
    · exact ⟨face_subset_wedge h, fun h' => h'.1.ne h.1.symm⟩
    · refine ⟨nullBoost_mem_wedge h, fun h' => h'.2.ne ?_⟩
      show Real.exp β * R.1 = Real.exp (2 * β) * (Real.exp (-β) * R.2.1)
      rw [← mul_assoc, ← exp_rel, h.1]

/-! ### The gluing map -/

omit [Fact (0 < β)] in
theorem continuousAt_unlift_of_adm (h : Adm R) : ContinuousAt (unlift β) R := by
  rcases h with h | h
  · exact continuousAt_unlift h.1.ne' h.2.ne'
  · refine ContinuousAt.prodMk continuousAt_snd.snd ?_
    rw [ContinuousAt, h.1, zero_mul, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    refine squeeze_zero_norm (a := fun R : ℝ × ℝ × ℝ => Real.sqrt (R.1 * R.2.1)) (fun S => ?_) ?_
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    · have hc : Continuous fun R : ℝ × ℝ × ℝ => Real.sqrt (R.1 * R.2.1) :=
        Real.continuous_sqrt.comp (continuous_fst.mul continuous_snd.fst)
      have := hc.tendsto R
      rwa [h.1, zero_mul, Real.sqrt_zero] at this

variable (β) in
/-- The angle of a point of the wedge, in `[0, 2π]`. -/
noncomputable def wAngle (R : ℝ × ℝ × ℝ) : ℝ := Real.log (R.1 / R.2.1) / (2 * rate β)

theorem rate_pos : 0 < rate β := div_pos Fact.out (by positivity)

theorem wAngle_mem (h : R ∈ wedge β) : wAngle β R ∈ Icc 0 (2 * π) := by
  have hr := rate_pos (β := β)
  have hβ : 0 < β := Fact.out
  rcases adm_of_wedge h with h0 | h0
  · have h1 : 1 ≤ R.1 / R.2.1 := (one_le_div h0.2).2 h.1
    have h2 : R.1 / R.2.1 ≤ Real.exp (2 * β) := (div_le_iff₀ h0.2).2 h.2
    refine ⟨div_nonneg (Real.log_nonneg h1) (by positivity), ?_⟩
    rw [wAngle, div_le_iff₀ (by positivity)]
    calc Real.log (R.1 / R.2.1) ≤ 2 * β := by
          rw [← Real.log_exp (2 * β)]; exact Real.log_le_log (by linarith) h2
      _ = 2 * π * (2 * rate β) := by have := rate_mul_two_pi β; linarith
  · simp only [wAngle, h0.1, h0.2, div_zero, Real.log_zero, zero_div]
    exact ⟨le_rfl, by positivity⟩

theorem lift_wAngle (h : R ∈ wedge β) : lift β (unlift β R) (wAngle β R) = R :=
  lift_unlift (adm_of_wedge h)

omit [Fact (0 < β)] in
/-- The angle of a point of the wedge is an angle of its image. -/
theorem polar_wAngle (R : ℝ × ℝ × ℝ) : Polar (unlift β R) (wAngle β R) := polar_unlift

variable (β) in
/-- The gluing map, from the wedge to the cone. -/
noncomputable def wedgeMap (R : wedge β) : MisnerCone β := unlift β R

theorem continuous_wedgeMap : Continuous (wedgeMap β) :=
  continuous_iff_continuousAt.2 fun R =>
    ContinuousAt.comp (f := (Subtype.val : wedge β → ℝ × ℝ × ℝ))
      (continuousAt_unlift_of_adm (adm_of_wedge R.2)) continuous_subtype_val.continuousAt

theorem lift_mem_wedge (x : ℝ × ℂ) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) : lift β x θ ∈ wedge β := by
  have hr := rate_pos (β := β)
  have hx := rad_nonneg x
  have h2 := rate_mul_two_pi β
  constructor
  · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hx
    linarith [mul_nonneg hr.le hθ.1]
  · show rad x * Real.exp (rate β * θ) ≤ Real.exp (2 * β) * (rad x * Real.exp (-(rate β * θ)))
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hx
    have := mul_le_mul_of_nonneg_left hθ.2 hr.le
    linarith

theorem exists_polar_Icc (x : ℝ × ℂ) : ∃ θ ∈ Icc 0 (2 * π), Polar x θ := by
  rcases le_or_gt 0 (Complex.arg x.2) with h | h
  · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi x.2, Real.pi_pos]⟩, polar_arg x⟩
  · have hp := (polar_arg x).add_int 1
    refine ⟨_, ⟨?_, ?_⟩, hp⟩
    · push_cast; linarith [Complex.neg_pi_lt_arg x.2, Real.pi_pos]
    · push_cast; linarith

theorem surjective_wedgeMap : Function.Surjective (wedgeMap β) := fun x => by
  obtain ⟨θ, hθ, hx⟩ := exists_polar_Icc x
  exact ⟨⟨lift β x θ, lift_mem_wedge x hθ⟩, unlift_lift hx⟩

omit [Fact (0 < β)] in
theorem lift_two_pi (x : ℝ × ℂ) : lift β x (2 * π) = nullBoost β (lift β x 0) := by
  simp only [lift, nullBoost, rate_mul_two_pi, mul_zero, neg_zero, Real.exp_zero, mul_one]
  refine Prod.ext (mul_comm _ _) (Prod.ext (mul_comm _ _) rfl)

omit [Fact (0 < β)] in
theorem lift_zero_mem_face (x : ℝ × ℂ) : lift β x 0 ∈ face := by
  simp only [lift, face, mem_setOf_eq, mul_zero, neg_zero, true_and]
  exact mul_nonneg (rad_nonneg x) (Real.exp_pos _).le

/-- A point of the face and its image by the boost are glued. -/
theorem unlift_nullBoost (h : R ∈ face) : unlift β (nullBoost β R) = unlift β R := by
  obtain ⟨a, b, c⟩ := R
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1
  have hR : ((a, a, c) : ℝ × ℝ × ℝ) = lift β ((c, (a : ℂ)) : ℝ × ℂ) 0 := by
    have : rad ((c, (a : ℂ)) : ℝ × ℂ) = a := by
      show ‖(a : ℂ)‖ = a
      rw [Complex.norm_real, Real.norm_of_nonneg h2]
    simp [lift, this]
  have hp : Polar ((c, (a : ℂ)) : ℝ × ℂ) 0 := by
    have : rad ((c, (a : ℂ)) : ℝ × ℂ) = a := by
      show ‖(a : ℂ)‖ = a
      rw [Complex.norm_real, Real.norm_of_nonneg h2]
    show (a : ℂ) = (rad ((c, (a : ℂ)) : ℝ × ℂ) : ℂ) * cexp (((0 : ℝ) : ℂ) * I)
    rw [this]; simp
  have hp2 : Polar ((c, (a : ℂ)) : ℝ × ℂ) (2 * π) := by
    have := hp.add_int 1
    simpa using this
  rw [hR, ← lift_two_pi, unlift_lift hp, unlift_lift hp2]

/-- **The fibres of the gluing map**: only a point of the face and its image are identified. -/
theorem wedge_fibre (h : R ∈ wedge β) (h' : R' ∈ wedge β) (he : unlift β R = unlift β R') :
    R = R' ∨ (R ∈ face ∧ R' = nullBoost β R) ∨ (R' ∈ face ∧ R = nullBoost β R') := by
  have e := lift_wAngle h
  have e' := lift_wAngle h'
  have hp : Polar (unlift β R) (wAngle β R) := polar_unlift
  have hp' : Polar (unlift β R) (wAngle β R') := by rw [he]; exact polar_unlift
  rw [← he] at e'
  have hm := wAngle_mem h
  have hm' := wAngle_mem h'
  set x := unlift β R
  set θ := wAngle β R
  set θ' := wAngle β R'
  have hπ := Real.pi_pos
  rcases (rad_nonneg x).eq_or_lt with h0 | h0
  · left; rw [← e, ← e']; simp [lift, ← h0]
  · obtain ⟨k, hk⟩ := hp.eq_add_int hp' h0
    have hk1 : (k : ℝ) ≤ 1 := by
      by_contra hc
      nlinarith [not_le.1 hc, hm.1, hm'.2]
    have hk2 : (-1 : ℝ) ≤ k := by
      by_contra hc
      nlinarith [not_le.1 hc, hm.2, hm'.1]
    have hk1' : k ≤ 1 := by exact_mod_cast hk1
    have hk2' : -1 ≤ k := by exact_mod_cast hk2
    obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    · have h1 : θ' = 0 := by push_cast at hk; linarith [hm.2, hm'.1]
      have h2 : θ = 2 * π := by push_cast at hk; linarith
      right; right
      rw [← e, ← e', h1, h2]
      exact ⟨lift_zero_mem_face x, lift_two_pi x⟩
    · left; rw [← e, ← e', hk]; simp
    · have h1 : θ = 0 := by push_cast at hk; linarith [hm'.2, hm.1]
      have h2 : θ' = 2 * π := by push_cast at hk; linarith
      right; left
      rw [← e, ← e', h1, h2]
      exact ⟨lift_zero_mem_face x, lift_two_pi x⟩

/-- The gluing map is proper. -/
theorem isProperMap_wedgeMap : IsProperMap (wedgeMap β) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨continuous_wedgeMap, fun K hK => ?_⟩
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_wedge.isClosedEmbedding_subtypeVal.isClosedMap _
      (hK.isClosed.preimage continuous_wedgeMap))
  · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ × ℝ))
      (r := max (Real.exp (2 * β) * M) (max M M))).subset ?_
    rintro _ ⟨R, hR, rfl⟩
    have hN := hM _ hR
    obtain ⟨hb, ha⟩ := wedge_nonneg R.2
    have hrad : rad (unlift β R.1) = Real.sqrt (R.1.1 * R.1.2.1) := rad_unlift
    have hN1 : |R.1.2.2| ≤ M := (norm_fst_le (wedgeMap β R)).trans hN
    have hN2 : Real.sqrt (R.1.1 * R.1.2.1) ≤ M := by
      rw [← hrad]; exact (norm_snd_le (wedgeMap β R)).trans hN
    have hbM : R.1.2.1 ≤ M := by
      refine le_trans ?_ hN2
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [R.2.1]
    have haM : R.1.1 ≤ Real.exp (2 * β) * M :=
      R.2.2.trans (mul_le_mul_of_nonneg_left hbM (Real.exp_pos _).le)
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    exact max_le_max haM (max_le_max hbM hN1)

/-! ### Gluing a polytope presented by the wedge -/

/-- **The quotient**: if `Φ` maps the wedge onto `P` and the relation `r` on `P` is, through `Φ`,
the identification of the face with its image by the boost (in either direction), then the
quotient of `P` by `r` is the Misner cone, through `unlift`. -/
theorem exists_homeomorph_of_wedge {P : Set (Minkowski 2)} (Φ : (ℝ × ℝ × ℝ) ≃ₜ Minkowski 2)
    (hP : Φ '' wedge β = P) {r : P → P → Prop}
    (hr : (∀ p q : P, r p q ↔ Φ.symm p ∈ face ∧ Φ.symm q = nullBoost β (Φ.symm p)) ∨
      (∀ p q : P, r p q ↔ Φ.symm q ∈ face ∧ Φ.symm p = nullBoost β (Φ.symm q))) :
    (∃ h : Quot r ≃ₜ MisnerCone β, ∀ p : P, h (Quot.mk r p) = unlift β (Φ.symm p)) ∧
      IsClosedMap (Quot.mk r) := by
  have hmem : ∀ p : P, Φ.symm p ∈ wedge β := fun p => by
    have hp : (p : Minkowski 2) ∈ Φ '' wedge β := by rw [hP]; exact p.2
    obtain ⟨R, hR, hRp⟩ := hp
    rw [← hRp, Φ.symm_apply_apply]; exact hR
  let ρ : P ≃ₜ wedge β :=
    { toFun := fun p => ⟨Φ.symm p, hmem p⟩
      invFun := fun R => ⟨Φ R, hP ▸ mem_image_of_mem _ R.2⟩
      left_inv := fun p => Subtype.ext (Φ.apply_symm_apply _)
      right_inv := fun R => Subtype.ext (Φ.symm_apply_apply _)
      continuous_toFun := (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (Φ.continuous.comp continuous_subtype_val).subtype_mk _ }
  let F : P → MisnerCone β := wedgeMap β ∘ ρ
  have hF : ∀ p, F p = unlift β (Φ.symm p) := fun _ => rfl
  have hFc : IsClosedMap F := isProperMap_wedgeMap.isClosedMap.comp ρ.isClosedMap
  have hresp : ∀ p q, r p q → F p = F q := fun p q hpq => by
    rcases hr with hr | hr
    · obtain ⟨h1, h2⟩ := (hr p q).1 hpq
      rw [hF, hF, h2, unlift_nullBoost h1]
    · obtain ⟨h1, h2⟩ := (hr p q).1 hpq
      rw [hF, hF, h2, unlift_nullBoost h1]
  have hinj : ∀ p q, F p = F q → Quot.mk r p = Quot.mk r q := fun p q hpq => by
    rcases wedge_fibre (hmem p) (hmem q) hpq with h | h | h
    · rw [show p = q from Subtype.ext (Φ.symm.injective h)]
    · rcases hr with hr | hr
      · exact Quot.sound ((hr p q).2 h)
      · exact (Quot.sound ((hr q p).2 h)).symm
    · rcases hr with hr | hr
      · exact (Quot.sound ((hr q p).2 h)).symm
      · exact Quot.sound ((hr p q).2 h)
  let f : Quot r → MisnerCone β := Quot.lift F hresp
  have hfb : Function.Bijective f := by
    constructor
    · rintro ⟨p⟩ ⟨q⟩ h; exact hinj p q h
    · intro x
      obtain ⟨R, hR⟩ := surjective_wedgeMap x
      exact ⟨Quot.mk r (ρ.symm R), by
        show wedgeMap β (ρ (ρ.symm R)) = x
        rw [ρ.apply_symm_apply]; exact hR⟩
  have hfc : Continuous f := continuous_quot_lift _ (continuous_wedgeMap.comp ρ.continuous)
  have hfcl : IsClosedMap f := fun K hK => by
    have : f '' K = F '' (Quot.mk r ⁻¹' K) := by
      ext x
      constructor
      · rintro ⟨⟨p⟩, hp, rfl⟩; exact ⟨p, hp, rfl⟩
      · rintro ⟨p, hp, rfl⟩; exact ⟨Quot.mk r p, hp, rfl⟩
    rw [this]
    exact hFc _ (hK.preimage continuous_quot_mk)
  refine ⟨⟨(Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hfc hfcl, fun p => rfl⟩,
    fun K hK => ?_⟩
  have : Quot.mk r '' K = f ⁻¹' (F '' K) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, hpx⟩; exact ⟨p, hp, hfb.1 hpx⟩
  rw [this]
  exact (hFc K hK).preimage hfc

end Misner

end Causal
