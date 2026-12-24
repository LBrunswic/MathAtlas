import Causal.Remarks.SingularCone.Order

/-!
# The timelike cones at the singular line

Target `T-loc-singular-cone-hull`, part (3). No label of ETT is certified; cited: `defi:causal_Ealpha`, `defi:causal_E0` — `ETT.tex:1336–1347`.

* **On `E_κ`, `κ > 0`**: the timelike cones of the regular part, with `|w| < min(1, 2π/κ) dt` on the line, form an open cone field inside the hull
  (`massiveOpen`), for every `κ`. **`massivePair_causality`**: the cone pair (this field, the hull) has the causality of the model, `≤` and `≪`, on every
  open set. The cone on the line is the one contained in the cones in all directions.
* **On `E₀`** no open cone fits: **`e0_openConeField_eq_empty`**, an open cone field inside the hull has no vector on the BTZ line. With the timelike
  cones of the regular part and nothing on the line (`e0Open`), **`e0Pair_lt_iff`**: from a point off the line, `≪` of the pair is the `≪` of the model, on every open set.

## SCOPE (disclosed)

* Which `≪` a cone pair should have at a point without open cone is a question put to the author (OQ-217). Nothing here decides it: the statements on `E₀` are for a
  first point off the line, where a curve never meets the line, so that the chains of timelike arcs are the reading (B) of that question. Its reading (A), the interior of `≤`,
  gives the `≪` of `E₀` at every point: `modelField_le_iff` with `E0.lt_iff_mem_interior_le`. Reading (B) from a point of the line is by hand.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Complex Relation
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Causal

namespace SingularCone

open SingularSmooth MassAModelsInstance

variable {o : Option {κ : ℝ // 0 < κ}}

/-! ### The timelike cones of the regular part -/

theorem fst_pos_of_mem_modelOpen {z : ℂ} {v : V} (h : v ∈ modelOpen o z) : 0 < v.1 :=
  pos_of_mul_pos_left ((norm_nonneg _).trans_lt h) (norm_nonneg _)

theorem ne_zero_of_mem_modelOpen {z : ℂ} {v : V} (h : v ∈ modelOpen o z) : z ≠ 0 := by
  rintro rfl
  simp [modelOpen] at h

theorem modelOpen_subset (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : modelOpen o z ⊆ modelCone o z := fun v hv ↦ by
  have h1 := fst_pos_of_mem_modelOpen hv
  refine (mem_modelCone_iff_of_ne (ne_zero_of_mem_modelOpen hv)).2 ⟨?_, h1.le, le_of_lt hv⟩
  rintro rfl
  exact lt_irrefl _ h1

theorem modelOpen_isCone (o : Option {κ : ℝ // 0 < κ}) (z : ℂ) : IsCone (modelOpen o z) where
  smul k v hk hv := by
    change ‖coneForm o z (k • v)‖ < (k • v).1 * ‖z‖
    rw [coneForm_smul, norm_smul, Real.norm_of_nonneg hk.le, Prod.smul_fst, smul_eq_mul, mul_assoc]
    exact mul_lt_mul_of_pos_left hv hk
  add v w hv hw := by
    change ‖coneForm o z (v + w)‖ < (v + w).1 * ‖z‖
    rw [coneForm_add, Prod.fst_add, add_mul]
    exact (norm_add_le _ _).trans_lt (add_lt_add hv hw)

theorem isOpen_modelTimeVec (o : Option {κ : ℝ // 0 < κ}) : IsOpen (modelTimeVec o) := by
  have h1 : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ (p.1 : V) := FiberBundle.continuous_proj _ _
  have h2 := continuous_snd_tangent (V := V)
  exact isOpen_lt ((continuous_coneForm o).comp ((continuous_snd.comp h1).prodMk h2)).norm (by fun_prop)

/-! ### Relations of arcs -/

/-- The arcs of `U` read the cones over `U` only. -/
theorem coneLt_mono_on {S S' : Set (TangentBundle 𝓘(ℝ, V) V)} {U : Set V} (h : ∀ p : TangentBundle 𝓘(ℝ, V) V, p.1 ∈ U → p ∈ S → p ∈ S')
    {x y : V} (hxy : ConeLt S U x y) : ConeLt S' U x y := by
  refine TransGen.mono ?_ hxy
  rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
  exact ⟨γ, a, b, ⟨hγ.lt, hγ.mem, hγ.contMDiffAt, fun t ht ↦ h _ (hγ.mem t ht) (hγ.vel_mem t ht)⟩, rfl, rfl⟩

theorem isTimeArc_line {S : Set (TangentBundle 𝓘(ℝ, V) V)} {B : Set V} (hB : Convex ℝ B) {x y : V} (hx : x ∈ B) (hy : y ∈ B)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, (⟨x + s • (y - x), y - x⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S) : ConeLt S B x y := by
  refine .single ⟨fun s ↦ x + s • (y - x), 0, 1, ⟨zero_lt_one, fun s hs ↦ hB.add_smul_sub_mem hx hy hs,
    fun _ _ ↦ contMDiffAt_iff_contDiffAt.2 (by fun_prop), fun s hs ↦ ?_⟩, by simp, by simp⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) s := by
    simpa using ((hasDerivAt_id s).smul_const (y - x)).const_add x
  rw [vel_eq_of_hasDerivAt h1]
  exact hS s hs

/-- Near a parameter where an arc is off the line, its points are chronally related in the model, in any open set around. -/
theorem lt_near_of_arc {S : Set (TangentBundle 𝓘(ℝ, V) V)}
    (hSo : ∀ p : TangentBundle 𝓘(ℝ, V) V, (p.1 : V).2 ≠ 0 → (p ∈ S ↔ p ∈ modelTimeVec o)) {U : Set V} {γ : ℝ → V} {a b t : ℝ}
    (hγ : IsTimeArc S U γ a b) (ht : t ∈ Icc a b) (h0 : (γ t).2 ≠ 0) {N : Opens V} (htN : γ t ∈ N) :
    ∃ l u, l < t ∧ t < u ∧ ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, l < s → s < s' → s' < u → (modelCausality o).lt N (γ s) (γ s') := by
  obtain ⟨W, hW, hWne, hWr⟩ := modelLocal (o := o) h0
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hγ.continuousOn t ht ((N ⊓ W).isOpen.mem_nhds ⟨htN, hW⟩))
  refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
  refine (modelCausality o).lt_mono (inf_le_left : N ⊓ W ≤ N) ((hWr (N ⊓ W) inf_le_right _ _).2.1 ?_)
  refine coneLt_mono_on (S := S) (fun p hp hpS ↦ (hSo p (hWne _ hp.2)).1 hpS) (.single ⟨γ, s, s', ?_, rfl, rfl⟩)
  refine hγ.subarc hs.1 h2 hs'.2 fun q hq ↦ hsub ⟨?_, hs.1.trans hq.1, hq.2.trans hs'.2⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- The two sides near a point off the line. -/
theorem lt_local_off {S : Set (TangentBundle 𝓘(ℝ, V) V)}
    (hSo : ∀ p : TangentBundle 𝓘(ℝ, V) V, (p.1 : V).2 ≠ 0 → (p ∈ S ↔ p ∈ modelTimeVec o)) (p : V) (hp : p.2 ≠ 0) :
    ∃ W : Opens V, p ∈ W ∧ ∀ O ≤ W, ∀ x y, (modelCausality o).lt O x y → ConeLt S (O : Set V) x y := by
  obtain ⟨W, hW, hWne, hWr⟩ := modelLocal (o := o) hp
  exact ⟨W, hW, fun O hO x y hxy ↦ coneLt_mono_on (fun q hq hqS ↦ (hSo q (hWne _ (hO hq))).2 hqS) ((hWr O hO x y).2.2 hxy)⟩

/-- In a causally arc-connected spacetime, chronally related points of a causally convex set are so in every open set which contains it. -/
theorem lt_in_of_causallyConvexIn {M : Type*} [TopologicalSpace M] {C : Causality M} (hC : C.CausallyArcConnected)
    {W : Set M} {N : Opens M} (hW : C.CausallyConvexIn W ⊤) (hWN : W ⊆ N) {x y : M} (hx : x ∈ W) (hy : y ∈ W) (hxy : C.lt ⊤ x y) :
    C.lt N x y := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := (hC ⊤ le_rfl x y).2.1 hxy
  have hle : C.CausalCurveOn ⊤ γ 0 1 := hγ.causalCurveOn
  have hγN : C.ChronalCurveOn N γ 0 1 := CurveOn.restrict hγ le_rfl le_rfl le_top fun t ht ↦
    hWN (hW.2 _ hx _ hy (Causality.mem_diamond.2 ⟨hle.le_of_le le_rfl ht.1 ht.2, hle.le_of_le ht.1 ht.2 le_rfl⟩))
  exact hγN.lt_of_lt le_rfl zero_lt_one le_rfl

/-! ### `E₀` -/

/-- The timelike cones of the regular part of the model `o`, none on its line. -/
def regularOpen (o : Option {κ : ℝ // 0 < κ}) : OpenConeField V V where
  carrier := modelTimeVec o
  isCone x := modelOpen_isCone o x.2
  isOpen := isOpen_modelTimeVec o

theorem regularOpen_coneAt_eq_empty {x : V} (hx : x.2 = 0) : coneAt (regularOpen o).carrier x = ∅ :=
  eq_empty_of_forall_notMem fun _ hv ↦ ne_zero_of_mem_modelOpen (o := o) hv hx

/-- The timelike cones of the regular part with the hull. -/
def regularPair (o : Option {κ : ℝ // 0 < κ}) : ConePair V V where
  timelike := regularOpen o
  causal := modelField o
  subset p hp := by
    refine (mem_modelField (o := o)).2 ?_
    exact modelOpen_subset o _ (show (p.2 : V) ∈ modelOpen o (p.1 : V).2 from hp)

/-- The timelike cones of `E₀`: those of the regular part, none on the BTZ line. -/
def e0Open : OpenConeField V V := regularOpen none

/-- The timelike cones of `E₀` with the hull. -/
def e0Pair : ConePair V V := regularPair none

/-- **No open cone fits on the BTZ line**: an open cone field inside the hull has no vector there. -/
theorem e0_openConeField_eq_empty (Ω : OpenConeField V V) (h : Ω.carrier ⊆ (modelField none).carrier) {x : V} (hx : x.2 = 0) :
    coneAt Ω.carrier x = ∅ := by
  -- a vector at `x` is `(dt, 0)`
  have key : ∀ v : V, (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ Ω.carrier → v.2 = 0 := by
    intro v hv
    obtain ⟨e, he, hw⟩ := exists_unit v.2
    have he0 : e ≠ 0 := by rintro rfl; simp at he
    -- the same vector at `(t, -s e)`
    have hc : Continuous fun s : ℝ ↦ (⟨((x.1, -(s • e)) : V), v⟩ : TangentBundle 𝓘(ℝ, V) V) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (((x.1, -(s • e)) : V), v))
    have h0 : (⟨((x.1, -((0 : ℝ) • e)) : V), v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ Ω.carrier := by
      rwa [zero_smul, neg_zero, show ((x.1, 0) : V) = x from Prod.ext rfl hx.symm]
    have h1 := ((hc.tendsto 0).eventually (Ω.isOpen.mem_nhds h0)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
    have hs0' : (0 : ℝ) < s := hs0
    have h2 : v ∈ modelCone none (-(s • e)) := h hs
    have h3 : coneForm none (-(s • e)) v = (s * (‖v.2‖ + v.1)) • e := by
      simp only [coneForm, norm_neg, norm_smul, he, Real.norm_of_nonneg hs0'.le, mul_one]
      conv_lhs => rw [hw]
      rw [smul_neg, sub_neg_eq_add, smul_smul, smul_smul, ← add_smul]; ring_nf
    have h4 := h2.2.2
    have h5 := fst_pos_of_mem_modelCone h2
    rw [h3, norm_neg, norm_smul, norm_smul, he, mul_one, mul_one, Real.norm_of_nonneg hs0'.le,
      Real.norm_of_nonneg (by positivity)] at h4
    have h6 : s * ‖v.2‖ ≤ 0 := by linarith
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h6 hs0')
  refine eq_empty_of_forall_notMem fun (v : V) hv ↦ ?_
  have hv' : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ Ω.carrier := hv
  have hc : Continuous fun s : ℝ ↦ (⟨x, (v : V) + s • ((0, 1) : V)⟩ : TangentBundle 𝓘(ℝ, V) V) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).symm.continuous.comp (by fun_prop : Continuous fun s : ℝ ↦ (x, (v : V) + s • ((0, 1) : V)))
  have h1 := ((hc.tendsto 0).eventually (Ω.isOpen.mem_nhds (by simpa using hv'))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨s, hs, hs0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := key _ hs
  rw [Prod.snd_add, key _ hv', zero_add] at h2
  have h3 : (s : ℂ) = 0 := by simpa using h2
  exact (ne_of_gt hs0) (by exact_mod_cast h3)

/-- **On `E₀`, from a point off the BTZ line, the chains of timelike arcs give the `≪` of the model**, on every open set. -/
theorem e0Pair_lt_iff {U : Opens V} {x y : V} (hx : x.2 ≠ 0) :
    e0Pair.causality.lt U x y ↔ (modelCausality none).lt U x y := by
  have hSo : ∀ p : TangentBundle 𝓘(ℝ, V) V, (p.1 : V).2 ≠ 0 → (p ∈ modelTimeVec none ↔ p ∈ modelTimeVec none) := fun _ _ ↦ Iff.rfl
  constructor
  · intro h
    have step : ∀ a b, TimeStep e0Pair.timelike.carrier (U : Set V) a b → (modelCausality none).lt U a b := by
      rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
      have hc : CurveOn (modelCausality none).lt U γ a b := by
        refine ⟨hγ.mem, fun t ht N _ htN ↦ ?_⟩
        have h0 : (γ t).2 ≠ 0 := ne_zero_of_mem_modelOpen (o := none) (hγ.vel_mem t ht)
        exact lt_near_of_arc hSo hγ ht h0 htN
      exact hc.rel_of_lt (modelCausality none).isRelFamily_lt le_rfl hγ.lt le_rfl
    have h' : TransGen (TimeStep e0Pair.timelike.carrier (U : Set V)) x y := h
    induction h' with
    | single h1 => exact step _ _ h1
    | tail h1 h2 ih => exact (modelCausality none).lt_trans (ih h1) (step _ _ h2)
  · intro h
    obtain ⟨c, hc, rfl, rfl⟩ := ((modelCausality_causallyArcConnected none U le_top x y).2).1 h
    have hR := e0Pair.precausality.isRelFamily_lt
    -- the curve stays off the line
    have hne : ∀ t ∈ Icc (0 : ℝ) 1, (c t).2 ≠ 0 := by
      intro t ht h0
      have hle : (modelCausality none).le ⊤ (c 0) (c t) := (modelCausality none).le_mono le_top
        (hc.causalCurveOn.le_of_le le_rfl ht.1 ht.2)
      rw [modelCausality_le_top] at hle
      exact hx ((E0.le_axis_iff' (p := c t) h0).1 (E0.le_top_iff.1 hle)).1
    exact (curveOn_of_ne hc hR hne fun p hp ↦ lt_local_off hSo p hp).rel_of_lt hR le_rfl zero_lt_one le_rfl

/-! ### `E_κ` -/

section Massive

variable {κ : {κ : ℝ // 0 < κ}}

variable (κ) in
/-- The slope of the timelike cone on the line of `E_κ`: `min(1, 2π/κ)`. -/
def innerSlope : ℝ := min 1 (2 * Real.pi / κ.1)

theorem innerSlope_pos : 0 < innerSlope κ := lt_min one_pos (div_pos (by positivity) κ.2)

theorem innerSlope_le_one : innerSlope κ ≤ 1 := min_le_left _ _

/-- `|Re u + iλ Im u| ≤ |u| / μ`, `λ = κ/2π`, `μ = min(1, 1/λ)`. -/
theorem norm_coneForm_le (z : ℂ) (v : V) : innerSlope κ * ‖coneForm (some κ) z v‖ ≤ ‖v.2‖ * ‖z‖ := by
  set l := κ.1 / (2 * Real.pi) with hl
  have hl0 : 0 < l := div_pos κ.2 (by positivity)
  have hμ0 := innerSlope_pos (κ := κ)
  have h1 : innerSlope κ * l ≤ 1 := by
    have : innerSlope κ ≤ l⁻¹ := by rw [hl, inv_div]; exact min_le_right _ _
    calc _ ≤ l⁻¹ * l := mul_le_mul_of_nonneg_right this hl0.le
      _ = 1 := inv_mul_cancel₀ hl0.ne'
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h2 := norm_sq_stretch l (v.2 * conj z)
  have h3 := re_im_sq z v.2
  have h4 : ‖coneForm (some κ) z v‖ ^ 2 = (v.2 * conj z).re ^ 2 + (l * (v.2 * conj z).im) ^ 2 := h2
  rw [mul_pow, mul_pow, h4, ← h3, mul_add]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hμ0.le innerSlope_le_one)
  · rw [← mul_pow, ← mul_assoc, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by positivity) h1)

/-- A vector of slope less than `μ` is timelike at every point off the line. -/
theorem mem_modelOpen_of_inner {v : V} (hv : ‖v.2‖ < innerSlope κ * v.1) {z : ℂ} (hz : z ≠ 0) : v ∈ modelOpen (some κ) z := by
  have h1 := norm_coneForm_le (κ := κ) z v
  have hz' := norm_pos_iff.2 hz
  have h2 : innerSlope κ * ‖coneForm (some κ) z v‖ < innerSlope κ * (v.1 * ‖z‖) := by
    rw [← mul_assoc]; exact h1.trans_lt (mul_lt_mul_of_pos_right hv hz')
  exact lt_of_mul_lt_mul_left h2 innerSlope_pos.le

/-- A vector of slope at most `μ` is in the hull at every point. -/
theorem mem_modelCone_of_inner {v : V} (hv0 : v ≠ 0) (hv : ‖v.2‖ ≤ innerSlope κ * v.1) (z : ℂ) : v ∈ modelCone (some κ) z := by
  have h0 : 0 ≤ v.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hv) innerSlope_pos
  have h1 : innerSlope κ ≤ slopeOf (some κ) := innerSlope_le_one.trans (le_max_left _ _)
  refine ⟨hv0, hv.trans (mul_le_mul_of_nonneg_right h1 h0), ?_⟩
  have h2 : innerSlope κ * ‖coneForm (some κ) z v‖ ≤ innerSlope κ * (v.1 * ‖z‖) := by
    rw [← mul_assoc]; exact (norm_coneForm_le z v).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  exact le_of_mul_le_mul_left h2 innerSlope_pos

theorem massive_coneAt_eq (z : ℂ) : {v : V | ‖v.2‖ < innerSlope κ * v.1 ∨ v ∈ modelOpen (some κ) z} =
    if z = 0 then slopeOpen ℂ (innerSlope κ) else modelOpen (some κ) z := by
  split_ifs with hz
  · ext v
    refine ⟨fun h ↦ h.resolve_right fun h' ↦ ne_zero_of_mem_modelOpen h' hz, Or.inl⟩
  · ext v
    exact ⟨fun h ↦ h.elim (fun h ↦ mem_modelOpen_of_inner h hz) id, Or.inr⟩

variable (κ) in
/-- **The timelike cones of `E_κ`**: those of the regular part, and `|w| < min(1, 2π/κ) dt` on the line. -/
def massiveOpen : OpenConeField V V where
  carrier := {p | ‖(p.2 : V).2‖ < innerSlope κ * (p.2 : V).1 ∨ (p.2 : V) ∈ modelOpen (some κ) (p.1 : V).2}
  isCone x := by
    have h : IsCone {v : V | ‖v.2‖ < innerSlope κ * v.1 ∨ v ∈ modelOpen (some κ) x.2} := by
      rw [massive_coneAt_eq]
      split_ifs
      · exact slopeOpen_isCone _
      · exact modelOpen_isCone _ _
    exact h
  isOpen := by
    have h2 := continuous_snd_tangent (V := V)
    have h3 : IsOpen {p : TangentBundle 𝓘(ℝ, V) V | ‖(p.2 : V).2‖ < innerSlope κ * (p.2 : V).1} :=
      isOpen_lt (continuous_snd.comp h2).norm (continuous_const.mul (continuous_fst.comp h2))
    exact h3.union (isOpen_modelTimeVec (some κ))

theorem massiveOpen_off (p : TangentBundle 𝓘(ℝ, V) V) (hp : (p.1 : V).2 ≠ 0) :
    p ∈ (massiveOpen κ).carrier ↔ p ∈ modelTimeVec (some κ) :=
  ⟨fun h ↦ h.elim (fun h ↦ mem_modelOpen_of_inner h hp) id, Or.inr⟩

variable (κ) in
/-- **The cone pair of `E_κ`**: the timelike cones, inside the closed hull. -/
def massivePair : ConePair V V where
  timelike := massiveOpen κ
  causal := modelField (some κ)
  subset p hp := by
    refine (mem_modelField (o := some κ)).2 ?_
    rcases hp with hp | hp
    · have h1 : 0 < (p.2 : V).1 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hp) innerSlope_pos.le
      exact mem_modelCone_of_inner (fun h ↦ by rw [h] at h1; exact lt_irrefl _ h1) hp.le _
    · exact modelOpen_subset _ _ hp

/-- The coordinates distort the distance of `E_κ` by at most `1/μ`: points with `|z' - z| < μ (t' - t)` are chronally related. -/
theorem massive_lt_of_inner {x y : V} (h : ‖(y - x).2‖ < innerSlope κ * (y - x).1) : (modelCausality (some κ)).lt ⊤ x y := by
  haveI : Fact (0 < κ.1) := ⟨κ.2⟩
  have hμ := innerSlope_pos (κ := κ)
  -- a causal curve in the time `|z' - z| / μ`
  set y' : V := (x.1 + ‖(y - x).2‖ / innerSlope κ, y.2) with hy'
  have h1 : (modelCausality (some κ)).le ⊤ x y' := by
    refine modelField_le_iff.1 (isLipCurve_segment convex_univ trivial trivial fun s _ ↦ ?_)
    by_cases h0 : y' - x = 0
    · exact Or.inr h0
    · refine Or.inl (mem_modelCone_of_inner h0 (le_of_eq ?_) _)
      have e1 : (y' - x).2 = (y - x).2 := rfl
      have e2 : (y' - x).1 = ‖(y - x).2‖ / innerSlope κ := by simp [hy']
      rw [e1, e2, mul_div_cancel₀ _ hμ.ne']
  rw [modelCausality_le_top] at h1
  have h2 := massive_le_top_iff.1 h1
  rw [modelCausality_lt_top]
  refine massive_lt_top_iff.2 (lt_of_le_of_lt h2 ?_)
  change x.1 + ‖(y - x).2‖ / innerSlope κ - x.1 < y.1 - x.1
  rw [add_sub_cancel_left, div_lt_iff₀ hμ, mul_comm]
  exact h

/-- A timelike arc of the pair joins chronally related points of the model. -/
theorem lt_of_massive_arc {U : Opens V} {γ : ℝ → V} {a b : ℝ} (hγ : IsTimeArc (massiveOpen κ).carrier (U : Set V) γ a b) :
    (modelCausality (some κ)).lt U (γ a) (γ b) := by
  have hc : CurveOn (modelCausality (some κ)).lt U γ a b := by
    refine ⟨hγ.mem, fun t ht N _ htN ↦ ?_⟩
    by_cases h0 : (γ t).2 = 0
    · -- near a point of the line the velocity stays in the cone of slope `μ`
      have hd : ContDiffAt ℝ 1 γ t := contMDiffAt_iff_contDiffAt.1 (hγ.contMDiffAt t ht)
      have hcd : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 γ s := hd.eventually (by simp)
      have hvel : ∀ s, ContDiffAt ℝ 1 γ s → vel V γ s = ⟨γ s, deriv γ s⟩ := fun s hs ↦
        vel_eq_of_hasDerivAt (hs.differentiableAt one_ne_zero).hasDerivAt
      have h1 : deriv γ t ∈ slopeOpen ℂ (innerSlope κ) := by
        have h2 := hγ.vel_mem t ht
        rw [hvel t hd] at h2
        exact h2.resolve_right fun h3 ↦ ne_zero_of_mem_modelOpen (o := some κ) h3 h0
      have hcont : ContinuousAt (deriv γ) t := by
        have h2 : ContinuousAt (fderiv ℝ γ) t := (hd.fderiv_right (m := 0) (by simp)).continuousAt
        exact (h2.clm_apply continuousAt_const : ContinuousAt (fun s ↦ fderiv ℝ γ s 1) t)
      have hev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 γ s ∧ deriv γ s ∈ slopeOpen ℂ (innerSlope κ) :=
        hcd.and (hcont.eventually ((isOpen_slopeOpen _).mem_nhds h1))
      obtain ⟨W, hW, hWN, hWc⟩ := modelCausality_stronglyCausal (some κ) (γ t) N (N.isOpen.mem_nhds htN)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hev.and (hd.continuousAt hW))
      have hin : ∀ s, t - δ < s → s < t + δ → s ∈ Metric.ball t δ := fun s h2 h3 ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      refine ⟨t - δ, t + δ, by linarith, by linarith, fun s _ s' _ h2 h3 h4 ↦ ?_⟩
      have h5 : γ s' - γ s ∈ slopeOpen ℂ (innerSlope κ) := by
        refine sub_mem_of_isTimeArc (S := {p : TangentBundle 𝓘(ℝ, V) V | (p.2 : V) ∈ slopeOpen ℂ (innerSlope κ)}) (U := univ)
          (slopeOpen_isCone _) (isOpen_slopeOpen _) (fun _ hp ↦ hp) ⟨h3, fun _ _ ↦ trivial, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
        · exact contMDiffAt_iff_contDiffAt.2 (hsub (hin q (h2.trans_le hq.1) (hq.2.trans_lt h4))).1.1
        · have h6 := (hsub (hin q (h2.trans_le hq.1) (hq.2.trans_lt h4))).1
          rw [hvel q h6.1]; exact h6.2
      exact lt_in_of_causallyConvexIn (modelCausality_causallyArcConnected _) hWc hWN
        (hsub (hin s h2 (h3.trans h4))).2 (hsub (hin s' (h2.trans h3) h4)).2 (massive_lt_of_inner h5)
    · exact lt_near_of_arc massiveOpen_off hγ ht h0 htN
  exact hc.rel_of_lt (modelCausality (some κ)).isRelFamily_lt le_rfl hγ.lt le_rfl

/-- On `E_κ` a radial vector of slope less than `1` is timelike off the line. -/
theorem radial_mem_modelOpen {v : V} (hv : ‖v.2‖ < v.1) {z : ℂ} (hz : z ≠ 0) {s : ℝ} (hs : z = s • v.2) : v ∈ modelOpen (some κ) z := by
  have h3 : v.2 * conj z = ((s * ‖v.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hs, real_smul, map_mul, conj_ofReal]
    calc v.2 * ((s : ℂ) * conj v.2) = s * (v.2 * conj v.2) := by ring
      _ = _ := by rw [mul_conj, normSq_eq_norm_sq]; push_cast; ring
  have h4 : ‖coneForm (some κ) z v‖ = ‖v.2‖ * ‖z‖ := by
    change ‖stretch _ (v.2 * conj z)‖ = _
    rw [h3, stretch_ofReal, norm_real, hs, norm_mul, norm_pow, norm_norm, norm_smul]; ring
  change ‖coneForm (some κ) z v‖ < v.1 * ‖z‖
  rw [h4]
  exact mul_lt_mul_of_pos_right hv (norm_pos_iff.2 hz)

/-- **To and from a point of the line**: two chronally related points, one of them on the line, are joined by timelike arcs in every open convex set
which contains them. The slope is reduced below `min(1, 2π/κ)` before the line is reached. -/
theorem coneLt_line {x y : V} (h : x.2 = 0 ∨ y.2 = 0) (hxy : ‖(y - x).2‖ < (y - x).1) {B : Opens V} (hB : Convex ℝ (B : Set V))
    (hx : x ∈ B) (hy : y ∈ B) : ConeLt (massiveOpen κ).carrier (B : Set V) x y := by
  have hμ := innerSlope_pos (κ := κ)
  have hμ1 := innerSlope_le_one (κ := κ)
  set w := (y - x).2 with hw
  set d := (y - x).1 with hd
  have hd0 : 0 < d := (norm_nonneg _).trans_lt hxy
  by_cases hw0 : w = 0
  · -- a vertical segment
    refine isTimeArc_line hB hx hy fun s _ ↦ Or.inl ?_
    change ‖(y - x).2‖ < innerSlope κ * (y - x).1
    rw [← hw, hw0, norm_zero]; exact mul_pos hμ hd0
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  -- the slow piece lasts `δ` and covers the part `η` of the radius
  let η : ℝ → ℝ := fun δ ↦ innerSlope κ * δ / (2 * ‖w‖)
  rcases h with h | h
  · -- from the line
    let m : ℝ → V := fun δ ↦ x + (δ, (η δ) • w)
    have hmc : Continuous m := by simp only [m, η]; fun_prop
    have hm0 : m 0 = x := by simp [m, η]
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), m δ ∈ B ∧ δ < d - ‖w‖ ∧ η δ < 1 := by
      refine ((hmc.tendsto 0).eventually (B.isOpen.mem_nhds (by rwa [hm0]))).filter_mono nhdsWithin_le_nhds |>.and ?_
      refine (((continuous_id.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simp; linarith : (id (0 : ℝ)) < d - ‖w‖))).and ?_).filter_mono
        nhdsWithin_le_nhds
      have : Continuous η := by simp only [η]; fun_prop
      exact (this.tendsto 0).eventually (Iio_mem_nhds (by simp [η]))
    obtain ⟨δ, ⟨hmB, hδ1, hη1⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hδ0' : 0 < δ := hδ0
    have hη0 : 0 < η δ := by positivity
    have hηw : η δ * ‖w‖ = innerSlope κ * δ / 2 := by simp only [η]; field_simp
    have hyx : y = x + (d, w) := by rw [hd, hw]; exact (add_sub_cancel x y).symm
    refine TransGen.trans (b := m δ) (isTimeArc_line hB hx hmB fun s _ ↦ Or.inl ?_) (isTimeArc_line hB hmB hy fun s hs ↦ ?_)
    · have e : m δ - x = (δ, (η δ) • w) := add_sub_cancel_left _ _
      change ‖(m δ - x).2‖ < innerSlope κ * (m δ - x).1
      rw [e]
      change ‖(η δ) • w‖ < innerSlope κ * δ
      rw [norm_smul, Real.norm_of_nonneg hη0.le, hηw]
      linarith [mul_pos hμ hδ0']
    · have e : y - m δ = (d - δ, (1 - η δ) • w) := by
        rw [hyx]
        change x + (d, w) - (x + (δ, (η δ) • w)) = _
        rw [add_sub_add_left_eq_sub, Prod.mk_sub_mk, sub_smul, one_smul]
      have hz : (m δ + s • (y - m δ)).2 = (η δ + s * (1 - η δ)) • w := by
        rw [e]
        change (x.2 + (η δ) • w) + s • ((1 - η δ) • w) = _
        rw [h, zero_add, smul_smul, ← add_smul]
      have hc : 0 < η δ + s * (1 - η δ) := by nlinarith [hs.1, mul_nonneg hs.1 (sub_nonneg.2 hη1.le)]
      refine Or.inr (radial_mem_modelOpen (s := (η δ + s * (1 - η δ)) / (1 - η δ)) ?_ ?_ ?_)
      · change ‖(y - m δ).2‖ < (y - m δ).1
        rw [e]
        change ‖(1 - η δ) • w‖ < d - δ
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith
      · change (m δ + s • (y - m δ)).2 ≠ 0
        rw [hz]; exact smul_ne_zero hc.ne' hw0
      · change (m δ + s • (y - m δ)).2 = _ • (y - m δ).2
        rw [hz, e]
        change _ = _ • ((1 - η δ) • w)
        rw [smul_smul, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - η δ ≠ 0)]
  · -- to the line
    let m : ℝ → V := fun δ ↦ y - (δ, (η δ) • w)
    have hmc : Continuous m := by simp only [m, η]; fun_prop
    have hm0 : m 0 = y := by simp [m, η]
    have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), m δ ∈ B ∧ δ < d - ‖w‖ ∧ η δ < 1 := by
      refine ((hmc.tendsto 0).eventually (B.isOpen.mem_nhds (by rwa [hm0]))).filter_mono nhdsWithin_le_nhds |>.and ?_
      refine (((continuous_id.tendsto (0 : ℝ)).eventually (Iio_mem_nhds (by simp; linarith : (id (0 : ℝ)) < d - ‖w‖))).and ?_).filter_mono
        nhdsWithin_le_nhds
      have : Continuous η := by simp only [η]; fun_prop
      exact (this.tendsto 0).eventually (Iio_mem_nhds (by simp [η]))
    obtain ⟨δ, ⟨hmB, hδ1, hη1⟩, hδ0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hδ0' : 0 < δ := hδ0
    have hη0 : 0 < η δ := by positivity
    have hηw : η δ * ‖w‖ = innerSlope κ * δ / 2 := by simp only [η]; field_simp
    have hxy' : x = y - (d, w) := by rw [hd, hw]; exact (sub_sub_cancel y x).symm
    refine TransGen.trans (b := m δ) (isTimeArc_line hB hx hmB fun s hs ↦ ?_) (isTimeArc_line hB hmB hy fun s _ ↦ Or.inl ?_)
    · have e : m δ - x = (d - δ, (1 - η δ) • w) := by
        rw [hxy']
        change y - (δ, (η δ) • w) - (y - (d, w)) = _
        rw [sub_sub_sub_cancel_left, Prod.mk_sub_mk, sub_smul, one_smul]
      have hx2 : x.2 = -w := by rw [hw, Prod.snd_sub, h, zero_sub, neg_neg]
      have hz : (x + s • (m δ - x)).2 = (-(1 - s * (1 - η δ))) • w := by
        rw [e]
        change x.2 + s • ((1 - η δ) • w) = _
        rw [hx2, smul_smul, neg_smul, sub_smul, one_smul]; abel
      have hc : 0 < 1 - s * (1 - η δ) := by nlinarith [hs.2, mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 hη1.le)]
      refine Or.inr (radial_mem_modelOpen (s := (-(1 - s * (1 - η δ))) / (1 - η δ)) ?_ ?_ ?_)
      · change ‖(m δ - x).2‖ < (m δ - x).1
        rw [e]
        change ‖(1 - η δ) • w‖ < d - δ
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith
      · change (x + s • (m δ - x)).2 ≠ 0
        rw [hz]; exact smul_ne_zero (neg_ne_zero.2 hc.ne') hw0
      · change (x + s • (m δ - x)).2 = _ • (m δ - x).2
        rw [hz, e]
        change _ = _ • ((1 - η δ) • w)
        rw [smul_smul, div_mul_cancel₀ _ (by linarith : (1 : ℝ) - η δ ≠ 0)]
    · have e : y - m δ = (δ, (η δ) • w) := sub_sub_cancel _ _
      change ‖(y - m δ).2‖ < innerSlope κ * (y - m δ).1
      rw [e]
      change ‖(η δ) • w‖ < innerSlope κ * δ
      rw [norm_smul, Real.norm_of_nonneg hη0.le, hηw]
      linarith [mul_pos hμ hδ0']

/-- **`≪` of the pair of `E_κ` is the `≪` of the model, on every open set.** -/
theorem massivePair_lt_iff {U : Opens V} {x y : V} :
    (massivePair κ).causality.lt U x y ↔ (modelCausality (some κ)).lt U x y := by
  constructor
  · intro h
    have h' : TransGen (TimeStep (massiveOpen κ).carrier (U : Set V)) x y := h
    clear h
    induction h' with
    | single h1 =>
      obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h1
      exact lt_of_massive_arc hγ
    | tail _ h2 ih =>
      obtain ⟨γ, a, b, hγ, h3, rfl⟩ := h2
      exact (modelCausality (some κ)).lt_trans ih (h3 ▸ lt_of_massive_arc hγ)
  · intro h
    obtain ⟨c, hc, rfl, rfl⟩ := ((modelCausality_causallyArcConnected (some κ) U le_top x y).2).1 h
    have hR := (massivePair κ).precausality.isRelFamily_lt
    have hcont : ContinuousOn c (Icc 0 1) := hc.continuousOn (modelCausality (some κ)).isRelFamily_lt
    refine CurveOn.rel_of_lt hR (c := c) (a := 0) (b := 1) ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩ le_rfl zero_lt_one le_rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 N.isOpen _ htN
    let B : Opens V := ⟨Metric.ball (c t) δ, Metric.isOpen_ball⟩
    have hBN : B ≤ N := hball
    have hBc : Convex ℝ (B : Set V) := convex_ball _ _
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht B (hBN.trans hN) (Metric.mem_ball_self hδ)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ hR.mono hBN ?_⟩
    have hsub : Icc s s' ⊆ Icc 0 1 := Icc_subset_Icc hs.1 hs'.2
    have hB : ∀ q ∈ Icc s s', c q ∈ B := by
      intro q hq
      rcases hq.1.eq_or_lt with rfl | h4
      · exact (modelCausality (some κ)).lt_mem_left (hrel s hs s' hs' h1 h2 h3)
      · exact (modelCausality (some κ)).lt_mem_right (hrel s hs q (hsub hq) h1 h4 (hq.2.trans_lt h3))
    have hseg : ∀ q ∈ Icc s s', ∀ q' ∈ Icc s s', q < q' → ((c q).2 = 0 ∨ (c q').2 = 0) →
        ConeLt (massiveOpen κ).carrier (B : Set V) (c q) (c q') := fun q hq q' hq' h4 h5 ↦
      coneLt_line h5 ((massive_line h5).2.1 ((modelCausality (some κ)).lt_mono le_top
        (hc.lt_of_lt (hsub hq).1 h4 (hsub hq').2))) hBc (hB q hq) (hB q' hq')
    by_cases hex : ∃ q ∈ Icc s s', (c q).2 = 0
    · obtain ⟨q₀, hq₀, h0⟩ := hex
      have ms : s ∈ Icc s s' := ⟨le_rfl, h2.le⟩
      have ms' : s' ∈ Icc s s' := ⟨h2.le, le_rfl⟩
      rcases hq₀.1.eq_or_lt with h5 | h5
      · subst h5
        exact hseg s ms s' ms' h2 (Or.inl h0)
      · rcases hq₀.2.eq_or_lt with h6 | h6
        · rw [← h6]; exact hseg s ms q₀ hq₀ h5 (Or.inr h0)
        · exact TransGen.trans (hseg s ms q₀ hq₀ h5 (Or.inr h0)) (hseg q₀ hq₀ s' ms' h6 (Or.inl h0))
    · push Not at hex
      have h4 : CurveOn (modelCausality (some κ)).lt B c s s' := CurveOn.restrict hc hs.1 hs'.2 (hBN.trans hN) hB
      exact (curveOn_of_ne h4 hR hex fun p hp ↦ lt_local_off massiveOpen_off p hp).rel_of_lt hR le_rfl h2 le_rfl

/-- **The cone pair of `E_κ` has the causality of `E_κ`**, `κ > 0`: `≤` by the closed hull, `≪` by the timelike cones, singular line included. -/
theorem massivePair_causality : (massivePair κ).causality = modelCausality (some κ) :=
  causality_eq_of_toPrecausality (Precausality.ext (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext modelField_le_iff)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ propext massivePair_lt_iff))

end Massive

end SingularCone

end Causal
