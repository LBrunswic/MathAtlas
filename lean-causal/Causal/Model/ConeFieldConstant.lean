import Causal.Cone.Limit
import Causal.Model.NoNullCut
import Causal.Flat.IsomCausal

/-!
# Constant cones on a normed space: Minkowski space and the wide pair

Target `T-cone-causality`, step (d). No label of ETT is certified; cited: `ex:causalities_lines` — `ETT.tex:265`,
item 5.

On a normed space `V`, seen as a manifold modelled on itself, a closed cone `K` and an open convex cone `Ω ⊆ K`
give a constant cone pair `constPair`.

* `constPair_le_iff_of_convex`, `constPair_lt_iff_of_convex`: on a convex open `U`, `x ≤_U y` iff `y - x ∈ K ∪ {0}`
  and `x ≪_U y` iff `y - x ∈ Ω` (with `x, y ∈ U`). In any dimension.
* `constPair_causality_eq`: so a causality given by these cones on the convex open sets is that of the pair.
* `slopePair a b` on `ℝ × F`, `0 < a ≤ b`: `‖dx‖ < a dt` inside `‖dx‖ ≤ b dt`.
* `slopePair_one_one_causality`: **the causality of Minkowski's cones is `Causal.minkowski n`**, `≤` and `≪`, on
  every open set.
* `slopePair_one_two_causality`: **the pair `‖dx‖ < dt`, `‖dx‖ ≤ 2 dt` gives `Causal.wideMinkowski n`.**
* `slopePair_self_eq_ofOpen`: `‖dx‖ ≤ a dt` is the closed hull of `‖dx‖ < a dt`.
* `slopePair_one_two_not_pushUp`: the causality of a cone pair need not have push-up.

## Hypothesis checklist

| | here |
|---|---|
| finite dimension | not used for the constant pairs; `Causal.minkowski n` has it |

## SCOPE (disclosed)

* The cones are given by a norm on `F`; no quadratic form enters. That the causality of a continuous Lorentzian metric is
  that of its cones is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u

/-! ### Constant pairs -/

section Const

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The second component of a tangent vector of `V`, continuous. -/
theorem continuous_snd_tangent : Continuous fun p : TangentBundle 𝓘(ℝ, V) V ↦ (p.2 : V) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous

/-- The constant closed cone field `K`. -/
def constClosed (K : Set V) (hK : IsCone K) (hr : K = univ ∨ IsRegularCone K) (hcl : IsClosed (K ∪ {0})) :
    ClosedConeField V V where
  carrier := {p | (p.2 : V) ∈ K}
  isCone _ := hK
  full_or_regular _ := hr
  isClosed := hcl.preimage continuous_snd_tangent

/-- The constant open cone field `Ω`. -/
def constOpen (Ω : Set V) (hΩ : IsCone Ω) (ho : IsOpen Ω) : OpenConeField V V where
  carrier := {p | (p.2 : V) ∈ Ω}
  isCone _ := hΩ
  isOpen := ho.preimage continuous_snd_tangent

/-- A constant cone pair on a normed space. -/
def constPair (Ω K : Set V) (hΩ : IsCone Ω) (ho : IsOpen Ω) (hK : IsCone K) (hr : K = univ ∨ IsRegularCone K)
    (hcl : IsClosed (K ∪ {0})) (h : Ω ⊆ K) : ConePair V V :=
  ⟨constOpen Ω hΩ ho, constClosed K hK hr hcl, fun _ hp ↦ h hp⟩

variable {S : Set (TangentBundle 𝓘(ℝ, V) V)} {T U : Set V} {x y : V}

/-- A segment is a `C¹` arc. -/
theorem isTimeArc_segment (hS : ∀ z, (⟨z, y - x⟩ : TangentBundle 𝓘(ℝ, V) V) ∈ S) (hU : Convex ℝ U) (hx : x ∈ U)
    (hy : y ∈ U) : IsTimeArc S U (fun t : ℝ ↦ x + t • (y - x)) 0 1 where
  lt := zero_lt_one
  mem _ ht := hU.add_smul_sub_mem hx hy ht
  contMDiffAt _ _ := contMDiffAt_iff_contDiffAt.2 (by fun_prop)
  vel_mem t _ := by
    have : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    rw [vel_eq_of_hasDerivAt this]
    exact hS _

/-- **The increment of a causal curve of constant cones lies in the closed cone**, in every open set. -/
theorem sub_mem_of_isLipCurve {K : Set V} (hK : IsCone K) (hr : K = univ ∨ IsRegularCone K)
    (hcl : IsClosed (K ∪ {0})) (hS : ∀ p ∈ S, (p.2 : V) ∈ K ∪ {0}) {γ : ℝ → V} {a b : ℝ}
    (h : IsLipCurve S U γ a b) : γ b - γ a ∈ K ∪ {0} := by
  by_contra hcon
  obtain ⟨p, hp1, hp2⟩ := exists_form_neg hK hcl hr hcon
  have hmono : MonotoneOn (fun t ↦ p (γ t)) (Icc a b) := by
    refine monotoneOn_of_ae_deriv_nonneg (fun t ht ↦ ?_) (h.vel_mem.mono fun t h' ht ↦ ?_)
    · exact (h.lip t ht).comp_vec (contMDiffAt_iff_contDiffAt.2 p.contDiff.contDiffAt)
    · obtain ⟨h1, h2⟩ := h' ht
      have h3 := (mdifferentiableAt_iff_differentiableAt.1 h1).hasDerivAt
      have h4 : HasDerivAt (fun t ↦ p (γ t)) (p (deriv γ t)) t := p.hasFDerivAt.comp_hasDerivAt t h3
      rw [h4.deriv]
      rw [vel_eq_of_hasDerivAt h3] at h2
      rcases hS _ h2 with h5 | h5
      · exact (hp1 _ h5).le
      · have : deriv γ t = 0 := h5
        rw [this, map_zero]
  have := hmono (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h.le
  rw [map_sub] at hp2
  linarith

/-- **The increment of a timelike arc of constant cones lies in the open cone**, in every open set. -/
theorem sub_mem_of_isTimeArc {Ω : Set V} (hΩ : IsCone Ω) (ho : IsOpen Ω) (hS : ∀ p ∈ S, (p.2 : V) ∈ Ω)
    {γ : ℝ → V} {a b : ℝ} (h : IsTimeArc S U γ a b) : γ b - γ a ∈ Ω := by
  by_contra hcon
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hΩ.convex ho hcon
  have hder : ∀ t ∈ Icc a b, HasDerivAt (fun t ↦ f (γ t)) (f (deriv γ t)) t ∧ deriv γ t ∈ Ω := fun t ht ↦ by
    have h1 := (mdifferentiableAt_iff_differentiableAt.1
      ((h.contMDiffAt t ht).mdifferentiableAt one_ne_zero)).hasDerivAt
    refine ⟨f.hasFDerivAt.comp_hasDerivAt t h1, ?_⟩
    have := hS _ (h.vel_mem t ht)
    rwa [vel_eq_of_hasDerivAt h1] at this
  set w := γ b - γ a with hw
  -- `f ≤ 0` on `Ω` and `0 ≤ f w`
  have h0 : 0 ≤ f w := by
    have ha := (hder a ⟨le_rfl, h.lt.le⟩).2
    have : Tendsto (fun k : ℝ ↦ k * f (deriv γ a)) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun k : ℝ ↦ k * f (deriv γ a)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine le_of_tendsto this ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    have := hf _ (hΩ.smul hk ha)
    rw [map_smul, smul_eq_mul] at this
    exact this.le
  have hneg : ∀ v ∈ Ω, f v < 0 := by
    have hle : ∀ v ∈ Ω, f v ≤ 0 := by
      intro v hv
      by_contra hpos
      rw [not_le] at hpos
      have := hf _ (hΩ.smul (show 0 < (f w + 1) / f v by positivity) hv)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    intro v hv
    refine (hle v hv).lt_of_ne fun hv0 ↦ ?_
    have hf0 : ∀ u, f u ≤ 0 := by
      intro u
      have hc : Continuous fun s : ℝ ↦ v + s • u := by fun_prop
      have hmem : (fun s : ℝ ↦ v + s • u) ⁻¹' Ω ∈ 𝓝[>] (0 : ℝ) :=
        nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds (ho.mem_nhds (by simpa using hv)))
      obtain ⟨s, hs1, hs2⟩ := (Filter.inter_mem hmem self_mem_nhdsWithin |> Filter.nonempty_of_mem)
      have := hle _ hs1
      rw [map_add, hv0, map_smul, zero_add, smul_eq_mul] at this
      by_contra hu
      exact absurd (mul_pos hs2 (not_le.1 hu)) (not_lt.2 this)
    have h1 := hf v hv
    exact absurd (h1.trans_le (hf0 w)) (by rw [hv0]; exact lt_irrefl _)
  have hanti : StrictAntiOn (fun t ↦ f (γ t)) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a b)
      (fun t ht ↦ (hder t ht).1.continuousAt.continuousWithinAt) fun t ht ↦ ?_
    have ht' := interior_subset ht
    rw [(hder t ht').1.deriv]
    exact hneg _ (hder t ht').2
  have := hanti (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) h.lt
  rw [hw, map_sub] at h0
  simp only at this
  linarith

variable {Ω K : Set V} {hΩ : IsCone Ω} {ho : IsOpen Ω} {hK : IsCone K} {hr : K = univ ∨ IsRegularCone K}
  {hcl : IsClosed (K ∪ {0})} {hΩK : Ω ⊆ K}

/-- **On a convex open set, `≤` of a constant pair is the closed cone.** -/
theorem constPair_le_iff_of_convex {U : Opens V} (hU : Convex ℝ (U : Set V)) :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.le U x y ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ K ∪ {0} := by
  constructor
  · intro h
    refine ⟨Precausality.le_mem_left _ h, Precausality.le_mem_right _ h, ?_⟩
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
    exact sub_mem_of_isLipCurve hK hr hcl (fun p hp ↦ hp) hγ
  · rintro ⟨hx, hy, h⟩
    exact ⟨_, 0, 1, (isTimeArc_segment (fun z ↦ h) hU hx hy).isLipCurve, by simp, by simp⟩

/-- **On a convex open set, `≪` of a constant pair is the open cone.** -/
theorem constPair_lt_iff_of_convex {U : Opens V} (hU : Convex ℝ (U : Set V)) :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.lt U x y ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ Ω := by
  constructor
  · intro h
    refine ⟨Precausality.lt_mem_left _ h, Precausality.lt_mem_right _ h, ?_⟩
    have step : ∀ x y, TimeStep (constPair Ω K hΩ ho hK hr hcl hΩK).timelike.carrier (U : Set V) x y → y - x ∈ Ω := by
      rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
      exact sub_mem_of_isTimeArc hΩ ho (fun p hp ↦ hp) hγ
    have h' : TransGen (TimeStep (constPair Ω K hΩ ho hK hr hcl hΩK).timelike.carrier (U : Set V)) x y := h
    clear h
    induction h' with
    | single h => exact step _ _ h
    | tail _ h ih => simpa using hΩ.add (step _ _ h) ih
  · rintro ⟨hx, hy, h⟩
    exact .single ⟨_, 0, 1, isTimeArc_segment (fun z ↦ h) hU hx hy, by simp, by simp⟩

/-- **A causality which is the cones `Ω`, `K` on the convex open sets is the causality of the pair.** -/
theorem constPair_causality_eq {C : Causality V}
    (hle : ∀ U : Opens V, Convex ℝ (U : Set V) → ∀ x y, C.le U x y ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ K ∪ {0})
    (hlt : ∀ U : Opens V, Convex ℝ (U : Set V) → ∀ x y, C.lt U x y ↔ x ∈ U ∧ y ∈ U ∧ y - x ∈ Ω) :
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality = C := by
  refine Causality.eq_of_agree_on_basis {O | Convex ℝ (O : Set V)} (fun W x hx ↦ ?_)
    (constPair Ω K hΩ ho hK hr hcl hΩK).causality.glues C.glues fun O hO x y ↦
      ⟨(constPair_le_iff_of_convex hO).trans (hle O hO x y).symm,
        (constPair_lt_iff_of_convex hO).trans (hlt O hO x y).symm⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 W.isOpen x hx
  exact ⟨⟨Metric.ball x ε, Metric.isOpen_ball⟩, convex_ball x ε, hb, Metric.mem_ball_self hε⟩

end Const

/-! ### Cones of given slope on `ℝ × F` -/

section Slope

variable (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The open cone `‖dx‖ < a dt`. -/
def slopeOpen (a : ℝ) : Set (ℝ × F) := {v | ‖v.2‖ < a * v.1}

/-- The closed cone `‖dx‖ ≤ b dt`, the origin removed. -/
def slopeClosed (b : ℝ) : Set (ℝ × F) := {v | v ≠ 0 ∧ ‖v.2‖ ≤ b * v.1}

variable {F}

omit [NormedSpace ℝ F] in
theorem slopeClosed_union_zero (b : ℝ) : slopeClosed F b ∪ {0} = {v | ‖v.2‖ ≤ b * v.1} := by
  ext v
  by_cases h : v = 0
  · subst h; simp
  · simp [slopeClosed, h]

theorem slopeOpen_isCone (a : ℝ) : IsCone (slopeOpen F a) where
  smul k v hk hv := by
    simp only [slopeOpen, mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos hk, smul_eq_mul] at hv ⊢
    nlinarith [mul_lt_mul_of_pos_left hv hk]
  add v w hv hw := by
    simp only [slopeOpen, mem_setOf_eq, Prod.fst_add, Prod.snd_add] at hv hw ⊢
    have := norm_add_le v.2 w.2
    nlinarith

omit [NormedSpace ℝ F] in
theorem isOpen_slopeOpen (a : ℝ) : IsOpen (slopeOpen F a) := isOpen_lt (by fun_prop) (by fun_prop)

omit [NormedSpace ℝ F] in
theorem fst_pos_of_slopeClosed {b : ℝ} (hb : 0 < b) {v : ℝ × F} (hv : v ∈ slopeClosed F b) : 0 < v.1 := by
  obtain ⟨h0, h⟩ := hv
  have h1 : 0 ≤ v.1 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) hb
  refine h1.lt_of_ne fun h2 ↦ h0 ?_
  rw [← h2, mul_zero] at h
  exact Prod.ext h2.symm (norm_le_zero_iff.1 h)

theorem slopeClosed_isCone {b : ℝ} (hb : 0 < b) : IsCone (slopeClosed F b) where
  smul k v hk hv := by
    refine ⟨smul_ne_zero hk.ne' hv.1, ?_⟩
    have := mul_le_mul_of_nonneg_left hv.2 hk.le
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_eq_mul]
    linarith
  add v w hv hw := by
    have h1 := fst_pos_of_slopeClosed hb hv
    have h2 := fst_pos_of_slopeClosed hb hw
    refine ⟨fun h ↦ ?_, ?_⟩
    · have : v.1 + w.1 = 0 := congrArg Prod.fst h
      linarith
    · have h3 := norm_add_le v.2 w.2
      have h4 := hv.2
      have h5 := hw.2
      simp only [Prod.fst_add, Prod.snd_add]
      linarith

theorem slopeClosed_isRegular {b : ℝ} (hb : 0 < b) : IsRegularCone (slopeClosed F b) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ F, fun _ hv ↦ fst_pos_of_slopeClosed hb hv⟩

omit [NormedSpace ℝ F] in
theorem isClosed_slopeClosed (b : ℝ) : IsClosed (slopeClosed F b ∪ {0}) := by
  rw [slopeClosed_union_zero]
  exact isClosed_le (by fun_prop) (by fun_prop)

omit [NormedSpace ℝ F] in
theorem slopeOpen_subset {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : slopeOpen F a ⊆ slopeClosed F b := by
  intro v hv
  have h1 : 0 < v.1 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hv) ha.le
  exact ⟨fun h ↦ by simp [h] at h1, hv.le.trans (mul_le_mul_of_nonneg_right hab h1.le)⟩

variable (F) in
/-- **The cone pair `‖dx‖ < a dt`, `‖dx‖ ≤ b dt`** on `ℝ × F`, `0 < a ≤ b`. -/
def slopePair (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) : ConePair (ℝ × F) (ℝ × F) :=
  constPair (slopeOpen F a) (slopeClosed F b) (slopeOpen_isCone a) (isOpen_slopeOpen a)
    (slopeClosed_isCone (ha.trans_le hab)) (Or.inr (slopeClosed_isRegular (ha.trans_le hab)))
    (isClosed_slopeClosed b) (slopeOpen_subset ha hab)

/-- Wider slopes give wider pairs. -/
theorem slopePair_le {a b a' b' : ℝ} (ha : 0 < a) (hab : a ≤ b) (ha' : 0 < a') (hab' : a' ≤ b') (h : a ≤ a')
    (h' : b ≤ b') : (slopePair F a b ha hab).Le (slopePair F a' b' ha' hab') := by
  constructor
  · intro p hp
    have h1 : ‖(p.2 : ℝ × F).2‖ < a * (p.2 : ℝ × F).1 := hp
    have h2 := pos_of_mul_pos_right ((norm_nonneg _).trans_lt h1) ha.le
    exact h1.trans_le (mul_le_mul_of_nonneg_right h h2.le)
  · intro p hp
    have h2 := fst_pos_of_slopeClosed (ha.trans_le hab) hp
    exact ⟨hp.1, hp.2.trans (mul_le_mul_of_nonneg_right h' h2.le)⟩

/-- **`‖dx‖ ≤ a dt` is the closed hull of `‖dx‖ < a dt`.** -/
theorem slopePair_self_eq_ofOpen {a : ℝ} (ha : 0 < a) :
    slopePair F a a ha le_rfl = ConePair.ofOpen (slopePair F a a ha le_rfl).timelike := by
  have key : (slopePair F a a ha le_rfl).causal =
      ClosedConeField.hull (slopePair F a a ha le_rfl).timelike.carrier := by
    refine ClosedConeField.ext (Subset.antisymm ?_ (ClosedConeField.hull_subset (slopePair F a a ha le_rfl).subset))
    rintro ⟨x, (v : ℝ × F)⟩ hv D hD
    have hv' : v ≠ 0 ∧ ‖v.2‖ ≤ a * v.1 := hv
    have hc : Continuous fun s : ℝ ↦ (⟨x, v + s • ((1 : ℝ), (0 : F))⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) :=
      (FiberBundle.continuous_totalSpaceMk (ℝ × F) (TangentSpace 𝓘(ℝ, ℝ × F)) x).comp
        (by fun_prop : Continuous fun s : ℝ ↦ v + s • ((1 : ℝ), (0 : F)))
    have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have hmem : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, ℝ × F) (ℝ × F)) ∈ D.carrier ∪ zeroVec (ℝ × F) (ℝ × F) := by
      have h1 := D.isClosed.mem_of_tendsto ht (by
        filter_upwards [self_mem_nhdsWithin] with s hs
        refine Or.inl (hD ?_)
        change ‖(v + s • ((1 : ℝ), (0 : F))).2‖ < a * (v + s • ((1 : ℝ), (0 : F))).1
        have : 0 < a * s := mul_pos ha hs
        simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
          mul_one, mul_add]
        linarith [hv'.2])
      rw [zero_smul, add_zero] at h1
      exact h1
    exact hmem.resolve_right hv'.1
  exact ConePair.ext rfl key

end Slope

/-! ### Minkowski space and the wide pair -/

section Minkowski

variable (n : ℕ)

/-- **The causality of Minkowski's cones is `Causal.minkowski n`**: the cone pair `‖dx‖ < dt`, `‖dx‖ ≤ dt` on
`ℝ × ℝⁿ`, with `≤` by locally Lipschitz curves and `≪` by piecewise `C¹` timelike curves. -/
theorem slopePair_one_one_causality :
    (slopePair (EuclideanSpace ℝ (Fin n)) 1 1 one_pos le_rfl).causality = minkowski n := by
  refine constPair_causality_eq (fun U hU x y ↦ ?_) (fun U hU x y ↦ ?_)
  · rw [Flat.le_iff_of_convex hU, minkowski_le_top_iff, slopeClosed_union_zero]
    simp
  · rw [Flat.lt_iff_of_convex hU, minkowski_lt_top_iff]
    simp [slopeOpen]

/-- `≤` of the wide cones on a convex open set. -/
theorem wideCones_le_iff_of_convex {U : Opens (Minkowski n)} (hU : Convex ℝ (U : Set (Minkowski n)))
    {x y : Minkowski n} : (wideCones n).le U x y ↔ x ∈ U ∧ y ∈ U ∧ ‖y.2 - x.2‖ ≤ 2 * (y.1 - x.1) := by
  have hconv : Convex ℝ (((dilation n).symm.opensCongr U : Opens (Minkowski n)) : Set (Minkowski n)) := by
    intro p hp q hq s t hs ht hst
    have hm : ∀ z, z ∈ (dilation n).symm.opensCongr U ↔ dilation n z ∈ U := fun z ↦ by
      conv_lhs => rw [← (dilation n).symm_apply_apply z]
      exact mem_opensCongr (dilation n).symm
    have hp' := (hm p).1 hp
    have hq' := (hm q).1 hq
    have e : dilation n (s • p + t • q) = s • dilation n p + t • dilation n q := by
      refine Prod.ext rfl ?_
      change (2 : ℝ) • (s • p.2 + t • q.2) = s • ((2 : ℝ) • p.2) + t • ((2 : ℝ) • q.2)
      module
    refine (hm _).2 ?_
    rw [e]
    exact hU hp' hq' hs ht hst
  have h1 : (wideCones n).le U x y ↔
      (minkowski n).le ((dilation n).symm.opensCongr U) ((dilation n).symm x) ((dilation n).symm y) := Iff.rfl
  have hm : ∀ z, (dilation n).symm z ∈ (dilation n).symm.opensCongr U ↔ z ∈ U := fun z ↦
    mem_opensCongr (dilation n).symm
  rw [h1, Flat.le_iff_of_convex hconv, minkowski_le_top_iff, hm, hm, dilation_symm, dilation_symm]
  simp only [← smul_sub, norm_smul]
  norm_num
  intro _ _
  constructor <;> intro h <;> linarith

/-- **The pair `‖dx‖ < dt`, `‖dx‖ ≤ 2 dt` gives `Causal.wideMinkowski n`.** -/
theorem slopePair_one_two_causality :
    (slopePair (EuclideanSpace ℝ (Fin n)) 1 2 one_pos one_le_two).causality = wideMinkowski n := by
  refine constPair_causality_eq (fun U hU x y ↦ ?_) (fun U hU x y ↦ ?_)
  · rw [slopeClosed_union_zero]
    exact wideCones_le_iff_of_convex n hU
  · change (minkowski n).lt U x y ↔ _
    rw [Flat.lt_iff_of_convex hU, minkowski_lt_top_iff]
    simp [slopeOpen]

/-- **The causality of a cone pair need not have push-up**: the closed cones may be wider than the closure of the
open ones. -/
theorem slopePair_one_two_not_pushUp (hn : 0 < n) :
    ¬ (slopePair (EuclideanSpace ℝ (Fin n)) 1 2 one_pos one_le_two).causality.PushUp := by
  rw [slopePair_one_two_causality]
  have h := wideMinkowski_separates_noNullCut (n := n) hn
  tauto

end Minkowski

end Causal
