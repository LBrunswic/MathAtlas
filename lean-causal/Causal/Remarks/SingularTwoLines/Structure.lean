import Causal.Remarks.SingularTwoLines.Cover
import Causal.FiniteProperMap
import Causal.Remarks.SingularPreGeometry
import Causal.Remarks.SingularGeneral
import Causal.Remarks.SingularLocallyClosed
import Causal.Remarks.BranchedMorphisms.Manifolds
import Causal.Remarks.SingularSmoothTime.Models

/-!
# The double cover is a globally hyperbolic singular flat spacetime

Programme target `T-loc-singular-two-lines` (layer 3, models `E₀` and `E_{4π}`). No label of ETT is certified; cited: `def:singular_spacetime` — `ETT.tex:1500`, `def:globally_hyperbolic` — `ETT.tex:995`.

* `isAEChart_of_charts`: an a.e. isomorphism chart, from one pair of charts at each point of its source.
* `Dbl.str`, `Dbl.causality`, **`Dbl.isMassSpacetime`**: the structure for which the sheets and the branch chart are a.e. isomorphism charts (`isAEChart_charts`); the change from the branch chart to a sheet is the
  development of `E_{4π}` followed by the inverse of the flat chart of `E₀` (`isAEChart_branch_sheet`).
* **`Dbl.mem_sing_iff`**: the singular points are those of the branch line, of angle `4π`, and those over the axis of `E₀`, of angle `0`.
* **`Dbl.sing_four_pi_eq`, `Dbl.sing_zero_eq`**: they are one massive line and two disjoint BTZ lines, each an embedded `(0, ∞)`, parametrised by `τ`.
* `Dbl.isAEMorphism_pr`: the projection is an a.e. morphism, branched along the massive line; so it respects `≤`.
* **`Dbl.globallyHyperbolic`**.

## SCOPE (disclosed)

* The structure is chosen by an existence theorem; it is determined by `isAEChart_charts`, not proved here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace
open scoped Real

/-- An a.e. isomorphism chart, from charts at each point of its source. -/
theorem isAEChart_of_charts {G X M N : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X] [LocallyConnectedSpace X]
    [TopologicalSpace M] [SingularGXStructure G X M] [TopologicalSpace N] [SingularGXStructure G X N] {ψ : OpenPartialHomeomorph M N}
    (h : ∀ x ∈ ψ.source, ∃ e ∈ aeAtlas G X M, ∃ e' ∈ aeAtlas G X N, x ∈ e.source ∧ ψ x ∈ e'.source ∧
      ∃ g : G, ∀ᶠ y in 𝓝 x, e' (ψ y) = g • e y) : IsAEChart G X ψ := by
  have hA := (isMaximalAEAtlas_aeAtlas G X M).1.1
  have hB := (isMaximalAEAtlas_aeAtlas G X N).1.1
  refine ⟨.of_exists hA hB (ψ.open_source.inter (isOpen_reg G X M)) (fun x hx ↦ hx.2) (fun x hx ↦ ?_) (ψ.continuousOn.mono inter_subset_left)
      fun x hx ↦ h x hx.1, .of_exists hB hA (ψ.open_target.inter (isOpen_reg G X N)) (fun x hx ↦ hx.2) (fun x hx ↦ ?_)
      (ψ.continuousOn_symm.mono inter_subset_left) fun y hy ↦ ?_⟩
  · obtain ⟨-, -, e', he', -, h2, -⟩ := h x hx.1
    exact mem_support.2 ⟨e', he', h2⟩
  · obtain ⟨e, he, -, -, h1, -⟩ := h _ (ψ.map_target hx.1)
    exact mem_support.2 ⟨e, he, h1⟩
  · obtain ⟨e, he, e', he', h1, h2, g, hg⟩ := h _ (ψ.map_target hy.1)
    rw [ψ.right_inv hy.1] at h2
    refine ⟨e', he', e, he, h2, h1, g⁻¹, ?_⟩
    filter_upwards [(ψ.continuousAt_symm hy.1).eventually hg, ψ.open_target.mem_nhds hy.1] with z hz hz'
    rw [ψ.right_inv hz'] at hz
    rw [hz, inv_smul_smul]

noncomputable section

namespace TwoLines

open E0 E0GX BPrimeE0 SingularSmooth BranchedMorphisms EAlphaGX MassAModelsInstance SingularGeneral SingularRigid

namespace Dbl

section Transitions

attribute [local instance] E0GX.singularGX EAlphaGX.singularGX

theorem isAEChart_sheet_sheet (x₀ x₁ : Dbl) (h₀ : rt x₀ ≠ 0) (h₁ : rt x₁ ≠ 0) :
    IsAEChart (Flat.isom 2) (Minkowski 2) ((sheet x₀ h₀).symm.trans (sheet x₁ h₁)) := by
  refine isAEChart_of_locally fun p hp ↦ ⟨OpenPartialHomeomorph.refl E0, isAEChart_refl, trivial, ?_⟩
  filter_upwards [((sheet x₀ h₀).symm.trans (sheet x₁ h₁)).open_source.mem_nhds hp] with q hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  exact (sheet x₀ h₀).right_inv hq.1

theorem isAEChart_branch_sheet (x₀ x₁ : Dbl) (h₁ : rt x₁ ≠ 0) :
    IsAEChart (Flat.isom 2) (Minkowski 2) ((branch x₀).symm.trans (sheet x₁ h₁)) := by
  have hpr : ∀ y ∈ branchTarget, pr ((branch x₀).symm y) = c₀.symm (dev y) := fun y hy ↦ pr_mk' (half_mem hy)
  have hrt : ∀ y ∈ branchTarget, rt ((branch x₀).symm y) = half (coneCoord y.2) := fun y hy ↦ rt_mk' (half_mem hy)
  refine isAEChart_of_charts fun y hy ↦ ?_
  have hy' := hy
  rw [OpenPartialHomeomorph.trans_source] at hy
  obtain ⟨hy1, hy2⟩ := hy
  have hy1 : y ∈ branchTarget := hy1
  have hreg : y ∈ regPart (4 * π) := by
    intro hs
    have h0 : coneCoord y.2 = 0 := coneCoord_eq_zero.2 hs
    have h1 : 0 < (rt ((branch x₀).symm y) / rt x₁).re := hy2
    rw [hrt y hy1, h0] at h1
    simp [half] at h1
  obtain ⟨k, hk⟩ := EAlphaSector.exists_mem_chart_source hreg
  have hk' := sectorAtlas_subset_aeAtlas (chart_mem_sectorAtlas k)
  obtain ⟨g, hg⟩ := (isRegularOn_cover four_pi).exists_smul_eq y hreg _ hk' _ twoPiChart_mem_aeAtlas hk (by rw [twoPiChart_source]; trivial)
  have hval : ∀ z ∈ branchTarget, ((branch x₀).symm.trans (sheet x₁ h₁)) z = c₀.symm (dev z) := hpr
  refine ⟨_, hk', c₀, E0GX.sectorAtlas_subset_aeAtlas (sectorChart_mem_sectorAtlas y₀_ne), hk, ?_, g, ?_⟩
  · rw [hval y hy1]; exact c₀.map_target hy1.1
  · filter_upwards [hg, (branch x₀).open_target.mem_nhds hy1] with z hz hz'
    have hz' : z ∈ branchTarget := hz'
    rw [hval z hz', c₀.right_inv hz'.1]
    exact hz

theorem isAEChart_branch_branch (x₀ : Dbl) : IsAEChart (Flat.isom 2) (Minkowski 2) ((branch x₀).symm.trans (branch x₀)) := by
  refine isAEChart_of_locally fun p hp ↦ ⟨OpenPartialHomeomorph.refl _, isAEChart_refl, trivial, ?_⟩
  filter_upwards [((branch x₀).symm.trans (branch x₀)).open_source.mem_nhds hp] with q hq
  rw [OpenPartialHomeomorph.trans_source] at hq
  exact (branch x₀).right_inv hq.1

end Transitions

/-- The indices of the charts: the branch line, and the points off it. -/
abbrev Idx : Type := Option {x : Dbl // rt x ≠ 0}

/-- `4π`, as an angle. -/
def fourPi : {κ : ℝ // 0 < κ} := ⟨4 * π, by positivity⟩

/-- The model of each chart. -/
def model : Idx → Option {κ : ℝ // 0 < κ}
  | none => some fourPi
  | some _ => none

/-- The charts. -/
def charts : ∀ i : Idx, OpenPartialHomeomorph Dbl (MassAModel (model i))
  | none => branch bp
  | some x => sheet x.1 x.2

theorem massCovered_model (o : Option {κ : ℝ // 0 < κ}) : MassCovered (MassAModel o) (Ici 0) :=
  ((isMassSpacetime_model_iff o _).2 (Or.inl (SFALocal.angle_nonneg o))).covered

attribute [local instance] E0GX.singularGX EAlphaGX.singularGX in
theorem exists_str : ∃ t : MassStr Dbl, letI := t.1; ∀ i, IsAEChart (Flat.isom 2) (Minkowski 2) (charts i) := by
  refine exists_massStr_of_charts (fun i ↦ (massCovered_model _).massACovered) charts (fun x ↦ ?_) ?_
  · by_cases h : rt x = 0
    · exact ⟨none, re_pos_of_rt h⟩
    · exact ⟨some ⟨x, h⟩, mem_sheet_source x h⟩
  · rintro (_ | x) (_ | y)
    · exact isAEChart_branch_branch bp
    · exact isAEChart_branch_sheet bp y.1 y.2
    · have h := (isAEChart_branch_sheet bp x.1 x.2).symm
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm] at h
      exact h
    · exact isAEChart_sheet_sheet x.1 y.1 x.2 y.2

/-- **The singular flat structure of the double cover.** -/
instance str : SingularGXStructure (Flat.isom 2) (Minkowski 2) Dbl := exists_str.choose.1

theorem massACovered : SFALocal.MassACovered Dbl := exists_str.choose.2

theorem isAEChart_charts (i : Idx) : IsAEChart (Flat.isom 2) (Minkowski 2) (charts i) := exists_str.choose_spec i

/-- **The natural causality of the double cover.** -/
def causality : Causality Dbl := atlasCausality (massCovered_Ici.2 massACovered)

theorem isMassSpacetime : IsMassSpacetime (Ici 0) causality := ⟨inferInstance, inferInstance, inferInstance, massCovered_Ici.2 massACovered, rfl⟩

/-! ### The two kinds of singular points -/

section Sing

attribute [local instance] E0GX.singularGX EAlphaGX.singularGX

/-- **The branch line is a massive line of angle `4π`.** -/
theorem mem_sing_four_pi {x : Dbl} (h : rt x = 0) : x ∈ SFALocal.sing Dbl (4 * π) := by
  refine ⟨some fourPi, rfl, charts none, isAEChart_charts none, re_pos_of_rt h, ?_⟩
  change branchMap x ∈ Sing (Flat.isom 2) (Minkowski 2) (Massive (4 * π))
  have h1 : Sing (Flat.isom 2) (Minkowski 2) (Massive (4 * π)) = singLine (4 * π) := EAlphaGX.sing_eq (by linarith [Real.pi_pos])
  have h2 : branchMap x ∈ singLine (4 * π) := by
    refine coneCoord_eq_zero.1 ?_
    rw [coneCoord_branchMap, h, zero_mul]
  exact h1 ▸ h2

/-- **The points over the axis of `E₀` are BTZ points.** -/
theorem mem_sing_zero {x : Dbl} (h : (pr x).2 = 0) : x ∈ SFALocal.sing Dbl 0 := by
  have h0 : rt x ≠ 0 := fun h' ↦ by
    have := re_pos_of_rt h'
    rw [h] at this; simp at this
  refine ⟨none, rfl, charts (some ⟨x, h0⟩), isAEChart_charts (some ⟨x, h0⟩), mem_sheet_source x h0, ?_⟩
  change pr x ∈ Sing (Flat.isom 2) (Minkowski 2) E0
  rw [E0GX.sing_eq]; exact h

theorem reg_of_ne {x : Dbl} (h : rt x ≠ 0) (h' : (pr x).2 ≠ 0) : x ∈ Reg (Flat.isom 2) (Minkowski 2) Dbl := by
  refine ((isAEChart_charts (some ⟨x, h⟩)).mem_reg_iff (mem_sheet_source x h)).2 ?_
  change pr x ∈ Reg (Flat.isom 2) (Minkowski 2) E0
  rw [E0GX.reg_eq]; exact h'

/-- **The singular points**: their angles are `4π`, on the branch line, and `0`, over the axis. -/
theorem mem_sing_iff {x : Dbl} {α : ℝ} : x ∈ SFALocal.sing Dbl α ↔ α = 4 * π ∧ rt x = 0 ∨ α = 0 ∧ (pr x).2 = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have huniq : ∀ β, x ∈ SFALocal.sing Dbl β → α = β := by
      rintro β ⟨o', rfl, ho'⟩
      obtain ⟨o, rfl, ho⟩ := h
      rw [SFALocal.eq_of_mem_singAt ho ho']
    by_cases h1 : rt x = 0
    · exact Or.inl ⟨huniq _ (mem_sing_four_pi h1), h1⟩
    · by_cases h2 : (pr x).2 = 0
      · exact Or.inr ⟨huniq _ (mem_sing_zero h2), h2⟩
      · exact absurd (reg_of_ne h1 h2) (SFALocal.sing_subset _ h)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact mem_sing_four_pi h
    · exact mem_sing_zero h

/-- The time of `E₀` on `Dbl`, as a positive number. -/
def time (x : Dbl) : Ioi (0 : ℝ) := ⟨(pr x).1, x.pos⟩

theorem continuous_time : Continuous time := (continuous_fst.comp continuous_pr).subtype_mk _

/-- **The massive line**, by its time. -/
def massiveLine (t : Ioi (0 : ℝ)) : Dbl := ⟨(((t : ℝ), ((t : ℝ) : ℂ)), 0), t.2, by rw [zeta_self t.2]; norm_num⟩

/-- **The two BTZ lines**, `ε = 1` and `ε = -1`, by their time. -/
def btzLine (ε : ℤˣ) (t : Ioi (0 : ℝ)) : Dbl := ⟨(((t : ℝ), (0 : ℂ)), ((ε : ℤ) : ℂ) * (√(t : ℝ) : ℝ)), t.2, by
  have h1 : ((ε : ℤ) : ℂ) ^ 2 = 1 := by rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  rw [zeta_axis, mul_pow, h1, one_mul, ← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ t from le_of_lt t.2)]⟩

theorem isEmbedding_massiveLine : IsEmbedding massiveLine :=
  Function.LeftInverse.isEmbedding (f := time) (fun _ ↦ rfl) continuous_time (isInducing_val.continuous_iff.2 (by
    change Continuous fun t : Ioi (0 : ℝ) ↦ ((((t : ℝ), ((t : ℝ) : ℂ)), (0 : ℂ)) : E0 × ℂ)
    fun_prop))

theorem isEmbedding_btzLine (ε : ℤˣ) : IsEmbedding (btzLine ε) :=
  Function.LeftInverse.isEmbedding (f := time) (fun _ ↦ rfl) continuous_time (isInducing_val.continuous_iff.2 (by
    change Continuous fun t : Ioi (0 : ℝ) ↦ ((((t : ℝ), (0 : ℂ)), ((ε : ℤ) : ℂ) * (√(t : ℝ) : ℝ)) : E0 × ℂ)
    fun_prop))

/-- **One massive line.** -/
theorem sing_four_pi_eq : SFALocal.sing Dbl (4 * π) = range massiveLine := by
  ext x
  rw [mem_sing_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact ⟨time x, ext' (Prod.ext rfl (snd_eq_of_rt h).symm) h.symm⟩
    · exact absurd h (by positivity)
  · rintro ⟨t, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

/-- **Two BTZ lines**, disjoint (`disjoint_btzLine`). -/
theorem sing_zero_eq : SFALocal.sing Dbl 0 = range (btzLine 1) ∪ range (btzLine (-1)) := by
  ext x
  rw [mem_sing_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, h⟩)
    · exact absurd h.symm (by positivity)
    · have h1 : pr x = ((pr x).1, (0 : ℂ)) := Prod.ext rfl h
      have h2 : rt x ^ 2 = ((√(pr x).1 : ℝ) : ℂ) ^ 2 := by
        rw [x.sq, h1, zeta_axis, ← Complex.ofReal_pow, Real.sq_sqrt x.pos.le]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
      · exact Or.inl ⟨time x, ext' h1.symm (by rw [h3]; change ((1 : ℤ) : ℂ) * _ = _; rw [Int.cast_one, one_mul]; rfl)⟩
      · exact Or.inr ⟨time x, ext' h1.symm (by rw [h3]; change ((-1 : ℤ) : ℂ) * _ = _; rw [Int.cast_neg, Int.cast_one, neg_one_mul]; rfl)⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact Or.inr ⟨rfl, rfl⟩

theorem disjoint_btzLine : Disjoint (range (btzLine 1)) (range (btzLine (-1))) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, rfl⟩ ⟨s, h⟩
  have h1 : ((-1 : ℤ) : ℂ) * ((√(s : ℝ) : ℝ) : ℂ) = ((1 : ℤ) : ℂ) * ((√(t : ℝ) : ℝ) : ℂ) := congrArg rt h
  have h2 : -√(s : ℝ) = √(t : ℝ) := by
    have := congrArg Complex.re h1
    simpa using this
  have h3 : 0 < √(s : ℝ) := Real.sqrt_pos.2 s.2
  have h4 : 0 < √(t : ℝ) := Real.sqrt_pos.2 t.2
  linarith

end Sing

/-! ### Global hyperbolicity -/

section GH

attribute [local instance] E0GX.singularGX

theorem isAEMorphism_pr : IsAEMorphism (Flat.isom 2) (Minkowski 2) pr := by
  have hloc : ∀ x ∈ Reg (Flat.isom 2) (Minkowski 2) Dbl, ∃ χ : OpenPartialHomeomorph Dbl E0, IsAEChart (Flat.isom 2) (Minkowski 2) χ ∧ x ∈ χ.source ∧
      ∀ y, χ y = pr y := fun x hx ↦ by
    have h0 : rt x ≠ 0 := fun h ↦ SFALocal.sing_subset _ (mem_sing_four_pi h) hx
    exact ⟨sheet x h0, isAEChart_charts (some ⟨x, h0⟩), mem_sheet_source x h0, fun _ ↦ rfl⟩
  refine (isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas _ _ _).1).2 ⟨continuous_pr, Reg (Flat.isom 2) (Minkowski 2) Dbl, isPortly_reg _ _ _,
    isOpen_reg _ _ _, subset_rfl, fun x hx ↦ ?_, continuous_pr.continuousOn, fun x hx e he e' he' hxe hxe' ↦ ?_⟩
  · obtain ⟨χ, hχ, hxχ, h⟩ := hloc x hx
    rw [← h]; exact (hχ.mem_reg_iff hxχ).1 hx
  · obtain ⟨χ, hχ, hxχ, h⟩ := hloc x hx
    rw [← h] at hxe'
    obtain ⟨g, hg⟩ := hχ.regularOn.exists_smul_eq x ⟨hxχ, hx⟩ e he e' he' hxe hxe'
    exact ⟨g, hg.mono fun y hy ↦ by rw [← h]; exact hy⟩

theorem isMassSpacetime_e0' : IsMassSpacetime (Ici 0) E0.causality := (isMassSpacetime_model_iff none _).2 (Or.inl (SFALocal.angle_nonneg none))

theorem le_pr {x y : Dbl} (h : causality.le ⊤ x y) : E0.causality.le ⊤ (pr x) (pr y) := by
  have hw : WeakMorphism causality E0.causality pr := weakMorphism_of_isAEMorphism massACovered isMassSpacetime_e0'.covered.massACovered
    (isMassSpacetime_iff.1 isMassSpacetime).2.2.2.2 (isMassSpacetime_iff.1 isMassSpacetime_e0').2.2.2.2 isAEMorphism_pr
  exact hw.le_top_of_absolutelyMinimal causality.absolutelyMinimal h

theorem fst_le {p q : E0} (h : E0.causality.le ⊤ p q) : p.1 ≤ q.1 := (CLe.le h).closed.1

/-- **The double cover is globally hyperbolic.** -/
theorem globallyHyperbolic : causality.GloballyHyperbolic := by
  have h := isMassSpacetime
  refine Causality.GloballyHyperbolic.of_finite_proper (D := E0.causality) (F := pr) (V := {p | 0 < p.1}) (SingularSmoothTime.massAModel_globallyHyperbolic none)
    isMassSpacetime_e0'.tarentin h.singularFlatSpacetime.causallyArcConnected (fun p ↦ ?_) continuous_pr (isOpen_lt continuous_const continuous_fst)
    ⟨fun _ _ ↦ trivial, fun p hp q _ r hr ↦ lt_of_lt_of_le hp (fst_le (Causality.mem_diamond.1 hr).1)⟩ pos
    (fun K hK hKc ↦ isCompact_preimage_pr hK hKc) finite_fibre fun _ _ ↦ le_pr
  obtain ⟨U, h1, -, h2⟩ := SingularLocallyClosed.exists_opens_closure_le h.isoChartsCover p univ_mem
  exact ⟨U, h1, fun z hz ↦ causality.le_mono le_top (h2 hz)⟩

end GH

end Dbl

end TwoLines

end

end Causal
