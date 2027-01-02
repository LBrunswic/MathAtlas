import Causal.Hierarchy.Wider
import Causal.GHWithoutTarentin
import Causal.LemmaKObstruction

/-!
# Two examples: a strict clock without a wider causality, and a road in the plane

ETT layer: two subspaces of `ℝ²` with the causality of a family of arcs (`arcCausality`); no metric. Target `T-abs-hierarchy-steps` (items 2 and 5), for
the lecture notes `lectures/ett`, chapter « The global hierarchy ». No label of `ETT.tex` is marked.

* **The half-line which divides in two** (`branching`). `M ⊂ ℝ²` is the union of the stem, from `(-1,-1)` to `(0,0)`, and of two branches, from `(0,0)`
  to `(1,0)` and to `(0,1)`; `x ≤_U y` iff the arc which goes up from `x` to `y` is in `U` (`branching_le_iff`). It is compact, causally arc-connected,
  `≤` is closed and locally closed, there is no time loop, and it is stably causal with a strict clock (`branching_properties`). Yet
  **`branching_not_exists_wider_isCausal`**: every causality wider than `≤` has a time loop. So stably causal does not mean « there is a causality which
  is wider, without time loop ». It does for relations: `LeLocallyClosed.stablyCausal_iff_exists_widerRel`.
  Proof. Let `D` be wider and `u = (0, ε)`. Since `0 ≤ (1,0)`, `u ≤' (1,0)` for `ε` small. Cover `M` by `{y > 0}` and `{y < ε}`: a chain from `u` to
  `(1,0)` leaves `{y > 0}` by a step in `{y < ε}`, from some `a = (0, α)`, `0 < α < ε`. So `u ≤' a`; and `a ≤ u`, so `a ≤' u`.
* **The road** (`road`). `M = ℝ²` with coordinates (position, time); the causal curves are those of the plane, and moreover one goes freely, in both
  directions, along the line `{t = 0}`. Then `x ≤ y` iff it is so in the plane, or `t(x) ≤ 0 ≤ t(y)` (`road_le_top_iff`). It is causally arc-connected and
  tarentin, the interiors of the intervals are a basis of the topology, and it has time loops:
  **`road_openDiamond_basis_not_stronglyCausal`**. The interval `J(a,b)` of two points close to `0`, one on each side, is a small square and the whole road,
  which has an empty interior.

## Hypothesis checklist

| the brief | here |
|---|---|
| item 2: « a half-line which divides in two, or three segments in the plane » | ✓ the three segments |
| item 2: `≤` closed, no time loop, causally arc-connected, locally compact, stably causal | ✓ `branching_properties`; moreover compact, `≤` locally closed, globally hyperbolic |
| item 5: « that is, iff the interiors of the intervals form a basis of the topology » | refuted for a tarentin, causally arc-connected causality of `ℝ²`, by `road` |

## SCOPE (disclosed)

* `branching` is not tarentin (`branching_not_tarentin`): at the point where it divides, two events of the two branches have no event after both. Whether
  a tarentin and stably causal spacetime has a wider causality without time loop is not decided here.
* `road` has time loops. Whether the interiors of the intervals can be a basis for a tarentin spacetime without time loop which is not strongly causal is not
  decided here.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

namespace Causal

/-! ## 1. The half-line which divides in two -/

/-- The two arcs: both go up the stem `{(t, t) | -1 ≤ t ≤ 0}`, then along the branch `{(t, 0)}` or along the branch `{(0, t)}`, `0 ≤ t ≤ 1`. -/
noncomputable def branchArc (i : Bool) (r : ℝ) : ℝ × ℝ :=
  if i then (2 * clampUnit r - 1, min (2 * clampUnit r - 1) 0) else (min (2 * clampUnit r - 1) 0, 2 * clampUnit r - 1)

/-- The half-line which divides in two: a stem and two branches. -/
def branchingSet : Set (ℝ × ℝ) := ⋃ i, range (branchArc i)

/-- The two arcs, as maps into `branchingSet`. -/
noncomputable def branchγ (i : Bool) (r : ℝ) : branchingSet := ⟨branchArc i r, mem_iUnion.2 ⟨i, mem_range_self r⟩⟩

theorem continuous_branchArc (i : Bool) : Continuous (branchArc i) := by
  have h : Continuous fun r : ℝ => 2 * clampUnit r - 1 := (continuous_const.mul continuous_clampUnit).sub continuous_const
  cases i
  · exact (h.min continuous_const).prodMk h
  · exact h.prodMk (h.min continuous_const)

theorem continuous_branchγ (i : Bool) : Continuous (branchγ i) := (continuous_branchArc i).subtype_mk _

/-- **The causality of the half-line which divides in two.** -/
noncomputable def branching : Causality branchingSet := arcCausality branchγ continuous_branchγ

theorem branchγ_fst_true {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (branchγ true r).1 = (2 * r - 1, min (2 * r - 1) 0) := by
  simp [branchγ, branchArc, clampUnit_of_mem hr]

theorem branchγ_fst_false {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : (branchγ false r).1 = (min (2 * r - 1) 0, 2 * r - 1) := by
  simp [branchγ, branchArc, clampUnit_of_mem hr]

theorem exists_branchγ (x : branchingSet) : ∃ i, ∃ r ∈ Icc (0 : ℝ) 1, branchγ i r = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hx
  have hr : clampUnit r ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  exact ⟨i, clampUnit r, hr, Subtype.ext (by simp only [branchγ, branchArc, clampUnit_of_mem hr])⟩

/-- The points of `M`: the stem and the two branches. -/
theorem mem_branchingSet {p : ℝ × ℝ} : p ∈ branchingSet ↔
    (p.1 = p.2 ∧ -1 ≤ p.1 ∧ p.1 ≤ 0) ∨ (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1) ∨ (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) := by
  constructor
  · intro hp
    obtain ⟨i, r, hr, h⟩ := exists_branchγ ⟨p, hp⟩
    have h' : (branchγ i r).1 = p := congrArg Subtype.val h
    cases i
    · rw [branchγ_fst_false hr] at h'
      subst h'
      rcases le_total (2 * r - 1) 0 with h0 | h0
      · exact Or.inl ⟨min_eq_left h0, by simp only [min_eq_left h0]; linarith [hr.1], min_le_right _ _⟩
      · exact Or.inr (Or.inr ⟨min_eq_right h0, h0, by show 2 * r - 1 ≤ 1; linarith [hr.2]⟩)
    · rw [branchγ_fst_true hr] at h'
      subst h'
      rcases le_total (2 * r - 1) 0 with h0 | h0
      · exact Or.inl ⟨(min_eq_left h0).symm, by show -1 ≤ 2 * r - 1; linarith [hr.1], h0⟩
      · exact Or.inr (Or.inl ⟨min_eq_right h0, h0, by show 2 * r - 1 ≤ 1; linarith [hr.2]⟩)
  · obtain ⟨a, b⟩ := p
    have key : ∀ i r, r ∈ Icc (0 : ℝ) 1 → (branchγ i r).1 = (a, b) → (a, b) ∈ branchingSet := fun i r _ h => h ▸ (branchγ i r).2
    rintro (⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩) <;> simp only at h h1 h2 <;> subst h
    · have hr : (a + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine key true _ hr ?_
      rw [branchγ_fst_true hr, show 2 * ((a + 1) / 2) - 1 = a by ring, min_eq_left h2]
    · have hr : (a + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine key true _ hr ?_
      rw [branchγ_fst_true hr, show 2 * ((a + 1) / 2) - 1 = a by ring, min_eq_right h1]
    · have hr : (b + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine key false _ hr ?_
      rw [branchγ_fst_false hr, show 2 * ((b + 1) / 2) - 1 = b by ring, min_eq_right h1]

theorem branchγ_coherent : ArcCoherent branchγ := by
  intro i j s s' hs hs' h
  have h' := congrArg Subtype.val h
  cases i <;> cases j
  · rw [branchγ_fst_false hs, branchγ_fst_false hs'] at h'
    exact ⟨by linarith [(Prod.ext_iff.1 h').2], fun _ _ => rfl⟩
  · rw [branchγ_fst_false hs, branchγ_fst_true hs'] at h'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    simp only at h1 h2
    have hs0 : 2 * s - 1 ≤ 0 := h2 ▸ min_le_right _ _
    rw [min_eq_left hs0] at h1
    refine ⟨by linarith, fun r hr => Subtype.ext ?_⟩
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
    rw [branchγ_fst_false hr1, branchγ_fst_true hr1, min_eq_left (by linarith [hr.2])]
  · rw [branchγ_fst_true hs, branchγ_fst_false hs'] at h'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    simp only at h1 h2
    have hs0 : 2 * s - 1 ≤ 0 := h1 ▸ min_le_right _ _
    rw [min_eq_left hs0] at h2
    refine ⟨by linarith, fun r hr => Subtype.ext ?_⟩
    have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
    rw [branchγ_fst_false hr1, branchγ_fst_true hr1, min_eq_left (by linarith [hr.2])]
  · rw [branchγ_fst_true hs, branchγ_fst_true hs'] at h'
    exact ⟨by linarith [(Prod.ext_iff.1 h').1], fun _ _ => rfl⟩

/-- **`x ≤ y` iff both coordinates of `x` are at most those of `y`.** -/
theorem branching_le_top_iff {x y : branchingSet} : branching.le ⊤ x y ↔ x.1.1 ≤ y.1.1 ∧ x.1.2 ≤ y.1.2 := by
  constructor
  · intro h
    rcases (branchγ_coherent.le_top_iff continuous_branchγ).1 h with rfl | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
    · exact ⟨le_rfl, le_rfl⟩
    · have h1 : 2 * s - 1 ≤ 2 * t - 1 := by linarith
      cases i
      · rw [branchγ_fst_false ⟨hs, hst.trans ht⟩, branchγ_fst_false ⟨hs.trans hst, ht⟩]
        exact ⟨min_le_min h1 le_rfl, h1⟩
      · rw [branchγ_fst_true ⟨hs, hst.trans ht⟩, branchγ_fst_true ⟨hs.trans hst, ht⟩]
        exact ⟨h1, min_le_min h1 le_rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨i, s, hs, rfl⟩ := exists_branchγ x
    obtain ⟨j, t, ht, rfl⟩ := exists_branchγ y
    refine (branchγ_coherent.le_top_iff continuous_branchγ).2 (Or.inr ⟨j, s, t, hs.1, ?_, ht.2, ?_, rfl⟩)
    · cases i <;> cases j <;> simp only [branchγ_fst_false, branchγ_fst_true, hs, ht] at h1 h2
      · linarith
      · linarith [min_le_left (2 * t - 1) 0]
      · linarith [min_le_left (2 * t - 1) 0]
      · linarith
    · cases i <;> cases j <;> simp only [branchγ_fst_false, branchγ_fst_true, hs, ht] at h1 h2
      · rfl
      · have h0 : 2 * s - 1 ≤ 0 := h2.trans (min_le_right _ _)
        exact Subtype.ext (by rw [branchγ_fst_false hs, branchγ_fst_true hs, min_eq_left h0])
      · have h0 : 2 * s - 1 ≤ 0 := h1.trans (min_le_right _ _)
        exact Subtype.ext (by rw [branchγ_fst_false hs, branchγ_fst_true hs, min_eq_left h0])
      · rfl

theorem branching_isCausal : branching.IsCausal := branchγ_coherent.isCausal continuous_branchγ

/-- **`x ≤_U y` iff the arc which goes up from `x` to `y` is in `U`.** -/
theorem branching_le_iff {U : Opens branchingSet} {x y : branchingSet} :
    branching.le U x y ↔ branching.le ⊤ x y ∧ branching.diamond ⊤ x y ⊆ U := by
  constructor
  · intro h
    refine ⟨branching.le_mono le_top h, fun z hz => ?_⟩
    rcases (branchγ_coherent.le_iff continuous_branchγ).1 h with ⟨hx, rfl⟩ | ⟨i, s, t, hs, hst, ht, rfl, rfl, hU⟩
    · rw [Causality.mem_diamond] at hz
      rwa [branching_isCausal hz.2 hz.1]
    · rw [branching, branchγ_coherent.diamond_eq_image continuous_branchγ i hs hst ht] at hz
      obtain ⟨r, hr, rfl⟩ := hz
      exact hU r hr
  · rintro ⟨h, hU⟩
    rcases (branchγ_coherent.le_top_iff continuous_branchγ).1 h with rfl | ⟨i, s, t, hs, hst, ht, rfl, rfl⟩
    · exact branching.le_refl (hU (Causality.mem_diamond.2 ⟨h, h⟩))
    · refine (branchγ_coherent.le_iff continuous_branchγ).2 (Or.inr ⟨i, s, t, hs, hst, ht, rfl, rfl, fun r hr => hU ?_⟩)
      rw [branching, branchγ_coherent.diamond_eq_image continuous_branchγ i hs hst ht]
      exact ⟨r, hr, rfl⟩

theorem branching_causallyArcConnected : branching.CausallyArcConnected := arcCausality_causallyArcConnected continuous_branchγ

theorem branching_isClosed_le : IsClosed {z : branchingSet × branchingSet | branching.le ⊤ z.1 z.2} := by
  simp only [branching_le_top_iff]
  exact (isClosed_le (f := fun z : branchingSet × branchingSet => z.1.1.1) (g := fun z => z.2.1.1) (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun z : branchingSet × branchingSet => z.1.1.2) (g := fun z => z.2.1.2) (by fun_prop) (by fun_prop))

theorem branching_leLocallyClosed : branching.LeLocallyClosed := by
  intro p N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have hmem : ∀ z : branchingSet, z ∈ Metric.ball p ε ↔ (-ε < z.1.1 - p.1.1 ∧ z.1.1 - p.1.1 < ε) ∧ -ε < z.1.2 - p.1.2 ∧ z.1.2 - p.1.2 < ε := fun z => by
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  refine ⟨⟨Metric.ball p ε, Metric.isOpen_ball⟩, Metric.mem_ball_self hε, hεN, ?_⟩
  convert branching_isClosed_le.preimage (continuous_subtype_val.prodMap continuous_subtype_val) using 1
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  refine branching_le_iff.trans ⟨fun h => h.1, fun h => ⟨h, fun z hz => ?_⟩⟩
  have hx' := (hmem x).1 hx
  have hy' := (hmem y).1 hy
  rw [Causality.mem_diamond, branching_le_top_iff, branching_le_top_iff] at hz
  exact (hmem z).2 ⟨⟨by linarith [hz.1.1], by linarith [hz.2.1]⟩, by linarith [hz.1.2], by linarith [hz.2.2]⟩

instance : CompactSpace branchingSet := isCompact_iff_compactSpace.1 <| isCompact_iUnion fun i => by
  have : range (branchArc i) = branchArc i '' Icc 0 1 := by
    refine (range_subset_iff.2 fun r => ?_).antisymm (image_subset_range _ _)
    have hr : clampUnit r ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
    exact ⟨clampUnit r, hr, by simp only [branchArc, clampUnit_of_mem hr]⟩
  rw [this]
  exact isCompact_Icc.image (continuous_branchArc i)

/-- The point at which the line divides. -/
def branchPoint : branchingSet := ⟨(0, 0), mem_branchingSet.2 (Or.inl ⟨rfl, by norm_num, le_rfl⟩)⟩

/-- Every neighbourhood of the point of division contains a point of each branch, at the same small distance. -/
theorem exists_mem_branches {V : Set branchingSet} (hV : V ∈ 𝓝 branchPoint) : ∃ ε : ℝ, 0 < ε ∧
    ∃ (h₁ : (ε, 0) ∈ branchingSet) (h₂ : (0, ε) ∈ branchingSet), (⟨_, h₁⟩ : branchingSet) ∈ V ∧ (⟨_, h₂⟩ : branchingSet) ∈ V := by
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have h0 : 0 < min (ε / 2) 1 := lt_min (by linarith) one_pos
  have h1 : min (ε / 2) 1 < ε := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨min (ε / 2) 1, h0, mem_branchingSet.2 (Or.inr (Or.inl ⟨rfl, h0.le, min_le_right _ _⟩)),
    mem_branchingSet.2 (Or.inr (Or.inr ⟨rfl, h0.le, min_le_right _ _⟩)), hεV ?_, hεV ?_⟩ <;>
  · rw [Metric.mem_ball, Subtype.dist_eq, branchPoint, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_zero, abs_of_pos h0]
    exact ⟨by assumption, by assumption⟩

theorem branching_not_tarentin : ¬ branching.Tarentin :=
  Causality.not_tarentin_of_branching (x := branchPoint) (N := univ) Filter.univ_mem fun V hV => by
    obtain ⟨ε, hε, h₁, h₂, hV₁, hV₂⟩ := exists_mem_branches hV
    refine ⟨_, hV₁, _, hV₂, fun q _ ⟨h, h'⟩ => ?_⟩
    have h3 := (branching_le_top_iff.1 h).1
    have h4 := (branching_le_top_iff.1 h').2
    simp only at h3 h4
    rcases mem_branchingSet.1 q.2 with ⟨-, -, h5⟩ | ⟨h5, -⟩ | ⟨h5, -⟩ <;> linarith

/-- The half-line which divides in two is compact, causally arc-connected, `≤` is closed and locally closed, it has no time loop, it is globally
hyperbolic, and it is stably causal, with a strict clock. -/
theorem branching_properties : CompactSpace branchingSet ∧ branching.CausallyArcConnected ∧
    IsClosed {z : branchingSet × branchingSet | branching.le ⊤ z.1 z.2} ∧ branching.LeLocallyClosed ∧ branching.IsCausal ∧ branching.GloballyHyperbolic ∧
    branching.StablyCausal ∧ branching.HasTimeFunction :=
  have h := Causality.stablyCausal_of_isClosed_le branching_isClosed_le branching_isCausal
  ⟨inferInstance, branching_causallyArcConnected, branching_isClosed_le, branching_leLocallyClosed, branching_isCausal,
    branchγ_coherent.globallyHyperbolic continuous_branchγ, h, h.hasTimeFunction⟩

/-- **Every causality wider than `branching` has a time loop.** -/
theorem branching_not_exists_wider_isCausal : ¬ ∃ D : Causality branchingSet, branching.Wider D ∧ D.IsCausal := by
  rintro ⟨D, hW, hD⟩
  have hW' : ∀ x y : branchingSet, branching.le ⊤ x y → x ≠ y → D.le ⊤ x y := fun x y h hne =>
    interior_subset (s := {z : branchingSet × branchingSet | D.le ⊤ z.1 z.2}) (hW h hne)
  let y : branchingSet := ⟨(1, 0), mem_branchingSet.2 (Or.inr (Or.inl ⟨rfl, zero_le_one, le_rfl⟩))⟩
  have h0 : ∀ᶠ z : branchingSet × branchingSet in 𝓝 (branchPoint, y), D.le ⊤ z.1 z.2 := mem_interior_iff_mem_nhds.1 <|
    hW (branching_le_top_iff.2 ⟨zero_le_one, le_rfl⟩) fun h => zero_ne_one (congrArg (fun z : branchingSet => z.1.1) h)
  -- a point `u` of the second branch, `u ≤' (1, 0)`
  obtain ⟨ε, hε, -, h₂, -, huy⟩ := exists_mem_branches (((Continuous.prodMk_left y).tendsto branchPoint).eventually h0)
  change D.le ⊤ _ y at huy
  generalize hu : (⟨(0, ε), h₂⟩ : branchingSet) = u at huy
  have hu2 : u.1.2 = ε := by rw [← hu]
  have hu1 : u.1.1 = 0 := by rw [← hu]
  let N : Opens branchingSet := ⟨{z | 0 < z.1.2}, isOpen_lt (by fun_prop) (by fun_prop)⟩
  let B : Opens branchingSet := ⟨{z | z.1.2 < ε}, isOpen_lt (by fun_prop) (by fun_prop)⟩
  have hcov : ∀ x ∈ (⊤ : Opens branchingSet), ∃ O ∈ ({N, B} : Set (Opens branchingSet)), x ∈ O := fun x _ => by
    rcases lt_or_ge 0 x.1.2 with h | h
    · exact ⟨N, Or.inl rfl, h⟩
    · exact ⟨B, Or.inr rfl, h.trans_lt hε⟩
  -- a chain from `u` which leaves the branch does it by a step in `B`
  have key : ∀ b, TransGen (fun a b => ∃ O ∈ ({N, B} : Set (Opens branchingSet)), D.le (⊤ ⊓ O) a b) u b →
      D.le ⊤ u b ∧ (0 < b.1.2 ∨ ∃ a : branchingSet, D.le ⊤ u a ∧ 0 < a.1.2 ∧ a.1.2 < ε) := by
    have hstep : ∀ a b, (∃ O ∈ ({N, B} : Set (Opens branchingSet)), D.le (⊤ ⊓ O) a b) → D.le ⊤ a b ∧ (0 < b.1.2 ∨ a.1.2 < ε) := by
      rintro a b ⟨O, rfl | rfl, h⟩
      · exact ⟨D.le_mono le_top h, Or.inl (D.le_mem_right h).2⟩
      · exact ⟨D.le_mono le_top h, Or.inr (D.le_mem_left h).2⟩
    intro b h
    induction h with
    | single h =>
      obtain ⟨h1, h2⟩ := hstep _ _ h
      exact ⟨h1, h2.imp_right fun h => absurd hu2 h.ne⟩
    | tail _ h ih =>
      obtain ⟨h1, h2⟩ := hstep _ _ h
      refine ⟨D.le_trans ih.1 h1, h2.imp_right fun h3 => ?_⟩
      rcases ih.2 with h4 | h4
      · exact ⟨_, ih.1, h4, h3⟩
      · exact h4
  obtain ⟨a, hua, ha0, haε⟩ := (key y ((D.glues ⊤ _ hcov ⊤ le_rfl u y).1 huy)).2.resolve_left (lt_irrefl _)
  have ha1 : a.1.1 ≤ 0 := by
    rcases mem_branchingSet.1 a.2 with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> [skip; skip; exact h.le] <;>
      rcases mem_branchingSet.1 a.2 with ⟨-, -, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> linarith
  have hne : a ≠ u := fun h => by rw [h, hu2] at haε; exact lt_irrefl _ haε
  exact hne (hD (hW' a u (branching_le_top_iff.2 ⟨ha1.trans hu1.ge, by rw [hu2]; exact haε.le⟩) hne) hua)

/-! ## 2. The road -/

/-- The segments of the road: from `p` to `q`, where `q` follows `p` in the plane (`|x(q) - x(p)| ≤ t(q) - t(p)`), or both are on the road `{t = 0}`. -/
def RoadStep : Type := {pq : (ℝ × ℝ) × (ℝ × ℝ) // |pq.2.1 - pq.1.1| ≤ pq.2.2 - pq.1.2 ∨ (pq.1.2 = 0 ∧ pq.2.2 = 0)}

/-- The segment from `p` to `q`, run at constant speed. -/
def roadArc (i : RoadStep) (r : ℝ) : ℝ × ℝ := (i.1.1.1 + r * (i.1.2.1 - i.1.1.1), i.1.1.2 + r * (i.1.2.2 - i.1.1.2))

theorem continuous_roadArc (i : RoadStep) : Continuous (roadArc i) := by unfold roadArc; fun_prop

/-- **The plane with a road**: the causality of the segments of `RoadStep`. -/
def road : Causality (ℝ × ℝ) := arcCausality roadArc continuous_roadArc

/-- **`x ≤ y` iff it is so in the plane, or `x` is not after the time of the road, and `y` not before.** -/
theorem road_le_top_iff {p q : ℝ × ℝ} : road.le ⊤ p q ↔ |q.1 - p.1| ≤ q.2 - p.2 ∨ (p.2 ≤ 0 ∧ 0 ≤ q.2) := by
  have htr : ∀ p q r : ℝ × ℝ, (|q.1 - p.1| ≤ q.2 - p.2 ∨ (p.2 ≤ 0 ∧ 0 ≤ q.2)) → (|r.1 - q.1| ≤ r.2 - q.2 ∨ (q.2 ≤ 0 ∧ 0 ≤ r.2)) →
      (|r.1 - p.1| ≤ r.2 - p.2 ∨ (p.2 ≤ 0 ∧ 0 ≤ r.2)) := by
    rintro p q r (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · left
      have := abs_add_le (r.1 - q.1) (q.1 - p.1)
      rw [sub_add_sub_cancel] at this
      linarith
    · exact Or.inr ⟨by linarith [abs_nonneg (q.1 - p.1)], k'⟩
    · exact Or.inr ⟨h, by linarith [abs_nonneg (r.1 - q.1)]⟩
    · exact Or.inr ⟨h, k'⟩
  have hcone : ∀ p q : ℝ × ℝ, (|q.1 - p.1| ≤ q.2 - p.2 ∨ (p.2 = 0 ∧ q.2 = 0)) → road.le ⊤ p q := fun p q h =>
    Or.inr (.single ⟨⟨(p, q), h⟩, 0, 1, le_rfl, zero_le_one, le_rfl, by simp [roadArc], by simp [roadArc], fun _ _ => trivial⟩)
  constructor
  · rintro (⟨-, rfl⟩ | h)
    · simp
    · have hstep : ∀ a b, arcStep roadArc (⊤ : Opens (ℝ × ℝ)) a b → (|b.1 - a.1| ≤ b.2 - a.2 ∨ (a.2 ≤ 0 ∧ 0 ≤ b.2)) := by
        rintro _ _ ⟨⟨⟨p, q⟩, h⟩, s, t, hs, hst, ht, rfl, rfl, -⟩
        simp only [roadArc]
        rcases h with h | ⟨h, h'⟩ <;> simp only at h
        · left
          rw [show p.1 + t * (q.1 - p.1) - (p.1 + s * (q.1 - p.1)) = (t - s) * (q.1 - p.1) by ring,
            show p.2 + t * (q.2 - p.2) - (p.2 + s * (q.2 - p.2)) = (t - s) * (q.2 - p.2) by ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
          exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 hst)
        · right
          simp only at h'
          simp [h, h']
      induction h with
      | single h => exact hstep _ _ h
      | tail _ h ih => exact htr _ _ _ ih (hstep _ _ h)
  · rintro (h | ⟨h, h'⟩)
    · exact hcone p q (Or.inl h)
    · refine road.le_trans (hcone p (p.1, 0) (Or.inl (by simpa using h))) (road.le_trans (hcone _ (q.1, 0) (Or.inr ⟨rfl, rfl⟩)) (hcone _ q (Or.inl ?_)))
      simpa using h'

theorem road_causallyArcConnected : road.CausallyArcConnected := arcCausality_causallyArcConnected continuous_roadArc

/-- An open square is contained in the interval. -/
theorem mem_openDiamond_road {x p : ℝ × ℝ} {δ : ℝ} (h : |p.1 - x.1| + |p.2 - x.2| < δ) :
    p ∈ road.openDiamond ⊤ (x.1, x.2 - δ) (x.1, x.2 + δ) := by
  refine interior_maximal (s := road.diamond ⊤ (x.1, x.2 - δ) (x.1, x.2 + δ)) (t := {p | |p.1 - x.1| + |p.2 - x.2| < δ}) (fun p hp => ?_)
    (isOpen_lt (by fun_prop) continuous_const) h
  have hp' : |p.1 - x.1| + |p.2 - x.2| < δ := hp
  rw [Causality.mem_diamond, road_le_top_iff, road_le_top_iff]
  refine ⟨Or.inl ?_, Or.inl ?_⟩
  · show |p.1 - x.1| ≤ p.2 - (x.2 - δ)
    linarith [neg_abs_le (p.2 - x.2)]
  · show |x.1 - p.1| ≤ x.2 + δ - p.2
    rw [abs_sub_comm]
    linarith [le_abs_self (p.2 - x.2)]

/-- The interior of a small interval is contained in a small box. -/
theorem openDiamond_road_subset {x p : ℝ × ℝ} {δ : ℝ} (hδ : x.2 = 0 ∨ δ < |x.2|) (h : p ∈ road.openDiamond ⊤ (x.1, x.2 - δ) (x.1, x.2 + δ)) :
    |p.1 - x.1| ≤ δ ∧ |p.2 - x.2| ≤ δ := by
  -- a point of the interval which is not on the road is in the closed square
  have h1 : ∀ q ∈ road.diamond ⊤ (x.1, x.2 - δ) (x.1, x.2 + δ), q.2 ≠ 0 ∨ x.2 ≠ 0 → |q.1 - x.1| + |q.2 - x.2| ≤ δ := by
    intro q hq hne
    rw [Causality.mem_diamond, road_le_top_iff, road_le_top_iff] at hq
    simp only at hq
    rw [abs_sub_comm x.1] at hq
    have h3 := abs_nonneg (q.1 - x.1)
    rcases hδ with hx | hx
    · have hq0 := hne.resolve_right (not_not.2 hx)
      rw [hx] at hq ⊢
      rcases lt_or_gt_of_ne hq0 with h0 | h0
      · rw [sub_zero, abs_of_neg h0]
        rcases hq.1 with h | h <;> linarith [h]
      · rw [sub_zero, abs_of_pos h0]
        rcases hq.2 with h | h <;> linarith [h]
    · rcases lt_abs.1 hx with hx | hx <;> obtain ⟨h4 | h4, h5 | h5⟩ := hq <;>
        rcases abs_cases (q.2 - x.2) with ⟨h6, -⟩ | ⟨h6, -⟩ <;> linarith
  have hp : p ∈ road.diamond ⊤ (x.1, x.2 - δ) (x.1, x.2 + δ) := Causality.openDiamond_subset_diamond h
  by_cases h0 : p.2 ≠ 0 ∨ x.2 ≠ 0
  · have := h1 p hp h0
    exact ⟨by linarith [abs_nonneg (p.2 - x.2)], by linarith [abs_nonneg (p.1 - x.1)]⟩
  · push Not at h0
    obtain ⟨η, hη, hηp⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h)
    have h2 := h1 (p.1, η / 2) (hηp (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, h0.1]
      simp only [dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
      exact ⟨hη, by linarith⟩)) (Or.inl (half_pos hη).ne')
    simp only at h2
    have h3 := abs_nonneg (η / 2 - x.2)
    refine ⟨by linarith, ?_⟩
    rw [h0.1, h0.2, sub_zero, abs_zero]
    linarith [abs_nonneg (p.1 - x.1)]

theorem road_tarentin : road.Tarentin := by
  intro x U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨(x.1, x.2 - ε / 2), hεU ?_, (x.1, x.2 + ε / 2), hεU ?_, mem_openDiamond_road (by simpa using hε)⟩ <;>
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [dist_self, Real.dist_eq, sub_sub_cancel_left, add_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact ⟨hε, by linarith⟩

theorem road_isTopologicalBasis : IsTopologicalBasis {S : Set (ℝ × ℝ) | ∃ a b, S = road.openDiamond ⊤ a b} := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ fun x U hx hU => ?_
  · rintro _ ⟨a, b, rfl⟩
    exact Causality.isOpen_openDiamond
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨δ, hδ0, hδε, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ (x.2 = 0 ∨ δ < |x.2|) := by
      by_cases h : x.2 = 0
      · exact ⟨ε / 2, by linarith, by linarith, Or.inl h⟩
      · obtain ⟨δ, h1, h2⟩ := exists_between (lt_min hε (abs_pos.2 h))
        exact ⟨δ, h1, h2.trans_le (min_le_left _ _), Or.inr (h2.trans_le (min_le_right _ _))⟩
    refine ⟨_, ⟨(x.1, x.2 - δ), (x.1, x.2 + δ), rfl⟩, mem_openDiamond_road (by simpa using hδ0), fun p hp => hεU ?_⟩
    obtain ⟨h1, h2⟩ := openDiamond_road_subset hδ hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨h1.trans_lt hδε, h2.trans_lt hδε⟩

theorem road_not_isCausal : ¬ road.IsCausal := fun h =>
  zero_ne_one (congrArg Prod.fst (h (road_le_top_iff.2 (Or.inr ⟨le_rfl, le_rfl⟩) : road.le ⊤ (0, 0) (1, 0))
    (road_le_top_iff.2 (Or.inr ⟨le_rfl, le_rfl⟩))))

/-- **A tarentin and causally arc-connected causality of the plane for which the interiors of the intervals are a basis of the topology, and which is
not strongly causal**: it has time loops. -/
theorem road_openDiamond_basis_not_stronglyCausal : road.CausallyArcConnected ∧ road.Tarentin ∧
    IsTopologicalBasis {S : Set (ℝ × ℝ) | ∃ a b, S = road.openDiamond ⊤ a b} ∧ ¬ road.IsCausal ∧ ¬ road.StronglyCausal :=
  ⟨road_causallyArcConnected, road_tarentin, road_isTopologicalBasis, road_not_isCausal, fun h => road_not_isCausal h.isCausal⟩

end Causal
