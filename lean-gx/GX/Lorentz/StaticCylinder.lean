import GX.Lorentz.FuchsianSpacetime

/-!
# BBS § 7, research: static cylinders about a point of `ℝ × X` and of `M(S)`, their future and past caps, the slab between two levels; the printed « open retract » of `bbsrem:itemize_spacelike_slice_through` is impossible in a Hausdorff spacetime, and its corrected form

Target `T-bbs-s7-static-cylinder` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N47 §§ 2–3; DEC-213, DEC-214, DEC-284, DEC-288, DEC-289, DEC-290). No
label is marked: this file is the causal part of the cylindrical neighbourhoods of
`bbsdef:singular_spacetime_homeomorphic_neighborhood` and the slab `M'` of
`bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3019–3040), assembled by
T-bbs-s7-cylindrical.

> A neighborhood $U$ of $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball;
> $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; there are two disjoint closed
> spacelike slices $S_-, S_+$ homeomorphic to $S$ such that $S_-\subset I^-(S_+)$ and
> $I^\pm(p)\cap S_\pm= \partial_\pm C$. (`colI_v1.tex` l.3021–3027)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family
> of neighborhoods. […] There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$.
> (`colI_v1.tex` l.3035–3038)
>
> Take an open deformation retract $M'\subset M$ with spacelike boundary such that
> $\partial_\pm C\subset\partial M'$. (`colI_v1.tex` l.3053–3054)

## Main declarations

* **Static cylinders** (`ℝ × X`, `X` any geodesic metric space, `C = Causal.staticCausality X`):
  `GX.staticCyl p δ = (s₀ − δ, s₀ + δ) × B(x, δ)`, the max-metric ball (`GX.staticCyl_eq_ball`),
  open, containing `p`, a basis of `𝓝 p` (`GX.nhds_hasBasis_staticCyl`);
  `I^±(p)` (`GX.staticCausality_Iplus_singleton`, `…_Iminus_singleton`);
  the caps `∂U ∩ I^±(p) = {s₀ ± δ} × B(x, δ) = I^±(p) ∩ {s = s₀ ± δ}`
  (`GX.frontier_staticCyl_inter_Iplus`, `GX.frontier_staticCyl_inter_Iminus`);
  `{s = a} ⊆ I⁻({s = b})` for `a < b` (`GX.staticCausality_level_subset_Iminus_level`).
* **Retracts**: `GX.IsRetract` (a continuous self-map onto the set fixing it) and
  `GX.IsStrongDeformationRetract`; in a `T2Space` a retract is closed
  (`GX.IsRetract.isClosed`), so an open set with a non-empty frontier is not a retract.
* **The refutation**: `GX.not_isRetract_of_isOpen_of_frontier_nonempty` (any Hausdorff `M`),
  `GX.not_isRetract_open_frontier_levels` (no open `M' ⊆ ℝ × X` with frontier `S₋ ∪ S₊` is a
  retract) and `GX.not_isRetract_open_slab`; a strong deformation retract is a retract
  (`GX.IsStrongDeformationRetract.isRetract`), so l.3053's « open deformation retract » falls too in
  the strong sense (in the weak sense of Hatcher, Ch. 0, the open slab is a deformation retract).
* **The corrected form** (N47 § 3): the open slab `(a, b) × X` is open with frontier
  `{a} × X ∪ {b} × X` (`GX.frontier_openSlab`), homeomorphic to `X × ℝ` (`GX.openSlabHomeomorph`),
  and its closure `[a, b] × X` (`GX.closure_openSlab`) is a strong deformation retract of
  `ℝ × X` by the clamp (`GX.isStrongDeformationRetract_closedSlab`).
* **In `M(S)`**: `GX.HypConeStructure.staticCyl_of_record` (every clause above, for every
  Causality of record), `GX.HypConeStructure.cylinder_slices_of_record` (`S±` disjoint
  space-like Cauchy surfaces of record, homeomorphic to `S`, `S₋ ⊆ I⁻(S₊)`) and
  `GX.HypConeStructure.corrected_slab_of_record` (the corrected `M'`: open, frontier `S₋ ∪ S₊`
  containing `∂±C`, `≅ S × ℝ`, closure a strong deformation retract, itself not a retract).
* **Instances**: `GX.HypPlaneCone.staticCyl_apex` (`X = HypPlaneCone θ`, `p = (0, apex)`,
  `δ = 1`), `GX.HypPlaneCone.not_isRetract_open_slab_self`, and `M(HypPlaneCone θ)` through
  `selfConeStructure θ`: `GX.HypPlaneCone.cylinder_of_record_self`.

## Hypothesis checklist

| the paper / N47 | here |
|---|---|
| `M` a singular spacetime homeomorphic to `S × ℝ` | ⚠ generalised: `ℝ × X`, `X` any geodesic metric space, with its static causality; `M(S)` the instance of record (DEC-288 (b)) |
| `p ∈ M` | ✓ any `p`; a point of a cone line included (nothing uses the cone structure) |
| `S_±` closed space-like slices homeomorphic to `S` | ✓ the levels `{s₀ ± δ} × S`: Cauchy surfaces and space-like surfaces of record in `M(S)` (`isCauchySurfaceFor_level`, `fuchsK_isSpacelikeSurface_level`), homeomorphic to `S` (`GX.levelHomeomorph`) |
| `M'` an « open retract » with boundary `S₋ ∪ S₊` | refuted in every `T2Space` (`not_isRetract_…`); corrected form: the open slab, homeomorphic to `S × ℝ`, whose closure is a strong deformation retract |

## SCOPE (disclosed)

* « `U` topologically a ball » and « `∂±C` a disk » need `B(x, δ) ≅ ℝ²` for small `δ`: that is
  T-bbs-s7-cone-ball (N47 § 4), not this file.
* « `∂±C` space-like » is read here as: `∂±C` is an open subset of a level, which is a space-like
  surface of record. The assembly into the definition of record is T-bbs-s7-cylindrical.
* The corrected form of the « open retract » clause is not ruled: no label is marked.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

/-! ## 1. Retracts -/

section Retract

variable {M : Type*} [TopologicalSpace M]

/-- **A retract**: `A` is the range of a continuous self-map of `M` fixing `A` pointwise. -/
def IsRetract (A : Set M) : Prop :=
  ∃ r : M → M, Continuous r ∧ (∀ x, r x ∈ A) ∧ ∀ a ∈ A, r a = a

/-- **A strong deformation retract**: a homotopy `H : [0,1] × M → M` from the identity to a map
into `A`, fixing `A` at every time. -/
def IsStrongDeformationRetract (A : Set M) : Prop :=
  ∃ H : unitInterval × M → M, Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ A) ∧
    ∀ t, ∀ a ∈ A, H (t, a) = a

theorem IsStrongDeformationRetract.isRetract {A : Set M} (h : IsStrongDeformationRetract A) :
    IsRetract A := by
  obtain ⟨H, hH, -, h1, hA⟩ := h
  exact ⟨fun x => H (1, x), hH.comp (continuous_const.prodMk continuous_id), h1,
    fun a ha => hA 1 a ha⟩

/-- In a Hausdorff space **a retract is closed**: it is the fixed set of a continuous map
(mathlib's `Function.LeftInverse.isClosed_range` in another form). -/
theorem IsRetract.isClosed [T2Space M] {A : Set M} (h : IsRetract A) : IsClosed A := by
  obtain ⟨r, hr, hrA, hfix⟩ := h
  have hA : A = {x | r x = x} := ext fun x => ⟨hfix x, fun hx => hx ▸ hrA x⟩
  rw [hA]
  exact isClosed_eq hr continuous_id

/-- **The printed « open retract » is impossible** (`bbsrem:itemize_spacelike_slice_through`,
`colI_v1.tex` l.3038: « There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. »):
in a Hausdorff space an open set with a non-empty frontier is not a retract. -/
theorem not_isRetract_of_isOpen_of_frontier_nonempty [T2Space M] {A : Set M} (hA : IsOpen A)
    (hf : (frontier A).Nonempty) : ¬ IsRetract A := by
  intro h
  have hc : IsClopen A := ⟨h.isClosed, hA⟩
  exact hf.ne_empty hc.frontier_eq

end Retract

/-! ## 2. The slab between two levels -/

section Slab

variable {X : Type*} [TopologicalSpace X]

/-- The open slab `(a, b) × X`. -/
def openSlab (X : Type*) (a b : ℝ) : Set (ℝ × X) := Ioo a b ×ˢ univ

theorem isOpen_openSlab (a b : ℝ) : IsOpen (openSlab X a b) := by
  exact isOpen_Ioo.prod isOpen_univ

/-- **The frontier of the slab is the union of its two levels.** -/
theorem frontier_openSlab {a b : ℝ} (hab : a < b) :
    frontier (openSlab X a b) = {q : ℝ × X | q.1 = a} ∪ {q | q.1 = b} := by
  rw [openSlab, frontier_prod_eq, frontier_univ, closure_univ, frontier_Ioo hab]
  ext ⟨s, y⟩
  simp

theorem closure_openSlab {a b : ℝ} (hab : a < b) :
    closure (openSlab X a b) = Icc a b ×ˢ (univ : Set X) := by
  rw [openSlab, closure_prod_eq, closure_Ioo hab.ne, closure_univ]

/-- **The printed « open retract » refuted on a slab** (`colI_v1.tex` l.3038: « There is an open
retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. »): for `a < b` and `X` non-empty Hausdorff,
the open slab `(a, b) × X` is not a retract of `ℝ × X`. -/
theorem not_isRetract_open_slab [T2Space X] [Nonempty X] {a b : ℝ} (hab : a < b) :
    ¬ IsRetract (openSlab X a b) := by
  refine not_isRetract_of_isOpen_of_frontier_nonempty (isOpen_openSlab a b)
    ⟨(a, Classical.arbitrary X), ?_⟩
  rw [frontier_openSlab hab]
  exact Or.inl rfl

/-- `(a, b) ≃ₜ ℝ`, through `orderIsoIooNegOneOne`. -/
def iooHomeomorphReal {a b : ℝ} (hab : a < b) : Ioo a b ≃ₜ ℝ :=
  have hba : 0 < b - a := sub_pos.2 hab
  ({ toFun := fun x => ⟨(2 * x - a - b) / (b - a), by
        obtain ⟨x, h1, h2⟩ := x
        constructor
        · rw [lt_div_iff₀ hba]; simp only; linarith
        · rw [div_lt_iff₀ hba]; simp only; linarith⟩
     invFun := fun y => ⟨((b - a) * y + a + b) / 2, by
        obtain ⟨y, h1, h2⟩ := y
        constructor
        · simp only; nlinarith
        · simp only; nlinarith⟩
     left_inv := fun x => by
        apply Subtype.ext
        simp only
        field_simp
        ring
     right_inv := fun y => by
        apply Subtype.ext
        simp only
        field_simp
        ring
     continuous_toFun := by fun_prop
     continuous_invFun := by fun_prop } : Ioo a b ≃ₜ Ioo (-1 : ℝ) 1).trans
    (orderIsoIooNegOneOne ℝ).toHomeomorph.symm

/-- **The open slab is homeomorphic to `X × ℝ`** (the corrected form, N47 § 3). -/
def openSlabHomeomorph {a b : ℝ} (hab : a < b) : openSlab X a b ≃ₜ X × ℝ :=
  ((Homeomorph.Set.prod (Ioo a b) (univ : Set X)).trans
    ((iooHomeomorphReal hab).prodCongr (Homeomorph.Set.univ X))).trans (Homeomorph.prodComm _ _)

/-- **The closed slab `[a, b] × X` is a strong deformation retract of `ℝ × X`** (the corrected
form, N47 § 3), by the clamp `s ↦ max a (min s b)`. -/
theorem isStrongDeformationRetract_closedSlab {a b : ℝ} (hab : a ≤ b) :
    IsStrongDeformationRetract (Icc a b ×ˢ (univ : Set X)) := by
  refine ⟨fun tq => (tq.2.1 + (tq.1 : ℝ) * (max a (min tq.2.1 b) - tq.2.1), tq.2.2), by fun_prop,
    fun q => by simp, fun q => ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩
  · simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact le_max_left _ _
  · simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact max_le hab (min_le_right _ _)
  · rintro t ⟨s, y⟩ ⟨⟨h1, h2⟩, -⟩
    simp [min_eq_left h2, max_eq_right h1]

/-- A level `{s = c}` of `ℝ × X` is homeomorphic to `X`. -/
def levelHomeomorph (c : ℝ) : {q : ℝ × X | q.1 = c} ≃ₜ X where
  toFun q := q.1.2
  invFun y := ⟨(c, y), rfl⟩
  left_inv := by
    rintro ⟨⟨s, y⟩, h⟩
    change s = c at h
    subst h
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

end Slab

/-! ## 3. Static cylinders -/

section Cylinder

variable {X : Type*} [MetricSpace X]

/-- **The static cylinder** `(s₀ − δ, s₀ + δ) × B(x, δ)` about `p = (s₀, x)`. -/
def staticCyl (p : ℝ × X) (δ : ℝ) : Set (ℝ × X) := Ioo (p.1 - δ) (p.1 + δ) ×ˢ ball p.2 δ

theorem staticCyl_eq_ball (p : ℝ × X) (δ : ℝ) : staticCyl p δ = ball p δ := by
  rw [staticCyl, ← Real.ball_eq_Ioo, ball_prod_same]

theorem isOpen_staticCyl (p : ℝ × X) (δ : ℝ) : IsOpen (staticCyl p δ) := by
  rw [staticCyl_eq_ball]
  exact isOpen_ball

theorem mem_staticCyl_self (p : ℝ × X) {δ : ℝ} (hδ : 0 < δ) : p ∈ staticCyl p δ := by
  rw [staticCyl_eq_ball]
  exact mem_ball_self hδ

/-- **The static cylinders about `p` form a basis of `𝓝 p`.** -/
theorem nhds_hasBasis_staticCyl (p : ℝ × X) :
    (𝓝 p).HasBasis (fun δ : ℝ => 0 < δ) (staticCyl p) := by
  have h : staticCyl p = ball p := funext (staticCyl_eq_ball p)
  rw [h]
  exact nhds_basis_ball

variable [Causal.GeodesicSpace X]

/-- `I⁺(p) = {q | d(x, y) < s − s₀}` for the static causality. -/
theorem staticCausality_Iplus_singleton (p : ℝ × X) :
    (Causal.staticCausality X).Iplus ⊤ {p} = {q | dist p.2 q.2 < q.1 - p.1} := by
  ext q
  exact Causal.staticCausality.mem_Iplus_top

/-- `I⁻(p) = {q | d(y, x) < s₀ − s}` for the static causality. -/
theorem staticCausality_Iminus_singleton (p : ℝ × X) :
    (Causal.staticCausality X).Iminus ⊤ {p} = {q | dist q.2 p.2 < p.1 - q.1} := by
  ext q
  exact Causal.staticCausality.mem_Iminus_top

/-- **The future cap**: `∂U ∩ I⁺(p) = {s₀ + δ} × B(x, δ) = I⁺(p) ∩ {s = s₀ + δ}`. -/
theorem frontier_staticCyl_inter_Iplus (p : ℝ × X) {δ : ℝ} (hδ : 0 < δ) :
    frontier (staticCyl p δ) ∩ (Causal.staticCausality X).Iplus ⊤ {p} =
        {p.1 + δ} ×ˢ ball p.2 δ ∧
      {p.1 + δ} ×ˢ ball p.2 δ =
        (Causal.staticCausality X).Iplus ⊤ {p} ∩ {q | q.1 = p.1 + δ} := by
  have hU := isOpen_staticCyl p δ
  rw [hU.frontier_eq, staticCyl, closure_prod_eq,
    closure_Ioo (by linarith : p.1 - δ ≠ p.1 + δ), staticCausality_Iplus_singleton]
  constructor
  · ext ⟨s, y⟩
    simp only [mem_inter_iff, Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_setOf_eq,
      mem_singleton_iff, mem_ball]
    constructor
    · rintro ⟨⟨⟨⟨-, h2⟩, -⟩, hn⟩, hI⟩
      have hd : dist y p.2 < δ := by rw [dist_comm]; linarith
      refine ⟨?_, hd⟩
      by_contra hne
      exact hn ⟨⟨by linarith [dist_nonneg (x := p.2) (y := y)], lt_of_le_of_ne h2 hne⟩, hd⟩
    · rintro ⟨rfl, hd⟩
      refine ⟨⟨⟨⟨by linarith, le_rfl⟩, subset_closure hd⟩, fun h => lt_irrefl _ h.1.2⟩, ?_⟩
      rw [dist_comm]; linarith
  · ext ⟨s, y⟩
    simp only [mem_inter_iff, mem_prod, mem_setOf_eq, mem_singleton_iff, mem_ball]
    constructor
    · rintro ⟨rfl, hd⟩
      exact ⟨by rw [dist_comm]; linarith, rfl⟩
    · rintro ⟨hI, rfl⟩
      exact ⟨rfl, by rw [dist_comm]; linarith⟩

/-- **The past cap**: `∂U ∩ I⁻(p) = {s₀ − δ} × B(x, δ) = I⁻(p) ∩ {s = s₀ − δ}`. -/
theorem frontier_staticCyl_inter_Iminus (p : ℝ × X) {δ : ℝ} (hδ : 0 < δ) :
    frontier (staticCyl p δ) ∩ (Causal.staticCausality X).Iminus ⊤ {p} =
        {p.1 - δ} ×ˢ ball p.2 δ ∧
      {p.1 - δ} ×ˢ ball p.2 δ =
        (Causal.staticCausality X).Iminus ⊤ {p} ∩ {q | q.1 = p.1 - δ} := by
  have hU := isOpen_staticCyl p δ
  rw [hU.frontier_eq, staticCyl, closure_prod_eq,
    closure_Ioo (by linarith : p.1 - δ ≠ p.1 + δ), staticCausality_Iminus_singleton]
  constructor
  · ext ⟨s, y⟩
    simp only [mem_inter_iff, Set.mem_sdiff, mem_prod, mem_Icc, mem_Ioo, mem_setOf_eq,
      mem_singleton_iff, mem_ball]
    constructor
    · rintro ⟨⟨⟨⟨h1, -⟩, -⟩, hn⟩, hI⟩
      have hd : dist y p.2 < δ := by linarith
      refine ⟨?_, hd⟩
      by_contra hne
      exact hn ⟨⟨lt_of_le_of_ne h1 (Ne.symm hne), by linarith [dist_nonneg (x := y) (y := p.2)]⟩,
        hd⟩
    · rintro ⟨rfl, hd⟩
      refine ⟨⟨⟨⟨le_rfl, by linarith⟩, subset_closure hd⟩, fun h => lt_irrefl _ h.1.1⟩, ?_⟩
      linarith
  · ext ⟨s, y⟩
    simp only [mem_inter_iff, mem_prod, mem_setOf_eq, mem_singleton_iff, mem_ball]
    constructor
    · rintro ⟨rfl, hd⟩
      exact ⟨by linarith, rfl⟩
    · rintro ⟨hI, rfl⟩
      exact ⟨rfl, by linarith⟩

/-- **`S₋ ⊆ I⁻(S₊)`**: a level lies in the chronological past of every later level. -/
theorem staticCausality_level_subset_Iminus_level {a b : ℝ} (hab : a < b) :
    {q : ℝ × X | q.1 = a} ⊆ (Causal.staticCausality X).Iminus ⊤ {q | q.1 = b} := by
  intro q hq
  change q.1 = a at hq
  refine ⟨(b, q.2), rfl, Causal.staticCausality.lt_top_iff.2 ?_⟩
  rw [dist_self, hq]
  linarith

end Cylinder

/-! ## 4. The refutation on `ℝ × X`, for any two levels -/

/-- **The printed « open retract » refuted** (`bbsrem:itemize_spacelike_slice_through`,
`colI_v1.tex` l.3038: « There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. »):
in `ℝ × X`, `X` non-empty Hausdorff, no open `M'` whose frontier is the union of two levels
`S₋ = {s = a}`, `S₊ = {s = b}` is a retract. -/
theorem not_isRetract_open_frontier_levels {X : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty X] {M' : Set (ℝ × X)} (hM' : IsOpen M') (a b : ℝ)
    (hf : frontier M' = {q : ℝ × X | q.1 = a} ∪ {q | q.1 = b}) : ¬ IsRetract M' := by
  refine not_isRetract_of_isOpen_of_frontier_nonempty hM' ⟨(a, Classical.arbitrary X), ?_⟩
  rw [hf]
  exact Or.inl rfl

/-! ## 5. In `M(S)` -/

namespace HypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : HypConeStructure S)

/-- **Static cylinders in `M(S)`**, for every Causality `C` of record (through
`HypConeStructure.eq_staticCausality`): open, containing `p`, a basis of `𝓝 p`; `I^±(p)`; the
caps `∂U ∩ I^±(p) = {s₀ ± δ} × B(x, δ) = I^±(p) ∩ S_±`; `S₋ ⊆ I⁻(S₊)`. No completeness is used. -/
theorem staticCyl_of_record (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S) {δ : ℝ} (hδ : 0 < δ) :
    IsOpen (staticCyl p δ) ∧ p ∈ staticCyl p δ ∧
      (𝓝 p).HasBasis (fun δ : ℝ => 0 < δ) (staticCyl p) ∧
      C.Iplus ⊤ {p} = {q | dist p.2 q.2 < q.1 - p.1} ∧
      C.Iminus ⊤ {p} = {q | dist q.2 p.2 < p.1 - q.1} ∧
      frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} = {p.1 + δ} ×ˢ ball p.2 δ ∧
      {p.1 + δ} ×ˢ ball p.2 δ = C.Iplus ⊤ {p} ∩ {q | q.1 = p.1 + δ} ∧
      frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} = {p.1 - δ} ×ˢ ball p.2 δ ∧
      {p.1 - δ} ×ˢ ball p.2 δ = C.Iminus ⊤ {p} ∩ {q | q.1 = p.1 - δ} ∧
      {q : ℝ × S | q.1 = p.1 - δ} ⊆ C.Iminus ⊤ {q | q.1 = p.1 + δ} := by
  have hCs := A.eq_staticCausality hM hC
  subst hCs
  exact ⟨isOpen_staticCyl p δ, mem_staticCyl_self p hδ, nhds_hasBasis_staticCyl p,
    staticCausality_Iplus_singleton p, staticCausality_Iminus_singleton p,
    (frontier_staticCyl_inter_Iplus p hδ).1, (frontier_staticCyl_inter_Iplus p hδ).2,
    (frontier_staticCyl_inter_Iminus p hδ).1, (frontier_staticCyl_inter_Iminus p hδ).2,
    staticCausality_level_subset_Iminus_level (by linarith)⟩

/-- **The slices `S_± = {s₀ ± δ} × S` of `M(S)`**, `S` complete: Cauchy surfaces of record for
every Causality `C` of record, space-like surfaces of record (closed), disjoint, each homeomorphic
to `S`, with `S₋ ⊆ I⁻(S₊)`. -/
theorem cylinder_slices_of_record [CompleteSpace S] (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (s₀ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = s₀ - δ} ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = s₀ + δ} ∧
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = s₀ - δ} ∧
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = s₀ + δ} ∧
      Disjoint {q : ℝ × S | q.1 = s₀ - δ} {q | q.1 = s₀ + δ} ∧
      Nonempty ({q : ℝ × S | q.1 = s₀ - δ} ≃ₜ S) ∧
      Nonempty ({q : ℝ × S | q.1 = s₀ + δ} ≃ₜ S) ∧
      {q : ℝ × S | q.1 = s₀ - δ} ⊆ C.Iminus ⊤ {q | q.1 = s₀ + δ} := by
  refine ⟨A.isCauchySurfaceFor_level hM hC _, A.isCauchySurfaceFor_level hM hC _,
    A.fuchsK_isSpacelikeSurface_level hM _, A.fuchsK_isSpacelikeSurface_level hM _, ?_,
    ⟨levelHomeomorph _⟩, ⟨levelHomeomorph _⟩, ?_⟩
  · rw [Set.disjoint_left]
    intro q h1 h2
    change q.1 = s₀ - δ at h1
    change q.1 = s₀ + δ at h2
    linarith
  · have hCs := A.eq_staticCausality hM hC
    subst hCs
    exact staticCausality_level_subset_Iminus_level (by linarith)

/-- **The corrected form of the slab `M'`** (N47 § 3), in `M(S)` with `S` complete: the open slab
`M' = (s₀ − δ, s₀ + δ) × S` is open, its frontier is `S₋ ∪ S₊` (Cauchy surfaces of record), it
contains the caps `∂±C` of the cylinder in its frontier, it is homeomorphic to `S × ℝ`, and its
closure `[s₀ − δ, s₀ + δ] × S` is a strong deformation retract of `M(S)`; `M'` itself is not a
retract when `S` is non-empty. -/
theorem corrected_slab_of_record [CompleteSpace S] (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S)
    {δ : ℝ} (hδ : 0 < δ) :
    IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
        {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = p.1 - δ} ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × S | q.1 = p.1 + δ} ∧
      frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
      closure (openSlab S (p.1 - δ) (p.1 + δ)) = Icc (p.1 - δ) (p.1 + δ) ×ˢ (univ : Set S) ∧
      IsStrongDeformationRetract (Icc (p.1 - δ) (p.1 + δ) ×ˢ (univ : Set S)) ∧
      ¬ IsRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  have hlt : p.1 - δ < p.1 + δ := by linarith
  have hp : Nonempty S := ⟨p.2⟩
  obtain ⟨-, -, -, -, -, hIp, -, hIm, -⟩ := A.staticCyl_of_record hM hC p hδ
  refine ⟨isOpen_openSlab _ _, frontier_openSlab hlt, A.isCauchySurfaceFor_level hM hC _,
    A.isCauchySurfaceFor_level hM hC _, ?_, ?_, ⟨openSlabHomeomorph hlt⟩, closure_openSlab hlt,
    isStrongDeformationRetract_closedSlab hlt.le, not_isRetract_open_slab hlt⟩
  · rw [hIp, frontier_openSlab hlt]
    rintro q ⟨hq, -⟩
    exact Or.inr hq
  · rw [hIm, frontier_openSlab hlt]
    rintro q ⟨hq, -⟩
    exact Or.inl hq

end HypConeStructure

/-! ## 6. Instances -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance**: in `ℝ × HypPlaneCone θ`, `p = (0, apex)`, `δ = 1`: the future and past caps of
the static cylinder are `{±1} × B(apex, 1)`. -/
theorem staticCyl_apex :
    frontier (staticCyl ((0 : ℝ), (apex : HypPlaneCone θ)) 1) ∩
        (Causal.staticCausality (HypPlaneCone θ)).Iplus ⊤ {((0 : ℝ), apex)} =
      {(1 : ℝ)} ×ˢ ball apex 1 ∧
    frontier (staticCyl ((0 : ℝ), (apex : HypPlaneCone θ)) 1) ∩
        (Causal.staticCausality (HypPlaneCone θ)).Iminus ⊤ {((0 : ℝ), apex)} =
      {(-1 : ℝ)} ×ˢ ball apex 1 := by
  have h1 := (frontier_staticCyl_inter_Iplus ((0 : ℝ), (apex : HypPlaneCone θ)) one_pos).1
  have h2 := (frontier_staticCyl_inter_Iminus ((0 : ℝ), (apex : HypPlaneCone θ)) one_pos).1
  rw [zero_add] at h1
  rw [zero_sub] at h2
  exact ⟨h1, h2⟩

omit [Fact (0 < θ)] in
/-- **Instance of the refutation**: the open slab `(−1, 1) × HypPlaneCone θ` is not a retract. -/
theorem not_isRetract_open_slab_self : ¬ IsRetract (openSlab (HypPlaneCone θ) (-1) 1) :=
  haveI : Nonempty (HypPlaneCone θ) := ⟨apex⟩
  not_isRetract_open_slab (by norm_num)

/-- **Instance in `M(HypPlaneCone θ)`** (through `selfConeStructure θ` and its § 6 Causality, a
Causality of record): the cylinder clauses at `p = (0, apex)`, `δ = 1`, the slices, and the
corrected slab. -/
theorem cylinder_of_record_self :
    let A := selfConeStructure θ
    let C := A.fuchsK.adsParticleCausality A.fuchsK_isParticleStructure
    frontier (staticCyl ((0 : ℝ), (apex : HypPlaneCone θ)) 1) ∩ C.Iplus ⊤ {((0 : ℝ), apex)} =
        {(0 : ℝ) + 1} ×ˢ ball apex 1 ∧
      frontier (staticCyl ((0 : ℝ), (apex : HypPlaneCone θ)) 1) ∩ C.Iminus ⊤ {((0 : ℝ), apex)} =
        {(0 : ℝ) - 1} ×ˢ ball apex 1 ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × HypPlaneCone θ | q.1 = 0 - 1} ∧
      A.fuchsK.IsCauchySurfaceFor C {q : ℝ × HypPlaneCone θ | q.1 = 0 + 1} ∧
      {q : ℝ × HypPlaneCone θ | q.1 = 0 - 1} ⊆ C.Iminus ⊤ {q | q.1 = 0 + 1} ∧
      Nonempty (openSlab (HypPlaneCone θ) (0 - 1) (0 + 1) ≃ₜ HypPlaneCone θ × ℝ) ∧
      ¬ IsRetract (openSlab (HypPlaneCone θ) (0 - 1) (0 + 1)) := by
  intro A C
  have hC : C.toPrecausality = A.fuchsK.precausality :=
    A.fuchsK.adsParticleCausality_toPrecausality _
  have hM := isConeMetric_self θ
  obtain ⟨-, -, -, -, -, hIp, -, hIm, -, hS⟩ :=
    A.staticCyl_of_record hM hC ((0 : ℝ), (apex : HypPlaneCone θ)) one_pos
  obtain ⟨-, -, hc1, hc2, -, -, ⟨e⟩, -, -, hn⟩ :=
    A.corrected_slab_of_record hM hC ((0 : ℝ), (apex : HypPlaneCone θ)) one_pos
  exact ⟨hIp, hIm, hc1, hc2, hS, ⟨e⟩, hn⟩

end HypPlaneCone

end GX
