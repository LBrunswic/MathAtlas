import GX.BBS.HSQuotient
import GX.BBS.KStructureGlue

/-!
# Totality of the time orientation of the isotropic leaves of a Hausdorff singular HS-surface

Research target `T-bbs-ds-isotropic-total` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`
N30 § 3, N31 § 3), BBS § 5.2, `papers/bbs/legacy/labeled/colI_v1.tex` l.2041, l.2044. No ledger
label of its own: pseudo-label `BBS:l2041:isotropic-total`, **not marked** (the master records
research results). 0 `sorry`. The time orientation of record is DEC-280 (b)'s, as in
`GX.BBS.HSIsotropicOrient`: `GX.DSLe` read in charts along a leaf (`IsoFutArc`, `IsoFutLeafRel`).

> Let $c: \R \to L$ be a parametrization of a leaf $L$ of $\cF_i$, increasing with respect to the
> time orientation. (l.2041)
>
> By assumption, $T$ contains no CCC. (l.2044)

## Main declarations

* **Abstract part.** For any relation `R`: if two steps leaving one point are comparable by a
  step (fork), chains leaving one point are comparable by a chain
  (`GX.reflTransGen_comparable_of_fork`); dually for join
  (`GX.reflTransGen_comparable_of_join`, through `Function.swap`); with both, two points of one
  class of `EqvGen R` are comparable for `ReflTransGen R` (`GX.reflTransGen_comparable_of_eqvGen`,
  the four cases `a ≤ b ≤ c`, `a ≤ b ≥ c`, `a ≥ b ≤ c`, `a ≥ b ≥ c` of N30 § 3).
* **Standard arcs.** `GX.SingularHSStructure.IsoStdArc A ε e σ L`: the chart `e` contains the
  leaf segment `isoCurve ε σ '' [0, L]`; its sub-arcs are future arcs (`…IsoStdArc.isoFutArc`),
  and every future arc is standard with the same ends (`…IsoFutArc.exists_isoStdArc`). Two
  standard arcs through one point agree near it up to a continuous increasing reparametrisation
  (`…IsoStdArc.exists_local_compare`: the chart change is near the point an element `g` of
  `SO₀(1,2)`, `g` maps `ε`-leaves to `ε`-leaves (`smul_isoLeaf`) and preserves `DSLe`
  (`dsLe_smul_iff`); the reparametrisation is `s ↦ isoParam σ₂ (g • isoCurve ε σ₁ s)`).
* **(i) Fork, (ii) join** on a Hausdorff surface (`…IsoStdArc.fork`, `…IsoStdArc.join`,
  `…isoFutArc_fork`, `…isoFutArc_join`): two future arcs leaving (ending at) one point are
  comparable by a single future arc between their other ends. The continuation argument of N30
  § 3: the parameters of the first arc whose points lie on the image of the second form a closed
  set (that image is compact, hence closed in the Hausdorff `M`: the only use of `T2Space`),
  containing `0`, and open to the right as long as the end of the second arc is not reached
  (mathlib's `IsClosed.Icc_subset_of_forall_mem_nhdsWithin`).
* **(iii) Totality.** `…reflTransGen_isoFutArc_total`: two points of one leaf `isoFolLeaf A ε x`
  of a Hausdorff singular HS-surface are comparable for the chains of future arcs;
  `…isoFutLeafRel_total` for the oriented leaf relation.
* **(iv) The order of l.2041.** `…isoLeafLinearOrder`: under `T2Space M` and `¬ A.HasCCC`,
  HSIsotropicOrient's partial order `isoLeafOrder` on every leaf is a linear order
  (`…isoLeafLinearOrder_le_iff`: its `≤` is `IsoFutLeafRel`).
* **(v) The branched surface.** `GX.hsBranch` on `GX.HSBranch`: two copies of `HS²` glued
  (`SingularChartStructure.glue`, KStructureGlue) along `HS² ∖ hsBranchSeg`, `hsBranchSeg` the
  closed segment `{[p₀ + s n] : 0 ≤ s ≤ 1}` of the `1`-leaf of `p₀ = [(0,1,0)]`. Every chart is
  the folding map on its domain (`GX.hsBranch_chart_eq`), so `dsTime ∘ fold` is a time function
  and there is no CCC; the point `[p₀ − n]` precedes the two copies of `[p₀ + n/2]`, which lie
  on its leaf and are incomparable (`GX.hsBranch_leaf_branches`). The surface is therefore not
  Hausdorff, which is proved there from (iii) itself.

## Hypothesis checklist

| roadmap / N30 § 3 | here |
|---|---|
| `A : SingularHSStructure M`, `[T2Space M]`, `ε ^ 2 = 1`, on `A.regDeSitter` | ⚠ strengthened: a `SingularHSStructure` does not carry Hausdorff separation, so `[T2Space M]` is an explicit hypothesis (the paper's surfaces are closed, hence Hausdorff; it is necessary: (v)); no compactness, positivity or causality; the points are those of `A.isoFolLeaf ε x`, which lies in `A.regDeSitter` |
| (i) fork, conclusion `ReflTransGen (IsoFutArc ε) y z ∨ …` | ✓ strengthened: a single `IsoFutArc` one way or the other |
| (ii) join | ✓ the same, a single arc |
| (iii) comparability on a leaf, through `eqvGen_isoFutArc_iff` | ✓ `reflTransGen_isoFutArc_total`, `isoFutLeafRel_total` (by induction on `EqvGen` with the chain fork/join; the « strong induction on the length » of the roadmap is replaced by two nested head inductions, no lengths) |
| (iv) under `¬ A.HasCCC`, `isoLeafOrder` linear | ✓ `isoLeafLinearOrder` (needs `T2Space M` as well) |
| (v) optional: a non-Hausdorff surface with two incomparable leaf points | ✓ built: `hsBranch_leaf_branches` (two copies of `HS²` glued off a closed segment of a leaf rather than a closed half-leaf: a half-leaf of `dS²` is not closed in `HS²`, its closure adds the null point `[n]`; argued, not formalized) |
| instances: `HS²`, the restriction of `HS²` to an open set | ✓ `isoFutLeafRel_total_hs2`, `isoFutLeafRel_total_restrictTo_hs2`, the linear order on a leaf of `HS²` with a strict inequality `isoLeafLinearOrder_hs2_instance`; and the Hausdorff Misner quotient with a CCC (`dsMisnerQuotient_isoFutLeafRel_total`, `dsMisnerQuotient_total_not_antisymm`) |

## SCOPE (disclosed)

* **(a) Readings.** As in HSIsotropicOrient (DEC-280 (b)). Totality is stated for
  `ReflTransGen (IsoFutArc ε)` and for `IsoFutLeafRel ε` (its transitive closure; on leaf points
  the two agree up to reflexivity).
* **(b) Totality does not need `¬ HasCCC`.** On the Hausdorff Misner quotient of HSQuotient the
  leaves are total while the oriented relation is not antisymmetric; only (iv) needs l.2044.
* **(c) Not here.** That a leaf is homeomorphic to `ℝ` or to a circle, i.e. the parametrisation
  `c : ℝ → L` of l.2041 as a map; the extension at degree-2 space-like singular points
  (l.2027–2028); Poincaré–Bendixson (l.2044, DEC-215).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on
`GX.BBS.HSIsotropicOrient` (through `GX.BBS.HSQuotient`, for the Misner instance) and
`GX.BBS.KStructureGlue` (the gluing of (v)); lean-causal only through these strict modules
(`Causal.Gluing`, DEC-33).
-/
noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. Fork, join and totality for an abstract relation -/

section Abstract

variable {α : Type*} {R : α → α → Prop}

/-- **Chains that leave one point are comparable**, when single steps that leave one point are. -/
theorem reflTransGen_comparable_of_fork
    (hfork : ∀ {x y z}, R x y → R x z → R y z ∨ R z y) {x y z : α}
    (hy : Relation.ReflTransGen R x y) (hz : Relation.ReflTransGen R x z) :
    Relation.ReflTransGen R y z ∨ Relation.ReflTransGen R z y := by
  induction hy using Relation.ReflTransGen.head_induction_on generalizing z with
  | refl => exact Or.inl hz
  | head hxu huy ih =>
    suffices key : ∀ {w}, Relation.ReflTransGen R w z → R w _ →
        Relation.ReflTransGen R _ z ∨ Relation.ReflTransGen R z _ from key hz hxu
    intro w hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => intro hzu; exact Or.inr (Relation.ReflTransGen.head hzu huy)
    | head hwv hvz ih2 =>
      intro hwu
      rcases hfork hwu hwv with h | h
      · exact ih (Relation.ReflTransGen.head h hvz)
      · exact ih2 h

/-- **Chains that end at one point are comparable**, when single steps that end at one point are. -/
theorem reflTransGen_comparable_of_join
    (hjoin : ∀ {x y z}, R y x → R z x → R y z ∨ R z y) {x y z : α}
    (hy : Relation.ReflTransGen R y x) (hz : Relation.ReflTransGen R z x) :
    Relation.ReflTransGen R y z ∨ Relation.ReflTransGen R z y := by
  have h := reflTransGen_comparable_of_fork (R := Function.swap R)
    (fun h₁ h₂ => (hjoin h₁ h₂).symm) (Relation.reflTransGen_swap.2 hy)
    (Relation.reflTransGen_swap.2 hz)
  exact (h.imp Relation.reflTransGen_swap.1 Relation.reflTransGen_swap.1).symm

/-- **Totality on the classes of the generated equivalence**: with fork and join, two points of
one class of `EqvGen R` are comparable for `ReflTransGen R`. -/
theorem reflTransGen_comparable_of_eqvGen
    (hfork : ∀ {x y z}, R x y → R x z → R y z ∨ R z y)
    (hjoin : ∀ {x y z}, R y x → R z x → R y z ∨ R z y) {x y : α}
    (h : Relation.EqvGen R x y) :
    Relation.ReflTransGen R x y ∨ Relation.ReflTransGen R y x := by
  induction h with
  | rel a b hab => exact Or.inl (Relation.ReflTransGen.single hab)
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with h₁ | h₁ <;> rcases ih₂ with h₂ | h₂
    · exact Or.inl (h₁.trans h₂)
    · exact reflTransGen_comparable_of_join (R := R) (fun h h' => hjoin h h') h₁ h₂
    · exact reflTransGen_comparable_of_fork (R := R) (fun h h' => hfork h h') h₁ h₂
    · exact Or.inr (h₂.trans h₁)

end Abstract

namespace SingularHSStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y z : M}

/-! ## 2. Standard future arcs -/

/-- **A standard future arc**: the chart `e ∈ A.atlas` contains the segment `isoCurve ε σ '' [0, L]`
of the leaf of a de Sitter point `σ`; its points in `M` are `e.symm (isoCurve ε σ s)`. -/
def IsoStdArc (A : SingularHSStructure M) (ε : ℝ) (e : OpenPartialHomeomorph M (HS 2)) (σ : HS 2)
    (L : ℝ) : Prop :=
  e ∈ A.atlas ∧ σ ∈ HS.piece 2 .deSitter ∧ 0 ≤ L ∧ ∀ s ∈ Icc 0 L, isoCurve ε σ s ∈ e.target

/-- **A sub-arc of a standard arc is a future arc.** -/
theorem IsoStdArc.isoFutArc (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} {σ : HS 2}
    {L : ℝ} (h : A.IsoStdArc ε e σ L) {s s' : ℝ} (hs : s ∈ Icc 0 L) (hs' : s' ∈ Icc 0 L)
    (hss : s ≤ s') : A.IsoFutArc ε (e.symm (isoCurve ε σ s)) (e.symm (isoCurve ε σ s')) := by
  obtain ⟨he, hσ, -, ht⟩ := h
  have hsub : Icc s s' ⊆ Icc 0 L := Icc_subset_Icc hs.1 hs'.2
  have hes : e (e.symm (isoCurve ε σ s)) = isoCurve ε σ s := e.right_inv (ht s hs)
  refine ⟨e, he, ?_, fun t => e.symm (isoCurve ε σ t), s, s', hss, ?_, rfl, rfl,
    fun t htI => ⟨e.map_target (ht t (hsub htI)), ?_⟩, fun t htI t' ht'I htt => ?_⟩
  · rw [hes]; exact isoCurve_mem_deSitter hε hσ s
  · exact e.continuousOn_symm.comp (continuous_isoCurve hε hσ).continuousOn
      fun t htI => ht t (hsub htI)
  · rw [e.right_inv (ht t (hsub htI)), hes,
      isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ s)]
    exact isoCurve_mem_isoLeaf ε σ t
  · simp only
    rw [e.right_inv (ht t (hsub htI)), e.right_inv (ht t' (hsub ht'I))]
    exact (dsLe_isoCurve_iff hε hσ).2 htt

/-- **Every future arc is a standard one** (same ends). -/
theorem IsoFutArc.exists_isoStdArc (hε : ε ^ 2 = 1) (h : A.IsoFutArc ε x y) :
    ∃ (e : OpenPartialHomeomorph M (HS 2)) (σ : HS 2) (L : ℝ), A.IsoStdArc ε e σ L ∧
      e.symm (isoCurve ε σ 0) = x ∧ e.symm (isoCurve ε σ L) = y := by
  obtain ⟨e, he, hd, c, a, b, hab, hcc, rfl, rfl, hl, hle⟩ := h
  set σ := e (c a) with hσ
  set f : ℝ → ℝ := fun t => isoParam σ (e (c t)) with hf
  have hfc : ContinuousOn f (Icc a b) :=
    (continuousOn_isoParam σ).comp (e.continuousOn.comp hcc fun t ht => (hl t ht).1)
      fun t ht => isoLeaf_subset_deSitter hε hd (hl t ht).2
  have hfa : f a = 0 := by
    have := isoParam_isoCurve hε hd 0
    rwa [isoCurve_zero] at this
  have hcurve : ∀ t ∈ Icc a b, isoCurve ε σ (f t) = e (c t) := fun t ht =>
    isoCurve_isoParam hε hd (hl t ht).2
  have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hfb : 0 ≤ f b := by
    rw [← hfa]
    exact (dsLe_iff_isoParam_le hε hd (hl a haI).2 (hl b hbI).2).1 (hle a haI b hbI hab)
  have hIVT : Icc (f a) (f b) ⊆ f '' Icc a b := intermediate_value_Icc hab hfc
  refine ⟨e, σ, f b, ⟨he, hd, hfb, fun s hs => ?_⟩, ?_, ?_⟩
  · rw [← hfa] at hs
    obtain ⟨t, ht, rfl⟩ := hIVT hs
    rw [hcurve t ht]
    exact e.map_source (hl t ht).1
  · rw [isoCurve_zero]
    exact e.left_inv (hl a haI).1
  · rw [hcurve b hbI]
    exact e.left_inv (hl b hbI).1

/-- **Two standard arcs through one point agree near it, up to an increasing reparametrisation**
(the chart change is locally an element of `SO₀(1,2)`, which maps `ε`-leaves to `ε`-leaves and
preserves `DSLe`). -/
theorem IsoStdArc.exists_local_compare (hε : ε ^ 2 = 1)
    {e₁ e₂ : OpenPartialHomeomorph M (HS 2)} {σ₁ σ₂ : HS 2} {L₁ L₂ : ℝ}
    (h₁ : A.IsoStdArc ε e₁ σ₁ L₁) (h₂ : A.IsoStdArc ε e₂ σ₂ L₂) {s₁ s₂ : ℝ}
    (hs₁ : s₁ ∈ Icc 0 L₁) (hs₂ : s₂ ∈ Icc 0 L₂)
    (heq : e₁.symm (isoCurve ε σ₁ s₁) = e₂.symm (isoCurve ε σ₂ s₂)) :
    ∃ r : ℝ → ℝ, ContinuousAt r s₁ ∧ r s₁ = s₂ ∧ Monotone r ∧
      ∀ᶠ s in 𝓝 s₁, e₁.symm (isoCurve ε σ₁ s) = e₂.symm (isoCurve ε σ₂ (r s)) := by
  obtain ⟨he₁, hσ₁, -, ht₁⟩ := h₁
  obtain ⟨he₂, hσ₂, -, ht₂⟩ := h₂
  set w := e₁.symm (isoCurve ε σ₁ s₁) with hw
  have hw1 : w ∈ e₁.source := e₁.map_target (ht₁ s₁ hs₁)
  have hw2 : w ∈ e₂.source := by rw [heq]; exact e₂.map_target (ht₂ s₂ hs₂)
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₁ he₁ e₂ he₂) hw1 hw2
  have hγc : ContinuousAt (fun s => e₁.symm (isoCurve ε σ₁ s)) s₁ :=
    (e₁.continuousAt_symm (ht₁ s₁ hs₁)).comp (continuous_isoCurve hε hσ₁).continuousAt
  have hev : ∀ᶠ s in 𝓝 s₁, (e₂ (e₁.symm (isoCurve ε σ₁ s)) =
      g • e₁ (e₁.symm (isoCurve ε σ₁ s)) ∧ e₁.symm (isoCurve ε σ₁ s) ∈ e₂.source) ∧
        isoCurve ε σ₁ s ∈ e₁.target :=
    (hγc.eventually (hg.and (e₂.open_source.mem_nhds hw2))).and
      ((continuous_isoCurve hε hσ₁).continuousAt.eventually
        (e₁.open_target.mem_nhds (ht₁ s₁ hs₁)))
  have hw₂e : e₂ w = isoCurve ε σ₂ s₂ := by rw [heq]; exact e₂.right_inv (ht₂ s₂ hs₂)
  have hgw : g • isoCurve ε σ₁ s₁ = isoCurve ε σ₂ s₂ := by
    rw [← hw₂e, hg.self_of_nhds, hw, e₁.right_inv (ht₁ s₁ hs₁)]
  have hgσ : g • σ₁ ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff g).2 hσ₁
  have hgL : ∀ s, g • isoCurve ε σ₁ s ∈ isoLeaf ε (g • σ₁) := fun s => by
    rw [← smul_isoLeaf hε g hσ₁]
    exact mem_image_of_mem _ (isoCurve_mem_isoLeaf ε σ₁ s)
  have hLL : isoLeaf ε (g • σ₁) = isoLeaf ε σ₂ := by
    have h1 := isoLeaf_eq_of_mem hε hgσ (hgw ▸ hgL s₁)
    rw [← h1]
    exact isoLeaf_eq_of_mem hε hσ₂ (isoCurve_mem_isoLeaf ε σ₂ s₂)
  have hL : ∀ s, g • isoCurve ε σ₁ s ∈ isoLeaf ε σ₂ := fun s => hLL ▸ hgL s
  refine ⟨fun s => isoParam σ₂ (g • isoCurve ε σ₁ s), ?_, ?_, ?_, ?_⟩
  · exact ContinuousAt.comp (f := fun s => g • isoCurve ε σ₁ s)
      ((continuousOn_isoParam σ₂).continuousAt (HS.isOpen_deSitter.mem_nhds
      (isoLeaf_subset_deSitter hε hσ₂ (hL s₁))))
      ((continuous_const_smul g).comp (continuous_isoCurve hε hσ₁)).continuousAt
  · simp only
    rw [hgw, isoParam_isoCurve hε hσ₂]
  · intro s s' hss
    have h1 : DSLe (isoCurve ε σ₁ s) (isoCurve ε σ₁ s') := (dsLe_isoCurve_iff hε hσ₁).2 hss
    rw [← dsLe_smul_iff g] at h1
    exact (dsLe_iff_isoParam_le hε hσ₂ (hL s) (hL s')).1 h1
  · filter_upwards [hev] with s hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    rw [isoCurve_isoParam hε hσ₂ (hL s), ← e₁.right_inv h3, ← h1, e₂.left_inv h2,
      e₁.right_inv h3]

/-! ## 3. Fork and join on a Hausdorff surface -/

/-- **Fork for standard arcs** (N30 § 3): two standard arcs leaving one point of a Hausdorff
surface are nested, and the rest of the longer one is a future arc between their ends. -/
theorem IsoStdArc.fork [T2Space M] (hε : ε ^ 2 = 1)
    {e₁ e₂ : OpenPartialHomeomorph M (HS 2)} {σ₁ σ₂ : HS 2} {L₁ L₂ : ℝ}
    (h₁ : A.IsoStdArc ε e₁ σ₁ L₁) (h₂ : A.IsoStdArc ε e₂ σ₂ L₂)
    (h0 : e₁.symm (isoCurve ε σ₁ 0) = e₂.symm (isoCurve ε σ₂ 0)) :
    A.IsoFutArc ε (e₁.symm (isoCurve ε σ₁ L₁)) (e₂.symm (isoCurve ε σ₂ L₂)) ∨
      A.IsoFutArc ε (e₂.symm (isoCurve ε σ₂ L₂)) (e₁.symm (isoCurve ε σ₁ L₁)) := by
  set γ₁ : ℝ → M := fun s => e₁.symm (isoCurve ε σ₁ s) with hγ₁
  set γ₂ : ℝ → M := fun s => e₂.symm (isoCurve ε σ₂ s) with hγ₂
  have h0₁ : (0 : ℝ) ∈ Icc 0 L₁ := ⟨le_rfl, h₁.2.2.1⟩
  have h0₂ : (0 : ℝ) ∈ Icc 0 L₂ := ⟨le_rfl, h₂.2.2.1⟩
  have hL₁ : L₁ ∈ Icc 0 L₁ := ⟨h₁.2.2.1, le_rfl⟩
  have hL₂ : L₂ ∈ Icc 0 L₂ := ⟨h₂.2.2.1, le_rfl⟩
  have hcont₁ : ContinuousOn γ₁ (Icc 0 L₁) :=
    e₁.continuousOn_symm.comp (continuous_isoCurve hε h₁.2.1).continuousOn h₁.2.2.2
  have hcont₂ : ContinuousOn γ₂ (Icc 0 L₂) :=
    e₂.continuousOn_symm.comp (continuous_isoCurve hε h₂.2.1).continuousOn h₂.2.2.2
  have hI₂ : IsClosed (γ₂ '' Icc 0 L₂) := (isCompact_Icc.image_of_continuousOn hcont₂).isClosed
  by_cases hz : ∃ s ∈ Icc 0 L₁, γ₁ s = γ₂ L₂
  · obtain ⟨s, hs, hsz⟩ := hz
    right
    have := h₁.isoFutArc hε hs hL₁ hs.2
    rwa [show e₁.symm (isoCurve ε σ₁ s) = γ₂ L₂ from hsz] at this
  · push Not at hz
    set C : Set ℝ := γ₁ ⁻¹' (γ₂ '' Icc 0 L₂) with hC
    have hclosed : IsClosed (C ∩ Icc 0 L₁) := by
      rw [inter_comm]
      exact hcont₁.preimage_isClosed_of_isClosed isClosed_Icc hI₂
    have h0C : (0 : ℝ) ∈ C := ⟨0, h0₂, h0.symm⟩
    have hsub : Icc 0 L₁ ⊆ C := by
      refine hclosed.Icc_subset_of_forall_mem_nhdsWithin h0C fun s hs => ?_
      obtain ⟨⟨r₀, hr₀, hr₀e⟩, hsI⟩ := hs
      have hsI' : s ∈ Icc 0 L₁ := Ico_subset_Icc_self hsI
      have hr₀L : r₀ < L₂ := lt_of_le_of_ne hr₀.2 fun h => hz s hsI' (by rw [← hr₀e, h])
      obtain ⟨r, hrc, hrs, hrm, hev⟩ := h₁.exists_local_compare hε h₂ hsI' hr₀ hr₀e.symm
      have hlt : ∀ᶠ s' in 𝓝 s, r s' < L₂ :=
        hrc.eventually (gt_mem_nhds (by rw [hrs]; exact hr₀L))
      filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
        with s' h1 h2 h3
      refine ⟨r s', ⟨?_, h2.le⟩, h1.symm⟩
      have := hrm (le_of_lt h3)
      rw [hrs] at this
      exact hr₀.1.trans this
    obtain ⟨r₀, hr₀, hr₀e⟩ := hsub hL₁
    left
    have := h₂.isoFutArc hε hr₀ hL₂ hr₀.2
    rwa [show e₂.symm (isoCurve ε σ₂ r₀) = γ₁ L₁ from hr₀e] at this

/-- **Join for standard arcs**: two standard arcs ending at one point of a Hausdorff surface are
nested, and the beginning of the longer one is a future arc between their starts. -/
theorem IsoStdArc.join [T2Space M] (hε : ε ^ 2 = 1)
    {e₁ e₂ : OpenPartialHomeomorph M (HS 2)} {σ₁ σ₂ : HS 2} {L₁ L₂ : ℝ}
    (h₁ : A.IsoStdArc ε e₁ σ₁ L₁) (h₂ : A.IsoStdArc ε e₂ σ₂ L₂)
    (hL : e₁.symm (isoCurve ε σ₁ L₁) = e₂.symm (isoCurve ε σ₂ L₂)) :
    A.IsoFutArc ε (e₁.symm (isoCurve ε σ₁ 0)) (e₂.symm (isoCurve ε σ₂ 0)) ∨
      A.IsoFutArc ε (e₂.symm (isoCurve ε σ₂ 0)) (e₁.symm (isoCurve ε σ₁ 0)) := by
  set γ₁ : ℝ → M := fun s => e₁.symm (isoCurve ε σ₁ s) with hγ₁
  set γ₂ : ℝ → M := fun s => e₂.symm (isoCurve ε σ₂ s) with hγ₂
  have h0₁ : (0 : ℝ) ∈ Icc 0 L₁ := ⟨le_rfl, h₁.2.2.1⟩
  have h0₂ : (0 : ℝ) ∈ Icc 0 L₂ := ⟨le_rfl, h₂.2.2.1⟩
  have hL₁ : L₁ ∈ Icc 0 L₁ := ⟨h₁.2.2.1, le_rfl⟩
  have hL₂ : L₂ ∈ Icc 0 L₂ := ⟨h₂.2.2.1, le_rfl⟩
  have hcont₁ : ContinuousOn γ₁ (Icc 0 L₁) :=
    e₁.continuousOn_symm.comp (continuous_isoCurve hε h₁.2.1).continuousOn h₁.2.2.2
  have hcont₂ : ContinuousOn γ₂ (Icc 0 L₂) :=
    e₂.continuousOn_symm.comp (continuous_isoCurve hε h₂.2.1).continuousOn h₂.2.2.2
  have hI₂ : IsClosed (γ₂ '' Icc 0 L₂) := (isCompact_Icc.image_of_continuousOn hcont₂).isClosed
  by_cases hz : ∃ s ∈ Icc 0 L₁, γ₁ s = γ₂ 0
  · obtain ⟨s, hs, hsz⟩ := hz
    left
    have := h₁.isoFutArc hε h0₁ hs hs.1
    rwa [show e₁.symm (isoCurve ε σ₁ s) = γ₂ 0 from hsz] at this
  · push Not at hz
    set C : Set ℝ := (fun u => γ₁ (L₁ - u)) ⁻¹' (γ₂ '' Icc 0 L₂) with hC
    have hmaps : MapsTo (fun u => L₁ - u) (Icc 0 L₁) (Icc 0 L₁) := fun u hu =>
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hcont : ContinuousOn (fun u => γ₁ (L₁ - u)) (Icc 0 L₁) :=
      hcont₁.comp (continuous_const.sub continuous_id).continuousOn hmaps
    have hclosed : IsClosed (C ∩ Icc 0 L₁) := by
      rw [inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hI₂
    have h0C : (0 : ℝ) ∈ C := ⟨L₂, hL₂, by simp only [sub_zero]; exact hL.symm⟩
    have hsub : Icc 0 L₁ ⊆ C := by
      refine hclosed.Icc_subset_of_forall_mem_nhdsWithin h0C fun u hu => ?_
      obtain ⟨⟨r₀, hr₀, hr₀e⟩, huI⟩ := hu
      have hsI : L₁ - u ∈ Icc 0 L₁ := hmaps (Ico_subset_Icc_self huI)
      have hr₀0 : 0 < r₀ := lt_of_le_of_ne hr₀.1 fun h => hz _ hsI (by rw [h]; exact hr₀e.symm)
      obtain ⟨r, hrc, hrs, hrm, hev⟩ := h₁.exists_local_compare hε h₂ hsI hr₀ hr₀e.symm
      have hpos : ∀ᶠ s' in 𝓝 (L₁ - u), 0 < r s' :=
        hrc.eventually (lt_mem_nhds (by rw [hrs]; exact hr₀0))
      have hcomp : Tendsto (fun u' => L₁ - u') (𝓝 u) (𝓝 (L₁ - u)) :=
        (continuous_const.sub continuous_id).tendsto u
      filter_upwards [nhdsWithin_le_nhds (hcomp.eventually hev),
        nhdsWithin_le_nhds (hcomp.eventually hpos), self_mem_nhdsWithin] with u' h1 h2 h3
      refine ⟨r (L₁ - u'), ⟨h2.le, ?_⟩, h1.symm⟩
      have := hrm (show L₁ - u' ≤ L₁ - u by linarith [mem_Ioi.1 h3])
      rw [hrs] at this
      exact this.trans hr₀.2
    obtain ⟨r₀, hr₀, hr₀e⟩ := hsub hL₁
    right
    have := h₂.isoFutArc hε h0₂ hr₀ hr₀.1
    have hr : e₂.symm (isoCurve ε σ₂ r₀) = γ₁ 0 := by
      have h := hr₀e
      simp only [sub_self] at h
      exact h
    rwa [hr] at this

/-- **(i) Fork**: two future arcs leaving one point of a Hausdorff singular HS-surface are
comparable by a future arc between their ends. -/
theorem isoFutArc_fork [T2Space M] (hε : ε ^ 2 = 1) (h₁ : A.IsoFutArc ε x y)
    (h₂ : A.IsoFutArc ε x z) : A.IsoFutArc ε y z ∨ A.IsoFutArc ε z y := by
  obtain ⟨e₁, σ₁, L₁, hs₁, rfl, rfl⟩ := h₁.exists_isoStdArc hε
  obtain ⟨e₂, σ₂, L₂, hs₂, h0, rfl⟩ := h₂.exists_isoStdArc hε
  exact IsoStdArc.fork hε hs₁ hs₂ h0.symm

/-- **(ii) Join**: two future arcs ending at one point of a Hausdorff singular HS-surface are
comparable by a future arc between their starts. -/
theorem isoFutArc_join [T2Space M] (hε : ε ^ 2 = 1) (h₁ : A.IsoFutArc ε y x)
    (h₂ : A.IsoFutArc ε z x) : A.IsoFutArc ε y z ∨ A.IsoFutArc ε z y := by
  obtain ⟨e₁, σ₁, L₁, hs₁, rfl, rfl⟩ := h₁.exists_isoStdArc hε
  obtain ⟨e₂, σ₂, L₂, hs₂, rfl, hL⟩ := h₂.exists_isoStdArc hε
  exact IsoStdArc.join hε hs₁ hs₂ hL.symm

/-! ## 4. Totality on a leaf -/

/-- **(iii) Two points of one leaf are comparable** for the chains of future arcs. -/
theorem reflTransGen_isoFutArc_total [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.isoFolLeaf ε x)
    (hz : z ∈ A.isoFolLeaf ε x) :
    Relation.ReflTransGen (A.IsoFutArc ε) y z ∨ Relation.ReflTransGen (A.IsoFutArc ε) z y := by
  have hx : x ∈ A.regDeSitter := (isoLeafRel_regDeSitter hε hy).1
  have hyz : Relation.EqvGen (A.IsoFutArc ε) y z := by
    have h1 := (eqvGen_isoFutArc_iff hε hx).2 hy
    have h2 := (eqvGen_isoFutArc_iff hε hx).2 hz
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h1) h2
  exact reflTransGen_comparable_of_eqvGen (R := A.IsoFutArc ε)
    (fun h h' => isoFutArc_fork hε h h') (fun h h' => isoFutArc_join hε h h') hyz

/-- **(iii) The oriented leaf relation is total on every leaf** of a Hausdorff singular
HS-surface. -/
theorem isoFutLeafRel_total [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.isoFolLeaf ε x)
    (hz : z ∈ A.isoFolLeaf ε x) : A.IsoFutLeafRel ε y z ∨ A.IsoFutLeafRel ε z y := by
  have hyd : y ∈ A.regDeSitter := (isoLeafRel_regDeSitter hε hy).2
  have hzd : z ∈ A.regDeSitter := (isoLeafRel_regDeSitter hε hz).2
  have conv : ∀ {u v : M}, u ∈ A.regDeSitter → Relation.ReflTransGen (A.IsoFutArc ε) u v →
      A.IsoFutLeafRel ε u v := fun hu h => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
    · rw [h]; exact isoFutLeafRel_refl hu
    · exact h
  rcases reflTransGen_isoFutArc_total hε hy hz with h | h
  · exact Or.inl (conv hyd h)
  · exact Or.inr (conv hzd h)

/-- **(iv) The time orientation of a leaf is a linear order** (l.2041), on a Hausdorff singular
HS-surface without CCC (l.2044): `isoLeafOrder` made linear. -/
abbrev isoLeafLinearOrder [T2Space M] (hε : ε ^ 2 = 1) (hA : ¬ A.HasCCC) (x : M) :
    LinearOrder (A.isoFolLeaf ε x) :=
  { isoLeafOrder hε hA x with
    le_total := fun y z => isoFutLeafRel_total hε y.2 z.2
    toDecidableLE := Classical.decRel _ }

theorem isoLeafLinearOrder_le_iff [T2Space M] (hε : ε ^ 2 = 1) (hA : ¬ A.HasCCC) {x : M}
    (y z : A.isoFolLeaf ε x) :
    (isoLeafLinearOrder hε hA x).le y z ↔ A.IsoFutLeafRel ε y z :=
  Iff.rfl

/-! ## 5. Instances -/

/-- **`HS²`** (recovering `isoFutLeafRel_total_ofHSSurface_hs2` from the general theorem). -/
theorem isoFutLeafRel_total_hs2 (hε : ε ^ 2 = 1) {σ τ τ' : HS 2}
    (hτ : τ ∈ (ofHSSurface (HS 2)).isoFolLeaf ε σ) (hτ' : τ' ∈ (ofHSSurface (HS 2)).isoFolLeaf ε σ) :
    (ofHSSurface (HS 2)).IsoFutLeafRel ε τ τ' ∨ (ofHSSurface (HS 2)).IsoFutLeafRel ε τ' τ :=
  isoFutLeafRel_total hε hτ hτ'

/-- **The restriction of `HS²` to an open set** (a Hausdorff surface whose leaves are the arcs of
the leaves of `HS²` inside `U`). -/
theorem isoFutLeafRel_total_restrictTo_hs2 (U : TopologicalSpace.Opens (HS 2)) (hε : ε ^ 2 = 1)
    {σ τ τ' : U} (hτ : τ ∈ ((ofHSSurface (HS 2)).restrictTo U).isoFolLeaf ε σ)
    (hτ' : τ' ∈ ((ofHSSurface (HS 2)).restrictTo U).isoFolLeaf ε σ) :
    ((ofHSSurface (HS 2)).restrictTo U).IsoFutLeafRel ε τ τ' ∨
      ((ofHSSurface (HS 2)).restrictTo U).IsoFutLeafRel ε τ' τ :=
  isoFutLeafRel_total hε hτ hτ'

/-- **The linear order of (iv) on a leaf of `HS²`** (no CCC: `not_hasCCC_ofHSSurface_hs2`): on the
`1`-leaf of `p₀ = [(0,1,0)]`, `p₀ ≤ [p₀ + n]` and not conversely. -/
theorem isoLeafLinearOrder_hs2_instance :
    ∃ y z : (ofHSSurface (HS 2)).isoFolLeaf 1 isoBasePt,
      (isoLeafLinearOrder (one_pow 2) not_hasCCC_ofHSSurface_hs2 isoBasePt).lt y z := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hd : isoBasePt ∈ (ofHSSurface (HS 2)).regDeSitter := by
    rw [regDeSitter_ofHSSurface_hs2]; exact isoBasePt_mem
  obtain ⟨h1, h2, -⟩ := isoFutLeafRel_instance
  have hz : isoCurve 1 isoBasePt 1 ∈ (ofHSSurface (HS 2)).isoFolLeaf 1 isoBasePt :=
    h1.isoLeafRel
  refine ⟨⟨isoBasePt, mem_isoFolLeaf_self hd⟩, ⟨_, hz⟩, ?_⟩
  letI := isoLeafLinearOrder hε not_hasCCC_ofHSSurface_hs2 isoBasePt
  show _ < _
  exact lt_of_le_not_ge h1 h2

end SingularHSStructure

/-- **A Hausdorff surface with a CCC** (the Misner-type quotient of `HS²`, `GX.BBS.HSQuotient`):
its leaves are totally ordered by the chains of future arcs, while the oriented leaf relation is
not antisymmetric there (`dsMisnerQuotient_isoFutLeafRel_cycle`). Totality does not need
`¬ HasCCC`; only antisymmetry does. -/
theorem dsMisnerQuotient_isoFutLeafRel_total {ζ : ℝ} (hζ : 0 < ζ)
    {x y z : Orbits (Multiplicative ℤ) (DSMisner ζ)}
    (hy : y ∈ (dsMisnerQuotient hζ).isoFolLeaf 1 x) (hz : z ∈ (dsMisnerQuotient hζ).isoFolLeaf 1 x) :
    (dsMisnerQuotient hζ).IsoFutLeafRel 1 y z ∨ (dsMisnerQuotient hζ).IsoFutLeafRel 1 z y := by
  haveI := t2Space_dsMisnerOrbits hζ
  exact SingularHSStructure.isoFutLeafRel_total (one_pow 2) hy hz

/-- **The Misner instance is non-trivial**: a leaf with two distinct points, each preceding the
other, on which the totality theorem applies. -/
theorem dsMisnerQuotient_total_not_antisymm {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ x y : Orbits (Multiplicative ℤ) (DSMisner ζ), y ∈ (dsMisnerQuotient hζ).isoFolLeaf 1 x ∧
      (dsMisnerQuotient hζ).IsoFutLeafRel 1 x y ∧ (dsMisnerQuotient hζ).IsoFutLeafRel 1 y x ∧
        x ≠ y := by
  obtain ⟨x, y, hxy, hyx, hne⟩ := dsMisnerQuotient_isoFutLeafRel_cycle hζ
  exact ⟨x, y, hxy.isoLeafRel, hxy, hyx, hne⟩

/-! ## 6. (v) Without Hausdorff separation a leaf branches -/

section Branch

open SingularHSStructure

/-- The closed segment `{[p₀ + s n] : 0 ≤ s ≤ 1}` of the `1`-leaf of `p₀ = [(0,1,0)]`. -/
def hsBranchSeg : Set (HS 2) := isoCurve 1 isoBasePt '' Icc 0 1

theorem isClosed_hsBranchSeg : IsClosed hsBranchSeg :=
  (isCompact_Icc.image (continuous_isoCurve (one_pow 2) isoBasePt_mem)).isClosed

/-- The open set `HS² ∖ hsBranchSeg` along which two copies of `HS²` are glued. -/
def hsBranchOpen : TopologicalSpace.Opens (HS 2) :=
  ⟨hsBranchSegᶜ, isClosed_hsBranchSeg.isOpen_compl⟩

theorem isoCurve_neg_one_mem_hsBranchOpen : isoCurve 1 isoBasePt (-1) ∈ hsBranchOpen := by
  rintro ⟨s, hs, h⟩
  have := isoCurve_injective (one_pow 2) isoBasePt_mem h
  linarith [hs.1]

theorem isoCurve_half_notMem_hsBranchOpen : isoCurve 1 isoBasePt (1 / 2) ∉ hsBranchOpen :=
  fun h => h ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

/-- The inclusion `HS² ∖ hsBranchSeg → HS²`. -/
abbrev hsBranchIncl : hsBranchOpen → HS 2 := Subtype.val

theorem isIsoEmbedding_hsBranchIncl :
    ((ofHSSurface (HS 2)).restrictTo hsBranchOpen).toChart.IsIsoEmbedding
      (ofHSSurface (HS 2)).toChart hsBranchIncl :=
  ⟨hsBranchOpen.openPartialHomeomorphSubtypeCoe ⟨⟨_, isoCurve_neg_one_mem_hsBranchOpen⟩⟩, rfl, rfl,
    (ofHSSurface (HS 2)).isIso_restrictTo hsBranchOpen ⟨⟨_, isoCurve_neg_one_mem_hsBranchOpen⟩⟩⟩

/-- **The branched surface**: two copies of `HS²` glued along `HS² ∖ hsBranchSeg`. -/
abbrev HSBranch : Type := Causal.Gluing hsBranchIncl hsBranchIncl

/-- Its singular HS-structure (no singular point): the gluing of `KStructureGlue`. -/
def hsBranch : SingularHSStructure HSBranch :=
  ofChart (SingularChartStructure.glue isIsoEmbedding_hsBranchIncl isIsoEmbedding_hsBranchIncl)

/-- The folding map `HSBranch → HS²`. -/
def hsBranchProj : HSBranch → HS 2 := Causal.Gluing.desc id id fun _ => rfl

/-- **Every chart of the branched surface is the folding map on its domain.** -/
theorem hsBranch_chart_eq {c : OpenPartialHomeomorph HSBranch (HS 2)} (hc : c ∈ hsBranch.atlas)
    {z : HSBranch} (hz : z ∈ c.source) : c z = hsBranchProj z := by
  rcases hc with ⟨e, he, hn, rfl⟩ | ⟨e, he, hn, rfl⟩
  · obtain ⟨x, -, rfl⟩ := SingularChartStructure.exists_of_mem_transChart_source _ hn e hz
    have he' : e = OpenPartialHomeomorph.refl (HS 2) := mem_atlas_ofHSSurface_hs2.1 he
    rw [SingularChartStructure.transChart_apply, he']
    rfl
  · obtain ⟨x, -, rfl⟩ := SingularChartStructure.exists_of_mem_transChart_source _ hn e hz
    have he' : e = OpenPartialHomeomorph.refl (HS 2) := mem_atlas_ofHSSurface_hs2.1 he
    rw [SingularChartStructure.transChart_apply, he']
    rfl

/-- A future arc of the branched surface increases under the folding map, and is constant when
its ends fold to one point. -/
theorem hsBranch_isoFutArc {ε : ℝ} {u v : HSBranch} (h : hsBranch.IsoFutArc ε u v) :
    DSLe (hsBranchProj u) (hsBranchProj v) ∧ (hsBranchProj u = hsBranchProj v → u = v) := by
  obtain ⟨e, he, -, c, a, b, hab, -, rfl, rfl, hl, hle⟩ := h
  have ha := (hl a ⟨le_rfl, hab⟩).1
  have hb := (hl b ⟨hab, le_rfl⟩).1
  rw [← hsBranch_chart_eq he ha, ← hsBranch_chart_eq he hb]
  exact ⟨hle a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab, fun h => e.injOn ha hb h⟩

theorem hsBranch_reflTransGen {ε : ℝ} {u v : HSBranch}
    (h : Relation.ReflTransGen (hsBranch.IsoFutArc ε) u v) :
    hsBranchProj u = hsBranchProj v ∨ DSLe (hsBranchProj u) (hsBranchProj v) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hwv ih =>
    have h2 := (hsBranch_isoFutArc hwv).1
    rcases ih with h1 | h1
    · rw [h1]; exact Or.inr h2
    · exact Or.inr (dsLe_trans h1 h2)

/-- A chain of future arcs of the branched surface whose ends fold to one point is trivial. -/
theorem hsBranch_eq_of_reflTransGen {ε : ℝ} {u v : HSBranch}
    (h : Relation.ReflTransGen (hsBranch.IsoFutArc ε) u v) (hp : hsBranchProj u = hsBranchProj v) :
    u = v := by
  induction h with
  | refl => rfl
  | tail huw hwv ih =>
    rename_i w v
    have h2 := (hsBranch_isoFutArc hwv).1
    have hwv' : hsBranchProj w = hsBranchProj v := by
      rcases hsBranch_reflTransGen huw with h1 | h1
      · rw [← h1, hp]
      · rw [hp] at h1; exact dsLe_antisymm h2 h1
    rw [ih (hp.trans hwv'.symm)]
    exact (hsBranch_isoFutArc hwv).2 hwv'

/-- The first copy of `HS²` in the branched surface. -/
abbrev hsBranchι₁ : HS 2 → HSBranch := Causal.Gluing.ι₁ hsBranchIncl hsBranchIncl

/-- The second copy of `HS²` in the branched surface. -/
abbrev hsBranchι₂ : HS 2 → HSBranch := Causal.Gluing.ι₂ hsBranchIncl hsBranchIncl

theorem hsBranchProj_ι₁ (σ : HS 2) : hsBranchProj (hsBranchι₁ σ) = σ := rfl

theorem hsBranchProj_ι₂ (σ : HS 2) : hsBranchProj (hsBranchι₂ σ) = σ := rfl

/-- The chart of the first copy. -/
def hsBranchChart₁ : OpenPartialHomeomorph HSBranch (HS 2) :=
  SingularChartStructure.transChart
    (SingularChartStructure.isOpenEmbedding_glue_ι₁ isIsoEmbedding_hsBranchIncl
      isIsoEmbedding_hsBranchIncl) ⟨isoBasePt⟩ (OpenPartialHomeomorph.refl (HS 2))

/-- The chart of the second copy. -/
def hsBranchChart₂ : OpenPartialHomeomorph HSBranch (HS 2) :=
  SingularChartStructure.transChart
    (SingularChartStructure.isOpenEmbedding_glue_ι₂ isIsoEmbedding_hsBranchIncl
      isIsoEmbedding_hsBranchIncl) ⟨isoBasePt⟩ (OpenPartialHomeomorph.refl (HS 2))

theorem hsBranchChart₁_mem : hsBranchChart₁ ∈ hsBranch.atlas :=
  Or.inl ⟨_, mem_atlas_ofHSSurface_hs2.2 rfl, _, rfl⟩

theorem hsBranchChart₂_mem : hsBranchChart₂ ∈ hsBranch.atlas :=
  Or.inr ⟨_, mem_atlas_ofHSSurface_hs2.2 rfl, _, rfl⟩

/-- The leaf of `p₀` in a copy of `HS²` is a future arc of the branched surface. -/
theorem hsBranch_isoFutArc_copy {c : OpenPartialHomeomorph HSBranch (HS 2)}
    (hc : c ∈ hsBranch.atlas) {ι : HS 2 → HSBranch} (hι : Continuous ι)
    (hs : ∀ σ, ι σ ∈ c.source) (hcι : ∀ σ, c (ι σ) = σ) {s s' : ℝ} (hss : s ≤ s') :
    hsBranch.IsoFutArc 1 (ι (isoCurve 1 isoBasePt s)) (ι (isoCurve 1 isoBasePt s')) := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  refine ⟨c, hc, ?_, fun t => ι (isoCurve 1 isoBasePt t), s, s', hss,
    (hι.comp (continuous_isoCurve hε isoBasePt_mem)).continuousOn, rfl, rfl,
    fun t _ => ⟨hs _, ?_⟩, fun t _ t' _ htt => ?_⟩
  · rw [hcι]; exact isoCurve_mem_deSitter hε isoBasePt_mem s
  · rw [hcι, hcι, isoLeaf_eq_of_mem hε isoBasePt_mem (isoCurve_mem_isoLeaf 1 _ s)]
    exact isoCurve_mem_isoLeaf 1 _ t
  · simp only
    rw [hcι, hcι]
    exact (dsLe_isoCurve_iff hε isoBasePt_mem).2 htt

theorem hsBranchChart₁_source (σ : HS 2) : hsBranchι₁ σ ∈ hsBranchChart₁.source :=
  (SingularChartStructure.mem_transChart_source_iff _ _ _).2 (mem_univ σ)

theorem hsBranchChart₂_source (σ : HS 2) : hsBranchι₂ σ ∈ hsBranchChart₂.source :=
  (SingularChartStructure.mem_transChart_source_iff _ _ _).2 (mem_univ σ)

theorem hsBranchChart₁_apply (σ : HS 2) : hsBranchChart₁ (hsBranchι₁ σ) = σ :=
  SingularChartStructure.transChart_apply _ _ _ σ

theorem hsBranchChart₂_apply (σ : HS 2) : hsBranchChart₂ (hsBranchι₂ σ) = σ :=
  SingularChartStructure.transChart_apply _ _ _ σ

/-- **(v) A leaf of a non-Hausdorff surface which is not totally ordered.** On the branched
surface (two copies of `HS²` glued off the closed segment `hsBranchSeg` of the `1`-leaf of `p₀`),
which has no CCC, the point `a = [p₀ − n]` (common to both copies) precedes the two copies
`b₁ ≠ b₂` of `[p₀ + n/2]`, which are on its leaf and incomparable for the chains of future arcs.
Hence the surface is not Hausdorff, and `T2Space` cannot be dropped from
`reflTransGen_isoFutArc_total`, `isoFutLeafRel_total` and `isoLeafLinearOrder`. -/
theorem hsBranch_leaf_branches :
    ¬ hsBranch.HasCCC ∧ ¬ T2Space HSBranch ∧
      ∃ a b₁ b₂ : HSBranch, hsBranch.IsoFutArc 1 a b₁ ∧ hsBranch.IsoFutArc 1 a b₂ ∧
        b₁ ∈ hsBranch.isoFolLeaf 1 a ∧ b₂ ∈ hsBranch.isoFolLeaf 1 a ∧ b₁ ≠ b₂ ∧
          ¬ Relation.ReflTransGen (hsBranch.IsoFutArc 1) b₁ b₂ ∧
            ¬ Relation.ReflTransGen (hsBranch.IsoFutArc 1) b₂ b₁ := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hinj : Function.Injective hsBranchIncl := Subtype.val_injective
  have hncc : ¬ hsBranch.HasCCC :=
    hsBranch.not_hasCCC_of_timeFunction (dsTime (mink3 1 0 0))
      (fun e he e' he' x hx hx' => by rw [hsBranch_chart_eq he hx, hsBranch_chart_eq he' hx'])
      (fun _ _ h => dsTime_mono isFutureTimelike_et h)
  have ha : hsBranchι₁ (isoCurve 1 isoBasePt (-1)) = hsBranchι₂ (isoCurve 1 isoBasePt (-1)) :=
    Causal.Gluing.ι₁_j₁ (⟨_, isoCurve_neg_one_mem_hsBranchOpen⟩ : hsBranchOpen)
  have hne : hsBranchι₁ (isoCurve 1 isoBasePt (1 / 2)) ≠ hsBranchι₂ (isoCurve 1 isoBasePt (1 / 2)) := by
    intro h
    obtain ⟨w, hw, -⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff hinj hinj).1 h
    exact isoCurve_half_notMem_hsBranchOpen (hw ▸ w.2)
  have h₁ : hsBranch.IsoFutArc 1 (hsBranchι₁ (isoCurve 1 isoBasePt (-1)))
      (hsBranchι₁ (isoCurve 1 isoBasePt (1 / 2))) :=
    hsBranch_isoFutArc_copy hsBranchChart₁_mem Causal.Gluing.continuous_ι₁ hsBranchChart₁_source
      hsBranchChart₁_apply (by norm_num)
  have h₂ : hsBranch.IsoFutArc 1 (hsBranchι₁ (isoCurve 1 isoBasePt (-1)))
      (hsBranchι₂ (isoCurve 1 isoBasePt (1 / 2))) := by
    rw [ha]
    exact hsBranch_isoFutArc_copy hsBranchChart₂_mem Causal.Gluing.continuous_ι₂
      hsBranchChart₂_source hsBranchChart₂_apply (by norm_num)
  have hincomp : ∀ {u v : HSBranch}, hsBranchProj u = hsBranchProj v → u ≠ v →
      ¬ Relation.ReflTransGen (hsBranch.IsoFutArc 1) u v := fun hp hne' h =>
    hne' (hsBranch_eq_of_reflTransGen h hp)
  have hy : hsBranchι₁ (isoCurve 1 isoBasePt (1 / 2)) ∈
      hsBranch.isoFolLeaf 1 (hsBranchι₁ (isoCurve 1 isoBasePt (-1))) :=
    Relation.TransGen.single h₁.isoArc
  have hz : hsBranchι₂ (isoCurve 1 isoBasePt (1 / 2)) ∈
      hsBranch.isoFolLeaf 1 (hsBranchι₁ (isoCurve 1 isoBasePt (-1))) :=
    Relation.TransGen.single h₂.isoArc
  have hn1 := hincomp (u := hsBranchι₁ (isoCurve 1 isoBasePt (1 / 2)))
    (v := hsBranchι₂ (isoCurve 1 isoBasePt (1 / 2))) rfl hne
  have hn2 := hincomp (u := hsBranchι₂ (isoCurve 1 isoBasePt (1 / 2)))
    (v := hsBranchι₁ (isoCurve 1 isoBasePt (1 / 2))) rfl (Ne.symm hne)
  refine ⟨hncc, fun hT2 => ?_, _, _, _, h₁, h₂, hy, hz, hne, hn1, hn2⟩
  rcases reflTransGen_isoFutArc_total hε hy hz with h | h
  · exact hn1 h
  · exact hn2 h

end Branch

end GX
