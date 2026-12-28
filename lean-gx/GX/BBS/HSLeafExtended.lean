import GX.BBS.HSApexFlowBox
import GX.BBS.GerochRegular

/-!
# The leaves continued through the space-like points of degree `2`: a compact stable set gives a closed causal curve or a closed continued leaf

Research target `T-bbs-leaf-trapped-extended` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 2),
a step towards `bbscor:Lclosed` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053). **No label is
marked**: `bbscor:Lclosed` claims much more (SCOPE (a)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)

`GX.BBS.HSLeafNotTrapped` proves that a non-empty compact set of regular de Sitter points stable under the
future `ε`-leaves gives a closed causal curve. Here the leaves are continued through the points of degree
`2`, and there is a second alternative: a continued leaf that closes up through such a point. It cannot be
dropped from the theorem, whose `S₂` contains the regular points declared singular
(`Parabolic.second_alternative`; what this shows and does not show: SCOPE (d)).

## Main declarations

`A` is a singular HS-structure on `M`, `ε = ±1`, `x →⁺ y` is `A.IsoFutLeafRel ε x y`; `FutureEnd A ε y x`,
`PastEnd A ε y x` (`GX.BBS.HSLeafEndsRegular`): the future, resp. past, `ε`-half-leaf of `y` converges to `x`.

* **Definitions.** `sTwo A` (`S₂`): the points with a link at a point of `dS²`, of degree `2`.
  `ExtRel A ε` (`y ⇝ y′`): the transitive closure of `→⁺`, of `(y, x)` when `FutureEnd A ε y x`, and of
  `(x, y)` when `PastEnd A ε y x`, for `x ∈ S₂`; `ExtRelOn A S ε` is the same for a set `S`, `ExtStep` one
  step. `HasClosedExtLeafIn A ε K`: there are a regular `y ∈ K` and `x ∈ S₂` with `y ⇝ x ⇝ y`.
* **The theorem.** `M` Hausdorff, `K` non-empty, compact, `K ⊆ A.regDeSitter ∪ S₂`.
  `ccc_or_closedExtLeaf_of_stable_future`: if `K` is stable under `⇝`, a closed causal curve starts at a
  point of `K`, or `HasClosedExtLeafIn A ε K`. `ccc_or_closedExtLeaf_of_stable_past`: the same for `K` stable
  under the reversed relation. `hasCCC_or_closedExtLeaf`: both, with `A.HasCCC` as first alternative.
  `core_future`, `core_past`: the same for any set `S` of points that have a flow box
  (`GX.ApexFlowBox.IsFlowBox`), the first alternative being two distinct points, one of them in `K`, each
  joined to the other by a future causal path.
* **A de Sitter region** `closure_extHalfLeaf_meets`: `M` compact, Hausdorff, locally connected, `T` a
  de Sitter region with no closed causal curve contained in `T` and not `HasClosedExtLeafIn A ε T`,
  `p ∈ T` regular: the closure of `{w | p ⇝ w}`, and that of `{w | w ⇝ p}`, contains a photon or a singular
  point outside `S₂`.
* **Tools.** `mem_closure_of_extRelOn`, `mem_closure_of_extRelOn_past` (closures of stable sets are
  stable); `mem_nhds_of_extRelOn` (passing beside the points of `S`: if `u ⇝ v`, and `J` is a neighbourhood
  of `v` stable under going back along future causal paths, it is a neighbourhood of `u`, punctured at `u`
  if `u ∈ S`); `ExtRelOn.leaf_or`; `exists_flowBox'` (`GX.LeafNotTrapped.exists_flowBox` with its function
  `q` continuous on the whole neighbourhood); `isFlowBox_antipodal`, `extRelOn_antipodal_iff`;
  `connectedComponentIn_eq_of_extRel`; `range_subset_dsRegion`.
* **Declaring a point singular.** `declareAt A x`; `exists_isApexLink_declareAt`: a regular de Sitter point
  declared singular has the regular link, of type `.trivialHolonomy 2`; `mem_sTwo_declareAt`: it is in `S₂`;
  `isSingularHSSurface_declareAt`.
* **Instances.** `Parabolic.second_alternative`: the second alternative holds and the first fails; about its
  surface, `Parabolic.not_compactSpace_ann`, `Parabolic.isPositiveGlue_surf` and
  `Parabolic.exists_ccc_range_eq_closedLeaf`.
  `first_alternative`: the first holds and the second fails. `closure_extHalfLeaf_meets_instance`: the
  statement on a region, with `S₂ ≠ ∅` and both `ε`. See SCOPE (d).

## Proof

As in `GX.BBS.HSLeafNotTrapped`, with one more lemma. Let `z` be a recurrent point of `K` for `⇝`
(`GX.LeafNotTrapped.exists_recurrent`); if `z ∈ S₂`, a point of the leaf that leaves `z` is recurrent too, so
take `z` regular. Let `z′` be a little later on its `ε`-leaf and `τ` the `(−ε)`-arc through `z′`. The extended
future half-leaf of `z′` comes back near `z`, at `y`, and from `y` meets `τ` at `w`.
If `w` is strictly before `z′` on `τ`, the points from which a future causal path goes to `z′` form a
neighbourhood of `y`, hence of `z′` (`mem_nhds_of_extRelOn`: the path avoids the points of `S₂` by going beside
them); so a path comes back to `z′` from a point strictly after `z′`. If `w` is after `z′`, the next return
is before `w`. If `w = z′`, then `z′ ⇝ y →⁺ z′`: a closed leaf of the regular part, or a closed extended leaf
through a point of `S₂`. The past form is the future one for the antipodal structure and `−ε`.

## Hypothesis checklist

| roadmap (T-bbs-leaf-trapped-extended) / l.2022–2044 | here |
|---|---|
| `S₂`: « the points of `A.sing` with a link at a point of `dS²` of degree 2 » | ✓ `sTwo`; that they are in `A.sing` follows (`sTwo_subset_sing`) |
| the extended relation | ✓ `ExtRel`, the three kinds of step as in the scope |
| `M` Hausdorff | ✓ carried |
| `K` non-empty, compact, `K ⊆ A.regDeSitter ∪ S₂`, stable under `⇝` | ✓ carried |
| `ε = ±1` | ✓ `ε ^ 2 = 1` |
| « then `A.HasCCC` » | ✓, and stronger: a closed causal curve `γ` with `γ 0 ∈ K` |
| « or `K` contains a closed extended leaf through a point of `S₂` (a regular `y` with `y ⇝ x ⇝ y`) » | ✓ `HasClosedExtLeafIn A ε K` |
| the dual (dispatch) | ✓ `ccc_or_closedExtLeaf_of_stable_past` |
| « one instance for each alternative » | ✓ SCOPE (d); for the second, not the fallback of the scope (the HS-torus) but a surface on which the first alternative fails |
| positive (l.2022–2024), causal (l.2027), `T` without CCC (l.2044) | ⚠ weakened: positivity and the clause of `bbsdef:Hcausal` on degrees are not used; the absence of closed causal curves is a hypothesis of `closure_extHalfLeaf_meets` only |
| not in l.2044 as read by OQ-139 (a): no closed extended `ε`-leaf through a point of `S₂` in `T` | ⚠ strengthened: a second hypothesis of `closure_extHalfLeaf_meets` (SCOPE (b)) |

## SCOPE (disclosed)

* **(a) Not `bbscor:Lclosed`.** `closure_extHalfLeaf_meets` gives one point of the closure, a photon or a
  singular point outside `S₂`, and does not say which; nor that the half-leaf converges, nor that it passes
  through finitely many points of `S₂`. For a singular HS-surface, under the hypotheses of `closure_extHalfLeaf_meets` and if
  every point of `T ∩ A.sing` is BTZ-like or in `S₂`, these are in `GX.LeafEndsGeneral.leaf_ends` and `statement`.
* **(b) A definition, not a reading of the paper.** The extended relation is a definition of this library,
  after l.2027–2028. A closed causal curve is `GX.SingularHSStructure.IsClosedCausalCurve`: it lives in the
  regular de Sitter part and does not pass through singular points (OQ-139 (a), as taken by DEC-231). A
  closed extended leaf is not one of these. Whether « CCC » at l.2044 includes the closed leaves through a
  space-like singularity is not decided here (N64 § 6 (b)).
* **(c) What a closed extended leaf is.** `HasClosedExtLeafIn` is a statement on the relation: `y ⇝ x ⇝ y`.
  That the points of the cycle form a circle is not stated. `S₂` contains the points of type
  `.trivialHolonomy 2` over `dS²` (`GX.ApexFlowBox.degree_two_types`), which are not singularities in the
  sense of l.893–915.
* **(d) What the instances show.** `Parabolic.second_alternative`: `Ω ⊆ dS²` is the complement of one
  isotropic line, `P` a parabolic, and the surface is `Ω/⟨P⟩` with one point `x₀` declared singular; `K` is the
  closed `1`-leaf through `x₀`. Every hypothesis holds, future and past, `K` contains a closed extended leaf
  through `x₀`, and there is no closed causal curve. So the second alternative cannot be dropped from the
  theorem, nor by adding positivity in the convention of record (`Parabolic.isPositiveGlue_surf`). It does
  *not* show this for a compact surface (`Parabolic.not_compactSpace_ann`), nor when the points of `S₂` have
  non-trivial holonomy: the link of `x₀` is the regular one, and before `x₀` is declared singular the closed
  leaf is a closed causal curve (`Parabolic.exists_ccc_range_eq_closedLeaf`). In the sense of the paper
  `x₀` is a regular point and the surface is not causal. So the instance says nothing on `bbscor:Lclosed`,
  nor on what « CCC » means at l.2044. A closed continued leaf is a closed causal curve in the
  sense of `bbslem:CTC`: `GX.ExtLeafCCC.hasExtCCC_of_hasClosedExtLeafIn` (`GX.BBS.ExtLeafCCC`). `first_alternative` is the compact leaf of
  `GX.LeafNotTrapped.compact_stable_one_instance`, where `S₂ = ∅`: there the theorem is the one of
  `GX.BBS.HSLeafNotTrapped`. `closure_extHalfLeaf_meets_instance` is `HS²` with one point of `dS²` declared
  singular, again a trivial link. The first two are for `ε = 1`.
* **(e) Signs.** The theorem does not distinguish the signs of the points of `S₂`, in either convention.
* **(f) `closure_extHalfLeaf_meets`** takes the closures in `M`, for `p` a regular point; for `p ∈ S₂` nothing
  is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSApexFlowBox` and `GX.BBS.GerochRegular` (`declareSing`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSink GX.SingularHSStructure
  GX.ApexFlowBox

namespace GX

namespace LeafExtended

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The extended leaf relation -/

section Defs

variable {M : Type*} [TopologicalSpace M]

/-- **`S₂`**: the points with a link (at `p̄`) of degree `2` at a point of `dS²`. -/
def sTwo (A : SingularHSStructure M) : Set M :=
  {x | ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.pt ∈ HS.piece 2 .deSitter ∧ C.linkType.degree = 2}

/-- **A step of the extended future `ε`-leaves**, continued through the points of a set `S`: along a
leaf of the regular de Sitter part; from `y` to `x ∈ S` when the future half-leaf of `y` converges to
`x`; from `x ∈ S` to `y` when the past half-leaf of `y` converges to `x`. -/
inductive ExtStep (A : SingularHSStructure M) (S : Set M) (ε : ℝ) : M → M → Prop
  | leaf {y y' : M} (h : A.IsoFutLeafRel ε y y') : ExtStep A S ε y y'
  | enter {y x : M} (hx : x ∈ S) (h : FutureEnd A ε y x) : ExtStep A S ε y x
  | leave {x y : M} (hx : x ∈ S) (h : PastEnd A ε y x) : ExtStep A S ε x y

/-- **The leaf relation continued through the points of `S`**: the transitive closure of `ExtStep`. -/
def ExtRelOn (A : SingularHSStructure M) (S : Set M) (ε : ℝ) : M → M → Prop :=
  Relation.TransGen (ExtStep A S ε)

/-- **The extended leaf relation `y ⇝ y′`**: the oriented `ε`-leaves continued through the points of
`S₂`. -/
def ExtRel (A : SingularHSStructure M) (ε : ℝ) : M → M → Prop := ExtRelOn A (sTwo A) ε

/-- **`K` contains a closed extended `ε`-leaf through a point of `S₂`**: a regular de Sitter point
`y ∈ K` and `x ∈ S₂` with `y ⇝ x ⇝ y`. -/
def HasClosedExtLeafIn (A : SingularHSStructure M) (ε : ℝ) (K : Set M) : Prop :=
  ∃ y ∈ K, y ∈ A.regDeSitter ∧ ∃ x ∈ sTwo A, ExtRel A ε y x ∧ ExtRel A ε x y

variable {A : SingularHSStructure M} {S : Set M} {ε : ℝ} {x y z u v : M}

theorem ExtRelOn.trans (h₁ : ExtRelOn A S ε x y) (h₂ : ExtRelOn A S ε y z) : ExtRelOn A S ε x z :=
  Relation.TransGen.trans h₁ h₂

theorem ExtRelOn.of_leaf (h : A.IsoFutLeafRel ε x y) : ExtRelOn A S ε x y := .single (.leaf h)

/-- The origin of a convergent half-leaf is regular. -/
theorem mem_reg_of_futureEnd (hε : ε ^ 2 = 1) (h : FutureEnd A ε y x) : y ∈ A.regDeSitter := by
  obtain ⟨c, -, h0, hle, -, -⟩ := h
  have := (hle 0 le_rfl 0 le_rfl).2 le_rfl
  rw [h0] at this
  exact (isoLeafRel_regDeSitter hε this.isoLeafRel).1

theorem mem_reg_of_pastEnd (hε : ε ^ 2 = 1) (h : PastEnd A ε y x) : y ∈ A.regDeSitter := by
  obtain ⟨c, -, h0, hle, -, -⟩ := h
  have := (hle 0 le_rfl 0 le_rfl).2 le_rfl
  simp only [h0] at this
  exact (isoLeafRel_regDeSitter hε this.isoLeafRel).1

theorem ExtStep.mem (hε : ε ^ 2 = 1) (h : ExtStep A S ε x y) :
    x ∈ A.regDeSitter ∪ S ∧ y ∈ A.regDeSitter ∪ S := by
  cases h with
  | leaf h =>
    have := isoLeafRel_regDeSitter hε h.isoLeafRel
    exact ⟨Or.inl this.1, Or.inl this.2⟩
  | enter hx h => exact ⟨Or.inl (mem_reg_of_futureEnd hε h), Or.inr hx⟩
  | leave hx h => exact ⟨Or.inr hx, Or.inl (mem_reg_of_pastEnd hε h)⟩

/-- The extended relation relates points of `A.regDeSitter ∪ S`. -/
theorem ExtRelOn.mem (hε : ε ^ 2 = 1) (h : ExtRelOn A S ε x y) :
    x ∈ A.regDeSitter ∪ S ∧ y ∈ A.regDeSitter ∪ S := by
  induction h with
  | single h => exact h.mem hε
  | tail _ h ih => exact ⟨ih.1, (h.mem hε).2⟩

/-- **Two regular points joined by an extended leaf are joined by a leaf, or the extended leaf passes
through a point of `S`.** -/
theorem ExtRelOn.leaf_or (hε : ε ^ 2 = 1) (hS : ∀ x ∈ S, x ∉ A.regDeSitter)
    (h : ExtRelOn A S ε u v) (hu : u ∈ A.regDeSitter) (hv : v ∈ A.regDeSitter) :
    A.IsoFutLeafRel ε u v ∨ ∃ x ∈ S, ExtRelOn A S ε u x ∧ ExtRelOn A S ε x v := by
  have key : ∀ {v}, ExtRelOn A S ε u v →
      A.IsoFutLeafRel ε u v ∨ (v ∈ S ∧ ExtRelOn A S ε u v) ∨
        ∃ x ∈ S, ExtRelOn A S ε u x ∧ ExtRelOn A S ε x v := by
    intro v h
    induction h with
    | single h =>
      cases h with
      | leaf h => exact Or.inl h
      | enter hx h => exact Or.inr (Or.inl ⟨hx, .single (.enter hx h)⟩)
      | leave hx h => exact absurd hu (hS _ hx)
    | tail h₁ h ih =>
      cases h with
      | leaf h =>
        rcases ih with h' | ⟨hs, h'⟩ | ⟨x, hx, h2, h3⟩
        · exact Or.inl (isoFutLeafRel_trans h' h)
        · exact absurd (isoLeafRel_regDeSitter hε h.isoLeafRel).1 (hS _ hs)
        · exact Or.inr (Or.inr ⟨x, hx, h2, h3.tail (.leaf h)⟩)
      | enter hx h => exact Or.inr (Or.inl ⟨hx, h₁.tail (.enter hx h)⟩)
      | leave hx h => exact Or.inr (Or.inr ⟨_, hx, h₁, .single (.leave hx h)⟩)
  rcases key h with h | ⟨hs, -⟩ | h
  · exact Or.inl h
  · exact absurd hv (hS _ hs)
  · exact Or.inr h

end Defs

/-! ## 2. Closures of stable sets, and the points that precede a given point -/

section Tools

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set M} {ε : ℝ}
  {x y z u v : M} {H : OpenPartialHomeomorph M (ℝ × ℝ)}

/-- **The closure of a set stable under the extended future leaves is stable** (`M` Hausdorff, a flow
box at each point of `S`). -/
theorem mem_closure_of_extRelOn [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) {V : Set M}
    (hV : ∀ x ∈ V, ∀ y, ExtRelOn A S ε x y → y ∈ V) (hx : x ∈ closure V)
    (h : ExtRelOn A S ε x y) : y ∈ closure V := by
  have hleaf : ∀ {x y}, x ∈ closure V → A.IsoFutLeafRel ε x y → y ∈ closure V := fun hx h =>
    mem_closure_of_isoFutLeafRel hε (fun x hx y h => hV x hx y (.of_leaf h)) hx h
  have step : ∀ {x y}, x ∈ closure V → ExtStep A S ε x y → y ∈ closure V := by
    intro x y hx h
    cases h with
    | leaf h => exact hleaf hx h
    | enter hxS h =>
      obtain ⟨c, -, h0, hle, -, hlim⟩ := h
      refine isClosed_closure.mem_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      exact hleaf hx (h0 ▸ (hle 0 le_rfl s hs).2 hs)
    | leave hxS h =>
      obtain ⟨H, hH⟩ := hbox _ hxS
      obtain ⟨y', hy', h1, h2, h3⟩ := hH.exists_of_pastEnd hε h
      refine hleaf ?_ h3
      have hT := hH.mem_target.1 (H.map_source hy')
      -- the point of the plaque of `s` over the first coordinate of `y'`
      have hc : ContinuousAt (fun s => H.symm ((H y').1, (H s).2)) x := by
        refine ContinuousAt.comp (g := H.symm) (H.continuousAt_symm ?_)
          (continuousAt_const.prodMk (continuousAt_snd.comp (H.continuousAt hH.mem)))
        simp only [hH.center]
        exact hH.mem_target.2 ⟨hT.1, by norm_num, by norm_num⟩
      have hy0 : H.symm ((H y').1, (H x).2) = y' := by
        rw [hH.center, show ((H y').1, ((0 : ℝ), (0 : ℝ)).2) = H y' from Prod.ext rfl h2.symm,
          H.left_inv hy']
      have hlt : ∀ᶠ s in 𝓝 x, s ∈ H.source ∧ (H s).1 < (H y').1 :=
        (show ∀ᶠ s in 𝓝 x, s ∈ H.source from H.open_source.mem_nhds hH.mem).and
          ((continuousAt_fst.comp (H.continuousAt hH.mem)).eventually
            (gt_mem_nhds (by simp only [Function.comp_apply, hH.center]; exact h1)))
      rw [← hy0]
      refine mem_closure_iff_frequently.2 (hc.tendsto.frequently ?_)
      refine (mem_closure_iff_frequently.1 hx).mp (hlt.mono fun s hs hsV => ?_)
      have hsT := hH.mem_target.1 (H.map_source hs.1)
      have hpT : ((H y').1, (H s).2) ∈ H.target := hH.mem_target.2 ⟨hT.1, hsT.2⟩
      have hr := H.right_inv hpT
      by_cases hb : (H s).2 = 0
      · have hpx : H.symm ((H y').1, (H s).2) = y' := by
          rw [hb, show ((H y').1, (0 : ℝ)) = H y' from Prod.ext rfl h2.symm, H.left_inv hy']
        rw [hpx]
        have hxy' : ExtRelOn A S ε x y' := .single (.leave hxS (hH.pastEnd hε hy' h1 h2))
        rcases lt_trichotomy (H s).1 0 with h4 | h4 | h4
        · exact hV s hsV _ (.trans (.single (.enter hxS (hH.futureEnd hε hs.1 h4 hb))) hxy')
        · exact hV s hsV _ (hH.eq_center hs.1 h4 hb ▸ hxy')
        · exact hV s hsV _ (.of_leaf (isoFutLeafRel_of_chain (hH.chain hε hs.1 hy'
            (h2.trans hb.symm) hs.2.le (Or.inr (mul_pos h4 h1)))))
      · exact hV s hsV _ (.of_leaf (isoFutLeafRel_of_chain (hH.chain hε hs.1 (H.map_target hpT)
          (by rw [hr]) (by rw [hr]; exact hs.2.le) (Or.inl hb))))
  induction h with
  | single h => exact step hx h
  | tail _ h ih => exact step ih h

/-- A set stable under going back along future causal paths which is a neighbourhood of a point is
one of every point of its past `ε`-half-leaf. -/
theorem mem_nhds_of_isoFutLeafRel (hε : ε ^ 2 = 1) {J : Set M}
    (hJ : ∀ a b, A.FutPathRel a b → b ∈ J → a ∈ J) (hv : J ∈ 𝓝 v) (h : A.IsoFutLeafRel ε u v) :
    J ∈ 𝓝 u := by
  have step : ∀ {u v}, J ∈ 𝓝 v → A.IsoFutArc ε u v → J ∈ 𝓝 u := by
    intro u v hv h
    obtain ⟨e, he, hue, hud, L, hL, hseg, rfl⟩ := read_from_start hε h
    obtain ⟨hc, hev⟩ := flow_near hε he hue hud (p := fun _ => L) continuousAt_const hseg
    filter_upwards [hev, hc.preimage_mem_nhds hv] with w h1 h2
    exact hJ _ _ (h1.1 hL).futPathRel h2
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact step hv h
  | head h _ ih => exact step ih h

/-- **Passing beside the points of `S`.** `J` is a set stable under going back along future causal paths
(of the regular part), and a neighbourhood of `v`. If `u ⇝ v` (through points of `S`, each with a flow
box), `J` is a neighbourhood of `u` when `u` is regular, and a punctured one when `u ∈ S`. -/
theorem mem_nhds_of_extRelOn [T1Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    {J : Set M} (hJ : ∀ a b, A.FutPathRel a b → b ∈ J → a ∈ J) (hv : J ∈ 𝓝 v)
    (h : ExtRelOn A S ε u v) :
    (u ∈ A.regDeSitter → J ∈ 𝓝 u) ∧ (u ∈ S → J ∈ 𝓝[≠] u) := by
  have hSd : ∀ x ∈ S, x ∉ A.regDeSitter := fun x hx => by
    obtain ⟨H, hH⟩ := hbox x hx; exact hH.notReg
  have step : ∀ {u v}, ((v ∈ A.regDeSitter → J ∈ 𝓝 v) ∧ (v ∈ S → J ∈ 𝓝[≠] v)) →
      ExtStep A S ε u v → (u ∈ A.regDeSitter → J ∈ 𝓝 u) ∧ (u ∈ S → J ∈ 𝓝[≠] u) := by
    intro u v hv h
    cases h with
    | leaf h =>
      have hr := isoLeafRel_regDeSitter hε h.isoLeafRel
      exact ⟨fun _ => mem_nhds_of_isoFutLeafRel hε hJ (hv.1 hr.2) h,
        fun hu => absurd hr.1 (hSd _ hu)⟩
    | enter hx h =>
      have hu := mem_reg_of_futureEnd hε h
      refine ⟨fun _ => ?_, fun h' => absurd hu (hSd _ h')⟩
      obtain ⟨O, hO, hOJ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hv.2 hx)
      obtain ⟨O', hO', hOo, hxO⟩ := mem_nhds_iff.1 hO
      obtain ⟨c, -, h0, hle, -, hlim⟩ := h
      obtain ⟨s, hs, hsO⟩ := ((eventually_ge_atTop (0 : ℝ)).and
        (hlim.eventually (hOo.mem_nhds hxO))).exists
      have hus : A.IsoFutLeafRel ε u (c s) := h0 ▸ (hle 0 le_rfl s hs).2 hs
      have hsx : c s ≠ v := fun he =>
        hSd _ hx (he ▸ (isoLeafRel_regDeSitter hε hus.isoLeafRel).2)
      refine mem_nhds_of_isoFutLeafRel hε hJ ?_ hus
      exact mem_of_superset ((hOo.inter isOpen_compl_singleton).mem_nhds ⟨hsO, hsx⟩)
        fun w hw => hOJ ⟨hO' hw.1, hw.2⟩
    | leave hx h =>
      have hu := mem_reg_of_pastEnd hε h
      refine ⟨fun h' => absurd h' (hSd _ hx), fun _ => ?_⟩
      obtain ⟨H, hH⟩ := hbox _ hx
      obtain ⟨y, hy, h1, h2, h3⟩ := hH.exists_of_pastEnd hε h
      have hJy : J ∈ 𝓝 y := mem_nhds_of_isoFutLeafRel hε hJ (hv.1 hu) h3
      have hT := hH.mem_target.1 (H.map_source hy)
      have hyT : ((H y).1, (0 : ℝ)) ∈ H.target := by rw [← h2]; exact H.map_source hy
      have hy0 : H.symm ((H y).1, 0) = y := by rw [← h2]; exact H.left_inv hy
      have hc : ContinuousAt (fun b : ℝ => H.symm ((H y).1, b)) 0 :=
        ContinuousAt.comp (g := H.symm) (H.continuousAt_symm hyT)
          (continuousAt_const.prodMk continuousAt_id)
      have hcJ : ∀ᶠ b in 𝓝 (0 : ℝ), H.symm ((H y).1, b) ∈ J ∧ |b| < 1 := by
        refine (hc.eventually (by simp only [hy0]; exact hJy)).and ?_
        have := Metric.ball_mem_nhds (0 : ℝ) one_pos
        filter_upwards [this] with b hb
        simpa [Real.dist_eq] using hb
      -- a point of `J` just above `y`
      obtain ⟨b₀, ⟨hb₀J, hb₀1⟩, hb₀⟩ := ((hcJ.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
      replace hb₀ : 0 < b₀ := hb₀
      have hb₀T : ((H y).1, b₀) ∈ H.target := hH.mem_target.2 ⟨hT.1, abs_lt.1 hb₀1⟩
      have hx1 : ContinuousAt (fun s => (H s).1) u := continuousAt_fst.comp (H.continuousAt hH.mem)
      have hx2 : ContinuousAt (fun s => (H s).2) u := continuousAt_snd.comp (H.continuousAt hH.mem)
      have hev : ∀ᶠ s in 𝓝 u, s ∈ H.source ∧ (H s).1 < (H y).1 ∧
          H.symm ((H y).1, (H s).2) ∈ J ∧ |(H s).2| < 1 :=
        (show ∀ᶠ s in 𝓝 u, s ∈ H.source from H.open_source.mem_nhds hH.mem).and
          ((hx1.eventually (gt_mem_nhds (by simp only [hH.center]; exact h1))).and
            (hx2.eventually (by simp only [hH.center]; exact hcJ)))
      filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s ⟨hs, hs1, hsJ, hsb⟩ hsx
      by_cases hb : (H s).2 = 0
      · have ha : (H s).1 ≠ 0 := fun ha => hsx (hH.eq_center hs ha hb)
        have hr := H.right_inv hb₀T
        exact hJ _ _ (hH.futPathRel_beside hε hs (H.map_target hb₀T) (by rw [hr]; exact hs1.le)
          (by rw [hr, hb]; exact hb₀.le) ha (by rw [hr]; exact hb₀.ne')) hb₀J
      · have hsT : ((H y).1, (H s).2) ∈ H.target := hH.mem_target.2 ⟨hT.1, abs_lt.1 hsb⟩
        have hr := H.right_inv hsT
        exact hJ _ _ (isoFutLeafRel_of_chain (hH.chain hε hs (H.map_target hsT) (by rw [hr])
          (by rw [hr]; exact hs1.le) (Or.inl hb))).futPathRel hsJ
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact step ⟨fun _ => hv, fun _ => nhdsWithin_le_nhds hv⟩ h
  | head h _ ih => exact step ih h

/-- **The flow box of `dS²`** (`GX.LeafNotTrapped.exists_meet`), with `q` continuous near `σ₀`. -/
theorem exists_meet' (hε : ε ^ 2 = 1) (σ₀ : HS.piece 2 .deSitter) (δ : ℝ) :
    ∃ p q : HS.piece 2 .deSitter → ℝ, ContinuousAt p σ₀ ∧ p σ₀ = δ ∧
      (∀ᶠ σ in 𝓝 σ₀, ContinuousAt q σ) ∧ q σ₀ = 0 ∧
      ∀ᶠ σ : HS.piece 2 .deSitter in 𝓝 σ₀,
        isoCurve ε (σ : HS 2) (p σ) = isoCurve (-ε) (isoCurve ε (σ₀ : HS 2) δ) (q σ) := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  set σ' : HS.piece 2 .deSitter := isoCurvePt hε σ₀ δ with hσ'
  set g : ℝ → HS.piece 2 .bdPlus := fun s => dsLabel (-ε) hε' (isoCurvePt hε' σ' s) with hg
  have hgo : IsOpenEmbedding g :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp (otherLabelHomeo hε' σ').isOpenEmbedding
  set h := hgo.toOpenPartialHomeomorph g with hh
  set ℓ : HS.piece 2 .deSitter → HS.piece 2 .bdPlus := dsLabel (-ε) hε' with hℓ
  have hz : isoCurvePt hε' σ' 0 = σ' := Subtype.ext (isoCurve_zero (-ε) (σ' : HS 2))
  have h0 : ℓ σ₀ = g 0 := by
    show _ = dsLabel (-ε) hε' (isoCurvePt hε' σ' 0)
    rw [hz]
    exact (dsLabel_neg_isoCurvePt hε σ₀ δ).symm
  have hℓc : Continuous ℓ := continuous_dsLabel hε'
  have hsymm : ∀ s, h.symm (g s) = s := fun s => h.left_inv (mem_univ s)
  have htgt : ℓ σ₀ ∈ h.target := by rw [h0]; exact h.map_source (mem_univ 0)
  set q : HS.piece 2 .deSitter → ℝ := fun σ => h.symm (ℓ σ) with hq
  have hev : ∀ᶠ σ in 𝓝 σ₀, ℓ σ ∈ h.target :=
    hℓc.continuousAt.eventually (h.open_target.mem_nhds htgt)
  have hqc : ∀ᶠ σ in 𝓝 σ₀, ContinuousAt q σ := hev.mono fun σ hσ =>
    ContinuousAt.comp (h.continuousAt_symm hσ) hℓc.continuousAt
  have hq0 : q σ₀ = 0 := by show h.symm (ℓ σ₀) = 0; rw [h0, hsymm]
  have hwc : ContinuousAt (fun σ => isoCurvePt hε' σ' (q σ)) σ₀ :=
    ContinuousAt.comp (g := fun s => isoCurvePt hε' σ' s)
      ((continuous_isoCurve hε' σ'.2).subtype_mk _).continuousAt hqc.self_of_nhds
  refine ⟨fun σ => isoParam (σ : HS 2) (isoCurvePt hε' σ' (q σ) : HS 2), q, ?_, ?_, hqc, hq0, ?_⟩
  · exact ContinuousAt.comp (f := fun σ => (σ, isoCurvePt hε' σ' (q σ)))
      continuous_isoParam_uncurry.continuousAt (continuousAt_id.prodMk hwc)
  · simp only
    rw [hq0, hz]
    exact isoParam_isoCurve hε σ₀.2 δ
  · filter_upwards [hev] with σ hσ
    have h1 : g (q σ) = ℓ σ := h.right_inv hσ
    exact isoCurve_isoParam hε σ.2 ((mem_isoLeaf_iff_dsLabel hε σ (isoCurvePt hε' σ' (q σ))).2 h1)

/-- **The flow box at a regular de Sitter point `z`** (`GX.LeafNotTrapped.exists_flowBox`, for one
`δ > 0`), with the function `q` continuous on the neighbourhood `N`, which is open. -/
theorem exists_flowBox' (hε : ε ^ 2 = 1) (hz : z ∈ A.regDeSitter) :
    ∃ (w : M → M) (q : M → ℝ) (N : Set M), IsOpen N ∧ z ∈ N ∧ (∀ y ∈ N, ContinuousAt q y) ∧
      (∀ y ∈ N, y ≠ w z) ∧ (∀ y ∈ N, A.IsoFutArc ε y (w y)) ∧
      (∀ y₁ ∈ N, ∀ y₂ ∈ N, q y₁ ≤ q y₂ → A.IsoFutArc (-ε) (w y₁) (w y₂)) ∧
      ∀ y₁ ∈ N, ∀ y₂ ∈ N, w y₁ = w y₂ ↔ q y₁ = q y₂ := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨e, he, hze, hzd⟩ := hz
  have hseg : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e z) s ∈ e.target := by
    refine (continuous_isoCurve hε hzd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact e.map_source hze
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hseg
  set δ := r / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδ' : δ < r := by simp only [δ]; linarith
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e z) (t * δ) ∈ e.target := fun t ht => by
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1, abs_of_pos hδ]
    nlinarith [ht.2]
  obtain ⟨d, hdc, hdz, hd⟩ := exists_reading hze hzd
  obtain ⟨p, q, hp, hp0, hq, hq0, hpq⟩ := exists_meet' hε (d z) δ
  rw [hdz] at hpq
  set σ' := isoCurve ε (e z) δ with hσ'
  have hσ'd : σ' ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hzd δ
  have hσ't : σ' ∈ e.target := by
    have := hseg' 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at this
  have hτ : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve (-ε) σ' s ∈ e.target := by
    refine (continuous_isoCurve hε' hσ'd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact hσ't
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 hτ
  -- `d` is continuous near `z`
  have hdc' : ∀ᶠ y in 𝓝 z, ContinuousAt d y := by
    filter_upwards [eventually_eventually_nhds.2 hd] with y hy
    rw [IsInducing.subtypeVal.continuousAt_iff]
    exact (e.continuousAt hy.self_of_nhds.1).congr (hy.mono fun u hu => hu.2.symm)
  have hqd : ∀ᶠ y in 𝓝 z, ContinuousAt (fun y => q (d y)) y := by
    filter_upwards [hdc', hdc.eventually hq] with y h1 h2
    exact ContinuousAt.comp h2 h1
  have hpd : ContinuousAt (fun y => p (d y)) z := ContinuousAt.comp hp hdc
  have hqr : ∀ᶠ y in 𝓝 z, |q (d y)| < r' := by
    have : ∀ᶠ y in 𝓝 z, q (d y) ∈ Metric.ball (0 : ℝ) r' :=
      hqd.self_of_nhds.eventually (by simp only [hq0]; exact Metric.ball_mem_nhds 0 hr')
    simpa [Real.dist_eq] using this
  have hneσ : ∀ᶠ y in 𝓝 z, e y ≠ σ' := by
    refine (e.continuousAt hze).eventually (isOpen_ne.mem_nhds fun h => hδ.ne' ?_)
    exact (isoCurve_injective hε hzd ((isoCurve_zero ε (e z)).trans h)).symm
  have hsgn : ∀ᶠ y in 𝓝 z, 0 < p (d y) :=
    hpd.eventually (lt_mem_nhds (show 0 < p (d z) by rw [hp0]; exact hδ))
  have hflow := (flow_near hε he hze hzd hpd (by simp only [hp0]; exact hseg')).2
  have hwT : ∀ {s : ℝ}, |s| < r' → isoCurve (-ε) σ' s ∈ e.target := fun hs =>
    hball' (by rwa [Real.dist_eq, sub_zero])
  have hwz : e.symm (isoCurve (-ε) σ' (q (d z))) = e.symm σ' := by rw [hq0, isoCurve_zero]
  obtain ⟨N, hN, hNo, hzN⟩ := mem_nhds_iff.1
    (hd.and (hqr.and (hneσ.and (hsgn.and (hflow.and ((hdc.eventually hpq).and hqd))))))
  refine ⟨fun y => e.symm (isoCurve (-ε) σ' (q (d y))), fun y => q (d y), N, hNo, hzN,
    fun y hy => (hN hy).2.2.2.2.2.2, fun y hy h => ?_, fun y hy => ?_, fun y₁ h₁ y₂ h₂ h => ?_,
    fun y₁ h₁ y₂ h₂ => ?_⟩
  · obtain ⟨⟨hys, -⟩, -, hy', -⟩ := hN hy
    exact hy' (by rw [h.trans hwz, e.right_inv hσ't])
  · obtain ⟨⟨hys, hdy⟩, -, -, hs, hf, hm, -⟩ := hN hy
    rw [hdy] at hm
    rw [hm] at hf
    exact hf.1 hs.le
  · refine isoFutArc_of_isoCurve hε' he hσ'd h fun s hs => hwT ?_
    exact abs_lt.2 ⟨(abs_lt.1 (hN h₁).2.1).1.trans_le hs.1,
      hs.2.trans_lt (abs_lt.1 (hN h₂).2.1).2⟩
  · refine ⟨fun h => ?_, fun h => by simp only [h]⟩
    exact isoCurve_injective hε' hσ'd
      (e.symm.injOn (hwT (hN h₁).2.1) (hwT (hN h₂).2.1) h)

/-- From a regular de Sitter point a future `ε`-arc goes to another point of any given neighbourhood. -/
theorem exists_isoFutArc_ne (hε : ε ^ 2 = 1) (hx : x ∈ A.regDeSitter) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ y ∈ V, y ≠ x ∧ A.IsoFutArc ε x y := by
  obtain ⟨e, he, hxe, hxd⟩ := hx
  have hT0 : isoCurve ε (e x) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hxe
  have h0 : e.symm (isoCurve ε (e x) 0) = x := by rw [isoCurve_zero, e.left_inv hxe]
  have hc := (continuous_isoCurve hε hxd).continuousAt (x := 0)
  have ev1 : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e x) s ∈ e.target :=
    hc.preimage_mem_nhds (e.open_target.mem_nhds hT0)
  have ev2 : ∀ᶠ s in 𝓝 (0 : ℝ), e.symm (isoCurve ε (e x) s) ∈ V :=
    (ContinuousAt.comp (g := e.symm) (e.continuousAt_symm hT0) hc).preimage_mem_nhds
      (by simp only [Function.comp_apply]; rw [h0]; exact hV)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hin : ∀ s ∈ Icc 0 (r / 2), dist s 0 < r := fun s hs => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]
  have hr2 : r / 2 ∈ Icc 0 (r / 2) := ⟨by linarith, le_rfl⟩
  refine ⟨_, (hball (hin _ hr2)).2, fun h => ?_, ?_⟩
  · have h1 := e.symm.injOn (hball (hin _ hr2)).1 hT0 (h.trans h0.symm)
    have := isoCurve_injective hε hxd h1
    linarith
  · have := isoFutArc_of_isoCurve hε he hxd hr2.1 fun s hs => (hball (hin s hs)).1
    rwa [h0] at this

end Tools

/-! ## 3. The theorem, for a set `S` of points with a flow box -/

section Core

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set M} {ε : ℝ}
  {K : Set M} {x y z u v : M}

/-- **The theorem, for a set `S` of points with a flow box.** `K` non-empty, compact, contained in
`A.regDeSitter ∪ S`, stable under the extended future `ε`-leaves: there are `a ∈ K`, `b ≠ a` and future
causal paths from `a` to `b` and from `b` to `a`, or `K` contains a regular point `y` with
`y ⇝ x ⇝ y` for some `x ∈ S`. -/
theorem core_future [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hK : IsCompact K) (hne : K.Nonempty) (hKd : K ⊆ A.regDeSitter ∪ S)
    (hst : ∀ x ∈ K, ∀ y, ExtRelOn A S ε x y → y ∈ K) :
    (∃ a ∈ K, ∃ b, a ≠ b ∧ A.FutPathRel a b ∧ A.FutPathRel b a) ∨
      ∃ y ∈ K, y ∈ A.regDeSitter ∧ ∃ x ∈ S, ExtRelOn A S ε y x ∧ ExtRelOn A S ε x y := by
  have hSd : ∀ x ∈ S, x ∉ A.regDeSitter := fun x hx => by
    obtain ⟨H, hH⟩ := hbox x hx; exact hH.notReg
  set R : M → M → Prop := Relation.ReflTransGen (ExtStep A S ε) with hR
  have hRE : ∀ {a b c}, R a b → ExtRelOn A S ε b c → ExtRelOn A S ε a c := fun h h' =>
    Relation.TransGen.trans_right h h'
  have hER : ∀ {a b}, ExtRelOn A S ε a b → R a b := fun h => h.to_reflTransGen
  have hcl : ∀ V : Set M, (∀ x ∈ V, ∀ y, R x y → y ∈ V) →
      ∀ x ∈ closure V, ∀ y, R x y → y ∈ closure V := fun V hV x hx y h => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact hx
    · exact mem_closure_of_extRelOn hε hbox (fun x hx y h => hV x hx y (hER h)) hx h
  have hstR : ∀ x ∈ K, ∀ y, R x y → y ∈ K := fun x hx y h => by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact hx
    · exact hst x hx y h
  obtain ⟨z₀, hz₀K, hz₀⟩ := exists_recurrent (R := R) hK hne (fun _ _ => .refl)
    (fun h h' => h.trans h') hstR fun V hV x _ hx y h => hcl V hV x hx y h
  -- a regular recurrent point
  obtain ⟨z, hzK, hzd, hz⟩ : ∃ z ∈ K, z ∈ A.regDeSitter ∧ ∀ y, R z y → z ∈ closure {w | R y w} := by
    rcases hKd hz₀K with h | h
    · exact ⟨z₀, hz₀K, h, hz₀⟩
    · obtain ⟨H, hH⟩ := hbox _ h
      obtain ⟨-, y, hy, h1, h2⟩ := hH.exists_axis
      have hzy : R z₀ y := hER (.single (.leave h (hH.pastEnd hε hy h1 h2)))
      refine ⟨y, hstR _ hz₀K _ hzy, hH.reg y hy fun he => ?_, fun t ht => ?_⟩
      · rw [he, hH.center] at h1; exact lt_irrefl _ h1
      · exact hcl _ (fun a ha b hab => Relation.ReflTransGen.trans ha hab) _
          (hz₀ t (hzy.trans ht)) _ hzy
  obtain ⟨w, q, N, hNo, hzN, hq, hne', hw, hτ, hinj⟩ := exists_flowBox' hε hzd
  have hwd : ∀ y ∈ N, w y ∈ A.regDeSitter := fun y hy =>
    (isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε y (w y) from .single (hw y hy)).isoLeafRel).2
  have hNd : ∀ y ∈ N, y ∈ A.regDeSitter := fun y hy =>
    (isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε y (w y) from .single (hw y hy)).isoLeafRel).1
  have hRw : ∀ y ∈ N, R y (w y) := fun y hy => .single (.leaf (.single (hw y hy)))
  -- a return strictly before the origin on the transversal
  have key : ∀ y₂ ∈ N, w y₂ ∈ K → ∀ y ∈ N, R (w y₂) y → q y < q y₂ →
      ∃ a ∈ K, ∃ b, a ≠ b ∧ A.FutPathRel a b ∧ A.FutPathRel b a := by
    intro y₂ h₂ hK₂ y hy hRy hlt
    have hJy : {u | A.FutPathRel u (w y₂)} ∈ 𝓝 y := by
      filter_upwards [hNo.mem_nhds hy, (hq y hy).eventually (gt_mem_nhds hlt)] with u hu hu2
      exact (hw u hu).futPathRel.trans (hτ u hu y₂ h₂ (le_of_lt hu2)).futPathRel
    have hJ : {u | A.FutPathRel u (w y₂)} ∈ 𝓝 (w y₂) :=
      (mem_nhds_of_extRelOn hε hbox (fun a b hab hb => hab.trans hb) hJy
        (hRE hRy (.of_leaf (isoFutLeafRel_refl (hNd y hy))))).1 (hwd _ h₂)
    obtain ⟨b, hb, hbne, hab⟩ := exists_isoFutArc_ne hε (hwd _ h₂) hJ
    exact ⟨w y₂, hK₂, b, hbne.symm, hab.futPathRel, hb⟩
  have hwzK : w z ∈ K := hstR _ hzK _ (hRw z hzN)
  obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1 (hz (w z) (hRw z hzN)) N (hNo.mem_nhds hzN)
  replace hy : R (w z) y := hy
  rcases lt_trichotomy (q y) (q z) with h | h | h
  · exact Or.inl (key z hzN hwzK y hyN hy h)
  · -- the return is at the origin: a leaf, or an extended leaf through a point of `S`
    have he : w y = w z := (hinj y hyN z hzN).2 h
    have hy' : ExtRelOn A S ε (w z) y := hRE hy (.of_leaf (isoFutLeafRel_refl (hNd y hyN)))
    rcases hy'.leaf_or hε hSd (hwd z hzN) (hNd y hyN) with h1 | ⟨x, hx, h1, h2⟩
    · exact Or.inl ⟨w z, hwzK, y, (hne' y hyN).symm, h1.futPathRel, he ▸ (hw y hyN).futPathRel⟩
    · exact Or.inr ⟨w z, hwzK, hwd z hzN, x, hx, h1,
        h2.trans (he ▸ .of_leaf (.single (hw y hyN)))⟩
  · -- the return is after the origin: return once more, before it
    have hlt : {t | q t < q y} ∈ 𝓝 z := (hq z hzN).eventually (gt_mem_nhds h)
    have hzw : R (w z) (w y) := hy.trans (hRw y hyN)
    obtain ⟨t, ⟨htN, htq⟩, ht⟩ := mem_closure_iff_nhds.1
      (hz (w y) ((hRw z hzN).trans hzw)) _ (inter_mem (hNo.mem_nhds hzN) hlt)
    exact Or.inl (key y hyN (hstR _ hwzK _ hzw) t htN ht htq)

end Core

/-! ## 4. The past: the antipodal structure -/

section Past

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set M} {ε : ℝ}
  {K : Set M} {x y a b : M}

/-- A future causal path of the antipodal structure is, reversed, one of `A`. -/
theorem futPathRel_of_antipodal (h : (antipodal A).FutPathRel a b) : A.FutPathRel b a := by
  obtain ⟨γ, T, hT, ⟨hc, hγ⟩, h0, h1⟩ := h
  refine ⟨fun t => γ (T - t), T, hT, ⟨hc.comp (by fun_prop), fun s => ?_⟩,
    fun t ht => h1 _ (by linarith), fun t ht => h0 _ (by linarith)⟩
  obtain ⟨_, ⟨e, he, rfl⟩, δ, hδ, h⟩ := hγ (T - s)
  have hm : ∀ t ∈ Ioo (s - δ) (s + δ), T - t ∈ Ioo (T - s - δ) (T - s + δ) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨e, he, δ, hδ, fun s₁ h₁ => ⟨by simpa using (h _ (hm _ h₁)).1, fun s₂ h₂ h12 => ?_⟩⟩
  have := (h _ (hm _ h₂)).2 _ (hm _ h₁) (by linarith)
  exact dsLe_neg_iff.1 this

/-- A future `(−η)`-arc of the antipodal structure inside `V` is, reversed, a future `η`-arc of `A`
inside `V`. -/
theorem isoFutArcIn_of_antipodal {η : ℝ} (hη : η ^ 2 = 1) {V : Set M}
    (h : (antipodal A).IsoFutArcIn (-η) V x y) : A.IsoFutArcIn η V y x := by
  have hη' : (-η) ^ 2 = 1 := neg_sq_eq_one hη
  obtain ⟨_, ⟨e, he, rfl⟩, hd, c, a, b, hab, hc, rfl, rfl, hl, hDS, hV⟩ := h
  have hd' : e (c a) ∈ HS.piece 2 .deSitter := neg_mem_deSitter_iff'.1 hd
  have hl' : ∀ t ∈ Icc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf η (e (c a)) := fun t ht => by
    obtain ⟨h1, h2⟩ := hl t ht
    refine ⟨by simpa using h1, ?_⟩
    replace h2 : -(e (c t)) ∈ isoLeaf (-η) (-(e (c a))) := h2
    rw [isoLeaf_eq_range_isoCurve] at h2 ⊢
    obtain ⟨u, hu⟩ := h2
    refine ⟨-u, ?_⟩
    have h3 := neg_isoCurve hη hd' (-u)
    rw [neg_neg, hu] at h3
    exact neg_injective h3
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hI : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨e, he, isoLeaf_subset_deSitter hη hd' (hl' b hb).2, fun t => c (-t), -b, -a,
    neg_le_neg hab, hc.comp (by fun_prop) hI, by simp only [neg_neg], by simp only [neg_neg],
    fun t ht => ⟨(hl' _ (hI t ht)).1, ?_⟩, fun t ht t' ht' htt => ?_, fun t ht => hV (hI t ht)⟩
  · rw [isoLeaf_eq_of_mem hη hd' (hl' b hb).2]
    exact (hl' _ (hI t ht)).2
  · exact dsLe_neg_iff.1 (hDS _ (hI t' ht') _ (hI t ht) (neg_le_neg htt))

/-- **A flow box for `A` and `ε` is, after `(a, b) ↦ (−a, −b)`, one for the antipodal structure and
`−ε`.** -/
theorem isFlowBox_antipodal (hε : ε ^ 2 = 1) {H : OpenPartialHomeomorph M (ℝ × ℝ)}
    (h : IsFlowBox A ε x H) :
    IsFlowBox (antipodal A) (-ε) x (H.transHomeomorph (Homeomorph.neg (ℝ × ℝ))) where
  target_eq := by
    ext ⟨a, b⟩
    show (-a, -b) ∈ H.target ↔ _
    rw [h.mem_target]
    simp only [mem_prod, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  mem := h.mem
  center := by
    show -(H x) = _
    rw [h.center]; simp
  reg y hy hyx := by rw [regDeSitter_antipodal]; exact h.reg y hy hyx
  notReg := by rw [regDeSitter_antipodal]; exact h.notReg
  arc y y' hyy := by
    have := h.arc _ _ (isoFutArcIn_of_antipodal hε hyy)
    exact ⟨by show -(H y').2 = -(H y).2; rw [this.1], neg_le_neg this.2⟩
  arc_neg y y' hyy := by
    have := h.arc_neg _ _ (isoFutArcIn_of_antipodal (neg_sq_eq_one hε) hyy)
    exact ⟨by show -(H y').1 = -(H y).1; rw [this.1], neg_le_neg this.2⟩

theorem futureEnd_antipodal (hε : ε ^ 2 = 1) :
    FutureEnd (antipodal A) (-ε) = PastEnd A ε := (pastEnd_eq hε).symm

theorem pastEnd_antipodal (hε : ε ^ 2 = 1) :
    PastEnd (antipodal A) (-ε) = FutureEnd A ε := by
  unfold PastEnd FutureEnd
  rw [isoFutLeafRel_antipodal hε]

/-- **The antipodal structure reverses the extended relation.** -/
theorem extStep_antipodal_iff (hε : ε ^ 2 = 1) :
    ExtStep (antipodal A) S (-ε) x y ↔ ExtStep A S ε y x := by
  constructor
  · intro h
    cases h with
    | leaf h => exact .leaf ((isoFutLeafRel_antipodal_iff hε).1 h)
    | enter hx h => exact .leave hx (by rwa [← futureEnd_antipodal hε])
    | leave hx h => exact .enter hx (by rwa [← pastEnd_antipodal hε])
  · intro h
    cases h with
    | leaf h => exact .leaf ((isoFutLeafRel_antipodal_iff hε).2 h)
    | enter hx h => exact .leave hx (by rwa [pastEnd_antipodal hε])
    | leave hx h => exact .enter hx (by rwa [futureEnd_antipodal hε])

theorem extRelOn_antipodal_iff (hε : ε ^ 2 = 1) :
    ExtRelOn (antipodal A) S (-ε) x y ↔ ExtRelOn A S ε y x := by
  have h : ExtStep (antipodal A) S (-ε) = Function.swap (ExtStep A S ε) := by
    ext a b; exact extStep_antipodal_iff hε
  unfold ExtRelOn
  rw [h]
  exact Relation.transGen_swap

/-- **The closure of a set stable under the extended past leaves is stable.** -/
theorem mem_closure_of_extRelOn_past [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) {V : Set M}
    (hV : ∀ x ∈ V, ∀ y, ExtRelOn A S ε y x → y ∈ V) (hx : x ∈ closure V)
    (h : ExtRelOn A S ε y x) : y ∈ closure V :=
  mem_closure_of_extRelOn (A := antipodal A) (ε := -ε) (neg_sq_eq_one hε)
    (fun x hx => (hbox x hx).elim fun _ h => ⟨_, isFlowBox_antipodal hε h⟩)
    (fun x hx y h => hV x hx y ((extRelOn_antipodal_iff hε).1 h)) hx
    ((extRelOn_antipodal_iff hε).2 h)

/-- **The theorem for a set `S` of points with a flow box, past form.** -/
theorem core_past [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hK : IsCompact K) (hne : K.Nonempty) (hKd : K ⊆ A.regDeSitter ∪ S)
    (hst : ∀ x ∈ K, ∀ y, ExtRelOn A S ε y x → y ∈ K) :
    (∃ a ∈ K, ∃ b, a ≠ b ∧ A.FutPathRel a b ∧ A.FutPathRel b a) ∨
      ∃ y ∈ K, y ∈ A.regDeSitter ∧ ∃ x ∈ S, ExtRelOn A S ε y x ∧ ExtRelOn A S ε x y := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  rcases core_future (A := antipodal A) (S := S) hε'
    (fun x hx => (hbox x hx).elim fun _ h => ⟨_, isFlowBox_antipodal hε h⟩) hK hne
    (by rwa [regDeSitter_antipodal])
    (fun x hx y h => hst x hx y ((extRelOn_antipodal_iff hε).1 h)) with
    ⟨a, ha, b, hab, h1, h2⟩ | ⟨y, hy, hyd, x, hx, h1, h2⟩
  · exact Or.inl ⟨a, ha, b, hab, futPathRel_of_antipodal h2, futPathRel_of_antipodal h1⟩
  · exact Or.inr ⟨y, hy, by rwa [regDeSitter_antipodal] at hyd, x, hx,
      (extRelOn_antipodal_iff hε).1 h2, (extRelOn_antipodal_iff hε).1 h1⟩

end Past

/-! ## 5. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {K T : Set M}
  {p x y : M}

/-- A point of `S₂` has a flow box, inside any given neighbourhood. -/
theorem exists_isFlowBox_of_mem_sTwo (hε : ε ^ 2 = 1) (hx : x ∈ sTwo A) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∃ H, IsFlowBox A ε x H ∧ H.source ⊆ V := by
  obtain ⟨L, _, C, hC, hp, hdeg⟩ := hx
  exact exists_isFlowBox hC hp hdeg hε hV

theorem sTwo_box (hε : ε ^ 2 = 1) : ∀ x ∈ sTwo A, ∃ H, IsFlowBox A ε x H := fun _ hx =>
  (exists_isFlowBox_of_mem_sTwo hε hx univ_mem).imp fun _ h => h.1

theorem sTwo_subset_sing : sTwo A ⊆ A.sing := by
  rintro x ⟨L, _, C, hC, -, -⟩; exact hC.mem_sing

theorem sTwo_subset_dsPart : sTwo A ⊆ A.dsPart := by
  rintro x ⟨L, _, C, hC, hp, -⟩; exact Or.inr ⟨L, inferInstance, C, hC, hp⟩

/-- **The theorem, future form** (`ε = ±1`). `M` Hausdorff, `K` non-empty, compact, contained in
`A.regDeSitter ∪ S₂`, stable under the extended future `ε`-leaves: `A` has a closed causal curve (of the
regular part) which starts at a point of `K`, or `K` contains a closed extended `ε`-leaf through a point
of `S₂`. -/
theorem ccc_or_closedExtLeaf_of_stable_future [T2Space M] (hε : ε ^ 2 = 1) (hK : IsCompact K)
    (hne : K.Nonempty) (hKd : K ⊆ A.regDeSitter ∪ sTwo A)
    (hst : ∀ x ∈ K, ∀ y, ExtRel A ε x y → y ∈ K) :
    (∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 ∈ K) ∨ HasClosedExtLeafIn A ε K := by
  rcases core_future hε (sTwo_box hε) hK hne hKd hst with ⟨a, ha, b, hab, h1, h2⟩ | h
  · obtain ⟨γ, hγ, h0, -⟩ := PosposSurvival.exists_ccc_of_futPathRel h1 h2 hab
    exact Or.inl ⟨γ, hγ, h0 ▸ ha⟩
  · exact Or.inr h

/-- **The theorem, past form.** -/
theorem ccc_or_closedExtLeaf_of_stable_past [T2Space M] (hε : ε ^ 2 = 1) (hK : IsCompact K)
    (hne : K.Nonempty) (hKd : K ⊆ A.regDeSitter ∪ sTwo A)
    (hst : ∀ x ∈ K, ∀ y, ExtRel A ε y x → y ∈ K) :
    (∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 ∈ K) ∨ HasClosedExtLeafIn A ε K := by
  rcases core_past hε (sTwo_box hε) hK hne hKd hst with ⟨a, ha, b, hab, h1, h2⟩ | h
  · obtain ⟨γ, hγ, h0, -⟩ := PosposSurvival.exists_ccc_of_futPathRel h1 h2 hab
    exact Or.inl ⟨γ, hγ, h0 ▸ ha⟩
  · exact Or.inr h

/-- **The statement of the roadmap**, future and past. -/
theorem hasCCC_or_closedExtLeaf [T2Space M] (hε : ε ^ 2 = 1) (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : K ⊆ A.regDeSitter ∪ sTwo A)
    (hst : (∀ x ∈ K, ∀ y, ExtRel A ε x y → y ∈ K) ∨ ∀ x ∈ K, ∀ y, ExtRel A ε y x → y ∈ K) :
    A.HasCCC ∨ HasClosedExtLeafIn A ε K := by
  rcases hst with h | h
  · exact (ccc_or_closedExtLeaf_of_stable_future hε hK hne hKd h).imp_left fun ⟨γ, h, _⟩ => ⟨γ, h⟩
  · exact (ccc_or_closedExtLeaf_of_stable_past hε hK hne hKd h).imp_left fun ⟨γ, h, _⟩ => ⟨γ, h⟩

/-! ### A de Sitter region of a compact surface -/

/-- Two points joined by an extended leaf lie in one component of `dS²(Σ)`. -/
theorem connectedComponentIn_eq_of_extRel [LocallyConnectedSpace M] (hε : ε ^ 2 = 1)
    (h : ExtRel A ε x y) : connectedComponentIn A.dsPart x = connectedComponentIn A.dsPart y := by
  have near : ∀ {p x : M} {R : M → M → Prop}, x ∈ sTwo A → ConvergesTo R p x →
      (∀ w, R p w → connectedComponentIn A.dsPart p = connectedComponentIn A.dsPart w) →
        connectedComponentIn A.dsPart p = connectedComponentIn A.dsPart x := by
    intro p x R hx ⟨c, _, _, _, him, hlim⟩ h
    have hxd := sTwo_subset_dsPart hx
    obtain ⟨s, hs, hsx⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hlim.eventually
      (A.isOpen_dsPart.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxd)))).exists
    rw [h (c s) (him.subset (mem_image_of_mem c hs)), connectedComponentIn_eq hsx]
  have step : ∀ {x y}, ExtStep A (sTwo A) ε x y →
      connectedComponentIn A.dsPart x = connectedComponentIn A.dsPart y := by
    intro x y h
    cases h with
    | leaf h => exact connectedComponentIn_eq_of_isoFutLeafRel hε h
    | enter hx h => exact near hx h fun w hw => connectedComponentIn_eq_of_isoFutLeafRel hε hw
    | leave hx h =>
      exact (near hx h fun w hw => (connectedComponentIn_eq_of_isoFutLeafRel hε hw).symm).symm
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

/-- A closed causal curve that meets a de Sitter region is contained in it. -/
theorem range_subset_dsRegion {γ : ℝ → M} (hγ : A.IsClosedCausalCurve γ) (hT : T ∈ A.dsRegions)
    {t : ℝ} (ht : γ t ∈ T) : range γ ⊆ T := by
  obtain ⟨x, -, rfl⟩ := hT
  rw [connectedComponentIn_eq ht]
  exact (isPreconnected_range hγ.1.1).subset_connectedComponentIn (mem_range_self t)
    (range_subset_iff.2 fun s => Or.inl (mem_regDeSitter_of_isClosedCausalCurve hγ s))

/-- A subset of a de Sitter region whose closure is in `dS²(Σ)` has its closure in the region. -/
theorem closure_subset_of_dsPart [LocallyConnectedSpace M] {V : Set M} (hT : T ∈ A.dsRegions)
    (hV : V ⊆ T) (h : closure V ⊆ A.dsPart) : closure V ⊆ T := by
  obtain ⟨t, -, rfl⟩ := hT
  intro u hu
  obtain ⟨v, hv, hvV⟩ := mem_closure_iff.1 hu _ (A.isOpen_dsPart.connectedComponentIn (x := u))
    (mem_connectedComponentIn (h hu))
  rw [connectedComponentIn_eq (hV hvV), ← connectedComponentIn_eq hv]
  exact mem_connectedComponentIn (h hu)

/-- A subset of `dS²(Σ)` whose closure has no photon and no singular point outside `S₂` has its closure
in `A.regDeSitter ∪ S₂`. -/
theorem closure_subset_union {V : Set M} (hV : V ⊆ A.dsPart)
    (h : ¬ (closure V ∩ (A.photonPart ∪ A.sing \ sTwo A)).Nonempty) :
    closure V ⊆ A.regDeSitter ∪ sTwo A := by
  intro x hx
  have hhyp : ∀ b, x ∉ A.hypPart b := fun b =>
    Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart b).symm.mono_left hV).closure_left
      (A.isOpen_hypPart b)) hx
  rcases A.mem_parts x with hp | hp | hp | hp
  · exact absurd hp (hhyp true)
  · exact absurd hp (hhyp false)
  · refine hp.imp_right fun hs => ?_
    by_contra h2
    exact h ⟨x, hx, Or.inr ⟨A.singPiece_subset_sing _ hs, h2⟩⟩
  · exact absurd ⟨x, hx, Or.inl hp⟩ h

/-- **The consequence for a de Sitter region `T`.** `M` compact, Hausdorff and locally connected (a
closed surface is), no closed causal curve contained in `T`, no closed extended `ε`-leaf through a point
of `S₂` in `T`, `p ∈ T` regular. The closure of the extended future `ε`-half-leaf of `p`, and that of the
extended past one, contains a photon or a singular point which is not in `S₂`. -/
theorem closure_extHalfLeaf_meets [CompactSpace M] [T2Space M] [LocallyConnectedSpace M]
    (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter) :
    (closure {w | ExtRel A ε p w} ∩ (A.photonPart ∪ A.sing \ sTwo A)).Nonempty ∧
      (closure {w | ExtRel A ε w p} ∩ (A.photonPart ∪ A.sing \ sTwo A)).Nonempty := by
  have hTp : T = connectedComponentIn A.dsPart p := by
    obtain ⟨t, -, rfl⟩ := hT; exact connectedComponentIn_eq hpT
  have hds : ∀ {w}, w ∈ A.regDeSitter ∪ sTwo A → w ∈ A.dsPart := fun h =>
    h.elim Or.inl fun h => sTwo_subset_dsPart h
  have hTds : T ⊆ A.dsPart := by rw [hTp]; exact connectedComponentIn_subset _ _
  have hpp : ExtRel A ε p p := .of_leaf (isoFutLeafRel_refl hp)
  have fin : ∀ {V : Set M}, V ⊆ T → closure V ⊆ A.regDeSitter ∪ sTwo A →
      ((∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 ∈ closure V) ∨
        HasClosedExtLeafIn A ε (closure V)) → False := by
    intro V hV hd h
    have hcl := closure_subset_of_dsPart hT hV fun w hw => hds (hd hw)
    rcases h with ⟨γ, hγ, h0⟩ | ⟨y, hy, h⟩
    · exact hc ⟨γ, hγ, range_subset_dsRegion hγ hT (hcl h0)⟩
    · exact hx ⟨y, hcl hy, h⟩
  constructor
  · by_contra h
    have hV : {w | ExtRel A ε p w} ⊆ T := fun w (hw : ExtRel A ε p w) => by
      rw [hTp, connectedComponentIn_eq_of_extRel hε hw]
      exact mem_connectedComponentIn (hds (hw.mem hε).2)
    have hd := closure_subset_union (hV.trans hTds) h
    exact fin hV hd (ccc_or_closedExtLeaf_of_stable_future hε isClosed_closure.isCompact
      ⟨p, subset_closure hpp⟩ hd fun u hu y huy => mem_closure_of_extRelOn hε (sTwo_box hε)
        (fun a ha b hab => ExtRelOn.trans ha hab) hu huy)
  · by_contra h
    have hV : {w | ExtRel A ε w p} ⊆ T := fun w (hw : ExtRel A ε w p) => by
      rw [hTp, ← connectedComponentIn_eq_of_extRel hε hw]
      exact mem_connectedComponentIn (hds (hw.mem hε).1)
    have hd := closure_subset_union (hV.trans hTds) h
    exact fin hV hd (ccc_or_closedExtLeaf_of_stable_past hε isClosed_closure.isCompact
      ⟨p, subset_closure hpp⟩ hd fun u hu y huy => mem_closure_of_extRelOn_past hε (sTwo_box hε)
        (fun a ha b hab => ExtRelOn.trans hab ha) hu huy)

end Main

/-! ## 6. A regular de Sitter point declared singular is a point of `S₂` -/

section Declare

variable {M : Type*} [TopologicalSpace M]

/-- **`A` with the point `x` declared singular** (`GX.SingularChartStructure.declareSing`). -/
def declareAt [T1Space M] (A : SingularHSStructure M) (x : M) : SingularHSStructure M :=
  ofChart (A.toChart.declareSing (isClosed_singleton (x := x)))

variable [T1Space M] {A : SingularHSStructure M} {x y : M} {ε : ℝ}

theorem declareAt_sing : (declareAt A x).sing = A.sing ∪ {x} := rfl

theorem mem_atlas_declareAt {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ (declareAt A x).atlas) :
    ∃ e₀ ∈ A.atlas, (∀ y, e y = e₀ y) ∧ e.source = e₀.source ∩ {x}ᶜ := by
  obtain ⟨e₀, he₀, rfl⟩ := he
  exact ⟨e₀, he₀, fun _ => rfl, OpenPartialHomeomorph.restrOpen_source _ _ _⟩

/-- **A regular de Sitter point declared singular has the regular link `ℓ(p)` at a point `p` of `dS²`**, of
type `.trivialHolonomy 2`. -/
theorem exists_isApexLink_declareAt (hx : x ∈ A.regDeSitter) :
    ∃ p ∈ HS.piece 2 .deSitter, (declareAt A x).IsApexLink x (GammaLinkCircle.regular p) ∧
      (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) := by
  have hxs := ((A.mem_regDeSitter_iff).1 hx).1
  obtain ⟨e, he, hxe, hd⟩ := hx
  set p := e x with hp
  have hC : (GammaLinkCircle.regular p).HasType (.trivialHolonomy 2) :=
    hasType_regular (by rw [HS.region_eq_of_mem hd]; exact ⟨by decide, by decide⟩)
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular p).nonempty_devData
  haveI := (GammaLinkCircle.regular p).nonempty
  obtain ⟨F, hFn, hFs, hF⟩ := Δ.regular_susp
  set φ : OpenPartialHomeomorph M (BiSusp (Link p)) :=
    (e.trans F.symm.toOpenPartialHomeomorph) with hφ
  have hφy : ∀ y, φ y = F.symm (e y) := fun _ => rfl
  have hφs : φ.source = e.source := by simp [φ]
  set O : Set M := e.source ∩ e ⁻¹' {-p}ᶜ with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage isOpen_compl_singleton
  have hxO : x ∈ O := ⟨hxe, fun h => neg_ne_self_hs p (h.symm)⟩
  refine ⟨p, hd, ⟨Δ, φ.restrOpen O hOo, ?_, ⟨?_, ?_⟩, ?_⟩, hC⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, hφs]; exact ⟨hxe, hxO⟩
  · intro y hy
    rw [OpenPartialHomeomorph.restrOpen_source, hφs] at hy
    show φ y ∈ BiSusp.poles (Link p) ↔ y ∈ A.sing ∪ {x}
    have hys : y ∉ A.sing := by
      have : y ∈ support A.atlas := mem_support.2 ⟨e, he, hy.1⟩
      rwa [A.support_eq] at this
    rw [BiSusp.poles_eq, hφy, mem_insert_iff, mem_singleton_iff, Homeomorph.symm_apply_eq,
      Homeomorph.symm_apply_eq, hFn, hFs]
    constructor
    · rintro (h | h)
      · exact Or.inr (e.injOn hy.1 hxe h)
      · exact absurd h hy.2.2
    · rintro (h | h)
      · exact absurd h hys
      · rw [mem_singleton_iff.1 h]; exact Or.inl rfl
  · intro y hy hys e₁ he₁ hye₁ χ hχ hyχ
    rw [OpenPartialHomeomorph.restrOpen_source, hφs] at hy
    obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he₁
    have hye₀ : y ∈ e₀.source := by rw [hes] at hye₁; exact hye₁.1
    obtain ⟨g₁, hg₁⟩ := hF χ hχ _ hyχ
    obtain ⟨g₂, hg₂⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₀ he₀ e he) hye₀ hy.1
    have hc : ContinuousAt φ y := φ.continuousAt (by rw [hφs]; exact hy.1)
    refine ⟨g₁⁻¹ * g₂, ?_⟩
    filter_upwards [hc.eventually hg₁, hg₂] with u h1 h2
    show χ (φ u) = _
    rw [mul_smul, hee, ← h2, eq_inv_smul_iff, ← h1, hφy, Homeomorph.apply_symm_apply]
  · show BiSusp.ht (φ x) = 0
    have h : F.symm p = BiSusp.north (Link p) := (Homeomorph.symm_apply_eq F).2 hFn.symm
    rw [hφy, ← hp, h]
    exact BiSusp.ht_mk _ _

/-- **A regular de Sitter point declared singular is in `S₂`.** -/
theorem mem_sTwo_declareAt (hx : x ∈ A.regDeSitter) : x ∈ sTwo (declareAt A x) := by
  obtain ⟨p, hp, hl, hC⟩ := exists_isApexLink_declareAt hx
  exact ⟨Link p, inferInstance, _, hl, hp, by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl⟩

theorem regDeSitter_declareAt : (declareAt A x).regDeSitter = A.regDeSitter \ {x} := by
  ext y
  constructor
  · rintro ⟨e, he, hy, hd⟩
    obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
    rw [hes] at hy
    exact ⟨⟨e₀, he₀, hy.1, by rwa [← hee]⟩, hy.2⟩
  · rintro ⟨⟨e₀, he₀, hy, hd⟩, hyx⟩
    exact ⟨_, ⟨e₀, he₀, rfl⟩, by
      rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hy, hyx⟩, hd⟩

/-- If `A` has no singular point, the only one of `declareAt A x`, `x` a regular de Sitter point, is `x`,
and `S₂ = {x}`. -/
theorem sTwo_declareAt (hA : A.sing = ∅) (hx : x ∈ A.regDeSitter) : sTwo (declareAt A x) = {x} := by
  refine Subset.antisymm (sTwo_subset_sing.trans ?_) (singleton_subset_iff.2 (mem_sTwo_declareAt hx))
  rw [declareAt_sing, hA, empty_union]

/-- **`declareAt A x` is a singular HS-surface**, for `A` a Hausdorff HS-structure without singular point
and `x` a regular de Sitter point. -/
theorem isSingularHSSurface_declareAt [T2Space M] (hA : A.sing = ∅) (hx : x ∈ A.regDeSitter) :
    IsSingularHSSurface M (declareAt A x) := by
  refine ⟨isTopologicalSurface_of_forall_chart fun y => ?_, ?_, fun y hy => ?_⟩
  · obtain ⟨e, -, hy⟩ := A.exists_chart (x := y) (by rw [hA]; exact notMem_empty y)
    exact ⟨HS 2, inferInstance, e, isTopologicalSurface_hs2, hy⟩
  · rw [declareAt_sing, hA, empty_union]; infer_instance
  · rw [declareAt_sing, hA, empty_union, mem_singleton_iff] at hy
    subst hy
    obtain ⟨L, _, C, ⟨Δ, φ, h1, h2, -⟩, -⟩ := mem_sTwo_declareAt hx
    exact ⟨L, inferInstance, C, Δ, φ, h1, h2⟩

end Declare

/-! ## 7. The surface `Ω/⟨P⟩`: `dS²` minus one isotropic line, modulo a parabolic `P` -/

namespace Parabolic

/-- The null coordinate `t − x` of `ℝ^{1,2}`, invariant by the parabolics `P_l = parab l`. -/
def wN (v : 𝕄) : ℝ := v.1 - v.2 0

/-- The function translated by the parabolics: `(t + x)/(1 − y)`, which is `−(y + 1)/(t − x)` on the
hyperboloid. -/
def phi (v : 𝕄) : ℝ := if wN v = 0 then (v.1 + v.2 0) / (1 - v.2 1) else -(v.2 1 + 1) / wN v

theorem continuous_wN : Continuous wN := by unfold wN; fun_prop

theorem hyp_coords {v : 𝕄} (h : Causal.Flat.minkQ v = 1) : wN v * (v.1 + v.2 0) = v.2 1 ^ 2 - 1 := by
  rw [minkQ_coords] at h
  unfold wN; linear_combination -h

theorem parab_mk (l : ℝ) (v : 𝕄) :
    wN (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) = wN v ∧
    (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v).2 1 = v.2 1 - 2 * l * wN v ∧
    (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v).1 +
      (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v).2 0 =
        v.1 + v.2 0 + 4 * l ^ 2 * wN v - 4 * l * v.2 1 := by
  rw [PosposLink.parab_apply]
  unfold wN
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] <;> ring

theorem phi_parab (l : ℝ) {v : 𝕄} (h : Causal.Flat.minkQ v = 1) (hv : wN v ≠ 0 ∨ v.2 1 < 0) :
    phi (((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) = phi v + 2 * l := by
  obtain ⟨h1, h2, h3⟩ := parab_mk l v
  unfold phi
  rw [h1, h2, h3]
  by_cases hw : wN v = 0
  · have hy : v.2 1 = -1 := by
      have h4 := hyp_coords h
      rw [hw, zero_mul] at h4
      have h5 := hv.resolve_left fun h => h hw
      nlinarith
    rw [if_pos hw, if_pos hw, hw, hy]; ring
  · rw [if_neg hw, if_neg hw]; field_simp; ring

theorem parab_add (a b : ℝ) :
    PosposGlue.parab (a + b) = PosposGlue.parab a * PosposGlue.parab b := by
  apply Subtype.ext
  apply LinearEquiv.ext fun v => ?_
  show _ = ((PosposGlue.parab a : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
    (((PosposGlue.parab b : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v)
  rw [PosposLink.parab_apply, PosposLink.parab_apply, PosposLink.parab_apply]
  apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] <;> ring

theorem parab_zero : PosposGlue.parab 0 = 1 := by
  apply Subtype.ext
  apply LinearEquiv.ext fun v => ?_
  show _ = v
  rw [PosposLink.parab_apply]
  apply mink3_ext <;> simp

/-- **`Ω`**: `dS²` minus one isotropic line, `{t = x, y = 1}` on the hyperboloid (written
`t ≠ x` or `y < 0`). -/
def dom : TopologicalSpace.Opens (HS 2) :=
  ⟨{σ | σ ∈ HS.piece 2 .deSitter ∧ dsHat σ ∈ {v : 𝕄 | wN v ≠ 0 ∨ v.2 1 < 0}},
    ContinuousOn.isOpen_inter_preimage
      (fun _ hσ => (continuousAt_dsHat hσ).continuousWithinAt) HS.isOpen_deSitter
      ((isOpen_ne.preimage continuous_wN).union
        (isOpen_Iio.preimage (show Continuous fun v : 𝕄 => v.2 1 by fun_prop)))⟩

theorem parab_smul_mem {l : ℝ} {σ : HS 2} (hσ : σ ∈ dom) : PosposGlue.parab l • σ ∈ dom := by
  obtain ⟨hd, hv⟩ := hσ
  refine ⟨(HS.smul_mem_piece_iff _).2 hd, ?_⟩
  obtain ⟨h1, h2, -⟩ := parab_mk l (dsHat σ)
  show wN _ ≠ 0 ∨ _
  rw [dsHat_smul _ hd, h1, h2]
  by_cases hw : wN (dsHat σ) = 0
  · right; rw [hw, mul_zero, sub_zero]; exact hv.resolve_left fun h => h hw
  · exact Or.inl hw

/-- `Ω` as a type, with the action of `ℤ` by `n ↦ P_{n/2} = P_{1/2}ⁿ`. -/
def Dom : Type := dom

namespace Dom

instance : TopologicalSpace Dom := inferInstanceAs (TopologicalSpace dom)

instance : T2Space Dom := inferInstanceAs (T2Space dom)

instance : LocallyCompactSpace Dom := dom.isOpen.locallyCompactSpace

/-- The point of `HS²` under a point of `Ω`. -/
def val (σ : Dom) : HS 2 := Subtype.val (p := (· ∈ dom)) σ

theorem val_mem (σ : Dom) : σ.val ∈ dom := Subtype.prop σ

/-- A point of `Ω` as a point of `Dom`. -/
def mk (σ : HS 2) (hσ : σ ∈ dom) : Dom := (⟨σ, hσ⟩ : dom)

theorem ext {σ τ : Dom} (h : σ.val = τ.val) : σ = τ := Subtype.ext h

theorem continuous_val : Continuous (val : Dom → HS 2) := continuous_subtype_val

instance mulAction : MulAction (Multiplicative ℤ) Dom where
  smul n σ := mk (PosposGlue.parab (n.toAdd / 2) • σ.val) (parab_smul_mem σ.val_mem)
  one_smul σ := ext <| by
    change PosposGlue.parab ((1 : Multiplicative ℤ).toAdd / 2) • σ.val = σ.val
    rw [toAdd_one, Int.cast_zero, zero_div, parab_zero, one_smul]
  mul_smul a b σ := ext <| by
    change PosposGlue.parab ((a * b).toAdd / 2) • σ.val =
      PosposGlue.parab (a.toAdd / 2) • PosposGlue.parab (b.toAdd / 2) • σ.val
    rw [toAdd_mul, Int.cast_add, add_div, parab_add, mul_smul]

theorem val_smul (n : Multiplicative ℤ) (σ : Dom) :
    (n • σ).val = PosposGlue.parab (n.toAdd / 2) • σ.val := rfl

instance : ContinuousConstSMul (Multiplicative ℤ) Dom :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp (continuous_subtype_val)) _⟩

/-- The invariant function `t − x`. -/
def w (σ : Dom) : ℝ := wN (dsHat σ.val)

/-- The function which the action translates by `n`. -/
def f (σ : Dom) : ℝ := phi (dsHat σ.val)

theorem hat (σ : Dom) : Causal.Flat.minkQ (dsHat σ.val) = 1 := minkQ_dsHat σ.val_mem.1

theorem w_smul (n : Multiplicative ℤ) (σ : Dom) : w (n • σ) = w σ := by
  rw [w, w, val_smul, dsHat_smul _ σ.val_mem.1, (parab_mk _ _).1]

theorem f_smul (n : Multiplicative ℤ) (σ : Dom) : f (n • σ) = f σ + n.toAdd := by
  rw [f, f, val_smul, dsHat_smul _ σ.val_mem.1, phi_parab _ σ.hat σ.val_mem.2]; ring

theorem continuous_hat : Continuous fun σ : Dom => dsHat σ.val :=
  continuous_iff_continuousAt.2 fun σ =>
    (continuousAt_dsHat σ.val_mem.1).comp continuous_val.continuousAt

theorem continuous_w : Continuous w := continuous_wN.comp continuous_hat

theorem continuous_f : Continuous f := by
  refine continuous_iff_continuousAt.2 fun σ => ?_
  have hy : Continuous fun σ : Dom => (dsHat σ.val).2 1 :=
    (show Continuous fun v : 𝕄 => v.2 1 by fun_prop).comp continuous_hat
  have hs : Continuous fun σ : Dom => (dsHat σ.val).1 + (dsHat σ.val).2 0 :=
    (show Continuous fun v : 𝕄 => v.1 + v.2 0 by fun_prop).comp continuous_hat
  by_cases hw : w σ = 0
  · have hσy : (dsHat σ.val).2 1 < 1 := by
      linarith [σ.val_mem.2.resolve_left fun h => h hw]
    refine ContinuousAt.congr (f := fun σ : Dom => ((dsHat σ.val).1 + (dsHat σ.val).2 0) /
      (1 - (dsHat σ.val).2 1)) (hs.continuousAt.div (continuousAt_const.sub hy.continuousAt)
        (by linarith)) ?_
    filter_upwards [hy.continuousAt.eventually (gt_mem_nhds hσy)] with τ hτ
    unfold f phi
    split_ifs with h
    · rfl
    · have h1 := hyp_coords τ.hat
      have h2 : 1 - (dsHat τ.val).2 1 ≠ 0 := by linarith
      rw [div_eq_div_iff h2 h]
      linear_combination h1
  · refine ContinuousAt.congr (f := fun σ : Dom => -((dsHat σ.val).2 1 + 1) / w σ)
      ((hy.add continuous_const).neg.continuousAt.div continuous_w.continuousAt hw) ?_
    filter_upwards [continuous_w.continuousAt.eventually (isOpen_ne.mem_nhds hw)] with τ hτ
    unfold f phi
    rw [if_neg (show wN (dsHat τ.val) ≠ 0 from hτ)]
    rfl

theorem eq_one_of_abs_lt {n : Multiplicative ℤ} (h : |(n.toAdd : ℝ)| < 1) : n = 1 := by
  have h2 : |n.toAdd| < 1 := by exact_mod_cast h
  exact toAdd_eq_zero.1 (Int.abs_lt_one_iff.1 h2)

theorem smul_free (n : Multiplicative ℤ) (σ : Dom) (h : n • σ = σ) : n = 1 := by
  have := f_smul n σ
  rw [h] at this
  exact eq_one_of_abs_lt (by rw [show (n.toAdd : ℝ) = 0 by linarith, abs_zero]; exact one_pos)

theorem smul_disc (x : Dom) : ∃ U ∈ 𝓝 x, ∀ γ : Multiplicative ℤ,
    ((γ • ·) '' U ∩ U).Nonempty → γ • x = x := by
  refine ⟨f ⁻¹' Ioo (f x - 1 / 2) (f x + 1 / 2),
    continuous_f.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),
    fun γ hγ => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
  simp only [mem_preimage, mem_Ioo, f_smul] at hz hγz
  rw [eq_one_of_abs_lt (n := γ) (abs_lt.2 ⟨by linarith, by linarith⟩), one_smul]

theorem properlyDiscontinuousSMul : ProperlyDiscontinuousSMul (Multiplicative ℤ) Dom := by
  refine ⟨fun {K L} hK hL => ?_⟩
  obtain ⟨C, hC⟩ := (hK.union hL).exists_bound_of_continuousOn continuous_f.continuousOn
  set N : ℤ := ⌈2 * C⌉
  refine ((Set.finite_Icc (-N) N).preimage Multiplicative.toAdd.injective.injOn).subset ?_
  intro γ hγ
  obtain ⟨_, ⟨k, hk, rfl⟩, hl⟩ := hγ
  have h1 := hC k (Or.inl hk)
  have h2 := hC _ (Or.inr hl)
  rw [f_smul, Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs] at h1
  have h3 : |(γ.toAdd : ℝ)| ≤ 2 * C := by
    have : (γ.toAdd : ℝ) = (f k + γ.toAdd) - f k := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith)
  have h5 : |(γ.toAdd : ℝ)| ≤ N := h3.trans (Int.le_ceil _)
  have h6 : |γ.toAdd| ≤ N := by exact_mod_cast h5
  exact ⟨by linarith [neg_abs_le γ.toAdd], (le_abs_self _).trans h6⟩

theorem isProperlyDiscontinuous : IsProperlyDiscontinuous (Multiplicative ℤ) Dom :=
  haveI := properlyDiscontinuousSMul
  IsProperlyDiscontinuous.of_properlyDiscontinuousSMul

/-- **The causal order of `dS²` read by `w` and `f`**: `w` does not decrease, and where it is constant
the two points are equal if `w ≠ 0`, and ordered by `f` in any case. -/
theorem step {σ τ : Dom} (h : DSLe σ.val τ.val) : w σ ≤ w τ ∧
    (w σ = w τ → f σ ≤ f τ ∧ (f σ = f τ → σ = τ) ∧ (w σ ≠ 0 → σ = τ)) := by
  obtain ⟨hσ, hτ, h0, hq⟩ := h
  have e1 := hyp_coords σ.hat
  have e2 := hyp_coords τ.hat
  have hσy := σ.val_mem.2
  have hτy := τ.val_mem.2
  have heq : dsHat σ.val = dsHat τ.val → σ = τ := fun h => ext ((dsHat_eq_iff hσ hτ).1 h)
  unfold w f phi
  set a := dsHat σ.val
  set b := dsHat τ.val
  rw [minkQ_coords] at hq
  simp only [Prod.fst_sub, Prod.snd_sub, PiLp.sub_apply] at h0 hq
  have hx : b.2 0 - a.2 0 ≤ b.1 - a.1 := by
    apply le_of_sq_le_sq _ h0; nlinarith [sq_nonneg (b.2 1 - a.2 1)]
  refine ⟨by unfold wN; linarith, fun hw => ?_⟩
  have hxx : b.2 0 - a.2 0 = b.1 - a.1 := by unfold wN at hw; linarith
  have hy : b.2 1 = a.2 1 := by
    rw [hxx] at hq
    nlinarith [sq_nonneg (b.2 1 - a.2 1)]
  have h3 : wN a * (b.1 - a.1) = 0 := by
    have : wN a * ((b.1 + b.2 0) - (a.1 + a.2 0)) = 0 := by
      rw [mul_sub, e1, hw, e2, hy, sub_self]
    rw [show (b.1 + b.2 0) - (a.1 + a.2 0) = 2 * (b.1 - a.1) by linarith] at this
    linarith
  have hab : b.1 = a.1 → a = b := fun h => mink3_ext h.symm (by linarith) hy.symm
  by_cases hw0 : wN a = 0
  · have h4 : a.2 1 < 0 := hσy.resolve_left fun h => h hw0
    rw [if_pos hw0, if_pos (hw ▸ hw0), hy]
    have h5 : 0 < 1 - a.2 1 := by linarith
    refine ⟨div_le_div_of_nonneg_right (by linarith) h5.le, fun h => heq (hab ?_),
      fun h => absurd hw0 h⟩
    rw [div_left_inj' h5.ne'] at h
    linarith
  · have h4 : b.1 = a.1 := by
      have := (mul_eq_zero.1 h3).resolve_left hw0; linarith
    have := heq (hab h4)
    rw [hab h4]
    exact ⟨le_rfl, fun _ => this, fun _ => this⟩

end Dom

/-! ### The surface -/

/-- The HS-structure of `Ω ⊆ HS²`. -/
def domStructure : SingularHSStructure Dom := (ofHSSurface (HS 2)).restrictTo dom

theorem domStructure_apply {e : OpenPartialHomeomorph Dom (HS 2)} (he : e ∈ domStructure.atlas)
    (τ : Dom) : e τ = τ.val := by
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  rw [mem_atlas_ofHSSurface_hs2.1 he₀]
  rfl

theorem isQuotientAction_dom : domStructure.IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun γ => ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ => ?_⟩, Dom.smul_disc,
    fun x _ γ hγ => Dom.smul_free γ x hγ⟩
  refine ⟨PosposGlue.parab (γ.toAdd / 2), Eventually.of_forall fun y => ?_⟩
  change e' (γ • y) = _ • e y
  rw [domStructure_apply he', domStructure_apply he, Dom.val_smul]

/-- The space `Ω/⟨P⟩`. -/
abbrev Ann : Type := Orbits (Multiplicative ℤ) Dom

/-- The projection `Ω → Ω/⟨P⟩`. -/
abbrev proj : Dom → Ann := orbitMk (Multiplicative ℤ)

instance : T2Space Ann := Dom.isProperlyDiscontinuous.t2Space

/-- **The regular surface** `Ω/⟨P⟩`. -/
def ann : SingularHSStructure Ann := domStructure.quotient (Multiplicative ℤ) isQuotientAction_dom

theorem ann_sing : ann.sing = ∅ := by
  show orbitMk (Multiplicative ℤ) '' domStructure.sing = ∅
  rw [show domStructure.sing = ∅ from rfl, image_empty]

theorem continuous_proj : Continuous proj := continuous_quot_mk

/-- A chart of `Ω/⟨P⟩` reads, near each point upstairs, as an element of `SO₀(1,2)`. -/
theorem ann_read {e : OpenPartialHomeomorph Ann (HS 2)} (he : e ∈ ann.atlas) {σ : Dom}
    (hσ : proj σ ∈ e.source) : ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 σ, e (proj y) = g • y.val := by
  obtain ⟨ψ, hσψ, hψ, hiso⟩ := exists_isIso_quotient_of_free isQuotientAction_dom Dom.smul_free σ
  obtain ⟨e', he', hσe'⟩ := domStructure.exists_chart (x := σ) (notMem_empty σ)
  obtain ⟨g, hg⟩ := hiso.2 σ hσψ (notMem_empty σ) e' he' hσe' e he (by rw [hψ]; exact hσ)
  refine ⟨g, hg.mono fun y hy => ?_⟩
  rw [hψ, domStructure_apply he'] at hy
  exact hy

theorem proj_mem_ann (σ : Dom) : proj σ ∈ ann.regDeSitter := by
  obtain ⟨e, he, hσ⟩ := ann.exists_chart (x := proj σ) (by rw [ann_sing]; exact notMem_empty _)
  obtain ⟨g, hg⟩ := ann_read he hσ
  exact ⟨e, he, hσ, by rw [hg.self_of_nhds]; exact (HS.smul_mem_piece_iff g).2 σ.val_mem.1⟩

/-! ### The closed leaf -/

/-- The point `[(0, 0, −1)]` of `dS²`. -/
def base : HS 2 := ⟨mink3 0 0 (-1), mem_sphere_zero_iff_norm.2 (by
  simp [mink3, Prod.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two])⟩

theorem base_mem : base ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ (mink3 0 0 (-1))
  rw [minkQ_coords]; simp

theorem base_add_smul (s : ℝ) :
    (base : 𝕄) + s • isoDir 1 (base : 𝕄) = mink3 s s (-1) := by
  have hn : ‖(base : 𝕄).2‖ = 1 := by
    simp [base, mink3, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [isoDir_eq, hn, inv_one, one_smul]
  apply mink3_ext <;> simp [base, nullDir]

theorem dsHat_leaf (s : ℝ) : dsHat (isoCurve 1 base s) = mink3 s s (-1) := by
  have hQ : Causal.Flat.minkQ (base : 𝕄) = 1 := by rw [minkQ_coords]; simp [base]
  rw [dsHat_isoCurve (one_pow 2) base_mem, base_add_smul, hQ, Real.sqrt_one, inv_one, one_smul]

theorem leaf_mem (s : ℝ) : isoCurve 1 base s ∈ dom :=
  ⟨isoCurve_mem_deSitter (one_pow 2) base_mem s, Or.inr (by rw [dsHat_leaf]; simp)⟩

/-- The point `[(s, s, −1)]` of the `1`-leaf of `[(0, 0, −1)]`. -/
def pt (s : ℝ) : Dom := Dom.mk (isoCurve 1 base s) (leaf_mem s)

theorem pt_val (s : ℝ) : (pt s).val = isoCurve 1 base s := rfl

theorem continuous_pt : Continuous pt :=
  Continuous.subtype_mk (continuous_isoCurve (one_pow 2) base_mem) _

theorem w_pt (s : ℝ) : (pt s).w = 0 := by
  rw [Dom.w, pt_val, dsHat_leaf]; simp [wN]

theorem f_pt (s : ℝ) : (pt s).f = s := by
  have h := w_pt s
  rw [Dom.w] at h
  rw [Dom.f, phi, if_pos h, pt_val, dsHat_leaf]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  ring

theorem eq_pt {σ : Dom} (h : σ.w = 0) : σ = pt σ.f := by
  refine Dom.ext ((dsHat_eq_iff σ.val_mem.1 (pt _).val_mem.1).1 ?_)
  have h1 := hyp_coords σ.hat
  have h2 := σ.val_mem.2.resolve_left fun h' => h' h
  have hw : wN (dsHat σ.val) = 0 := h
  rw [hw, zero_mul] at h1
  have hy : (dsHat σ.val).2 1 = -1 := by nlinarith
  rw [pt_val, dsHat_leaf, Dom.f, phi, if_pos hw, hy]
  unfold wN at hw
  apply mink3_ext <;> simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] <;> linarith

theorem smul_pt (n : Multiplicative ℤ) (s : ℝ) : n • pt s = pt (s + n.toAdd) := by
  have h : (n • pt s).w = 0 := by rw [Dom.w_smul, w_pt]
  rw [eq_pt h, Dom.f_smul, f_pt]

theorem proj_pt_eq_iff {s t : ℝ} : proj (pt s) = proj (pt t) ↔ ∃ n : ℤ, t = s + n := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
    rw [smul_pt] at hγ
    have := congrArg Dom.f hγ
    rw [f_pt, f_pt] at this
    exact ⟨γ.toAdd, this.symm⟩
  · rintro ⟨n, rfl⟩
    have := (orbitMk_smul (Multiplicative.ofAdd n) (pt s)).symm
    rw [smul_pt] at this
    exact this

/-- The point `x₀ = [(0, 0, −1)]` of the closed leaf. -/
def x₀ : Ann := proj (pt 0)

theorem proj_pt_ne {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : proj (pt s) ≠ x₀ := fun h => by
  obtain ⟨n, hn⟩ := proj_pt_eq_iff.1 h.symm
  rw [zero_add] at hn
  have h1 : (0 : ℝ) < n := hn ▸ hs.1
  have h2 : (n : ℝ) < 1 := hn ▸ hs.2
  have h1' : 0 < n := by exact_mod_cast h1
  have h2' : n < 1 := by exact_mod_cast h2
  omega

/-- **The surface of the instance**: `Ω/⟨P⟩` with the point `x₀` of the closed leaf declared singular. -/
def surf : SingularHSStructure Ann := declareAt ann x₀

theorem surf_read {e : OpenPartialHomeomorph Ann (HS 2)} (he : e ∈ surf.atlas) {σ : Dom}
    (hσ : proj σ ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 σ, proj y ∈ e.source ∧ e (proj y) = g • y.val := by
  obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
  obtain ⟨g, hg⟩ := ann_read he₀ (by rw [hes] at hσ; exact hσ.1)
  refine ⟨g, (continuous_proj.continuousAt.eventually (e.open_source.mem_nhds hσ)).and
    (hg.mono fun y hy => ?_)⟩
  rw [hee]; exact hy

theorem sTwo_surf : sTwo surf = {x₀} := sTwo_declareAt ann_sing (proj_mem_ann _)

theorem reg_surf : surf.regDeSitter = {x₀}ᶜ := by
  show (declareAt ann x₀).regDeSitter = _
  rw [regDeSitter_declareAt]
  ext m
  obtain ⟨σ, rfl⟩ := Quot.exists_rep m
  exact ⟨fun h => h.2, fun h => ⟨proj_mem_ann σ, h⟩⟩

/-! ### No closed causal curve -/

/-- `w` on `Ω/⟨P⟩`. -/
def wbar (m : Ann) : ℝ := (Quot.exists_rep m).choose.w

/-- The fractional part of `f` on `Ω/⟨P⟩`. -/
def fbar (m : Ann) : ℝ := Int.fract (Quot.exists_rep m).choose.f

theorem wbar_proj (σ : Dom) : wbar (proj σ) = σ.w := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq (Quot.exists_rep (proj σ)).choose_spec
  rw [wbar]
  conv_rhs => rw [← hγ, Dom.w_smul]

theorem fbar_proj (σ : Dom) : fbar (proj σ) = Int.fract σ.f := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq (Quot.exists_rep (proj σ)).choose_spec
  rw [fbar]
  conv_rhs => rw [← hγ, Dom.f_smul, Int.fract_add_intCast]

/-- A future causal curve of the surface lifts to `Ω`, near each parameter, to a curve increasing for
the causal order of `dS²`. -/
theorem exists_lift {γ : ℝ → Ann} (hγ : surf.IsFutureCausalCurve γ) (s : ℝ) :
    ∃ c : ℝ → Dom, ContinuousAt c s ∧ ∃ δ > 0, ∀ a ∈ Ioo (s - δ) (s + δ), proj (c a) = γ a ∧
      ∀ b ∈ Ioo (s - δ) (s + δ), a ≤ b → DSLe (c a).val (c b).val := by
  obtain ⟨σ, hσ⟩ := Quot.exists_rep (γ s)
  replace hσ : proj σ = γ s := hσ
  obtain ⟨ψ, hσψ, hψ, -⟩ := exists_isIso_quotient_of_free isQuotientAction_dom Dom.smul_free σ
  have hψσ : ψ σ = γ s := by rw [hψ]; exact hσ
  have hγt : γ s ∈ ψ.target := hψσ ▸ ψ.map_source hσψ
  have hs0 : ψ.symm (γ s) = σ := by rw [← hψσ, ψ.left_inv hσψ]
  have hc : ContinuousAt (fun a => ψ.symm (γ a)) s :=
    ContinuousAt.comp (g := ψ.symm) (ψ.continuousAt_symm hγt) hγ.1.continuousAt
  obtain ⟨e, he, ε, hε, h⟩ := hγ.2 s
  have hse : proj σ ∈ e.source := by rw [hσ]; exact (h s ⟨by linarith, by linarith⟩).1
  obtain ⟨g, hg⟩ := surf_read he hse
  have hev : ∀ᶠ a in 𝓝 s, γ a ∈ ψ.target ∧
      e (proj (ψ.symm (γ a))) = g • (ψ.symm (γ a)).val :=
    (hγ.1.continuousAt.eventually (ψ.open_target.mem_nhds hγt)).and
      ((hc.eventually (p := fun y => proj y ∈ e.source ∧ e (proj y) = g • y.val)
        (by simp only [hs0]; exact hg)).mono fun a h => h.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hin : ∀ a ∈ Ioo (s - min ε δ) (s + min ε δ), a ∈ Ioo (s - ε) (s + ε) ∧
      proj (ψ.symm (γ a)) = γ a ∧ e (γ a) = g • (ψ.symm (γ a)).val := fun a ha => by
    have m1 := min_le_left ε δ
    have m2 := min_le_right ε δ
    obtain ⟨h1, h2⟩ := hball (y := a) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2])
    have h3 : proj (ψ.symm (γ a)) = γ a := by
      have := ψ.right_inv h1
      rwa [hψ] at this
    rw [h3] at h2
    exact ⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, h3, h2⟩
  refine ⟨fun a => ψ.symm (γ a), hc, min ε δ, lt_min hε hδ, fun a ha => ⟨(hin a ha).2.1,
    fun b hb hab => ?_⟩⟩
  have := (h a (hin a ha).1).2 b (hin b hb).1 hab
  rwa [(hin a ha).2.2, (hin b hb).2.2, dsLe_smul_iff] at this

/-- **The surface has no closed causal curve** (in its regular part). Along one, `w` is constant by
`Dom.step`; if `w ≠ 0` the curve is constant; if `w = 0` it is in the closed leaf minus `x₀`, where the
fractional part of `f` is a time function. -/
theorem not_hasCCC_surf : ¬ surf.HasCCC := by
  rintro ⟨γ, hγ, hper, s₁, s₂, hne⟩
  have hreg : ∀ s, γ s ≠ x₀ := fun s h => by
    have := mem_regDeSitter_of_isClosedCausalCurve ⟨hγ, hper, s₁, s₂, hne⟩ s
    rw [reg_surf] at this
    exact this h
  have hw : ∀ s, wbar (γ s) = wbar (γ 0) := eq_of_monotone_periodic
    (F := fun s => wbar (γ s)) (monotone_of_local fun s => by
      obtain ⟨c, -, δ, hδ, h⟩ := exists_lift hγ s
      refine ⟨δ, hδ, fun a ha b hb hab => ?_⟩
      show wbar (γ a) ≤ wbar (γ b)
      rw [← (h a ha).1, ← (h b hb).1, wbar_proj, wbar_proj]
      exact (Dom.step ((h a ha).2 b hb hab)).1) fun s => by show wbar (γ (s + 1)) = _; rw [hper s]
  -- near each parameter: lifts ordered by `f`, whose integer part is constant
  have loc : ∀ s, ∃ c : ℝ → Dom, ∃ δ > 0, ∀ a ∈ Ioo (s - δ) (s + δ), proj (c a) = γ a ∧
      ∀ b ∈ Ioo (s - δ) (s + δ), a ≤ b → fbar (γ a) ≤ fbar (γ b) ∧
        (fbar (γ a) = fbar (γ b) → c a = c b) := by
    intro s
    obtain ⟨c, hc, δ, hδ, h⟩ := exists_lift hγ s
    have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    have hww : ∀ a ∈ Ioo (s - δ) (s + δ), ∀ b ∈ Ioo (s - δ) (s + δ), (c a).w = (c b).w :=
      fun a ha b hb => by
        rw [← wbar_proj, ← wbar_proj, (h a ha).1, (h b hb).1, hw a, hw b]
    by_cases h0 : (c s).w = 0
    · have hfl : ∀ᶠ a in 𝓝 s, (c a).f ∈ Ioo (⌊(c s).f⌋ : ℝ) (⌊(c s).f⌋ + 1) := by
        refine (Dom.continuous_f.continuousAt.comp hc).eventually (Ioo_mem_nhds ?_
          (Int.lt_floor_add_one _))
        refine lt_of_le_of_ne (Int.floor_le _) fun he => hreg s ?_
        rw [← (h s hs).1, eq_pt h0]
        exact (proj_pt_eq_iff.2 ⟨⌊(c s).f⌋, by rw [zero_add]; exact he.symm⟩).symm
      obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 hfl
      refine ⟨c, min δ δ', lt_min hδ hδ', fun a ha => ?_⟩
      have hin : ∀ a ∈ Ioo (s - min δ δ') (s + min δ δ'), a ∈ Ioo (s - δ) (s + δ) ∧
          fbar (γ a) = (c a).f - ⌊(c s).f⌋ := fun a ha => by
        have m1 := min_le_left δ δ'
        have m2 := min_le_right δ δ'
        have ha' : a ∈ Ioo (s - δ) (s + δ) := ⟨by linarith [ha.1], by linarith [ha.2]⟩
        have h1 := hball (y := a) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2])
        refine ⟨ha', ?_⟩
        rw [← (h a ha').1, fbar_proj, Int.fract, Int.floor_eq_iff.2 ⟨h1.1.le, h1.2⟩]
      refine ⟨(h a (hin a ha).1).1, fun b hb hab => ?_⟩
      have h1 := (Dom.step ((h a (hin a ha).1).2 b (hin b hb).1 hab)).2
        (hww a (hin a ha).1 b (hin b hb).1)
      rw [(hin a ha).2, (hin b hb).2]
      exact ⟨by linarith [h1.1], fun he => h1.2.1 (by linarith)⟩
    · refine ⟨c, δ, hδ, fun a ha => ⟨(h a ha).1, fun b hb hab => ?_⟩⟩
      have h1 := ((Dom.step ((h a ha).2 b hb hab)).2 (hww a ha b hb)).2.2
        (by rw [hww a ha s hs]; exact h0)
      rw [← (h a ha).1, ← (h b hb).1, h1]
      exact ⟨le_rfl, fun _ => rfl⟩
  have hf : ∀ s, fbar (γ s) = fbar (γ 0) := eq_of_monotone_periodic
    (F := fun s => fbar (γ s)) (monotone_of_local fun s => by
      obtain ⟨c, δ, hδ, h⟩ := loc s
      exact ⟨δ, hδ, fun a ha b hb hab => ((h a ha).2 b hb hab).1⟩)
      fun s => by show fbar (γ (s + 1)) = _; rw [hper s]
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun s => ?_
    obtain ⟨c, δ, hδ, h⟩ := loc s
    have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    rw [← (h a ha).1, ← (h s hs).1]
    rcases le_total a s with has | has
    · rw [((h a ha).2 s hs has).2 (by rw [hf a, hf s])]
    · rw [((h s hs).2 a ha has).2 (by rw [hf a, hf s])]
  exact hne (hlc.apply_eq_of_preconnectedSpace s₁ s₂)

/-! ### The half-leaves of the points of the closed leaf -/

/-- A monotone or antitone parametrisation of a part of the closed leaf minus `x₀` is a leaf ray. -/
theorem isLeafRay {κ : ℝ} {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) (hinj : InjOn φ (Ici 0))
    (hφ1 : ∀ r, 0 ≤ r → φ r ∈ Ioo (0 : ℝ) 1)
    (hm : κ = -1 → ∀ r, 0 ≤ r → ∀ r', r ≤ r' → φ r ≤ φ r')
    (ha : κ = 1 → ∀ r, 0 ≤ r → ∀ r', r ≤ r' → φ r' ≤ φ r) :
    IsLeafRay surf κ 1 fun r => proj (pt (φ r)) := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hc : ContinuousOn (fun r => pt (φ r)) (Ici 0) := continuous_pt.comp_continuousOn hφ
  refine ⟨continuous_proj.comp_continuousOn hc, fun r hr r' hr' h => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := proj_pt_eq_iff.1 h
    have h2 := hφ1 r hr
    have h3 := hφ1 r' hr'
    have h4 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
    have h5 : |n| < 1 := by exact_mod_cast h4
    rw [Int.abs_lt_one_iff.1 h5, Int.cast_zero, add_zero] at hn
    exact hinj hr hr' hn.symm
  · obtain ⟨e, he, hse, -⟩ : proj (pt (φ s)) ∈ surf.regDeSitter := by
      rw [reg_surf]; exact proj_pt_ne (hφ1 s hs)
    obtain ⟨g, hg⟩ := surf_read he hse
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc s hs).eventually hg)
    have hin : ∀ t, 0 ≤ t → |t - s| < δ → proj (pt (φ t)) ∈ e.source ∧
        e (proj (pt (φ t))) = g • isoCurve 1 base (φ t) := fun t ht hts =>
      hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩
    have hs' := (hin s hs (by simpa using hδ)).2
    have hld : ∀ u, isoCurve 1 base u ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter h1 base_mem
    refine ⟨e, he, hse, ?_, δ, hδ, fun t ht hts => ⟨(hin t ht hts).1, ?_, fun t' htt hts' => ?_⟩⟩
    · rw [hs']; exact (HS.smul_mem_piece_iff g).2 (hld _)
    · rw [hs', (hin t ht hts).2, ← smul_isoLeaf h1 g (hld _),
        isoLeaf_eq_of_mem h1 base_mem (isoCurve_mem_isoLeaf 1 base _)]
      exact mem_image_of_mem _ (isoCurve_mem_isoLeaf 1 base _)
    · rw [(hin t ht hts).2, (hin t' (ht.trans htt) hts').2, dsLe_smul_iff, dsLe_smul_iff,
        dsLe_isoCurve_iff h1 base_mem, dsLe_isoCurve_iff h1 base_mem]
      exact ⟨fun hk => hm hk t ht t' htt, fun hk => ha hk t ht t' htt⟩

theorem x₀_notReg : x₀ ∉ surf.regDeSitter := by rw [reg_surf]; exact fun h => h rfl

/-- **The future half-leaf of a point of the closed leaf** converges to `x₀` and stays in the leaf. -/
theorem future_pt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : FutureEnd surf 1 (proj (pt s)) x₀ ∧
    ∀ m, surf.IsoFutLeafRel 1 (proj (pt s)) m → ∃ s' ∈ Ioo (0 : ℝ) 1, m = proj (pt s') := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  set φ : ℝ → ℝ := fun r => 1 - (1 - s) / (1 + r) with hφ
  have hφ1 : ∀ r, 0 ≤ r → φ r ∈ Ioo (0 : ℝ) 1 := fun r hr => by
    have h2 : (1 - s) / (1 + r) ≤ 1 - s := div_le_self hs1.le (by linarith)
    have h3 : 0 < (1 - s) / (1 + r) := div_pos hs1 (by linarith)
    exact ⟨by simp only [φ]; linarith [hs.1], by simp only [φ]; linarith⟩
  have hc := isLeafRay (κ := -1) (φ := φ)
    (continuousOn_const.sub (continuousOn_const.div (by fun_prop) fun r hr => by
      have : (0 : ℝ) ≤ r := hr
      linarith))
    (fun r hr r' hr' h => by
      have hr0 : (0 : ℝ) ≤ r := hr
      have hr0' : (0 : ℝ) ≤ r' := hr'
      have h2 : (1 - s) / (1 + r) = (1 - s) / (1 + r') := by simp only [φ] at h; linarith
      rw [div_eq_div_iff (by linarith) (by linarith)] at h2
      linarith [mul_left_cancel₀ hs1.ne' h2])
    hφ1 (fun _ r hr r' hrr => by
      have := div_le_div_of_nonneg_left hs1.le (show 0 < 1 + r by linarith)
        (show 1 + r ≤ 1 + r' by linarith)
      simp only [φ]; linarith) (fun h => by norm_num at h)
  have hlim : Tendsto (fun r => proj (pt (φ r))) atTop (𝓝 x₀) := by
    have h2 : Tendsto φ atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id))
    have h3 : x₀ = proj (pt (1 - 0)) := proj_pt_eq_iff.2 ⟨1, by norm_num⟩
    rw [h3]
    exact ((continuous_proj.comp continuous_pt).tendsto _).comp h2
  have h0 : φ 0 = s := by simp only [φ]; ring
  have he := hc.futureEnd h1 hlim x₀_notReg
  simp only [h0] at he
  refine ⟨he, fun m hm => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hc.mem_image_of_rel h1 hlim x₀_notReg le_rfl (w := m) (by
    simp only [h0]; exact hm)
  exact ⟨_, hφ1 r hr, rfl⟩

/-- **The past half-leaf of a point of the closed leaf** converges to `x₀` and stays in the leaf. -/
theorem past_pt {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : PastEnd surf 1 (proj (pt s)) x₀ ∧
    ∀ m, surf.IsoFutLeafRel 1 m (proj (pt s)) → ∃ s' ∈ Ioo (0 : ℝ) 1, m = proj (pt s') := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h1' : (-1 : ℝ) ^ 2 = 1 := neg_sq_eq_one h1
  set φ : ℝ → ℝ := fun r => s / (1 + r) with hφ
  have hφ1 : ∀ r, 0 ≤ r → φ r ∈ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨div_pos hs.1 (by linarith), (div_le_self hs.1.le (by linarith)).trans_lt hs.2⟩
  have hc := (isLeafRay (κ := 1) (φ := φ)
    (continuousOn_const.div (by fun_prop) fun r hr => by
      have : (0 : ℝ) ≤ r := hr
      linarith)
    (fun r hr r' hr' h => by
      have hr0 : (0 : ℝ) ≤ r := hr
      have hr0' : (0 : ℝ) ≤ r' := hr'
      simp only [φ] at h
      rw [div_eq_div_iff (by linarith) (by linarith)] at h
      linarith [mul_left_cancel₀ hs.1.ne' h])
    hφ1 (fun h => by norm_num at h) (fun _ r hr r' hrr =>
      div_le_div_of_nonneg_left hs.1.le (show 0 < 1 + r by linarith)
        (show 1 + r ≤ 1 + r' by linarith))).antipodal h1
  have hlim : Tendsto (fun r => proj (pt (φ r))) atTop (𝓝 x₀) := by
    have h2 : Tendsto φ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
    exact ((continuous_proj.comp continuous_pt).tendsto _).comp h2
  have h0 : φ 0 = s := by simp only [φ]; ring
  have hx : x₀ ∉ (antipodal surf).regDeSitter := by rw [regDeSitter_antipodal]; exact x₀_notReg
  have he := hc.futureEnd h1' hlim hx
  simp only [h0] at he
  refine ⟨by rw [pastEnd_eq h1]; exact he, fun m hm => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hc.mem_image_of_rel h1' hlim hx le_rfl (w := m) (by
    simp only [h0]; exact (isoFutLeafRel_antipodal_iff h1).2 hm)
  exact ⟨_, hφ1 r hr, rfl⟩

/-- The closed leaf, `x₀` included. -/
def closedLeaf : Set Ann := (fun s => proj (pt s)) '' Icc 0 1

theorem mem_closedLeaf_iff {m : Ann} :
    m ∈ closedLeaf ↔ m = x₀ ∨ ∃ s ∈ Ioo (0 : ℝ) 1, m = proj (pt s) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.1.eq_or_lt with rfl | h0
    · exact Or.inl rfl
    rcases hs.2.eq_or_lt with rfl | h1
    · exact Or.inl (proj_pt_eq_iff.2 ⟨-1, by norm_num⟩)
    · exact Or.inr ⟨s, ⟨h0, h1⟩, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩

theorem half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num

/-- The closed leaf is stable under the extended future and past `1`-leaves. -/
theorem closedLeaf_stable :
    (∀ x ∈ closedLeaf, ∀ y, ExtRel surf 1 x y → y ∈ closedLeaf) ∧
      ∀ x ∈ closedLeaf, ∀ y, ExtRel surf 1 y x → y ∈ closedLeaf := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hx₀ : x₀ ∈ sTwo surf := by rw [sTwo_surf]; rfl
  have hS : ∀ {x}, x ∈ sTwo surf → x = x₀ := fun h => by rwa [sTwo_surf] at h
  obtain ⟨H, hH⟩ := sTwo_box h1 _ hx₀
  have hreg : ∀ {x}, x ∈ closedLeaf → x ∈ surf.regDeSitter →
      ∃ s ∈ Ioo (0 : ℝ) 1, x = proj (pt s) := fun h hd =>
    (mem_closedLeaf_iff.1 h).resolve_left fun h => x₀_notReg (h ▸ hd)
  have hin : ∀ {m}, (∃ s ∈ Ioo (0 : ℝ) 1, m = proj (pt s)) → m ∈ closedLeaf := fun h =>
    mem_closedLeaf_iff.2 (Or.inr h)
  have h0 : x₀ ∈ closedLeaf := mem_closedLeaf_iff.2 (Or.inl rfl)
  have fut : ∀ {x y}, x ∈ closedLeaf → surf.IsoFutLeafRel 1 x y → y ∈ closedLeaf := by
    intro x y hx h
    obtain ⟨s, hs, rfl⟩ := hreg hx (isoLeafRel_regDeSitter h1 h.isoLeafRel).1
    exact hin ((future_pt hs).2 y h)
  have past : ∀ {x y}, x ∈ closedLeaf → surf.IsoFutLeafRel 1 y x → y ∈ closedLeaf := by
    intro x y hx h
    obtain ⟨s, hs, rfl⟩ := hreg hx (isoLeafRel_regDeSitter h1 h.isoLeafRel).2
    exact hin ((past_pt hs).2 y h)
  constructor
  · intro x hx y h
    induction h with
    | single h =>
      cases h with
      | leaf h => exact fut hx h
      | enter hs h => rw [hS hs]; exact h0
      | leave hs h =>
        rw [hS hs] at h
        obtain ⟨q, h2, h3⟩ := (hH.ends_unique h1).2 h (past_pt half_mem).1
        exact fut (past (hin ⟨_, half_mem, rfl⟩) h3) h2
    | tail _ h ih =>
      cases h with
      | leaf h => exact fut ih h
      | enter hs h => rw [hS hs]; exact h0
      | leave hs h =>
        rw [hS hs] at h
        obtain ⟨q, h2, h3⟩ := (hH.ends_unique h1).2 h (past_pt half_mem).1
        exact fut (past (hin ⟨_, half_mem, rfl⟩) h3) h2
  · intro x hx y h
    have step : ∀ {x y}, x ∈ closedLeaf → ExtStep surf (sTwo surf) 1 y x → y ∈ closedLeaf := by
      intro x y hx h
      cases h with
      | leaf h => exact past hx h
      | leave hs h => rw [hS hs]; exact h0
      | enter hs h =>
        rw [hS hs] at h
        obtain ⟨q, h2, h3⟩ := (hH.ends_unique h1).1 h (future_pt half_mem).1
        exact past (fut (hin ⟨_, half_mem, rfl⟩) h3) h2
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact step hx h
    | head h _ ih => exact step ih h

/-- **The instance for the second alternative, and the first one fails.** `surf` is a singular
HS-surface; `K`, the closed leaf through `x₀`, satisfies every hypothesis of the theorem, future and
past; `K` contains a closed extended `1`-leaf through a point of `S₂`; and `surf` has no closed causal
curve. -/
theorem second_alternative :
    IsSingularHSSurface Ann surf ∧ (T2Space Ann ∧ IsCompact closedLeaf ∧ closedLeaf.Nonempty ∧
      closedLeaf ⊆ surf.regDeSitter ∪ sTwo surf ∧
      (∀ x ∈ closedLeaf, ∀ y, ExtRel surf 1 x y → y ∈ closedLeaf) ∧
      ∀ x ∈ closedLeaf, ∀ y, ExtRel surf 1 y x → y ∈ closedLeaf) ∧
    HasClosedExtLeafIn surf 1 closedLeaf ∧ ¬ surf.HasCCC := by
  have hx₀ : x₀ ∈ sTwo surf := by rw [sTwo_surf]; rfl
  refine ⟨isSingularHSSurface_declareAt ann_sing (proj_mem_ann _), ⟨inferInstance,
    isCompact_Icc.image (continuous_proj.comp continuous_pt), ⟨x₀, mem_closedLeaf_iff.2 (Or.inl rfl)⟩,
    fun x _ => ?_, closedLeaf_stable⟩, ?_, not_hasCCC_surf⟩
  · rw [reg_surf, sTwo_surf, compl_union_self]; trivial
  · refine ⟨proj (pt (1 / 2)), mem_closedLeaf_iff.2 (Or.inr ⟨_, half_mem, rfl⟩), ?_, x₀, hx₀,
      .single (.enter hx₀ (future_pt half_mem).1), .single (.leave hx₀ (past_pt half_mem).1)⟩
    rw [reg_surf]; exact proj_pt_ne half_mem

/-- **Before `x₀` is declared singular, the closed leaf is a closed causal curve** of `Ω/⟨P⟩`: one whose
image is `closedLeaf`. -/
theorem exists_ccc_range_eq_closedLeaf :
    ∃ γ : ℝ → Ann, ann.IsClosedCausalCurve γ ∧ range γ = closedLeaf := by
  refine ⟨fun t => proj (pt t), ⟨⟨continuous_proj.comp continuous_pt, fun s => ?_⟩, fun s => ?_,
    0, 1 / 2, fun h => proj_pt_ne half_mem h.symm⟩, Subset.antisymm (range_subset_iff.2 fun t =>
      ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
        proj_pt_eq_iff.2 ⟨⌊t⌋, (Int.fract_add_floor t).symm⟩⟩) (image_subset_range _ _)⟩
  · obtain ⟨e, he, hσ⟩ := ann.exists_chart (x := proj (pt s)) (by rw [ann_sing]; exact notMem_empty _)
    obtain ⟨g, hg⟩ := ann_read he hσ
    have h2 := (((continuous_proj.comp continuous_pt).continuousAt (x := s)).eventually
      (e.open_source.mem_nhds hσ)).and (continuous_pt.continuousAt.eventually hg)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 h2
    have hin : ∀ a ∈ Ioo (s - δ) (s + δ), dist a s < δ := fun a ha => by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, ha.2]
    refine ⟨e, he, δ, hδ, fun a ha => ⟨(hb (hin a ha)).1, fun b hb' hab => ?_⟩⟩
    show DSLe (e (proj (pt a))) (e (proj (pt b)))
    rw [(hb (hin a ha)).2, (hb (hin b hb')).2, dsLe_smul_iff]
    exact (dsLe_isoCurve_iff (one_pow 2) base_mem).2 hab
  · exact (proj_pt_eq_iff.2 ⟨1, by norm_num⟩).symm

/-- Before `x₀` is declared singular, the surface has a closed causal curve. -/
theorem hasCCC_ann : ann.HasCCC :=
  exists_ccc_range_eq_closedLeaf.imp fun _ h => h.1

theorem dsHat_leaf_neg (s : ℝ) : dsHat (isoCurve (-1) base s) = mink3 s (-s) (-1) := by
  have hQ : Causal.Flat.minkQ (base : 𝕄) = 1 := by rw [minkQ_coords]; simp [base]
  have hn : ‖(base : 𝕄).2‖ = 1 := by
    simp [base, mink3, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h : (base : 𝕄) + s • isoDir (-1) (base : 𝕄) = mink3 s (-s) (-1) := by
    rw [isoDir_eq, hn, inv_one, one_smul]
    apply mink3_ext <;> simp [base, nullDir]
  rw [dsHat_isoCurve (by norm_num) base_mem, h, hQ, Real.sqrt_one, inv_one, one_smul]

/-- **The surface of the instance is not compact**: the function `t − x` is not bounded on it. -/
theorem not_compactSpace_ann : ¬ CompactSpace Ann := by
  intro hc
  have hw : Continuous wbar := continuous_coinduced_dom.2
    ((show wbar ∘ proj = Dom.w from funext wbar_proj) ▸ Dom.continuous_w)
  obtain ⟨C, hC⟩ := (isCompact_univ (X := Ann)).exists_bound_of_continuousOn hw.continuousOn
  have hm : isoCurve (-1) base (|C| + 1) ∈ dom :=
    ⟨isoCurve_mem_deSitter (by norm_num) base_mem _, Or.inr (by rw [dsHat_leaf_neg]; simp)⟩
  have h := hC (proj (Dom.mk _ hm)) trivial
  have e : (Dom.mk _ hm).w = 2 * (|C| + 1) := by
    show wN (dsHat (isoCurve (-1) base (|C| + 1))) = _
    rw [dsHat_leaf_neg]; simp only [wN, mink3_fst, mink3_snd_zero]; ring
  rw [wbar_proj, e, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  linarith [le_abs_self C, abs_nonneg C]

/-- **The surface of the instance is positive in the convention of record.** -/
theorem isPositiveGlue_surf : surf.IsPositiveGlue := by
  intro y hy
  have h : y ∈ ann.sing ∪ {x₀} := hy
  rw [ann_sing, empty_union, mem_singleton_iff] at h
  subst h
  obtain ⟨p, -, hl, -⟩ := exists_isApexLink_declareAt (A := ann) (proj_mem_ann (pt 0))
  exact ⟨_, _, _, hl, GammaLinkCircle.isPositiveGlue_regular p⟩

end Parabolic

/-! ## 8. The other instances -/

section Instances

open GX.PosposGlue GX.PosposCausal

/-- Without a point in `S` the extended relation is the leaf relation. -/
theorem extRelOn_empty {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y : M} :
    ExtRelOn A ∅ ε x y ↔ A.IsoFutLeafRel ε x y := by
  refine ⟨fun h => ?_, .of_leaf⟩
  have step : ∀ {x y}, ExtStep A ∅ ε x y → A.IsoFutLeafRel ε x y := fun h => by
    cases h with
    | leaf h => exact h
    | enter hx _ => exact absurd hx (notMem_empty _)
    | leave hx _ => exact absurd hx (notMem_empty _)
  induction h with
  | single h => exact step h
  | tail _ h ih => exact isoFutLeafRel_trans ih (step h)

/-- **The instance for the first alternative, and the second one fails**: a compact `1`-leaf of the
surgered surface at `ζ = 1`, `λ = 1` (`GX.LeafNotTrapped.compact_stable_one_instance`). There `S₂ = ∅`. -/
theorem first_alternative :
    ∃ K : Set (Sp one_pos 1), (T2Space (Sp one_pos 1) ∧ IsCompact K ∧ K.Nonempty ∧
      K ⊆ (Surf one_pos 1).regDeSitter ∪ sTwo (Surf one_pos 1) ∧
      (∀ x ∈ K, ∀ y, ExtRel (Surf one_pos 1) 1 x y → y ∈ K) ∧
      ∀ x ∈ K, ∀ y, ExtRel (Surf one_pos 1) 1 y x → y ∈ K) ∧
      (∃ γ : ℝ → Sp one_pos 1, (Surf one_pos 1).IsClosedCausalCurve γ ∧ γ 0 ∈ K) ∧
      ¬ HasClosedExtLeafIn (Surf one_pos 1) 1 K := by
  obtain ⟨K, hK, hne, hd, hf, hp, -⟩ := compact_stable_one_instance
  haveI : T2Space (Sp one_pos 1) := PosposGlue.t2Space _ _ _
  have h2 : sTwo (Surf one_pos 1) = ∅ := subset_empty_iff.1
    (sTwo_subset_sing.trans (by rw [Surf, surgered_sing]))
  have hrel : ∀ {x y}, ExtRel (Surf one_pos 1) 1 x y → (Surf one_pos 1).IsoFutLeafRel 1 x y :=
    fun h => by rw [ExtRel, h2] at h; exact extRelOn_empty.1 h
  have hc : ¬ HasClosedExtLeafIn (Surf one_pos 1) 1 K := fun ⟨y, _, _, x, hx, _⟩ => by
    rw [h2] at hx; exact hx
  have hf' : ∀ x ∈ K, ∀ y, ExtRel (Surf one_pos 1) 1 x y → y ∈ K := fun x hx y h =>
    hf x hx y (hrel h)
  exact ⟨K, ⟨inferInstance, hK, hne, hd.trans subset_union_left, hf',
    fun x hx y h => hp x hx y (hrel h)⟩, (ccc_or_closedExtLeaf_of_stable_future (one_pow 2) hK hne
      (hd.trans subset_union_left) hf').resolve_right hc, hc⟩

/-- `HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular. -/
def hsPt : SingularHSStructure (HS 2) := declareAt (ofHSSurface (HS 2)) isoBasePt

theorem base_mem_reg : isoBasePt ∈ (ofHSSurface (HS 2)).regDeSitter := by
  rw [regDeSitter_ofHSSurface_hs2]; exact isoBasePt_mem

theorem sTwo_hsPt : sTwo hsPt = {isoBasePt} := sTwo_declareAt rfl base_mem_reg

theorem hsPt_apply {e : OpenPartialHomeomorph (HS 2) (HS 2)} (he : e ∈ hsPt.atlas) (σ : HS 2) :
    e σ = σ := by
  obtain ⟨e₀, he₀, h, -⟩ := mem_atlas_declareAt he
  rw [h, mem_atlas_ofHSSurface_hs2.1 he₀]; rfl

theorem not_hasCCC_hsPt : ¬ hsPt.HasCCC :=
  hsPt.not_hasCCC_of_timeFunction (dsTime (mink3 1 0 0))
    (fun e he e' he' x _ _ => by rw [hsPt_apply he, hsPt_apply he'])
    (fun _ _ h => dsTime_mono isFutureTimelike_et h)

/-- Along a convergent half-leaf a strict time function is strictly beyond its initial value at the
limit. -/
theorem lt_of_convergesTo {M : Type*} [TopologicalSpace M] {R : M → M → Prop} {p z : M} {τ : M → ℝ}
    (h : ConvergesTo R p z) (hτ : ContinuousAt τ z) (hm : ∀ x y, R x y → τ x ≤ τ y ∧ (τ x = τ y → x = y)) :
    τ p < τ z := by
  obtain ⟨c, -, h0, hle, -, hlim⟩ := h
  have h01 := (hle 0 le_rfl 1 zero_le_one).2 zero_le_one
  have h1 : τ (c 0) < τ (c 1) := lt_of_le_of_ne (hm _ _ h01).1 fun he => by
    have h2 := (hm _ _ h01).2 he
    have := (hle 1 zero_le_one 0 le_rfl).1 (by rw [← h2] at h01 ⊢; exact h01)
    linarith
  rw [← h0]
  refine h1.trans_le (ge_of_tendsto (hτ.tendsto.comp hlim) ?_)
  filter_upwards [eventually_ge_atTop 1] with s hs
  exact (hm _ _ ((hle 1 zero_le_one s (zero_le_one.trans hs)).2 hs)).1

/-- **On `HS²` with a point declared singular, the time `dsTime (1, 0, 0)` increases along the extended
leaves**, strictly between distinct points. -/
theorem extRel_hsPt_lt {ε : ℝ} {x y : HS 2} (h : ExtRel hsPt ε x y) :
    dsTime (mink3 1 0 0) x ≤ dsTime (mink3 1 0 0) y ∧
      (dsTime (mink3 1 0 0) x = dsTime (mink3 1 0 0) y → x = y) := by
  set τ := dsTime (mink3 1 0 0) with hτ
  have arc : ∀ {x y}, hsPt.IsoFutArc ε x y → τ x ≤ τ y ∧ (τ x = τ y → x = y) := by
    rintro x y ⟨e, he, hd, c, a, b, hab, -, rfl, rfl, hl, hle⟩
    have := hle a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
    rw [hsPt_apply he, hsPt_apply he] at this
    exact dsTime_mono isFutureTimelike_et this
  have tr : ∀ {x y z}, (τ x ≤ τ y ∧ (τ x = τ y → x = y)) → (τ y ≤ τ z ∧ (τ y = τ z → y = z)) →
      τ x ≤ τ z ∧ (τ x = τ z → x = z) := fun h h' =>
    ⟨h.1.trans h'.1, fun he => (h.2 (le_antisymm h.1 (he ▸ h'.1))).trans
      (h'.2 (le_antisymm h'.1 (he ▸ h.1)))⟩
  have leaf : ∀ {x y}, hsPt.IsoFutLeafRel ε x y → τ x ≤ τ y ∧ (τ x = τ y → x = y) := by
    intro x y h
    induction h with
    | single h => exact arc h
    | tail _ h ih => exact tr ih (arc h)
  have hc : ∀ x ∈ sTwo hsPt, ContinuousAt τ x := fun x hx => by
    rw [sTwo_hsPt, mem_singleton_iff] at hx
    subst hx
    exact ((show Continuous fun v : 𝕄 => -Causal.Flat.minkB v (mink3 1 0 0) by
      simp only [minkB_coords]; fun_prop).continuousAt).comp (continuousAt_dsHat isoBasePt_mem)
  have step : ∀ {x y}, ExtStep hsPt (sTwo hsPt) ε x y → τ x ≤ τ y ∧ (τ x = τ y → x = y) := by
    intro x y h
    cases h with
    | leaf h => exact leaf h
    | enter hx h =>
      have := lt_of_convergesTo h (hc _ hx) fun _ _ h => leaf h
      exact ⟨this.le, fun h => absurd h this.ne⟩
    | leave hx h =>
      have := lt_of_convergesTo (τ := fun x => -τ x) h (hc _ hx).neg fun a b h =>
        ⟨neg_le_neg (leaf h).1, fun h' => ((leaf h).2 (neg_injective h').symm).symm⟩
      have h2 := neg_lt_neg_iff.1 this
      exact ⟨h2.le, fun h => absurd h h2.ne⟩
  induction h with
  | single h => exact step h
  | tail _ h ih => exact tr ih (step h)

/-- **The hypotheses of `closure_extHalfLeaf_meets` hold with `S₂ ≠ ∅`**: `HS²` with the point
`q = [(0, 1, 0)]` declared singular, the de Sitter region `T ∋ q`, both `ε`. A regular point `p ∈ T` has a
future half-leaf that ends at `q`, so that the extended half-leaf of `p` does pass through `S₂`; and the
conclusion. -/
theorem closure_extHalfLeaf_meets_instance {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsSingularHSSurface (HS 2) hsPt ∧ sTwo hsPt = {isoBasePt} ∧ ∃ T ∈ hsPt.dsRegions, isoBasePt ∈ T ∧
      (¬ ∃ γ : ℝ → HS 2, hsPt.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ ¬ HasClosedExtLeafIn hsPt ε T ∧
      ∃ p ∈ T, p ∈ hsPt.regDeSitter ∧ FutureEnd hsPt ε p isoBasePt ∧
        (closure {w | ExtRel hsPt ε p w} ∩ (hsPt.photonPart ∪ hsPt.sing \ sTwo hsPt)).Nonempty ∧
        (closure {w | ExtRel hsPt ε w p} ∩ (hsPt.photonPart ∪ hsPt.sing \ sTwo hsPt)).Nonempty := by
  haveI : LocallyConnectedSpace (HS 2) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (HS 2)
  have hq : isoBasePt ∈ sTwo hsPt := by rw [sTwo_hsPt]; rfl
  have hqd := sTwo_subset_dsPart hq
  obtain ⟨H, hH⟩ := sTwo_box hε _ hq
  obtain ⟨⟨p, hp, h1, h2⟩, -⟩ := hH.exists_axis
  have hpq := hH.futureEnd hε hp h1 h2
  have hpd := mem_reg_of_futureEnd hε hpq
  have hT : connectedComponentIn hsPt.dsPart isoBasePt ∈ hsPt.dsRegions := ⟨_, hqd, rfl⟩
  have hc : ¬ ∃ γ : ℝ → HS 2, hsPt.IsClosedCausalCurve γ ∧
      range γ ⊆ connectedComponentIn hsPt.dsPart isoBasePt := fun ⟨γ, h, _⟩ => not_hasCCC_hsPt ⟨γ, h⟩
  have hx : ¬ HasClosedExtLeafIn hsPt ε (connectedComponentIn hsPt.dsPart isoBasePt) := by
    rintro ⟨y, -, hy, x, hx, h1, h2⟩
    have e1 := extRel_hsPt_lt h1
    have := e1.2 (le_antisymm e1.1 (extRel_hsPt_lt h2).1)
    exact ((hsPt.mem_regDeSitter_iff).1 hy).1 (this ▸ sTwo_subset_sing hx)
  have hpT : p ∈ connectedComponentIn hsPt.dsPart isoBasePt := by
    rw [← connectedComponentIn_eq_of_extRel hε (.single (.enter hq hpq))]
    exact mem_connectedComponentIn (Or.inl hpd)
  exact ⟨isSingularHSSurface_declareAt rfl base_mem_reg, sTwo_hsPt, _, hT,
    mem_connectedComponentIn hqd, hc, hx, p, hpT, hpd, hpq,
    closure_extHalfLeaf_meets hε hT hc hx hpT hpd⟩

end Instances

end LeafExtended

end GX
