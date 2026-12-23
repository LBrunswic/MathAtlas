import GX.BBS.HSTachyonPassage
import GX.BBS.HSLeafEndsGeneral

/-!
# The transport of the `ε`-leaves along a leaf continued through several space-like points of degree `2`: two elements of `SO₀(1,2)`, and the factors multiply

Research target `T-bbs-cycle-return` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 4), for BBS § 5.2,
`papers/bbs/legacy/labeled/colI_v1.tex` l.2027–2028, l.2044 and l.2142–2145. **No label is marked**: this is not a statement of the paper
(SCOPE (a)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> There is a natural identification between $L_{1}$ and $L'_{1}$, and since all light-like singularities and tachyons in
> $T \cup C$ are positive, \textit{the deviation of $f$ with respect to $f'$ is in the past direction,} (l.2142–2143)

## The situation

`A` is a singular HS-structure on a space `M`, `ε = ±1`, `x →⁺ y` is `A.IsoFutLeafRel ε x y`, `S₂` is `GX.LeafExtended.sTwo A` (the points with a
link at a point of `dS²`, of degree `2`), `y ⇝ y′` is `GX.LeafExtended.ExtRel A ε y y′`, `isoField ε (e q)` the future null direction of the
`ε`-leaf of `q` read in a chart `e`. `GX.TachyonPassage.tachyon_passage` treats the leaves beside one point of `S₂`. Here a leaf goes from `y` to `y′`
through several points of `S₂`; `y = y′` is allowed (a closed leaf).

**The two elements belong to a chain, not to the pair `(y, y′)`.** On a closed leaf one can go round once or twice, and the points met are not
the same with multiplicity (`closed_leaf_instance`). So a chain carries the list `l` of the points of `S₂` it passes through, in order:
`Chain A ε y l y′`.

## Main declarations

* **Chains.** `Chain A ε y l y′`: composites of leaf steps `y →⁺ y′` (`l = []`) and of passages through `x ∈ S₂`, with `FutureEnd A ε y x` and `PastEnd A ε y′ x`
  (`l = [x]`). For `ε = ±1`: its ends are regular de Sitter points (`Chain.mem_reg`); two regular de Sitter points with `y ⇝ y′` are joined by a
  chain (`exists_chain`), and if `y ⇝ x ⇝ y′`, `x ∈ S₂`, by one with `x ∈ l` (`exists_chain_through`). For any chain `y ⇝ y′` (`Chain.extRel`), every `x ∈ l` is in `S₂` with
  `y ⇝ x ⇝ y′` (`Chain.mem`), and `l` is in the order of `⇝` (`Chain.pairwise`). If `M` is locally connected and `y` is in a de Sitter region `T`, the points of `l`
  are in `T` (`Chain.mem_region`, `ε = ±1`).
* **How many chains.** `M` Hausdorff, `ε = ±1`. `Chain.mem_or_after`: if `x ∈ S₂` and `y ⇝ x`, then `x ∈ l` or `y′ ⇝ x`. `Chain.mem_iff`, `Chain.unique`: if `x ⇝ x` for no `x ∈ S₂` with
  `y ⇝ x ⇝ y′`, then `l` consists of the `x ∈ S₂` with `y ⇝ x ⇝ y′`, has no repetition, and is the same for all chains from `y` to `y′`.
* **The theorem** `cycle_return`. `ε = ±1`, `y`, `y′` regular de Sitter points, `y ⇝ y′`, `e`, `e′` charts of `A` at `y`, `y′`. There is a chain from `y` to `y′`, one through each
  `x ∈ S₂` with `y ⇝ x ⇝ y′`; and for each chain, with list `l`, there are `G₋, G₊ ∈ SO₀(1,2)` (`Gm`, `Gp`) and `c > 0` with:
  - `G₋` and `G₊` send `isoField ε (e y)` to `isoField ε (e′ y′)`;
  - for all neighbourhoods `U` of `y`, `V` of `y′` inside the sources of the charts, and `q` near `y`: if `q` is in the past of the leaf of `y` inside `U`
    (`GX.TachyonPassage.PastSide`), there is `q′ ∈ V`, `q →⁺ q′`, in the past of the leaf of `y′` inside `V`, with `isoField ε (e′ q′) = G₋ • isoField ε (e q)`; the same with
    « future » and `G₊`;
  - `G₋⁻¹ G₊` multiplies the null vector `isoField ε (e y)` by `c`;
  - if every `x ∈ l` is positive of record (`IsPositiveGlueAt`), `c ≥ 1`, and `c > 1` if some `x ∈ l` has a link of non-trivial holonomy (`HasHolonomyAt`);
  - if every `x ∈ l` is positive in the literal convention (`IsPositiveAt`), `c ≤ 1`, and `c < 1` if some `x ∈ l` has a link of non-trivial holonomy;
  - if no `x ∈ l` has one, `c = 1` and `G₋ = G₊`.
* **The product.** `exists_transport`: the same in the form `GX.TachyonPassage.PassBy`, with one factor for each point met: `c` is the product of a list `cs`, `PassFactor A x c_x` for
  each `x` of `l`. `PassFactor A x c`: `c > 0`; `c = 1` if `x` has no link of non-trivial holonomy; if it has one, `c > 1` for `x` positive of record and `c < 1` if not. `factor_mul`: the
  factors of two successive passages multiply. `one_le_prod`, `prod_le_one`, `prod_eq_one`: the signs of the product. `isPositiveAt_iff_not`: at a point of `S₂` with a link of non-trivial holonomy the
  two conventions are opposite.
* **A closed chain** `closed_chain_return` (for T-bbs-tachyon-cycle-positive). `y = y′`, one chart `e` at `y`, `ε = ±1`. Then `G₋`, `G₊` multiply the vector `isoField ε (e y)` by `m > 0`, `p > 0`, with
  `m ≤ p` if all the points met are positive of record, `m < p` if moreover one has non-trivial holonomy; `p ≤ m`, `p < m` for the literal convention; `m = p` and `G₋ = G₊` if none has.
* **Instances.** `tachyon_instance`: at every `p ∈ dS²`, a suspension with a chain through one apex, positive of record with non-trivial holonomy, and one where it is
  positive in the literal convention with non-trivial holonomy, for all developing data and both `ε`. `closed_leaf_instance`: the closed `1`-leaf of
  `GX.LeafExtended.Parabolic.surf` through its point `x₀`: chains from `y` to `y` with lists `[x₀]` and `[x₀, x₀]`, one `G` for the two sides, and every `G` that satisfies `PassBy` from `y` to `y` on
  one side fixes the null vector: both factors `m`, `p` are `1` (`parabolic_factor`).

## Proof

`ExtRel` is unfolded from `y`: a point of `S₂` is entered from a regular point and left to a regular point, so the steps group in passages. On a leaf step
`exists_passBy_leaf` gives one element for the two sides; at a point of `S₂`, `exists_passBy` gives two; `PassBy.trans` composes them, side by side. With `N` the null vector at `y`, `N′` that at the next
point, `G₋ N = a N′`, `a > 0`, and `(G₋′ G₋)⁻¹ (G₊′ G₊) = G₋⁻¹ (G₋′⁻¹ G₊′) G₋ · G₋⁻¹ G₊`: so `N` is multiplied by the product. For the uniqueness of the list, the first point of `S₂` after a regular
point is unique (`GX.LeafEndsGeneral.head_or`), and one leaf leaves each point of `S₂` (`leave_total`).

*The closed leaf.* `surf` is `Ω/⟨P⟩`, `P` parabolic, with one point declared singular. Along a leaf of `surf` the label of a lift to `Ω` is constant (`lift_label`), so for `q` near `y` on one side
`G` sends the label of `q` to its image by `Pⁿ`, `n ∈ ℤ` depending on `q` (read in the chart). There are uncountably many `q`: two of different labels have the same `n`. Then `G` and `Pⁿ` agree at three null directions, one of which
is that of the leaf, whose vector `Pⁿ` fixes; so does `G` (`eq_self_of_three`).

## Hypothesis checklist

| roadmap (T-bbs-cycle-return) / l.2022–2044, l.2142–2145 | here |
|---|---|
| `A : SingularHSStructure M`, `ε = ±1` | ✓ |
| `M` Hausdorff | ⚠ weakened: not used in `cycle_return`, `exists_transport`, `closed_chain_return`; used for the uniqueness of the list |
| `y`, `y′` regular with `y ⇝ y′`, `e`, `e′` charts at `y`, `y′` | ✓; `y = y′` allowed |
| `G₋`, `G₊` before `V` and `q`; both send `isoField ε (e y)` to `isoField ε (e′ y′)` | ✓; they come after the chain |
| for every `V ∈ 𝓝 y′`, `q` near `y` strictly on the past, resp. future, side along the `(−ε)`-arcs; `q →⁺ q′ ∈ V`, same side, `G₋`, resp. `G₊` | ✓ for `U`, `V` inside the sources of the charts (no loss) |
| every point of `S₂` on the chain satisfies `IsPositiveGlueAt`: factor `≥ 1` | ✓ asked of the points of `l` only |
| factor `> 1` if `y ⇝ x ⇝ y′` for the chain used and `x` has a link of non-trivial holonomy | ✓ `x ∈ l`; such a chain exists for each `x` |
| the opposite sign (dispatch) | ✓ `IsPositiveAt` |
| instance: one tachyon | ✓ `tachyon_instance` |
| instance: the closed leaf of `Parabolic.surf`, « both factors are 1 » | ✓ `closed_leaf_instance` |
| `Σ` closed, connected, causal, positive (l.2022–2027) | ⚠ weakened: only the signs of the points met; the degree `2` is in the definition of `S₂` |

## SCOPE (disclosed)

* **(a) Not a statement of the paper.** l.2134–2145 compares the return map `f` of a leaf `L₁` of `ℱ₁` along the leaves of `ℱ₂` with that of a regularised region. Here there is
  no regularisation, and no return map is defined; the past and the future side of one leaf are compared. That a factor `c > 1` is a deviation to the past is argued in `GX.BBS.HSTachyonPassage`, SCOPE (a), not stated in Lean.
* **(b) `G₋`, `G₊` are not unique, and `q′` is one point.** They are asserted to exist for each chain. It is not stated that `q′` is reached from `q` by following
  the chain: for `y = y′` the statement does not say how many times one goes round, and if no point met has non-trivial holonomy `G₋ = G₊ = 1`, `q′ = q` satisfies it too (by hand). `c ≠ 1` excludes this.
* **(c) What is not here, and is in `GX.BBS.HSTachyonCycle`:** the order of the labels along the `(−ε)`-arc through `y`, and that a return strictly earlier on this arc gives a closed causal curve (for a
  chain from `y` to `y`, `q′` may be `q`, see (b), and this gives none). For this it is convenient to end the chain at a point a little before `y` on its leaf, with `exists_transport`, and not at `y`.
* **(d) Signs (OQ-179).** Both conventions are in the statement, side by side. If points of both signs are met the product may be `1`, `> 1` or `< 1`, and nothing is stated but the product.
* **(e) The factors.** `PassFactor A x` is a set of numbers: that the factor depends only on `x` is not stated. Nor is the position on the leaf: `GX.TachyonPassage.exists_passBy` gives, for one point of `S₂`, a point `σ` of
  the leaf strictly after `e y` with `G₋ σ = G₊ σ` strictly before `e′ y′`; nothing of this is stated here for a chain. For a chain all of whose points are positive of record, the position of `G₊` against `G₋` on the leaf, before `e y` and from `e′ y′` on, is `GX.TurnTachyon.exists_transport_spreads`.
* **(f) `S₂` contains regular points declared singular** (type `.trivialHolonomy 2`), not singularities in the sense of l.893–915; they are met with factor `1`. The signs and the types do not depend on the link
  (`GX.SingularHSStructure.IsApexLink.linkType_eq`, `…isPositiveGlue`, `…isPositive`).
* **(g) What the instances do not show.** No surface is given here with a chain through two points of non-trivial holonomy, nor with a closed chain through one: the strict inequalities `m < p`, `p < m` of
  `closed_chain_return` have no instance here. On a Hausdorff space, if no closed causal curve starts in some neighbourhood of `y`, the first
  does not occur, nor does the chain, when every `x ∈ S₂` with `y ⇝ x ⇝ y` and non-trivial holonomy is positive of record and there is one: `GX.TachyonCycle.trivialHolonomy_of_cycle`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSTachyonPassage` and `GX.BBS.HSLeafEndsGeneral`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.SingularHSStructure GX.ApexFlowBox
  GX.LeafExtended GX.TachyonPassage

namespace GX

namespace CycleReturn

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Chains with the list of their points of `S₂` -/

section Chains

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y y' z : M}
  {l l' : List M}

/-- **A chain from `y` to `y′` that passes through the points of the list `l`**, in this order: a piece of a
future `ε`-leaf of the regular de Sitter part (`l = []`); from `y` to `y′` through `x ∈ S₂`, when the future
half-leaf of `y` and the past one of `y′` converge to `x` (`l = [x]`); and the composites. -/
inductive Chain (A : SingularHSStructure M) (ε : ℝ) : M → List M → M → Prop
  | leaf {y y' : M} (h : A.IsoFutLeafRel ε y y') : Chain A ε y [] y'
  | pass {y x y' : M} (hx : x ∈ sTwo A) (h : FutureEnd A ε y x) (h' : PastEnd A ε y' x) : Chain A ε y [x] y'
  | trans {y z y' : M} {l l' : List M} (h : Chain A ε y l z) (h' : Chain A ε z l' y') :
      Chain A ε y (l ++ l') y'

/-- A point of `S₂` is singular, hence not regular. -/
theorem notReg_of_mem_sTwo (hx : x ∈ sTwo A) : x ∉ A.regDeSitter := fun h =>
  (A.mem_regDeSitter_iff.1 h).1 (sTwo_subset_sing hx)

/-- The two ends of a chain are regular de Sitter points. -/
theorem Chain.mem_reg (hε : ε ^ 2 = 1) (h : Chain A ε y l y') : y ∈ A.regDeSitter ∧ y' ∈ A.regDeSitter := by
  induction h with
  | leaf h => exact isoLeafRel_regDeSitter hε h.isoLeafRel
  | pass _ h h' => exact ⟨mem_reg_of_futureEnd hε h, mem_reg_of_pastEnd hε h'⟩
  | trans _ _ ih ih' => exact ⟨ih.1, ih'.2⟩

/-- A chain gives the extended leaf relation. -/
theorem Chain.extRel (h : Chain A ε y l y') : ExtRel A ε y y' := by
  induction h with
  | leaf h => exact .of_leaf h
  | pass hx h h' => exact .trans (.single (.enter hx h)) (.single (.leave hx h'))
  | trans _ _ ih ih' => exact ExtRelOn.trans ih ih'

/-- **The points of the list** are points of `S₂` between the two ends: `y ⇝ x ⇝ y′`. -/
theorem Chain.mem (h : Chain A ε y l y') (hx : x ∈ l) : x ∈ sTwo A ∧ ExtRel A ε y x ∧ ExtRel A ε x y' := by
  induction h with
  | leaf h => exact absurd hx List.not_mem_nil
  | pass hz h h' =>
    obtain rfl := List.mem_singleton.1 hx
    exact ⟨hz, .single (.enter hz h), .single (.leave hz h')⟩
  | trans h h' ih ih' =>
    rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(ih hx).1, (ih hx).2.1, ExtRelOn.trans (ih hx).2.2 h'.extRel⟩
    · exact ⟨(ih' hx).1, ExtRelOn.trans h.extRel (ih' hx).2.1, (ih' hx).2.2⟩

/-- The list is in the order of the leaf. -/
theorem Chain.pairwise (h : Chain A ε y l y') : l.Pairwise (ExtRel A ε) := by
  induction h with
  | leaf h => exact List.Pairwise.nil
  | pass _ _ _ => exact List.pairwise_singleton _ _
  | trans h h' ih ih' =>
    exact List.pairwise_append.2 ⟨ih, ih', fun a ha b hb => ExtRelOn.trans (h.mem ha).2.2 (h'.mem hb).2.1⟩

/-- **From the relation to chains.** From a regular `y`, `y ⇝ v` gives a chain from `y` to `v` if `v` is
regular, and if `v ∈ S₂` a chain from `y` to some `z` whose future half-leaf converges to `v`. -/
theorem exists_chain_aux (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) {v : M} (h : ExtRel A ε y v) :
    (v ∈ A.regDeSitter → ∃ l, Chain A ε y l v) ∧
      (v ∈ sTwo A → ∃ z l, Chain A ε y l z ∧ FutureEnd A ε z v) := by
  induction h with
  | single h =>
    cases h with
    | leaf h =>
      exact ⟨fun _ => ⟨_, .leaf h⟩, fun hs =>
        absurd (isoLeafRel_regDeSitter hε h.isoLeafRel).2 (notReg_of_mem_sTwo hs)⟩
    | enter hx h =>
      exact ⟨fun hr => absurd hr (notReg_of_mem_sTwo hx), fun _ => ⟨y, _, .leaf (isoFutLeafRel_refl hy), h⟩⟩
    | leave hx h => exact absurd hy (notReg_of_mem_sTwo hx)
  | tail _ h ih =>
    cases h with
    | leaf h =>
      obtain ⟨h1, h2⟩ := isoLeafRel_regDeSitter hε h.isoLeafRel
      obtain ⟨l, hl⟩ := ih.1 h1
      exact ⟨fun _ => ⟨_, hl.trans (.leaf h)⟩, fun hs => absurd h2 (notReg_of_mem_sTwo hs)⟩
    | enter hx h =>
      obtain ⟨l, hl⟩ := ih.1 (mem_reg_of_futureEnd hε h)
      exact ⟨fun hr => absurd hr (notReg_of_mem_sTwo hx), fun _ => ⟨_, l, hl, h⟩⟩
    | leave hx h =>
      obtain ⟨z, l, hl, hz⟩ := ih.2 hx
      exact ⟨fun _ => ⟨_, hl.trans (.pass hx hz h)⟩, fun hs =>
        absurd (mem_reg_of_pastEnd hε h) (notReg_of_mem_sTwo hs)⟩

/-- **Two regular points with `y ⇝ y′` are joined by a chain.** -/
theorem exists_chain (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (hy' : y' ∈ A.regDeSitter)
    (h : ExtRel A ε y y') : ∃ l, Chain A ε y l y' := (exists_chain_aux hε hy h).1 hy'

/-- **If `y ⇝ x ⇝ y′`, `x ∈ S₂`, some chain from `y` to `y′` passes through `x`.** -/
theorem exists_chain_through (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (hy' : y' ∈ A.regDeSitter)
    (hx : x ∈ sTwo A) (h : ExtRel A ε y x) (h' : ExtRel A ε x y') : ∃ l, x ∈ l ∧ Chain A ε y l y' := by
  obtain ⟨z, l, hl, hz⟩ := (exists_chain_aux hε hy h).2 hx
  obtain ⟨d, hd, h1, h2⟩ := LeafEndsGeneral.head_of_mem (sTwo_box hε) h' hx hε
  have hl' : ∃ l', Chain A ε d l' y' := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h2
    · exact ⟨_, .leaf (isoFutLeafRel_refl hd)⟩
    · exact exists_chain hε hd hy' h2
  obtain ⟨l', hl'⟩ := hl'
  exact ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self x)),
    (hl.trans (.pass hx hz h1)).trans hl'⟩

/-- **A point of `S₂` after `y` is on the chain or after its end** (`M` Hausdorff). -/
theorem Chain.mem_or_after [T2Space M] (hε : ε ^ 2 = 1) (h : Chain A ε y l y') (hx : x ∈ sTwo A)
    (h1 : ExtRel A ε y x) : x ∈ l ∨ ExtRel A ε y' x := by
  have hbox := sTwo_box (A := A) hε
  induction h with
  | leaf h =>
    right
    rcases LeafEndsGeneral.head_or hε hbox h1 (isoLeafRel_regDeSitter hε h.isoLeafRel).1 with h2 | ⟨x', hx', h2, h3⟩
    · exact absurd (isoLeafRel_regDeSitter hε h2.isoLeafRel).2 (notReg_of_mem_sTwo hx)
    · exact LeafEndsGeneral.of_trans_refl (.single (.enter hx' (RegionAnnulus.futureEnd_of_later h2 h))) h3
  | pass hz h h' =>
    rcases LeafEndsGeneral.head_or hε hbox h1 (mem_reg_of_futureEnd hε h) with h2 | ⟨x', hx', h2, h3⟩
    · exact absurd (isoLeafRel_regDeSitter hε h2.isoLeafRel).2 (notReg_of_mem_sTwo hx)
    · obtain rfl := h2.unique h
      rcases Relation.reflTransGen_iff_eq_or_transGen.1 h3 with rfl | h3
      · exact Or.inl (List.mem_singleton_self _)
      right
      obtain ⟨d, hd, h4, h5⟩ := LeafEndsGeneral.head_of_mem hbox h3 hz hε
      rcases LeafEndsGeneral.leave_total hε hbox hz h' h4 with h6 | h6
      · exact LeafEndsGeneral.of_trans_refl (.of_leaf h6) h5
      · have h7 : ExtRel A ε d x := (Relation.reflTransGen_iff_eq_or_transGen.1 h5).resolve_left
          fun he => notReg_of_mem_sTwo hx (he ▸ hd)
        rcases LeafEndsGeneral.head_or hε hbox h7 hd with h2 | ⟨x', hx', h2, h3⟩
        · exact absurd (isoLeafRel_regDeSitter hε h2.isoLeafRel).2 (notReg_of_mem_sTwo hx)
        · exact LeafEndsGeneral.of_trans_refl
            (.single (.enter hx' (RegionAnnulus.futureEnd_of_later h2 h6))) h3
  | trans _ _ ih ih' =>
    rcases ih h1 with h2 | h2
    · exact Or.inl (List.mem_append_left _ h2)
    · exact (ih' h2).imp_left (List.mem_append_right _)

/-- **The points met by a chain, when no extended leaf closes up between its ends** (`M` Hausdorff): if `x ⇝ x`
for no `x ∈ S₂` with `y ⇝ x ⇝ y′`, the chain meets exactly the points `x ∈ S₂` with `y ⇝ x ⇝ y′`. -/
theorem Chain.mem_iff [T2Space M] (hε : ε ^ 2 = 1) (h : Chain A ε y l y')
    (hno : ∀ x ∈ sTwo A, ExtRel A ε y x → ExtRel A ε x y' → ¬ ExtRel A ε x x) :
    x ∈ l ↔ x ∈ sTwo A ∧ ExtRel A ε y x ∧ ExtRel A ε x y' :=
  ⟨fun hx => h.mem hx, fun ⟨hx, h1, h2⟩ => (h.mem_or_after hε hx h1).resolve_right fun h3 =>
    hno x hx h1 h2 (ExtRelOn.trans h2 h3)⟩

/-- **Then the list is unique**, order included, and has no repetition. -/
theorem Chain.unique [T2Space M] (hε : ε ^ 2 = 1) (h : Chain A ε y l y') (h' : Chain A ε y l' y')
    (hno : ∀ x ∈ sTwo A, ExtRel A ε y x → ExtRel A ε x y' → ¬ ExtRel A ε x x) : l = l' ∧ l.Nodup := by
  have nd : ∀ {l}, Chain A ε y l y' → l.Nodup := fun {l} h => by
    refine h.pairwise.imp_of_mem fun {a b} ha _ hab he => ?_
    subst he
    exact hno a (h.mem ha).1 (h.mem ha).2.1 (h.mem ha).2.2 hab
  refine ⟨List.Perm.eq_of_pairwise (le := ExtRel A ε) (fun a b ha _ hab hba => ?_) h.pairwise h'.pairwise
    ((List.perm_ext_iff_of_nodup (nd h) (nd h')).2 fun x => by rw [h.mem_iff hε hno, h'.mem_iff hε hno]), nd h⟩
  exact absurd (ExtRelOn.trans hab hba) (hno a (h.mem ha).1 (h.mem ha).2.1 (h.mem ha).2.2)

end Chains

/-! ## 2. The factor of a point, and the product -/

section Factor

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y y' : M} {l : List M}

/-- **`x` has a link (at `p̄`) of non-trivial holonomy**: of type different from `.trivialHolonomy 2`. -/
def HasHolonomyAt (A : SingularHSStructure M) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.linkType ≠ .trivialHolonomy 2

/-- **The factors allowed at a point `x ∈ S₂`** by its sign and its holonomy, whatever the link: `c = 1` for trivial
holonomy; otherwise `c > 1` if `x` is positive of record, `c < 1` if it is not. -/
def PassFactor (A : SingularHSStructure M) (x : M) (c : ℝ) : Prop :=
  0 < c ∧ (¬ HasHolonomyAt A x → c = 1) ∧ (HasHolonomyAt A x → A.IsPositiveGlueAt x → 1 < c) ∧
    (HasHolonomyAt A x → ¬ A.IsPositiveGlueAt x → c < 1)

/-- At a point of `S₂` of non-trivial holonomy, the two conventions of sign are opposite. -/
theorem isPositiveAt_iff_not (hx : x ∈ sTwo A) (hh : HasHolonomyAt A x) :
    A.IsPositiveAt x ↔ ¬ A.IsPositiveGlueAt x := by
  obtain ⟨L, _, C, hC, hp, hd⟩ := hx
  obtain ⟨L', _, C', hC', ht⟩ := hh
  rw [hC.linkType_eq hC'] at ht
  have e1 : A.IsPositiveAt x ↔ C.IsPositive :=
    ⟨fun ⟨_, _, _, h, h'⟩ => h.isPositive hC h', fun h => ⟨L, inferInstance, C, hC, h⟩⟩
  have e2 : A.IsPositiveGlueAt x ↔ C.IsPositiveGlue :=
    ⟨fun ⟨_, _, _, h, h'⟩ => h.isPositiveGlue hC h', fun h => ⟨L, inferInstance, C, hC, h⟩⟩
  have key : ∀ b, C.HasType (.spacelike b 2) → (C.IsPositiveGlue ↔ ¬ C.IsPositive) := by
    rintro (_ | _) ⟨θ, hθ, E, D, f, hl, -, hk, g, hfix, hh, hfg, -⟩ <;>
    exact GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_deSitter hp hθ hl hk hfix hh hfg
  rw [e1, e2]
  rcases degree_two_types.1 ⟨hp, hd⟩ with h | h | h
  · rw [key _ h, not_not]
  · rw [key _ h, not_not]
  · exact absurd (GammaLinkCircle.hasType_iff.1 h.2) ht

/-- **The factors of successive passages multiply.** `Gm` carries the null direction `n` to `n′`; if `Gm⁻¹ Gp`
multiplies the vector `n` by `c` and `Gm′⁻¹ Gp′` the vector `n′` by `c′`, then `(Gm′ Gm)⁻¹ (Gp′ Gp)` multiplies `n`
by `c c′`. -/
theorem factor_mul {n n' : HS 2} {Gm Gp Gm' Gp' : Causal.Flat.lorentz 2} {c c' : ℝ} (hm : Gm • n = n')
    (h : ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄) = c • (n : 𝕄))
    (h' : ((Gm'⁻¹ * Gp' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n' : 𝕄) = c' • (n' : 𝕄)) :
    (((Gm' * Gm)⁻¹ * (Gp' * Gp) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄) = (c * c') • (n : 𝕄) := by
  obtain ⟨a, ha, h1⟩ := HS.exists_coe_smul Gm n
  rw [hm] at h1
  have e : (Gm' * Gm)⁻¹ * (Gp' * Gp) = Gm⁻¹ * (Gm'⁻¹ * Gp') * Gm * (Gm⁻¹ * Gp) := by group
  have i : ((Gm⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄)) = n :=
    LinearEquiv.symm_apply_apply (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) _
  have k : (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄) = a⁻¹ • (n' : 𝕄) := by rw [h1, inv_smul_smul₀ ha.ne']
  rw [e]
  show ((Gm⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (((Gm'⁻¹ * Gp' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
    ((Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄)))) = _
  rw [h, map_smul, map_smul, map_smul, k, map_smul, h', smul_comm a⁻¹ c', ← k, map_smul, i, smul_smul]

/-- One passage beside `x ∈ S₂`, with a factor allowed at `x`. -/
theorem exists_passBy_sTwo (hε : ε ^ 2 = 1) (hx : x ∈ sTwo A) (h : FutureEnd A ε y x) (h' : PastEnd A ε y' x)
    {e e' : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hye : y ∈ e.source) (he' : e' ∈ A.atlas)
    (hye' : y' ∈ e'.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ),
      PassBy (A.IsoFutLeafRel ε) ε 1 e y e' y' Gm ∧ PassBy (A.IsoFutLeafRel ε) ε (-1) e y e' y' Gp ∧
      PassFactor A x c ∧ ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) =
        c • ((isoField ε (e y) : HS 2) : 𝕄) ∧ (¬ HasHolonomyAt A x → Gm = Gp) := by
  obtain ⟨L, _, C, hC, hp, hd⟩ := hx
  obtain ⟨Gm, Gp, c, h1, h2, h3, h4, -, h5, h6, h7, -⟩ := exists_passBy hC hp hd hε h h' he hye he' hye'
  have ht : ¬ HasHolonomyAt A x → C.linkType = .trivialHolonomy 2 := fun hn => by
    by_contra hc; exact hn ⟨L, inferInstance, C, hC, hc⟩
  have ht' : HasHolonomyAt A x → C.linkType ≠ .trivialHolonomy 2 := fun ⟨_, _, _, h8, h9⟩ => by
    rwa [← hC.linkType_eq h8]
  exact ⟨Gm, Gp, c, h1, h2, ⟨h3, fun hn => (h5 (ht hn)).1,
    fun hh ⟨_, _, _, h8, h9⟩ => h6 (h8.isPositiveGlue hC h9) (ht' hh),
    fun _ hn => h7 fun h9 => hn ⟨L, inferInstance, C, hC, h9⟩⟩, h4, fun hn => (h5 (ht hn)).2⟩

/-- **The transport along a chain, `PassBy` form** (`ε² = 1`), with one factor for each point met, `G₋` for the side `1` (past), `G₊` for the side `−1`;
`G₋⁻¹ G₊` multiplies the null vector at `y` by the product; `G₋ = G₊` if no point met has non-trivial holonomy. -/
theorem exists_transport (hε : ε ^ 2 = 1) (h : Chain A ε y l y') {e e' : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y' ∈ e'.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (cs : List ℝ),
      PassBy (A.IsoFutLeafRel ε) ε 1 e y e' y' Gm ∧ PassBy (A.IsoFutLeafRel ε) ε (-1) e y e' y' Gp ∧
      List.Forall₂ (PassFactor A) l cs ∧
      ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) =
        cs.prod • ((isoField ε (e y) : HS 2) : 𝕄) ∧ ((∀ x ∈ l, ¬ HasHolonomyAt A x) → Gm = Gp) := by
  have htr : ∀ a b c, A.IsoFutLeafRel ε a b → A.IsoFutLeafRel ε b c → A.IsoFutLeafRel ε a c :=
    fun _ _ _ h₁ h₂ => isoFutLeafRel_trans h₁ h₂
  induction h generalizing e e' with
  | leaf h =>
    obtain ⟨G, -, hG⟩ := exists_passBy_leaf hε h he hye he' hye'
    refine ⟨G, G, [], hG 1, hG (-1), .nil, ?_, fun _ => rfl⟩
    rw [inv_mul_cancel, List.prod_nil, one_smul]; rfl
  | pass hx h h' =>
    obtain ⟨Gm, Gp, c, h1, h2, h3, h4, h5⟩ := exists_passBy_sTwo hε hx h h' he hye he' hye'
    exact ⟨Gm, Gp, [c], h1, h2, .cons h3 .nil, by rw [List.prod_singleton]; exact h4,
      fun hn => h5 (hn _ (List.mem_singleton_self _))⟩
  | trans h h' ih ih' =>
    obtain ⟨e₀, he₀, hze, -⟩ := (h.mem_reg hε).2
    obtain ⟨Gm, Gp, cs, h1, h2, h3, h4, h5⟩ := ih he hye he₀ hze
    obtain ⟨Gm', Gp', cs', h1', h2', h3', h4', h5'⟩ := ih' he₀ hze he' hye'
    refine ⟨Gm' * Gm, Gp' * Gp, cs ++ cs', h1.trans htr h1', h2.trans htr h2', List.rel_append h3 h3', ?_,
      fun hn => ?_⟩
    · rw [List.prod_append]; exact factor_mul h1.1 h4 h4'
    · rw [h5 fun x hx => hn x (List.mem_append_left _ hx), h5' fun x hx => hn x (List.mem_append_right _ hx)]

end Factor

/-! ## 3. The sign of the product -/

section Sign

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {l : List M} {cs : List ℝ}

/-- At a point positive of record the factor is `≥ 1`. -/
theorem PassFactor.one_le {x : M} {c : ℝ} (h : PassFactor A x c) (hp : A.IsPositiveGlueAt x) : 1 ≤ c := by
  by_cases hh : HasHolonomyAt A x
  · exact (h.2.2.1 hh hp).le
  · exact (h.2.1 hh).ge

/-- At a point of `S₂` positive in the literal convention the factor is `≤ 1`. -/
theorem PassFactor.le_one {x : M} {c : ℝ} (h : PassFactor A x c) (hx : x ∈ sTwo A) (hp : A.IsPositiveAt x) :
    c ≤ 1 := by
  by_cases hh : HasHolonomyAt A x
  · exact (h.2.2.2 hh ((isPositiveAt_iff_not hx hh).1 hp)).le
  · exact (h.2.1 hh).le

/-- The product of the factors is positive. -/
theorem prod_pos (h : List.Forall₂ (PassFactor A) l cs) : 0 < cs.prod := by
  induction h with
  | nil => simp
  | cons h _ ih => rw [List.prod_cons]; exact mul_pos h.1 ih

/-- **All the points met positive of record**: the product is `≥ 1`, and `> 1` if one has non-trivial holonomy. -/
theorem one_le_prod (h : List.Forall₂ (PassFactor A) l cs) (hp : ∀ x ∈ l, A.IsPositiveGlueAt x) :
    1 ≤ cs.prod ∧ ((∃ x ∈ l, HasHolonomyAt A x) → 1 < cs.prod) := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have h3 := h.one_le (hp _ List.mem_cons_self)
    rw [List.prod_cons]
    refine ⟨one_le_mul_of_one_le_of_one_le h3 h1, ?_⟩
    rintro ⟨x, hx, hh⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_lt_mul_of_lt_of_le (h.2.2.1 hh (hp _ List.mem_cons_self)) h1
    · exact one_lt_mul_of_le_of_lt h3 (h2 ⟨x, hx, hh⟩)

/-- **The opposite convention of sign** (`IsPositiveAt`): the product is `≤ 1`, and `< 1` if one point has
non-trivial holonomy. -/
theorem prod_le_one (h : List.Forall₂ (PassFactor A) l cs) (hS : ∀ x ∈ l, x ∈ sTwo A)
    (hp : ∀ x ∈ l, A.IsPositiveAt x) :
    cs.prod ≤ 1 ∧ ((∃ x ∈ l, HasHolonomyAt A x) → cs.prod < 1) := by
  induction h with
  | nil => simp
  | @cons a c l cs h h' ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => hS x (List.mem_cons_of_mem _ hx)) fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have h3 := h.le_one (hS _ List.mem_cons_self) (hp _ List.mem_cons_self)
    have h4 := prod_pos h'
    rw [List.prod_cons]
    refine ⟨by nlinarith [h.1], ?_⟩
    rintro ⟨x, hx, hh⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h.2.2.2 hh ((isPositiveAt_iff_not (hS _ List.mem_cons_self) hh).1 (hp _ List.mem_cons_self))
      nlinarith [h.1]
    · nlinarith [h.1, h2 ⟨x, hx, hh⟩]

/-- No holonomy at all: the product is `1`. -/
theorem prod_eq_one (h : List.Forall₂ (PassFactor A) l cs) (hn : ∀ x ∈ l, ¬ HasHolonomyAt A x) :
    cs.prod = 1 := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    rw [List.prod_cons, h.2.1 (hn _ List.mem_cons_self), ih fun x hx => hn x (List.mem_cons_of_mem _ hx), one_mul]

end Sign

/-! ## 4. The theorem -/

section Theorem

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y y' : M} {l : List M}

/-- **The transport along a leaf continued through points of `S₂`.** `A` is a singular HS-structure on a space `M`, `ε² = 1`, `y`, `y′`
regular de Sitter points with `y ⇝ y′`, `e`, `e′` charts of `A` at `y`, `y′`. There is a chain from `y` to `y′`; for each `x ∈ S₂` with
`y ⇝ x ⇝ y′` there is one through `x`; and for each chain, `l` the list of the points of `S₂` it passes through, there are `G₋, G₊ ∈ SO₀(1,2)` and
`c > 0` such that:
* both send the null direction `isoField ε (e y)` to `isoField ε (e′ y′)`;
* for all neighbourhoods `U` of `y` and `V` of `y′` inside the sources of the charts, every `q` near `y` in the past of the leaf of `y` along the
  `(−ε)`-arcs inside `U` has a `q′ ∈ V` on its future `ε`-half-leaf, in the past of the leaf of `y′`, with `isoField ε (e′ q′) = G₋ • isoField ε (e q)`;
  the same with « future » and `G₊`;
* `G₋⁻¹ G₊` multiplies the null vector `isoField ε (e y)` by `c`;
* if every point of `l` is positive of record, `c ≥ 1`, and `c > 1` if one has a link of non-trivial holonomy; if every point of `l` is positive in the
  literal convention, `c ≤ 1`, and `c < 1` if one has such a link; if none has one, `c = 1` and `G₋ = G₊`. -/
theorem cycle_return (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (hy' : y' ∈ A.regDeSitter) (h : ExtRel A ε y y')
    {e e' : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hye : y ∈ e.source) (he' : e' ∈ A.atlas)
    (hye' : y' ∈ e'.source) :
    (∃ l, Chain A ε y l y') ∧
    (∀ x ∈ sTwo A, ExtRel A ε y x → ExtRel A ε x y' → ∃ l, x ∈ l ∧ Chain A ε y l y') ∧
    ∀ l, Chain A ε y l y' → ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ),
      Gm • isoField ε (e y) = isoField ε (e' y') ∧ Gp • isoField ε (e y) = isoField ε (e' y') ∧
      (∀ U ∈ 𝓝 y, U ⊆ e.source → ∀ V ∈ 𝓝 y', V ⊆ e'.source → ∀ᶠ q in 𝓝 y,
        (TachyonPassage.PastSide A ε U y q → ∃ q' ∈ V, A.IsoFutLeafRel ε q q' ∧
          isoField ε (e' q') = Gm • isoField ε (e q) ∧ TachyonPassage.PastSide A ε V y' q') ∧
        (TachyonPassage.FutureSide A ε U y q → ∃ q' ∈ V, A.IsoFutLeafRel ε q q' ∧
          isoField ε (e' q') = Gp • isoField ε (e q) ∧ TachyonPassage.FutureSide A ε V y' q')) ∧
      0 < c ∧ ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) =
        c • ((isoField ε (e y) : HS 2) : 𝕄) ∧
      ((∀ x ∈ l, A.IsPositiveGlueAt x) → 1 ≤ c ∧ ((∃ x ∈ l, HasHolonomyAt A x) → 1 < c)) ∧
      ((∀ x ∈ l, A.IsPositiveAt x) → c ≤ 1 ∧ ((∃ x ∈ l, HasHolonomyAt A x) → c < 1)) ∧
      ((∀ x ∈ l, ¬ HasHolonomyAt A x) → c = 1 ∧ Gm = Gp) := by
  refine ⟨exists_chain hε hy hy' h, fun x hx h1 h2 => exists_chain_through hε hy hy' hx h1 h2, fun l hl => ?_⟩
  obtain ⟨Gm, Gp, cs, h1, h2, h3, h4, h5⟩ := exists_transport hε hl he hye he' hye'
  refine ⟨Gm, Gp, cs.prod, h1.1, h2.1, fun U hU hUe V hV hVe => ?_, prod_pos h3, h4, one_le_prod h3,
    prod_le_one h3 fun x hx => (hl.mem hx).1, fun hn => ⟨prod_eq_one h3 hn, h5 hn⟩⟩
  have h6 := eventually_side_iff hε hy' he' hye' hV hVe
  filter_upwards [eventually_side_iff hε hy he hye hU hUe, h1.2 _ (inter_mem hV h6), h2.2 _ (inter_mem hV h6)]
    with q h7 h8 h9
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q', ⟨m1, m2⟩, m3, -, m4, m5⟩ := h8 (h7.1.2 h)
    exact ⟨q', m1, m3, m4, m2.1.1 m5⟩
  · obtain ⟨q', ⟨m1, m2⟩, m3, -, m4, m5⟩ := h9 (h7.2.1.2 h)
    exact ⟨q', m1, m3, m4, m2.2.1.1 m5⟩

/-- **The return along a closed chain**, `ε² = 1`, read in one chart `e` at `y`: `G₋` and `G₊` multiply the null vector of the leaf of `y` by
`m > 0` and `p > 0`. If every point of `l` is positive of record, `m ≤ p`, and `m < p` if one has a link of non-trivial holonomy; if every point of `l` is
positive in the literal convention, `p ≤ m`, and `p < m` if one has such a link; if none has one, `m = p` and `G₋ = G₊`. -/
theorem closed_chain_return (hε : ε ^ 2 = 1) (h : Chain A ε y l y) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hye : y ∈ e.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (m p : ℝ),
      PassBy (A.IsoFutLeafRel ε) ε 1 e y e y Gm ∧ PassBy (A.IsoFutLeafRel ε) ε (-1) e y e y Gp ∧
      0 < m ∧ 0 < p ∧
      (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) = m • ((isoField ε (e y) : HS 2) : 𝕄) ∧
      (Gp : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) = p • ((isoField ε (e y) : HS 2) : 𝕄) ∧
      ((∀ x ∈ l, A.IsPositiveGlueAt x) → m ≤ p ∧ ((∃ x ∈ l, HasHolonomyAt A x) → m < p)) ∧
      ((∀ x ∈ l, A.IsPositiveAt x) → p ≤ m ∧ ((∃ x ∈ l, HasHolonomyAt A x) → p < m)) ∧
      ((∀ x ∈ l, ¬ HasHolonomyAt A x) → m = p ∧ Gm = Gp) := by
  obtain ⟨Gm, Gp, cs, h1, h2, h3, h4, h5⟩ := exists_transport hε h he hye he hye
  obtain ⟨m, hm, e1⟩ := HS.exists_coe_smul Gm (isoField ε (e y))
  rw [h1.1] at e1
  have e2 : (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) = m⁻¹ • ((isoField ε (e y) : HS 2) : 𝕄) :=
    (eq_inv_smul_iff₀ hm.ne').2 e1.symm
  have hc := prod_pos h3
  have e3 : (Gp : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) =
      (cs.prod * m⁻¹) • ((isoField ε (e y) : HS 2) : 𝕄) := by
    have h6 := congrArg (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) h4
    have h7 : (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2)) =
        (Gp : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) :=
      LinearEquiv.apply_symm_apply (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) _
    rw [h7, map_smul, e2, smul_smul] at h6
    exact h6
  have hi := inv_pos.2 hm
  refine ⟨Gm, Gp, m⁻¹, cs.prod * m⁻¹, h1, h2, hi, mul_pos hc hi, e2, e3, fun hp => ?_, fun hp => ?_,
    fun hn => ⟨by rw [prod_eq_one h3 hn, one_mul], h5 hn⟩⟩
  · obtain ⟨h6, h7⟩ := one_le_prod h3 hp
    exact ⟨le_mul_of_one_le_left hi.le h6, fun hh => lt_mul_of_one_lt_left hi (h7 hh)⟩
  · obtain ⟨h6, h7⟩ := prod_le_one h3 (fun x hx => (h.mem hx).1) hp
    exact ⟨mul_le_of_le_one_left hi.le h6, fun hh => mul_lt_of_lt_one_left hi (h7 hh)⟩

/-- **The points met by a chain are in the de Sitter region of its origin** (`M` locally connected, `ε² = 1`). -/
theorem Chain.mem_region [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (h : Chain A ε y l y') {T : Set M}
    (hT : T ∈ A.dsRegions) (hy : y ∈ T) (hx : x ∈ l) : x ∈ T ∩ sTwo A :=
  ⟨(LeafEndsGeneral.mem_region_iff hε hT (h.mem hx).2.1).1 hy, (h.mem hx).1⟩

end Theorem

/-! ## 5. Instances -/

section Instances

/-- **One tachyon.** At every `p ∈ dS²` there is a circle `C` at `p` such that, for all developing data (which exist) and both `ε`, the suspension of `C` has a chain with
list `[p̄]`, the apex `p̄` being positive of record with a link of non-trivial holonomy; and a circle `C` at `p` for which the same holds with « positive in the
literal convention ». So in both cases all the hypotheses of `cycle_return` hold, with those of its strict inequality. -/
theorem tachyon_instance {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧ Nonempty C.DevData ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        ∃ y y', Chain Δ.suspStructure ε y [C.apexNorth] y' ∧
          Δ.suspStructure.IsPositiveGlueAt C.apexNorth ∧ HasHolonomyAt Δ.suspStructure C.apexNorth) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧ Nonempty C.DevData ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
        ∃ y y', Chain Δ.suspStructure ε y [C.apexNorth] y' ∧
          Δ.suspStructure.IsPositiveAt C.apexNorth ∧ HasHolonomyAt Δ.suspStructure C.apexNorth) := by
  obtain ⟨⟨L, i, C, h1, h2, h3, -⟩, L', i', C', h1', h2', h3', -⟩ := exists_apexChart_degree_two hp
  have key : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 →
      C.pt = p → C.linkType.degree = 2 → Δ.suspStructure.IsApexLink C.apexNorth C ∧
        ∃ y y', Chain Δ.suspStructure ε y [C.apexNorth] y' := by
    intro L _ C Δ ε hε h1 h3
    haveI := C.t2Space_susp
    have hl : Δ.suspStructure.IsApexLink C.apexNorth C :=
      ⟨Δ, OpenPartialHomeomorph.refl _, mem_univ _, Δ.suspStructure.isIso_refl, rfl⟩
    obtain ⟨y, y', -, -, a1, a2, -⟩ := exists_ends hl (h1 ▸ hp) h3 hε
    exact ⟨hl, y, y', .pass ⟨L, inferInstance, C, hl, h1 ▸ hp, h3⟩ a1 a2⟩
  have hne : C.linkType ≠ .trivialHolonomy 2 := fun ht => by
    obtain ⟨Δ⟩ := C.nonempty_devData
    have hl := (key Δ 1 (one_pow 2) h1 h3).1
    haveI := C.t2Space_susp
    obtain ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6⟩ := exists_ends hl (h1 ▸ hp) h3 (one_pow 2)
    obtain ⟨_, _, c, -, -, -, -, -, b1, -, b2, -⟩ := exists_passBy hl (h1 ▸ hp) h3 (one_pow 2) a1 a2 a3 a4 a5 a6
    exact absurd (b1 ht).1 (b2 h2.not_isPositiveGlue).ne
  constructor
  · refine ⟨L', i', C', h1', C'.nonempty_devData, fun Δ ε hε => ?_⟩
    obtain ⟨hl, y, y', h⟩ := key Δ ε hε h1' h3'
    exact ⟨y, y', h, ⟨L', i', C', hl, h2'.isPositiveGlue⟩,
      ⟨L', i', C', hl, linkType_ne_of_isSpacelikeNegative h2'⟩⟩
  · refine ⟨L, i, C, h1, C.nonempty_devData, fun Δ ε hε => ?_⟩
    obtain ⟨hl, y, y', h⟩ := key Δ ε hε h1 h3
    exact ⟨y, y', h, ⟨L, i, C, hl, h2.isPositive⟩, ⟨L, i, C, hl, hne⟩⟩

end Instances

/-! ## 6. The closed extended leaf of `Parabolic.surf` -/

section Parabolic

open Parabolic

/-- Two distinct points of one `(−ε)`-line of `dS²` have distinct `ε`-labels: `B ≠ 0` for their null vectors. -/
theorem isoCurve_label_ne {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {t t' : ℝ}
    (hne : t ≠ t') : Causal.Flat.minkB ((isoField ε (isoCurve (-ε) σ t) : HS 2) : 𝕄)
      ((isoField ε (isoCurve (-ε) σ t') : HS 2) : 𝕄) ≠ 0 := by
  have hε' := neg_sq_eq_one hε
  have h1 := isoCurve_mem_deSitter hε' hσ t
  have h2 := isoCurve_mem_deSitter hε' hσ t'
  set τ := isoCurve (-ε) σ t with hτ
  set τ' := isoCurve (-ε) σ t' with hτ'
  rw [coe_isoField_dS hε h1, coe_isoField_dS hε h2]
  intro h0
  have q1 := (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter h1)).2.1
  have q2 := (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter h2)).2.1
  have heq : isoDir ε (τ : 𝕄) = isoDir ε (τ' : 𝕄) := by
    set a := isoDir ε (τ : 𝕄) with ha
    set b := isoDir ε (τ' : 𝕄) with hb
    have a1 : a.1 = 1 := isoDir_fst _ _
    have b1 : b.1 = 1 := isoDir_fst _ _
    change -(a.1 * b.1) + inner ℝ a.2 b.2 = 0 at h0
    have h3 : ‖a.2 - b.2‖ ^ 2 = 0 := by
      have q1' : -a.1 ^ 2 + ‖a.2‖ ^ 2 = 0 := by rw [← q1]; rfl
      have q2' : -b.1 ^ 2 + ‖b.2‖ ^ 2 = 0 := by rw [← q2]; rfl
      rw [norm_sub_sq_real]
      rw [a1] at q1' h0
      rw [b1] at q2' h0
      linarith
    exact Prod.ext (by rw [a1, b1]) (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)))
  have hmem : τ' ∈ isoLeaf (-ε) τ := by
    rw [isoLeaf_eq_of_mem hε' hσ (isoCurve_mem_isoLeaf _ _ t)]; exact isoCurve_mem_isoLeaf _ _ t'
  have hs := isoCurve_isoParam hε' h1 hmem
  have h4 := sign_cross hε h1 (isoParam τ τ')
  rw [hs, heq, (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter h2)).2.2.2, sign_zero] at h4
  have h5 : isoParam τ τ' = 0 :=
    sign_eq_zero_iff.1 ((by decide : ∀ a : SignType, 0 = -a → a = 0) _ h4)
  rw [h5, isoCurve_zero] at hs
  exact hne (isoCurve_injective hε' hσ hs)

/-- The projection `Ω → Ω/⟨P⟩` is open. -/
theorem proj_image_nhds {τ : Dom} {O : Set Dom} (hO : O ∈ 𝓝 τ) : proj '' O ∈ 𝓝 (proj τ) :=
  (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := Dom)).image_mem_nhds hO

/-- A relation along the `1`-leaves of the surface lifts to `Ω`, with the same label. -/
theorem lift_label {q q' : Ann} (h : surf.IsoFutLeafRel 1 q q') : ∀ τ : Dom, proj τ = q →
    ∃ τ' : Dom, proj τ' = q' ∧ isoField 1 τ'.val = isoField 1 τ.val := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have htr : ∀ {p q r : Ann}, (∀ τ : Dom, proj τ = p → ∃ τ' : Dom, proj τ' = q ∧ isoField 1 τ'.val = isoField 1 τ.val) →
      (∀ τ : Dom, proj τ = q → ∃ τ' : Dom, proj τ' = r ∧ isoField 1 τ'.val = isoField 1 τ.val) →
      ∀ τ : Dom, proj τ = p → ∃ τ' : Dom, proj τ' = r ∧ isoField 1 τ'.val = isoField 1 τ.val :=
    fun h₁ h₂ τ hτ => by
      obtain ⟨τ', h3, h4⟩ := h₁ τ hτ
      obtain ⟨τ'', h5, h6⟩ := h₂ τ' h3
      exact ⟨τ'', h5, h6.trans h4⟩
  have step : ∀ {q q' : Ann}, surf.IsoFutArc 1 q q' → ∀ τ : Dom, proj τ = q →
      ∃ τ' : Dom, proj τ' = q' ∧ isoField 1 τ'.val = isoField 1 τ.val := by
    rintro _ _ ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, -⟩
    refine rel_of_local_Icc (R := fun q q' => ∀ τ : Dom, proj τ = q →
      ∃ τ' : Dom, proj τ' = q' ∧ isoField 1 τ'.val = isoField 1 τ.val) htr hab fun t ht => ?_
    obtain ⟨σ, hσ⟩ := Quot.exists_rep (c t)
    replace hσ : proj σ = c t := hσ
    obtain ⟨g, hg⟩ := surf_read he (σ := σ) (by rw [hσ]; exact (hl t ht).1)
    have h2 := proj_image_nhds hg
    rw [hσ] at h2
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hc t ht h2)
    refine ⟨δ, hδ, fun u hu v hv hut hvt _ τ hτ => ?_⟩
    obtain ⟨τu, ⟨-, r1⟩, p1⟩ : c u ∈ proj '' _ := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩
    obtain ⟨τv, ⟨-, r2⟩, p2⟩ : c v ∈ proj '' _ := hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hv⟩
    have s1 := ((mem_isoLeaf_iff' h1 hd).1 (hl u hu).2).2
    have s2 := ((mem_isoLeaf_iff' h1 hd).1 (hl v hv).2).2
    rw [← p1, r1, isoField_smul h1 g τu.val_mem.1] at s1
    rw [← p2, r2, isoField_smul h1 g τv.val_mem.1] at s2
    have s3 : isoField 1 τv.val = isoField 1 τu.val := MulAction.injective g (s2.trans s1.symm)
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (hτ.trans p1.symm)
    refine ⟨n⁻¹ • τv, (orbitMk_smul _ _).trans p2, ?_⟩
    have hn' : τ = n⁻¹ • τu := by rw [← hn, inv_smul_smul]
    rw [hn', Dom.val_smul, Dom.val_smul, isoField_smul h1 _ τv.val_mem.1, isoField_smul h1 _ τu.val_mem.1, s3]
  induction h with
  | single h => exact step h
  | tail _ h ih => exact htr ih (step h)

/-- An element of `SO₀(1,2)` that fixes three points of the sphere, pairwise with `B ≠ 0`, fixes the vectors. -/
theorem eq_self_of_three {H : Causal.Flat.lorentz 2} {a b d : HS 2} (ha : H • a = a) (hb : H • b = b)
    (hd : H • d = d) (hab : Causal.Flat.minkB (a : 𝕄) (b : 𝕄) ≠ 0) (had : Causal.Flat.minkB (a : 𝕄) (d : 𝕄) ≠ 0)
    (hbd : Causal.Flat.minkB (b : 𝕄) (d : 𝕄) ≠ 0) : (H : 𝕄 ≃ₗ[ℝ] 𝕄) (d : 𝕄) = d := by
  have key : ∀ {u : HS 2}, H • u = u → ∃ k : ℝ, 0 < k ∧ (H : 𝕄 ≃ₗ[ℝ] 𝕄) (u : 𝕄) = k • (u : 𝕄) := by
    intro u hu
    obtain ⟨m, hm, h1⟩ := HS.exists_coe_smul H u
    rw [hu] at h1
    exact ⟨m⁻¹, inv_pos.2 hm, (eq_inv_smul_iff₀ hm.ne').2 h1.symm⟩
  have mul : ∀ {u v : HS 2} {k k' : ℝ}, (H : 𝕄 ≃ₗ[ℝ] 𝕄) (u : 𝕄) = k • (u : 𝕄) →
      (H : 𝕄 ≃ₗ[ℝ] 𝕄) (v : 𝕄) = k' • (v : 𝕄) → Causal.Flat.minkB (u : 𝕄) (v : 𝕄) ≠ 0 → k * k' = 1 := by
    intro u v k k' h1 h2 h3
    have h4 := Causal.Flat.lorentz.minkB_apply H.2 (u : 𝕄) (v : 𝕄)
    rw [h1, h2, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, ← mul_assoc] at h4
    exact mul_right_cancel₀ h3 (by rw [h4, one_mul])
  obtain ⟨k, hk, e1⟩ := key ha
  obtain ⟨k', hk', e2⟩ := key hb
  obtain ⟨m, hm, e3⟩ := key hd
  have m1 := mul e1 e2 hab
  have m2 := mul e1 e3 had
  have m3 := mul e2 e3 hbd
  have h4 : k' = m := mul_left_cancel₀ hk.ne' (m1.trans m2.symm)
  have h5 : m = 1 := by rw [h4] at m3; nlinarith
  rw [e3, h5, one_smul]

/-- The parabolics fix the null vector of the closed leaf. -/
theorem parab_label (l s : ℝ) : PosposGlue.parab l • isoField 1 (pt s).val = isoField 1 (pt s).val ∧
    ((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField 1 (pt s).val : HS 2) =
      ((isoField 1 (pt s).val : HS 2) : 𝕄) := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : isoField 1 (pt s).val = isoField 1 base :=
    (mem_isoLeaf_iff h1 base_mem (pt s).val_mem.1).1 (isoCurve_mem_isoLeaf 1 base s)
  have h3 : isoDir 1 (base : 𝕄) = mink3 1 1 0 := by
    have := base_add_smul 1
    rw [one_smul] at this
    rw [eq_sub_of_add_eq' this]
    apply mink3_ext <;> simp [base]
  have h4 : ((PosposGlue.parab l : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField 1 (pt s).val : HS 2) =
      ((isoField 1 (pt s).val : HS 2) : 𝕄) := by
    rw [h2, coe_isoField_dS h1 base_mem, h3, PosposLink.parab_apply]
    apply mink3_ext <;> simp
  refine ⟨?_, h4⟩
  obtain ⟨m, hm, h5⟩ := HS.exists_coe_smul (PosposGlue.parab l) (isoField 1 (pt s).val)
  rw [h4] at h5
  have hN : ∀ u : HS 2, ‖(u : 𝕄)‖ = 1 := fun u => mem_sphere_zero_iff_norm.1 u.2
  have h6 := congrArg norm h5
  rw [hN, norm_smul, hN, mul_one, Real.norm_eq_abs, abs_of_pos hm] at h6
  exact Subtype.ext (by rw [h5, ← h6, one_smul])

/-- **The factors of the return along the closed leaf are `1`**: in a chart `e` of `Parabolic.surf` at the point `y` of parameter `1/2` of the closed leaf, every `G` that
satisfies `PassBy` from `y` to `y` along the `1`-leaves on one side (`s ≠ 0`) fixes the null vector of the leaf. -/
theorem parabolic_factor {e : OpenPartialHomeomorph Ann (HS 2)} (he : e ∈ surf.atlas)
    (hye : proj (pt (1 / 2)) ∈ e.source) {s : SignType} (hs : s ≠ 0) {G : Causal.Flat.lorentz 2}
    (h : PassBy (surf.IsoFutLeafRel 1) 1 s e (proj (pt (1 / 2))) e (proj (pt (1 / 2))) G) :
    (G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField 1 (e (proj (pt (1 / 2)))) : HS 2) =
      ((isoField 1 (e (proj (pt (1 / 2)))) : HS 2) : 𝕄) := by
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h1' : (-1 : ℝ) ^ 2 = 1 := neg_sq_eq_one h1
  obtain ⟨g, hg⟩ := surf_read he hye
  have hσ : (pt (1 / 2)).val ∈ HS.piece 2 .deSitter := (pt (1 / 2)).val_mem.1
  have hey : isoField 1 (e (proj (pt (1 / 2)))) = g • isoField 1 (pt (1 / 2)).val := by
    rw [hg.self_of_nhds.2, isoField_smul h1 g hσ]
  set σ : HS 2 := (pt (1 / 2)).val with hσd
  -- the points of `Ω` near the base point
  have hP := hg.and ((continuous_proj.continuousAt (x := pt (1 / 2))).eventually
    (h.2 _ (proj_image_nhds hg)))
  rw [show 𝓝 (pt (1 / 2)) = comap Dom.val (𝓝 σ) from nhds_induced Dom.val _] at hP
  obtain ⟨W, hW, hWP⟩ := mem_comap.1 hP
  have hcur := continuous_isoCurve h1' hσ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), isoCurve (-1) σ t ∈ W ∩ dom := by
    refine hcur.continuousAt.eventually_mem ?_
    rw [isoCurve_zero]
    exact inter_mem hW (dom.isOpen.mem_nhds (pt (1 / 2)).val_mem)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hev
  -- each parameter gives an integer
  have key : ∀ t : ℝ, |t| < δ → -SignType.sign t = s → ∃ n : ℤ,
      G • g • isoField 1 (isoCurve (-1) σ t) =
        g • PosposGlue.parab ((n : ℝ) / 2) • isoField 1 (isoCurve (-1) σ t) := by
    intro t ht hts
    obtain ⟨hw, hd⟩ := hb (by rwa [Real.dist_eq, sub_zero] : dist t 0 < δ)
    obtain ⟨⟨-, r1⟩, r2⟩ := hWP (show Dom.mk _ hd ∈ Dom.val ⁻¹' W from hw)
    have hside : side 1 e (proj (pt (1 / 2))) (proj (Dom.mk _ hd)) = s := by
      unfold side
      rw [r1, hey, sign_minkB_smul, coe_isoField_dS h1 hσ, ← hts]
      exact sign_cross h1 hσ t
    obtain ⟨q', ⟨τ', ⟨-, r3⟩, rfl⟩, r4, -, r5, -⟩ := r2 hside
    obtain ⟨τ'', r6, r7⟩ := lift_label r4 _ rfl
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq r6
    refine ⟨n.toAdd, ?_⟩
    rw [r3, r1, isoField_smul h1 g τ'.val_mem.1, isoField_smul h1 g (Dom.mk _ hd).val_mem.1, ← hn, Dom.val_smul,
      isoField_smul h1 _ τ''.val_mem.1, r7] at r5
    exact r5.symm
  -- two parameters give the same integer
  obtain ⟨t, t', n, htt, ht0, ht0', e1, e2⟩ : ∃ (t t' : ℝ) (n : ℤ), t ≠ t' ∧ t ≠ 0 ∧ t' ≠ 0 ∧
      G • g • isoField 1 (isoCurve (-1) σ t) =
        g • PosposGlue.parab ((n : ℝ) / 2) • isoField 1 (isoCurve (-1) σ t) ∧
      G • g • isoField 1 (isoCurve (-1) σ t') =
        g • PosposGlue.parab ((n : ℝ) / 2) • isoField 1 (isoCurve (-1) σ t') := by
    obtain ⟨a, b, hab, hJ⟩ : ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, t ≠ 0 ∧ |t| < δ ∧ -SignType.sign t = s := by
      rcases s with _ | _ | _
      · exact absurd rfl hs
      · exact ⟨0, δ, hδ, fun t ht => ⟨ht.1.ne', by rw [abs_of_pos ht.1]; exact ht.2, by rw [sign_pos ht.1]; rfl⟩⟩
      · exact ⟨-δ, 0, neg_lt_zero.2 hδ, fun t ht => ⟨ht.2.ne, by rw [abs_of_neg ht.2]; linarith [ht.1],
          by rw [sign_neg ht.2]; rfl⟩⟩
    choose! f hf using fun (t : ℝ) (ht : t ∈ Ioo a b) => key t (hJ t ht).2.1 (hJ t ht).2.2
    have hni : ¬ InjOn f (Ioo a b) := fun hi => by
      have h2 : (Ioo a b).Countable := (mapsTo_univ f _).countable_of_injOn hi (Set.countable_univ)
      exact absurd (Cardinal.le_aleph0_iff_set_countable.2 h2)
        (by rw [Cardinal.mk_Ioo_real hab]; exact not_le.2 Cardinal.aleph0_lt_continuum)
    simp only [InjOn, not_forall] at hni
    obtain ⟨t, ht, t', ht', hff, hne⟩ := hni
    exact ⟨t, t', f t, hne, (hJ t ht).1, (hJ t' ht').1, hf t ht, hff ▸ hf t' ht'⟩
  set P := PosposGlue.parab ((n : ℝ) / 2) with hPd
  set K : Causal.Flat.lorentz 2 := g * P * g⁻¹ with hK
  have hKg : ∀ a : HS 2, K • g • a = g • P • a := fun a => by
    rw [hK, mul_smul, mul_smul, inv_smul_smul]
  obtain ⟨p1, p2⟩ := parab_label ((n : ℝ) / 2) (1 / 2)
  have hfix : ∀ {a : HS 2}, G • g • a = g • P • a → (K⁻¹ * G) • g • a = g • a := fun {a} ha => by
    rw [mul_smul, ha, ← hKg, inv_smul_smul]
  have hB : ∀ {a b : HS 2}, Causal.Flat.minkB (a : 𝕄) (b : 𝕄) ≠ 0 →
      Causal.Flat.minkB ((g • a : HS 2) : 𝕄) ((g • b : HS 2) : 𝕄) ≠ 0 := fun {a b} hab h0 => by
    have := sign_minkB_smul g a b
    rw [h0, sign_zero] at this
    exact hab (sign_eq_zero_iff.1 this.symm)
  have hne0 : ∀ {t : ℝ}, t ≠ 0 → Causal.Flat.minkB ((isoField 1 (isoCurve (-1) σ t) : HS 2) : 𝕄)
      ((isoField 1 σ : HS 2) : 𝕄) ≠ 0 := fun {t} ht => by
    have := isoCurve_label_ne h1 hσ ht
    rwa [isoCurve_zero] at this
  have hN : G • g • isoField 1 σ = g • P • isoField 1 σ := by
    rw [p1, ← hey]; exact h.1
  have h9 := eq_self_of_three (hfix e1) (hfix e2) (hfix hN) (hB (isoCurve_label_ne h1 hσ htt)) (hB (hne0 ht0))
    (hB (hne0 ht0'))
  have h10 : (G : 𝕄 ≃ₗ[ℝ] 𝕄) ((g • isoField 1 σ : HS 2) : 𝕄) =
      (K : 𝕄 ≃ₗ[ℝ] 𝕄) ((g • isoField 1 σ : HS 2) : 𝕄) := by
    have h11 : (K : 𝕄 ≃ₗ[ℝ] 𝕄) (((K⁻¹ * G : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((g • isoField 1 σ : HS 2) : 𝕄)) =
        (G : 𝕄 ≃ₗ[ℝ] 𝕄) ((g • isoField 1 σ : HS 2) : 𝕄) := LinearEquiv.apply_symm_apply (K : 𝕄 ≃ₗ[ℝ] 𝕄) _
    rw [← h11, h9]
  rw [hey, h10]
  obtain ⟨m, hm, h12⟩ := HS.exists_coe_smul g (isoField 1 σ)
  rw [h12, map_smul]
  congr 1
  show (g : 𝕄 ≃ₗ[ℝ] 𝕄) ((P : 𝕄 ≃ₗ[ℝ] 𝕄) (((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
    ((g : 𝕄 ≃ₗ[ℝ] 𝕄) ((isoField 1 σ : HS 2) : 𝕄)))) = _
  have h13 : ((g⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) ((isoField 1 σ : HS 2) : 𝕄)) =
      ((isoField 1 σ : HS 2) : 𝕄) := LinearEquiv.symm_apply_apply (g : 𝕄 ≃ₗ[ℝ] 𝕄) _
  rw [h13, p2]

/-- **The closed extended leaf of `Parabolic.surf`**, a singular HS-surface without closed causal curve: from the point `y` of parameter `1/2` to itself there are chains with
the lists `[x₀]` and `[x₀, x₀]`; `x₀` is positive in both conventions and has no link of non-trivial holonomy; in every chart at `y` one element `G` is a passage for the two
sides, and every element that is a passage from `y` to `y` for one side fixes the null vector of the leaf. -/
theorem closed_leaf_instance :
    IsSingularHSSurface Ann surf ∧ T2Space Ann ∧ ¬ surf.HasCCC ∧ proj (pt (1 / 2)) ∈ surf.regDeSitter ∧
    Chain surf 1 (proj (pt (1 / 2))) [x₀] (proj (pt (1 / 2))) ∧
    Chain surf 1 (proj (pt (1 / 2))) [x₀, x₀] (proj (pt (1 / 2))) ∧
    surf.IsPositiveGlueAt x₀ ∧ surf.IsPositiveAt x₀ ∧ ¬ HasHolonomyAt surf x₀ ∧
    ∀ e ∈ surf.atlas, proj (pt (1 / 2)) ∈ e.source →
      (∃ G : Causal.Flat.lorentz 2,
        PassBy (surf.IsoFutLeafRel 1) 1 1 e (proj (pt (1 / 2))) e (proj (pt (1 / 2))) G ∧
        PassBy (surf.IsoFutLeafRel 1) 1 (-1) e (proj (pt (1 / 2))) e (proj (pt (1 / 2))) G) ∧
      ∀ s : SignType, s ≠ 0 → ∀ G : Causal.Flat.lorentz 2,
        PassBy (surf.IsoFutLeafRel 1) 1 s e (proj (pt (1 / 2))) e (proj (pt (1 / 2))) G →
          (G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField 1 (e (proj (pt (1 / 2)))) : HS 2) =
            ((isoField 1 (e (proj (pt (1 / 2)))) : HS 2) : 𝕄) := by
  have hx₀ : x₀ ∈ sTwo surf := by rw [sTwo_surf]; rfl
  have hc : Chain surf 1 (proj (pt (1 / 2))) [x₀] (proj (pt (1 / 2))) :=
    .pass hx₀ (future_pt half_mem).1 (past_pt half_mem).1
  obtain ⟨p, -, hl, ht⟩ := exists_isApexLink_declareAt (A := ann) (proj_mem_ann (pt 0))
  have hh : ¬ HasHolonomyAt surf x₀ := fun ⟨_, _, _, h, h'⟩ =>
    h' ((hl.linkType_eq h).trans (GammaLinkCircle.hasType_iff.1 ht))
  refine ⟨second_alternative.1, inferInstance, second_alternative.2.2.2, (hc.mem_reg (one_pow 2)).1, hc,
    hc.trans hc, ⟨_, _, _, hl, GammaLinkCircle.isPositiveGlue_regular p⟩,
    ⟨_, _, _, hl, GammaLinkCircle.isPositive_regular p⟩, hh, fun e he hye => ⟨?_, fun s hs G hG =>
      parabolic_factor he hye hs hG⟩⟩
  obtain ⟨Gm, Gp, _, _, h1, h2, -, -, -, -, -, -, h3⟩ := closed_chain_return (one_pow 2) hc he hye
  obtain ⟨-, rfl⟩ := h3 fun x hx => by rw [List.mem_singleton.1 hx]; exact hh
  exact ⟨Gm, h1, h2⟩

end Parabolic

end CycleReturn

end GX
