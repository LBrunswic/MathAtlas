import GX.BBS.HSLeafExtended
import GX.BBS.HSRegionAnnulus

/-!
# The ends of the leaves of a de Sitter region, continued through the space-like points of degree `2`

Research target `T-bbs-leaf-ends-general` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 2, N66
§ 5), on `bbscor:Lclosed` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053). **No label is marked**
(SCOPE (a), (b)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `S₂ = sTwo A` the points with a link
at a point of `dS²` of degree `2`, `p ⇝ q` the relation `ExtRel A ε p q`: the oriented `ε`-leaves continued
through `S₂` (`GX.BBS.HSLeafExtended`). `IsEnd A T b z` (`GX.LeafEndsNoTachyon`): `z` is a point of `T` of
type `.btzFuture` (`.btzPast` for `b = false`), or a photon of `∂ℍ²₊(Σ)` (`∂ℍ²₋(Σ)`) in `frontier T`.

* **Definitions.** `ExtFutureEnd A ε p z`: `z ∉ S₂` and the future half-leaf (of the regular part) of some
  regular `w` with `p ⇝ w` converges to `z`. `ExtPastEnd A ε p z`: the same with `w ⇝ p` and the past
  half-leaf. `ExtFutureEndOn`, `ExtPastEndOn`: with a set `S` in place of `S₂`.
* **The hypotheses (H)** of the theorems on a region: `Σ` a compact singular HS-surface, `ε = ±1`, `T ∈
  A.dsRegions`, no closed causal curve contained in `T`, no closed extended `ε`-leaf through a point of `S₂`
  in `T` (`¬ HasClosedExtLeafIn A ε T`), every point of `T ∩ 𝒮` BTZ-like or in `S₂`.
* **The theorem** `leaf_ends`, under (H), for `p ∈ T` regular or in `S₂`: exactly one `z` has `ExtFutureEnd A
  ε p z`, and it is an end of `T` of sign `+`; exactly one has `ExtPastEnd A ε p z`, and it is an end of `T`
  of sign `−`. `statement`: the same for `p` regular, with the other clauses of the roadmap: the points of
  `S₂` after `p`, and before `p`, are finitely many; `x ⇝ x` for no `x ∈ T ∩ S₂`; two regular points after
  `p`, or before `p`, are comparable for `⇝`. `limitSets`: under (H), for the same `p`, the limit set along `⇝` of
  the extended future half-leaf is one point, an end of `T` of sign `+`, and that of the past one is one
  point, an end of `T` of sign `−`.
* **(I3).** `dsEndsAt`: under (H), for one `ε`, `DSEndsAt A T`. `dsEnds`: `GX.ThierryAssembly.DSEnds A` if (H)
  holds at every de Sitter region, for an `ε` that may depend on it.
* **The hypothesis on closed extended leaves** is necessary for the conclusion: `ends_iff_no_closed`, under the other
  hypotheses of (H) it holds iff the extended future half-leaf of every regular point of `T` has an end. Whether it follows
  from them, on a compact surface, is not decided here (SCOPE (a), (c)); it does if every point of `T ∩ S₂` is positive in the convention of record and has a link of non-trivial holonomy
  (`GX.TachyonCycle.noClosedExtLeafIn_surface`).
  `no_end_of_closed`, `no_pastEnd_of_closed`: the points after, resp. before, a point `x ∈ S` with `x ⇝ x`
  have no future, resp. past, end. `parabolic_no_end`: a surface where this happens (SCOPE (c)).
* **The order**, for `M` Hausdorff and any set `S` of points with a flow box (`GX.ApexFlowBox.IsFlowBox`),
  without compactness or causality: `head_or` (the first point of `S`), `comparable`, `comparable_past`;
  `extFutureEndOn_iff`, `extPastEndOn_iff` (the end does not change along an extended leaf);
  `ExtFutureEndOn.unique`; `ExtFutureEndOn.eventually` (from some point on, the extended half-leaf stays in a
  given neighbourhood of its end); `ExtFutureEndOn.limitSet_eq`. In a region: `mem_region_iff`;
  `no_closed_iff`; `eq_of_extRel_cycle`, `⇝` is antisymmetric on `T` if `T` contains neither a closed causal
  curve nor a closed extended `ε`-leaf; `exists_last`.
* **Nearby points**, for the same `M` and `S`. `eventually_extRelOn`: if `p ⇝ q`, `q` regular, the points `p′` near `p` have some regular `v` near `q`
  with `p′ ⇝ v`, also for `p ∈ S`. `ExtFutureEndOn.eventually_near`: if `z` is the end after `p`, the extended future
  half-leaves of the points near `p` come near `z`. Where they end is not stated here; if `z` has the sink property and a neighbourhood
  without point of `S`, they end near `z`: `GX.ExtLeafProduct.eventually_extEnd`.
* **Instances.** `Hyps A`: compact, singular HS-surface, no closed causal curve, `x ⇝ x` for no `x ∈ S₂` and
  neither `ε`, every point of `𝒮` in `dS²(Σ)` BTZ-like or in `S₂`. `Hyps.conclusion`: then (H) and the
  conclusion of `leaf_ends` at every `T` and for both `ε`, and (I3). `Hyps.passes`: some extended half-leaf
  passes through each point of `S₂`. `hyps_hsPt`: `HS²` with the point `[(0, 1, 0)]` of `dS²` declared
  singular. `hyps_susp`: the suspension of every circle over a point of `dS²` of degree `2`, both apices in
  `S₂`; `instances_spacelike`: such circles of type `.spacelike c 2` exist, for both signs `c`.
  `exists_leaf_from_apex`: in such a suspension some half-leaf goes from an apex to a regular photon of `∂ℍ²₊`.
  `hyps_dsDouble`: the double of every de Sitter triangle with time-like sides (`GX.DSTriangle`); its one de Sitter region is the whole surface
  and contains a tachyon, and for every `x ∈ S₂` some extended future half-leaf passes through `x` and ends at a point
  of type `.btzFuture`. `no_self_of_time`: if no point of `S` is regular, a function continuous at the points of `S` that increases
  along the leaves, strictly between distinct points, excludes `x ⇝ x` for `x ∈ S`.

## Proof

(1) From a regular `b`, `b ⇝ c` is a relation along the leaf of `b`, or the half-leaf of `b` ends at `x ∈ S₂`
and `x = c` or `x ⇝ c` (`head_or`). One leaf leaves each point of `S₂`
(`GX.ApexFlowBox.IsFlowBox.ends_unique`), and a leaf is totally ordered; so `⇝` is total on what follows `p`
(`comparable`). (2) `𝒮` is finite, and `⇝` is a strict order on `T ∩ S₂`; let `w` be a regular point after the
last point of `S₂` (`exists_last`). Its extended half-leaf is its half-leaf. (3) By
`GX.LeafExtended.closure_extHalfLeaf_meets` the closure of this half-leaf contains a photon or a point of `𝒮 ∖
S₂`. The half-leaf being one of the regular part, the lemmas of `GX.BBS.HSLeafEndsNoTachyon` and
`GX.BBS.HSLeafSink` exclude the wrong sign and give the convergence: no sink property for `⇝` is needed. (4)
The past half is proved for the last `w ⇝ p`, with the past forms of the same lemmas; the statements on the
order are transported by the antipodal structure. (5) If `x ⇝ x`, `x ∈ S₂`, every point after `x` has `x`
after it, hence no end. (6) In a suspension the leaf that leaves an apex keeps one direction `[(1 − u) p + u
n]`, `0 < u < 1`, and ends at the photon `[n]`; so `x ⇝ x` fails by (5). (7) On the double of a triangle the time of the
fold (`GX.DSTriangle.fold_time_local`) is continuous, the apices included, and increases along the leaves.

## Hypothesis checklist

| roadmap (T-bbs-leaf-ends-general) / l.2022–2052 | here |
|---|---|
| `A` a singular HS-surface on a compact `M`, `ε = ±1`, `T ∈ A.dsRegions` | ✓ carried |
| no closed causal curve contained in `T` (l.2044) | ✓ carried; not droppable: `GX.LeafEndsRegular.no_ccc_needed_torus`, where `𝒮 = ∅` |
| `¬ HasClosedExtLeafIn A ε T` | ✓ carried; **not in l.2044 as read by OQ-139 (a)**; necessary (`ends_iff_no_closed`) |
| every point of `T ∩ 𝒮` BTZ-like or in `S₂` | ✓ carried; it is not a clause of l.2022–2052 (SCOPE (b)) |
| regular `p ∈ T` | ⚠ weakened in `leaf_ends` and `limitSets`: regular or in `S₂` |
| `{x ∈ S₂ : p ⇝ x}` finite | ✓ `statement` (i); it holds because `𝒮` is finite |
| « no `x ∈ S₂` has `x ⇝ x` » | ✓ read on `T`: `x ∈ T ∩ S₂` (the hypotheses are on `T` only) |
| two regular points after `p` comparable | ✓ `statement` (iii); `comparable` without (H) |
| exactly one `z`, some regular `w` with `p ⇝ w`, `FutureEnd A ε w z`, `z ∉ S₂` | ✓ `ExtFutureEnd` |
| `IsEnd A T true z`; the past half, `IsEnd A T false` | ✓ |
| `DSEndsAt A T`; `DSEnds A` if every region is such | ✓ `dsEndsAt`, `dsEnds` |
| positive (l.2022–2024), causal (l.2027), « no singular point of degree `≥ 4` » | ⚠ weakened: not used; that the space-like points of `T` have degree `2` is part of « BTZ-like or in `S₂` » |
| the two instances | ✓ `hyps_hsPt`, `hyps_susp`, `instances_spacelike`; and a third, `hyps_dsDouble` |

## SCOPE (disclosed)

* **(a) Not `bbscor:Lclosed`: a hypothesis is added**, that `T` contains no closed extended `ε`-leaf. It is
  *not* proved here to follow from positivity or from the absence of closed causal curves. (Under the other hypotheses of (H), if every point of
  `T ∩ S₂` is positive in the convention of record and has a link of non-trivial holonomy, it holds: `GX.TachyonCycle.leaf_ends_of_positive`.) A closed causal
  curve is `GX.SingularHSStructure.IsClosedCausalCurve`, which does not pass through the points of `𝒮` (OQ-139
  (a), as taken by DEC-231); whether « CCC » at l.2044 includes the leaves closed through a space-like
  singularity is not decided here (N64 § 6 (b)).
* **(b) The points of `T ∩ 𝒮`.** The Misner points, and the points over `dS²` of a degree other than `2` that are not BTZ-like, are excluded by hypothesis. On a singular HS-surface this
  hypothesis holds for every `T ∈ A.dsRegions` that contains no closed causal curve, if no point of `T ∩ 𝒮` has degree `≥ 4`: `GX.MisnerNear.sing_of_region`, and `GX.MisnerNear.leaf_ends_of_region` for `leaf_ends`. `S₂` contains the regular points declared singular (type `.trivialHolonomy 2`),
  which are not in the paper's list (l.855–922).
* **(c) What `parabolic_no_end` shows.** The surface satisfies (H) but for compactness and for the closed
  extended `1`-leaf, and is positive in the convention of record; the two half-leaves of one regular point
  have no end. Its point of `S₂` is a regular point declared singular, and before that the leaf is a closed
  causal curve (`GX.LeafExtended.Parabolic.exists_ccc_range_eq_closedLeaf`). So it says nothing on
  `bbscor:Lclosed`. No *compact* example, without closed causal curve in `T` but with a closed extended leaf
  there, is given here; `GX.LclosedCycle.surf` is one (`GX.BBS.LclosedTachyonCycle`, `lclosed_fails`); by `ends_iff_no_closed`
  the conclusion of `leaf_ends` fails on any that satisfies the other hypotheses of (H).
* **(d) Extended leaves.** `⇝` is a definition of the library after l.2027–2028. The statements are on the two
  extended half-leaves of a point, not on a parametrisation by `ℝ`: that the points after `p` form a half-line
  is not stated. (Under (H), for a `T` beside a component of the non-isolated photons, if no photon has degree `≥ 4`, it follows from the product `GX.ExtLeafProduct.extRegionOver`.) For `x ∈ S₂` in `T`, `x ⇝ x` fails under (H), so `comparable` has « or equal ».
* **(e) Limit sets** are taken in `Σ` along `⇝`; l.2042–2043 use sequences and points of `T`.
* **(f) The boundary component** through an end in `frontier T`, when no photon of `Σ` has degree `≥ 4`, is
  `GX.LeafEndsNoTachyon.boundary_component`, whose hypotheses do not concern the points of `T ∩ 𝒮`; it is not restated.
* **(g) The instances.** `hyps_hsPt` and `hyps_susp` have no BTZ-like point: their ends are photons. `hyps_dsDouble` has no
  photon: its ends are BTZ-like. No instance has ends of both kinds. For BTZ-like points and `S₂ = ∅` see
  `GX.LeafEndsNoTachyon.instances`.
* **(h) Names.** `leaf_ends`, `limitSets`, `dsEndsAt`, `dsEnds`, `exists_regular`, `Hyps` and `Hyps.conclusion` exist also in
  `GX.LeafEndsNoTachyon`, the first three also in `GX.LeafEndsRegular`: qualify them in a file that opens these namespaces.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLeafExtended` and `GX.BBS.HSRegionAnnulus` (and through it on `GX.BBS.HSLeafEndsNoTachyon`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSink GX.SingularHSStructure
  GX.ApexFlowBox GX.LeafExtended GX.LeafEndsNoTachyon GX.LeafSinkLight

namespace GX.LeafEndsGeneral

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The order on an extended half-leaf, for a set `S` of points with a flow box -/

section Order

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set M} {ε : ℝ}
  {p q w x y z z' b c : M}

/-- **The end of the extended future `ε`-half-leaf of `p`** (continued through the points of `S`): `z ∉ S`,
and the future half-leaf of some regular `w` with `p ⇝ w` converges to `z`. -/
def ExtFutureEndOn (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (p z : M) : Prop :=
  z ∉ S ∧ ∃ w ∈ A.regDeSitter, ExtRelOn A S ε p w ∧ FutureEnd A ε w z

/-- **The end of the extended past `ε`-half-leaf of `p`**: `z ∉ S`, and the past half-leaf of some regular
`w` with `w ⇝ p` converges to `z`. -/
def ExtPastEndOn (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (p z : M) : Prop :=
  z ∉ S ∧ ∃ w ∈ A.regDeSitter, ExtRelOn A S ε w p ∧ PastEnd A ε w z

/-- The end of an extended past half-leaf is that of an extended future one of the antipodal structure. -/
theorem extPastEndOn_eq (hε : ε ^ 2 = 1) :
    ExtPastEndOn A S ε = ExtFutureEndOn (antipodal A) S (-ε) := by
  ext p z
  simp only [ExtPastEndOn, ExtFutureEndOn, regDeSitter_antipodal, extRelOn_antipodal_iff hε,
    futureEnd_antipodal hε]

theorem box_antipodal (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) :
    ∀ x ∈ S, ∃ H, IsFlowBox (antipodal A) (-ε) x H := fun x hx =>
  (hbox x hx).elim fun _ h => ⟨_, isFlowBox_antipodal hε h⟩

theorem notReg_of_box (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (hx : x ∈ S) : x ∉ A.regDeSitter :=
  (hbox x hx).elim fun _ h => h.notReg

/-- `x = y` or `x ⇝ y`, and `y ⇝ z`, give `x ⇝ z`. -/
theorem of_refl_trans (h : Relation.ReflTransGen (ExtStep A S ε) x y) (h' : ExtRelOn A S ε y z) :
    ExtRelOn A S ε x z := Relation.TransGen.trans_right h h'

/-- `x ⇝ y`, and `y = z` or `y ⇝ z`, give `x ⇝ z`. -/
theorem of_trans_refl (h : ExtRelOn A S ε x y) (h' : Relation.ReflTransGen (ExtStep A S ε) y z) :
    ExtRelOn A S ε x z := Relation.TransGen.trans_left h h'

/-- **The first point of `S` on an extended half-leaf.** From a regular point `b`, `b ⇝ c` is either a
relation along the leaf of `b`, or the future half-leaf of `b` ends at a point `x ∈ S` and `x = c` or
`x ⇝ c`. -/
theorem head_or [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtRelOn A S ε b c) (hb : b ∈ A.regDeSitter) :
    A.IsoFutLeafRel ε b c ∨
      ∃ x ∈ S, FutureEnd A ε b x ∧ Relation.ReflTransGen (ExtStep A S ε) x c := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    cases h with
    | leaf h => exact Or.inl h
    | enter hx h => exact Or.inr ⟨_, hx, h, .refl⟩
    | leave hx h => exact absurd hb (notReg_of_box hbox hx)
  | head h h' ih =>
    cases h with
    | leaf h =>
      rcases ih (isoLeafRel_regDeSitter hε h.isoLeafRel).2 with h1 | ⟨x, hx, h1, h2⟩
      · exact Or.inl (isoFutLeafRel_trans h h1)
      · exact Or.inr ⟨x, hx, futureEnd_of_rel hε (notReg_of_box hbox hx) h h1, h2⟩
    | enter hx h => exact Or.inr ⟨_, hx, h, h'.to_reflTransGen⟩
    | leave hx h => exact absurd hb (notReg_of_box hbox hx)

/-- **The first step from a point of `S`**: the extended half-leaf leaves `x` along a half-leaf whose past end
is `x`. -/
theorem head_of_mem (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (h : ExtRelOn A S ε x c) (hx : x ∈ S)
    (hε : ε ^ 2 = 1) :
    ∃ d ∈ A.regDeSitter, PastEnd A ε d x ∧ Relation.ReflTransGen (ExtStep A S ε) d c := by
  obtain ⟨d, h1, h2⟩ := Relation.TransGen.head'_iff.1 h
  cases h1 with
  | leaf h => exact absurd (isoLeafRel_regDeSitter hε h.isoLeafRel).1 (notReg_of_box hbox hx)
  | enter hx' h => exact absurd (mem_reg_of_futureEnd hε h) (notReg_of_box hbox hx)
  | leave hx' h => exact ⟨d, mem_reg_of_pastEnd hε h, h, h2⟩

/-- Two half-leaves that leave the same point of `S` are on one leaf. -/
theorem leave_total [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (hx : x ∈ S)
    (h : PastEnd A ε b x) (h' : PastEnd A ε c x) :
    A.IsoFutLeafRel ε b c ∨ A.IsoFutLeafRel ε c b := by
  obtain ⟨H, hH⟩ := hbox x hx
  obtain ⟨q, h1, h2⟩ := (hH.ends_unique hε).2 h h'
  exact isoFutLeafRel_total hε (x := q) h1.isoLeafRel h2.isoLeafRel

/-- If `b →⁺ b′` and `b ⇝ c`, then `b′` and `c` are comparable. -/
theorem comparable_leaf [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    {b' : M} (h : A.IsoFutLeafRel ε b b') (hc : ExtRelOn A S ε b c) :
    ExtRelOn A S ε b' c ∨ ExtRelOn A S ε c b' := by
  rcases head_or hε hbox hc (isoLeafRel_regDeSitter hε h.isoLeafRel).1 with h1 | ⟨x, hx, h1, h2⟩
  · exact (isoFutLeafRel_total hε (x := b) h.isoLeafRel h1.isoLeafRel).imp .of_leaf .of_leaf
  · exact Or.inl (of_trans_refl (.single (.enter hx (RegionAnnulus.futureEnd_of_later h1 h))) h2)

/-- **Two points of one extended future half-leaf are comparable**, for a set `S` of points with a flow box:
`p ⇝ q` and `p ⇝ w` give `q = w`, `q ⇝ w` or `w ⇝ q`. No hypothesis on closed curves or closed extended leaves. -/
theorem comparable [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hq : ExtRelOn A S ε p q) (hw : ExtRelOn A S ε p w) :
    q = w ∨ ExtRelOn A S ε q w ∨ ExtRelOn A S ε w q := by
  have step : ∀ {b b'}, ExtStep A S ε b b' → ExtRelOn A S ε b w →
      b' = w ∨ ExtRelOn A S ε b' w ∨ ExtRelOn A S ε w b' := by
    intro b b' h hbw
    cases h with
    | leaf h => exact Or.inr (comparable_leaf hε hbox h hbw)
    | enter hx h =>
      rcases head_or hε hbox hbw (mem_reg_of_futureEnd hε h) with h1 | ⟨x', hx', h1, h2⟩
      · exact Or.inr (Or.inr (.single (.enter hx (RegionAnnulus.futureEnd_of_later h h1))))
      · obtain rfl := h.unique h1
        rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with h3 | h3
        · exact Or.inl h3.symm
        · exact Or.inr (Or.inl h3)
    | leave hx h =>
      obtain ⟨d, hd, h1, h2⟩ := head_of_mem hbox hbw hx hε
      rcases leave_total hε hbox hx h h1 with h3 | h3
      · exact Or.inr (Or.inl (of_trans_refl (.of_leaf h3) h2))
      · rcases Relation.reflTransGen_iff_eq_or_transGen.1 h2 with rfl | h4
        · exact Or.inr (Or.inr (.of_leaf h3))
        · exact Or.inr (comparable_leaf hε hbox h3 h4)
  induction hq with
  | single h => exact step h hw
  | tail _ h ih =>
    rcases ih with rfl | h1 | h1
    · exact Or.inr (Or.inr (.single h))
    · exact step h h1
    · exact Or.inr (Or.inr (h1.tail h))

/-- **Two points of one extended past half-leaf are comparable.** -/
theorem comparable_past [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hq : ExtRelOn A S ε q p) (hw : ExtRelOn A S ε w p) :
    q = w ∨ ExtRelOn A S ε q w ∨ ExtRelOn A S ε w q := by
  have h := comparable (A := antipodal A) (neg_sq_eq_one hε) (box_antipodal hε hbox)
    ((extRelOn_antipodal_iff hε).2 hq) ((extRelOn_antipodal_iff hε).2 hw)
  simp only [extRelOn_antipodal_iff hε] at h
  exact h.imp_right Or.symm

/-- After a regular point whose future half-leaf ends outside `S`, the extended half-leaf is the half-leaf. -/
theorem leaf_of_futureEnd [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hz : z ∉ S) (h : FutureEnd A ε w z) (hc : ExtRelOn A S ε w c) : A.IsoFutLeafRel ε w c :=
  (head_or hε hbox hc (mem_reg_of_futureEnd hε h)).resolve_right fun ⟨_, hx, h1, _⟩ =>
    hz (h.unique h1 ▸ hx)

/-- **The end does not change along an extended leaf**: if `p ⇝ q`, `z` is the end of the extended future
half-leaf of `p` iff it is that of `q`. -/
theorem extFutureEndOn_iff [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtRelOn A S ε p q) : ExtFutureEndOn A S ε p z ↔ ExtFutureEndOn A S ε q z := by
  refine ⟨fun ⟨hz, w, hwd, hw, hwz⟩ => ?_, fun ⟨hz, w, hwd, hw, hwz⟩ => ⟨hz, w, hwd, h.trans hw, hwz⟩⟩
  rcases comparable hε hbox h hw with rfl | h1 | h1
  · exact ⟨hz, q, hwd, .of_leaf (isoFutLeafRel_refl hwd), hwz⟩
  · exact ⟨hz, w, hwd, h1, hwz⟩
  · have h2 := leaf_of_futureEnd hε hbox hz hwz h1
    have hqd := (isoLeafRel_regDeSitter hε h2.isoLeafRel).2
    exact ⟨hz, q, hqd, .of_leaf (isoFutLeafRel_refl hqd), RegionAnnulus.futureEnd_of_later hwz h2⟩

/-- The same for the past ends. -/
theorem extPastEndOn_iff [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtRelOn A S ε q p) : ExtPastEndOn A S ε p z ↔ ExtPastEndOn A S ε q z := by
  rw [extPastEndOn_eq hε]
  exact extFutureEndOn_iff (neg_sq_eq_one hε) (box_antipodal hε hbox) ((extRelOn_antipodal_iff hε).2 h)

/-- **One end at most.** -/
theorem ExtFutureEndOn.unique [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtFutureEndOn A S ε p z) (h' : ExtFutureEndOn A S ε p z') : z' = z := by
  obtain ⟨hz, w, hwd, hw, hwz⟩ := h
  obtain ⟨hz', w', hwd', hw', hwz'⟩ := (extFutureEndOn_iff hε hbox hw).1 h'
  exact (RegionAnnulus.futureEnd_of_later hwz (leaf_of_futureEnd hε hbox hz hwz hw')).unique hwz'

theorem ExtPastEndOn.unique [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtPastEndOn A S ε p z) (h' : ExtPastEndOn A S ε p z') : z' = z := by
  rw [extPastEndOn_eq hε] at h h'
  exact ExtFutureEndOn.unique (neg_sq_eq_one hε) (box_antipodal hε hbox) h h'

/-- **The whole extended half-leaf converges to its end**: from some regular point after `p` on, it stays in a
given neighbourhood of `z`. -/
theorem ExtFutureEndOn.eventually [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (h : ExtFutureEndOn A S ε p z) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∃ q ∈ A.regDeSitter, ExtRelOn A S ε p q ∧ ∀ w, ExtRelOn A S ε q w → w ∈ V := by
  obtain ⟨hz, w, hwd, hw, hwz⟩ := h
  obtain ⟨q, hq, hqV⟩ := ConvergesTo.eventually hwz isoFutLeafRel_trans hV
  replace hq : A.IsoFutLeafRel ε w q := hq
  refine ⟨q, (isoLeafRel_regDeSitter hε hq.isoLeafRel).2, hw.trans (.of_leaf hq), fun v hv => hqV v ?_⟩
  exact leaf_of_futureEnd hε hbox hz (RegionAnnulus.futureEnd_of_later hwz hq) hv

/-- **The points near `p` have an extended half-leaf that passes near `q`**, if `p ⇝ q` and `q` is regular; every
point of `S` has a flow box, and `p` may be in `S`. (The points whose extended half-leaf misses `V` form a stable set, and so does its closure:
`GX.LeafExtended.mem_closure_of_extRelOn`.) -/
theorem eventually_extRelOn [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtRelOn A S ε p q) (hq : q ∈ A.regDeSitter) {V : Set M} (hV : V ∈ 𝓝 q) :
    ∀ᶠ p' in 𝓝 p, ∃ v ∈ V, v ∈ A.regDeSitter ∧ ExtRelOn A S ε p' v := by
  by_contra hn
  set C : Set M := {p' | ¬ ∃ v ∈ V, v ∈ A.regDeSitter ∧ ExtRelOn A S ε p' v}
  have hp : p ∈ closure C := mem_closure_iff_frequently.2 fun h' => hn (h'.mono fun _ => not_not.1)
  have hC : ∀ x ∈ C, ∀ y, ExtRelOn A S ε x y → y ∈ C := fun x hx y hxy ⟨v, hv, hvd, hyv⟩ =>
    hx ⟨v, hv, hvd, hxy.trans hyv⟩
  obtain ⟨v, ⟨hv, hvd⟩, hvC⟩ := mem_closure_iff_nhds.1 (mem_closure_of_extRelOn hε hbox hC hp h) _
    (inter_mem hV (A.isOpen_regDeSitter.mem_nhds hq))
  exact hvC ⟨v, hv, hvd, .of_leaf (isoFutLeafRel_refl hvd)⟩

/-- **Near `p` every extended future half-leaf comes near the end `z` of that of `p`.** That it ends near `z` then
follows from a sink property at `z`, which is not a hypothesis here. -/
theorem ExtFutureEndOn.eventually_near [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (h : ExtFutureEndOn A S ε p z) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∀ᶠ p' in 𝓝 p, ∃ v ∈ V, v ∈ A.regDeSitter ∧ ExtRelOn A S ε p' v := by
  obtain ⟨q, hq, hpq, hqV⟩ := h.eventually hε hbox (interior_mem_nhds.2 hV)
  exact (eventually_extRelOn hε hbox hpq hq (isOpen_interior.mem_nhds
    (hqV q (.of_leaf (isoFutLeafRel_refl hq))))).mono fun _ ⟨v, hv, h⟩ => ⟨v, interior_subset hv, h⟩

/-- **The limit set of the extended future half-leaf is its end.** -/
theorem ExtFutureEndOn.limitSet_eq [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (h : ExtFutureEndOn A S ε p z) :
    limitSet (ExtRelOn A S ε) p = {z} := by
  ext u
  constructor
  · intro hu
    by_contra hne
    obtain ⟨U, V, hU, hV, huU, hzV, hUV⟩ := t2_separation hne
    obtain ⟨q, -, hq, hqV⟩ := h.eventually hε hbox (hV.mem_nhds hzV)
    obtain ⟨w, hwU, hw⟩ := hu U (hU.mem_nhds huU) q hq
    exact Set.disjoint_left.1 hUV hwU (hqV w hw)
  · rintro rfl V hV q hq
    obtain ⟨r, hr, hqr, hrV⟩ := ((extFutureEndOn_iff hε hbox hq).1 h).eventually hε hbox hV
    exact ⟨r, hrV r (.of_leaf (isoFutLeafRel_refl hr)), hqr⟩

theorem ExtPastEndOn.limitSet_eq [T2Space M] (hε : ε ^ 2 = 1)
    (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (h : ExtPastEndOn A S ε p z) :
    limitSet (fun x y => ExtRelOn A S ε y x) p = {z} := by
  rw [extPastEndOn_eq hε] at h
  have := h.limitSet_eq (neg_sq_eq_one hε) (box_antipodal hε hbox)
  rwa [show ExtRelOn (antipodal A) S (-ε) = fun x y => ExtRelOn A S ε y x from
    funext₂ fun a b => propext (extRelOn_antipodal_iff hε)] at this

/-- **An extended half-leaf that comes back to a point `x ∈ S` has only points from which it comes back.** -/
theorem back_of_closed [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H) (hx : x ∈ S)
    (h : ExtRelOn A S ε x x) (hc : ExtRelOn A S ε x c) : ExtRelOn A S ε c x := by
  have leaf : ∀ {b c}, A.IsoFutLeafRel ε b c → ExtRelOn A S ε b x → ExtRelOn A S ε c x := by
    intro b c h hb
    rcases head_or hε hbox hb (isoLeafRel_regDeSitter hε h.isoLeafRel).1 with h1 | ⟨_, hx', h1, h2⟩
    · exact absurd (isoLeafRel_regDeSitter hε h1.isoLeafRel).2 (notReg_of_box hbox hx)
    · exact of_trans_refl (.single (.enter hx' (RegionAnnulus.futureEnd_of_later h1 h))) h2
  have ne : ∀ {d}, d ∈ A.regDeSitter → Relation.ReflTransGen (ExtStep A S ε) d x → ExtRelOn A S ε d x :=
    fun hd h => (Relation.reflTransGen_iff_eq_or_transGen.1 h).resolve_left fun he =>
      notReg_of_box hbox hx (he ▸ hd)
  have step : ∀ {b c}, ExtStep A S ε b c → ExtRelOn A S ε b x → ExtRelOn A S ε c x := by
    intro b c h' hb
    cases h' with
    | leaf h' => exact leaf h' hb
    | enter hc h' =>
      rcases head_or hε hbox hb (mem_reg_of_futureEnd hε h') with h1 | ⟨x', hx', h1, h2⟩
      · exact absurd (isoLeafRel_regDeSitter hε h1.isoLeafRel).2 (notReg_of_box hbox hx)
      · obtain rfl := h'.unique h1
        exact of_refl_trans h2 h
    | leave hb' h' =>
      obtain ⟨d, hd, h1, h2⟩ := head_of_mem hbox hb hb' hε
      rcases leave_total hε hbox hb' h' h1 with h3 | h3
      · exact of_trans_refl (.of_leaf h3) h2
      · exact leaf h3 (ne hd h2)
  induction hc with
  | single h' => exact step h' h
  | tail _ h' ih => exact step h' ih

/-- **A closed extended leaf has no end**: if `x ∈ S`, `x ⇝ x` and `x ⇝ p`, the extended future half-leaf of `p` has
no end. -/
theorem no_end_of_closed [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hx : x ∈ S) (h : ExtRelOn A S ε x x) (hp : ExtRelOn A S ε x p) : ¬ ∃ z, ExtFutureEndOn A S ε p z := by
  rintro ⟨z, hz, w, hwd, hw, hwz⟩
  have h1 := leaf_of_futureEnd hε hbox hz hwz (back_of_closed hε hbox hx h (hp.trans hw))
  exact notReg_of_box hbox hx (isoLeafRel_regDeSitter hε h1.isoLeafRel).2

/-- The same for the past half-leaves, if `p ⇝ x`. -/
theorem no_pastEnd_of_closed [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (hx : x ∈ S) (h : ExtRelOn A S ε x x) (hp : ExtRelOn A S ε p x) : ¬ ∃ z, ExtPastEndOn A S ε p z := by
  rw [extPastEndOn_eq hε]
  exact no_end_of_closed (neg_sq_eq_one hε) (box_antipodal hε hbox) hx ((extRelOn_antipodal_iff hε).2 h)
    ((extRelOn_antipodal_iff hε).2 hp)

end Order

/-! ## 2. A de Sitter region -/

section Region

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T : Set M}
  {p q w x z z' : M}

/-- **The end of the extended future `ε`-half-leaf of `p`**, continued through the points of `S₂ = sTwo A`:
`z ∉ S₂`, and the future half-leaf of some regular `w` with `p ⇝ w` converges to `z`. -/
def ExtFutureEnd (A : SingularHSStructure M) (ε : ℝ) (p z : M) : Prop :=
  z ∉ sTwo A ∧ ∃ w ∈ A.regDeSitter, ExtRel A ε p w ∧ FutureEnd A ε w z

/-- **The end of the extended past `ε`-half-leaf of `p`**: `z ∉ S₂`, and the past half-leaf of some regular
`w` with `w ⇝ p` converges to `z`. -/
def ExtPastEnd (A : SingularHSStructure M) (ε : ℝ) (p z : M) : Prop :=
  z ∉ sTwo A ∧ ∃ w ∈ A.regDeSitter, ExtRel A ε w p ∧ PastEnd A ε w z

/-- On a compact singular HS-surface `A.sing` is finite. -/
theorem finite_sing [CompactSpace M] (hA : IsSingularHSSurface M A) : A.sing.Finite := by
  haveI := hA.2.1
  have hc : IsClosed A.sing := isOpen_compl_iff.1 A.isOpen_compl_sing
  exact hc.isCompact.finite (isDiscrete_iff_discreteTopology.2 hA.2.1)

theorem finite_sTwo [CompactSpace M] (hA : IsSingularHSSurface M A) : (sTwo A).Finite :=
  (finite_sing hA).subset sTwo_subset_sing

/-- An extended leaf that meets a de Sitter region is contained in it. -/
theorem mem_region_iff [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (h : ExtRel A ε p q) : p ∈ T ↔ q ∈ T := by
  have hd : ∀ {w}, w ∈ A.regDeSitter ∪ sTwo A → w ∈ A.dsPart := fun h =>
    h.elim Or.inl fun h => sTwo_subset_dsPart h
  have hm := ExtRelOn.mem hε h
  have he := connectedComponentIn_eq_of_extRel hε h
  obtain ⟨t, -, rfl⟩ := hT
  constructor <;> intro h'
  · rw [connectedComponentIn_eq h', he]; exact mem_connectedComponentIn (hd hm.2)
  · rw [connectedComponentIn_eq h', ← he]; exact mem_connectedComponentIn (hd hm.1)

/-- **No point of `S₂ ∩ T` is met twice**, if `T` contains no closed extended `ε`-leaf: `x ⇝ x` fails for
`x ∈ T ∩ S₂`. The converse holds too. -/
theorem no_closed_iff [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) :
    ¬ HasClosedExtLeafIn A ε T ↔ ∀ x ∈ T ∩ sTwo A, ¬ ExtRel A ε x x := by
  constructor
  · rintro h x ⟨hxT, hx⟩ hxx
    obtain ⟨d, hd, h1, h2⟩ := head_of_mem (sTwo_box hε) hxx hx hε
    have hxd : ExtRel A ε x d := .single (.leave hx h1)
    refine h ⟨d, (mem_region_iff hε hT hxd).1 hxT, hd, x, hx, ?_, hxd⟩
    exact (Relation.reflTransGen_iff_eq_or_transGen.1 h2).resolve_left fun he =>
      notReg_of_box (sTwo_box hε) hx (he ▸ hd)
  · rintro h ⟨y, hy, -, x, hx, h1, h2⟩
    exact h x ⟨(mem_region_iff hε hT h1).1 hy, hx⟩ (h2.trans h1)

/-- **The extended relation is antisymmetric on `T`**, if `T` contains neither a closed causal curve nor a
closed extended `ε`-leaf. -/
theorem eq_of_extRel_cycle [T2Space M] [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hpT : p ∈ T) (h : ExtRel A ε p q) (h' : ExtRel A ε q p) : p = q := by
  have hno := (no_closed_iff hε hT).1 hx
  have hqT := (mem_region_iff hε hT h).1 hpT
  have hpd := (ExtRelOn.mem hε h).1.resolve_right fun hs => hno p ⟨hpT, hs⟩ (h.trans h')
  have hqd := (ExtRelOn.mem hε h).2.resolve_right fun hs => hno q ⟨hqT, hs⟩ (h'.trans h)
  have hS : ∀ x ∈ sTwo A, x ∉ A.regDeSitter := fun x hx => notReg_of_box (sTwo_box hε) hx
  rcases ExtRelOn.leaf_or hε hS h hpd hqd with h1 | ⟨x, hx', h1, h2⟩
  · rcases ExtRelOn.leaf_or hε hS h' hqd hpd with h2 | ⟨x, hx', h2, h3⟩
    · by_contra hne
      obtain ⟨γ, hγ, h0, -⟩ := PosposSurvival.exists_ccc_of_futPathRel h1.futPathRel h2.futPathRel hne
      exact hc ⟨γ, hγ, range_subset_dsRegion hγ hT (h0 ▸ hpT)⟩
    · exact absurd ⟨q, hqT, hqd, x, hx', h2, h3.trans h⟩ hx
  · exact absurd ⟨p, hpT, hpd, x, hx', h1, ExtRelOn.trans h2 h'⟩ hx

/-- A finite non-empty set has a maximal element for a transitive relation which is irreflexive on it. -/
theorem exists_maximal_of_finite {α : Type*} {R : α → α → Prop} (htr : ∀ {a b c}, R a b → R b c → R a c)
    {F : Set α} (hF : F.Finite) (hne : F.Nonempty) (hirr : ∀ x ∈ F, ¬ R x x) :
    ∃ x ∈ F, ∀ y ∈ F, ¬ R x y := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact absurd hne not_nonempty_empty
  | @insert a F _ _ ih =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨a, mem_insert _ _, fun y hy => by
        rcases hy with rfl | hy
        · exact hirr y (mem_insert _ _)
        · exact absurd hy (notMem_empty _)⟩
    · obtain ⟨x, hx, hm⟩ := ih hF fun y hy => hirr y (mem_insert_of_mem _ hy)
      by_cases h : R x a
      · refine ⟨a, mem_insert _ _, fun y hy h' => ?_⟩
        rcases hy with rfl | hy
        · exact hirr y (mem_insert _ _) h'
        · exact hm y hy (htr h h')
      · refine ⟨x, mem_insert_of_mem _ hx, fun y hy h' => ?_⟩
        rcases hy with rfl | hy
        · exact h h'
        · exact hm y hy h'

/-- **After the last point of `S₂`**: `T` without closed extended `ε`-leaf, `p ∈ T`: some
regular `w` with `p ⇝ w` has no point of `S₂` on its extended future
half-leaf, and some regular `w` with `w ⇝ p` has none on its extended past half-leaf. -/
theorem exists_last [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hx : ¬ HasClosedExtLeafIn A ε T) (hpT : p ∈ T)
    (hp : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ w ∈ A.regDeSitter, ExtRel A ε p w ∧ ∀ x ∈ sTwo A, ¬ ExtRel A ε w x) ∧
      ∃ w ∈ A.regDeSitter, ExtRel A ε w p ∧ ∀ x ∈ sTwo A, ¬ ExtRel A ε x w := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hno := (no_closed_iff hε hT).1 hx
  -- a regular point after, and one before, each point of `S₂`
  have out : ∀ x ∈ sTwo A, (∃ y ∈ A.regDeSitter, ExtRel A ε x y) ∧ ∃ y ∈ A.regDeSitter, ExtRel A ε y x := by
    intro x hx
    obtain ⟨H, hH⟩ := sTwo_box hε x hx
    obtain ⟨⟨y, hy, h1, h2⟩, y', hy', h1', h2'⟩ := hH.exists_axis
    have e := hH.pastEnd hε hy' h1' h2'
    have e' := hH.futureEnd hε hy h1 h2
    exact ⟨⟨y', mem_reg_of_pastEnd hε e, .single (.leave hx e)⟩,
      y, mem_reg_of_futureEnd hε e', .single (.enter hx e')⟩
  constructor
  · have base : ∃ y ∈ A.regDeSitter, ExtRel A ε p y :=
      hp.elim (fun hp => ⟨p, hp, .of_leaf (isoFutLeafRel_refl hp)⟩) fun hp => (out p hp).1
    rcases {x | x ∈ sTwo A ∧ ExtRel A ε p x}.eq_empty_or_nonempty with hF | hF
    · obtain ⟨y, hy, h⟩ := base
      exact ⟨y, hy, h, fun x hx h' => (eq_empty_iff_forall_notMem.1 hF) x ⟨hx, ExtRelOn.trans h h'⟩⟩
    · obtain ⟨x, hxF, hmax⟩ := exists_maximal_of_finite (R := ExtRel A ε) (fun h h' => ExtRelOn.trans h h')
        ((finite_sTwo hA).subset fun x h => h.1) hF
        fun x h => hno x ⟨(mem_region_iff hε hT h.2).1 hpT, h.1⟩
      obtain ⟨y, hy, h⟩ := (out x hxF.1).1
      have hpy := ExtRelOn.trans hxF.2 h
      exact ⟨y, hy, hpy, fun x' hx' h' =>
        hmax x' ⟨hx', ExtRelOn.trans hpy h'⟩ (ExtRelOn.trans h h')⟩
  · have base : ∃ y ∈ A.regDeSitter, ExtRel A ε y p :=
      hp.elim (fun hp => ⟨p, hp, .of_leaf (isoFutLeafRel_refl hp)⟩) fun hp => (out p hp).2
    rcases {x | x ∈ sTwo A ∧ ExtRel A ε x p}.eq_empty_or_nonempty with hF | hF
    · obtain ⟨y, hy, h⟩ := base
      exact ⟨y, hy, h, fun x hx h' => (eq_empty_iff_forall_notMem.1 hF) x ⟨hx, ExtRelOn.trans h' h⟩⟩
    · obtain ⟨x, hxF, hmax⟩ := exists_maximal_of_finite (R := fun a b => ExtRel A ε b a)
        (fun h h' => ExtRelOn.trans h' h) ((finite_sTwo hA).subset fun x h => h.1) hF
        fun x h => hno x ⟨(mem_region_iff hε hT h.2).2 hpT, h.1⟩
      obtain ⟨y, hy, h⟩ := (out x hxF.1).2
      have hpy := ExtRelOn.trans h hxF.2
      exact ⟨y, hy, hpy, fun x' hx' h' =>
        hmax x' ⟨hx', ExtRelOn.trans h' hpy⟩ (ExtRelOn.trans h' h)⟩

/-- An end of `T` is not a point of `S₂`. -/
theorem IsEnd.notMem_sTwo (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) {b : Bool}
    (h : IsEnd A T b z) : z ∉ sTwo A := by
  haveI := hA.1.t2Space
  rintro hz
  rcases h with ⟨-, L, _, C, hC, ht⟩ | ⟨hzT, -⟩
  · obtain ⟨L', _, C', hC', -, hd⟩ := hz
    rw [hC.linkType_eq hC', GammaLinkCircle.hasType_iff.1 ht] at hd
    cases b <;> exact absurd hd (by decide)
  · refine hzT.2 ?_
    rw [(hA.isOpen_of_mem_dsRegions hT).interior_eq]
    haveI := hA.1.locallyConnectedSpace
    obtain ⟨u, hu, huT⟩ := mem_closure_iff.1 hzT.1 _ (A.isOpen_dsPart.connectedComponentIn (x := z))
      (mem_connectedComponentIn (sTwo_subset_dsPart hz))
    obtain ⟨t, -, rfl⟩ := hT
    rw [connectedComponentIn_eq huT, ← connectedComponentIn_eq hu]
    exact mem_connectedComponentIn (sTwo_subset_dsPart hz)

/-- **The ends of the extended half-leaves of a de Sitter region.** `Σ` a compact singular HS-surface, `ε = ±1`, `T` a
de Sitter region with no closed causal curve contained in `T` and no closed extended `ε`-leaf through a point of `S₂`,
every point of `T ∩ 𝒮` BTZ-like or in `S₂`, `p ∈ T` regular or in `S₂`. The extended future `ε`-half-leaf of `p` has
exactly one end, which is an end of `T` of sign `+`, and the past one exactly one, an end of `T` of sign `−`. -/
theorem leaf_ends [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ¬ HasClosedExtLeafIn A ε T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ z, IsEnd A T true z ∧ ExtFutureEnd A ε p z ∧ ∀ z', ExtFutureEnd A ε p z' → z' = z) ∧
      ∃ z, IsEnd A T false z ∧ ExtPastEnd A ε p z ∧ ∀ z', ExtPastEnd A ε p z' → z' = z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hbox := sTwo_box (A := A) hε
  obtain ⟨⟨w, hwd, hw, hwS⟩, w', hwd', hw', hwS'⟩ := exists_last hA hε hT hx hpT hp
  have hS : ∀ x ∈ sTwo A, x ∉ A.regDeSitter := fun x hx => notReg_of_box hbox hx
  constructor
  · have hwT := (mem_region_iff hε hT hw).1 hpT
    have heq : {u | ExtRel A ε w u} = {u | A.IsoFutLeafRel ε w u} := by
      ext u
      refine ⟨fun h => (head_or hε hbox h hwd).resolve_right fun ⟨x, hx, h1, _⟩ =>
        hwS x hx (.single (.enter hx h1)), .of_leaf⟩
    obtain ⟨y, hy, hyp⟩ := (closure_extHalfLeaf_meets hε hT hc hx hwT hwd).1
    rw [heq] at hy
    have hyT := closure_mono (future_subset hε hT hwT) hy
    have fin : ∀ {z}, IsEnd A T true z → FutureEnd A ε w z → ∃ z, IsEnd A T true z ∧ ExtFutureEnd A ε p z ∧
        ∀ z', ExtFutureEnd A ε p z' → z' = z := fun {z} h h' =>
      ⟨z, h, ⟨IsEnd.notMem_sTwo hA hT h, w, hwd, hw, h'⟩, fun z' hz' =>
        ExtFutureEndOn.unique hε hbox ⟨IsEnd.notMem_sTwo hA hT h, w, hwd, hw, h'⟩ hz'⟩
    have hph : y ∈ A.photonPart → ∃ z, IsEnd A T true z ∧ ExtFutureEnd A ε p z ∧
        ∀ z', ExtFutureEnd A ε p z' → z' = z := fun hph => by
      obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hA hph
      cases b
      · exact absurd hy (past_at_photon hε hT hyT hb w).2
      · exact fin (Or.inr ⟨mem_frontier hT hyT hph, hb⟩) ((future_at_photon hε hT hyT hb w).1 hy)
    rcases hyp with h | ⟨hys, hy2⟩
    · exact hph h
    rcases mem_or_photon_of_closure hT hyT with h | h
    · obtain ⟨L, _, C, hC, h' | h'⟩ := (hs y ⟨h, hys⟩).resolve_right hy2
      · exact absurd hy (LeafSink.notMem_closure_future_btzPast hC h' hε)
      · exact fin (Or.inl ⟨h, L, inferInstance, C, hC, h'⟩)
          (LeafSink.futureEnd_of_mem_closure_btzFuture hC h' hε hy)
    · exact hph h
  · have hwT := (mem_region_iff hε hT hw').2 hpT
    have heq : {u | ExtRel A ε u w'} = {u | A.IsoFutLeafRel ε u w'} := by
      ext u
      refine ⟨fun h => ?_, .of_leaf⟩
      rcases head_or (A := antipodal A) (neg_sq_eq_one hε) (box_antipodal hε hbox)
        ((extRelOn_antipodal_iff hε).2 h) (by rwa [regDeSitter_antipodal]) with h1 | ⟨x, hx, h1, -⟩
      · exact (isoFutLeafRel_antipodal_iff hε).1 h1
      · rw [futureEnd_antipodal hε] at h1
        exact absurd (.single (.leave hx h1)) (hwS' x hx)
    obtain ⟨y, hy, hyp⟩ := (closure_extHalfLeaf_meets hε hT hc hx hwT hwd').2
    rw [heq] at hy
    have hyT := closure_mono (past_subset hε hT hwT) hy
    have fin : ∀ {z}, IsEnd A T false z → PastEnd A ε w' z → ∃ z, IsEnd A T false z ∧ ExtPastEnd A ε p z ∧
        ∀ z', ExtPastEnd A ε p z' → z' = z := fun {z} h h' =>
      ⟨z, h, ⟨IsEnd.notMem_sTwo hA hT h, w', hwd', hw', h'⟩, fun z' hz' =>
        ExtPastEndOn.unique hε hbox ⟨IsEnd.notMem_sTwo hA hT h, w', hwd', hw', h'⟩ hz'⟩
    have hph : y ∈ A.photonPart → ∃ z, IsEnd A T false z ∧ ExtPastEnd A ε p z ∧
        ∀ z', ExtPastEnd A ε p z' → z' = z := fun hph => by
      obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hA hph
      cases b
      · exact fin (Or.inr ⟨mem_frontier hT hyT hph, hb⟩) ((past_at_photon hε hT hyT hb w').1 hy)
      · exact absurd hy (future_at_photon hε hT hyT hb w').2
    rcases hyp with h | ⟨hys, hy2⟩
    · exact hph h
    rcases mem_or_photon_of_closure hT hyT with h | h
    · obtain ⟨L, _, C, hC, h' | h'⟩ := (hs y ⟨h, hys⟩).resolve_right hy2
      · exact fin (Or.inl ⟨h, L, inferInstance, C, hC, h'⟩)
          (LeafSink.pastEnd_of_mem_closure_btzPast hC h' hε hy)
      · exact absurd hy (LeafSink.notMem_closure_past_btzFuture hC h' hε)
    · exact hph h

/-- **The statement of the roadmap for a regular `p ∈ T`**, all clauses. `Σ` a compact singular HS-surface, `ε = ±1`, `T` a
de Sitter region with no closed causal curve contained in `T` and no closed extended `ε`-leaf, every point of
`T ∩ 𝒮` BTZ-like or in `S₂`. (i) The points of `S₂` after `p`, and those before `p`, are finitely many; (ii) `x ⇝ x` for
no `x ∈ T ∩ S₂`; (iii) two regular points after `p` are comparable, and so are two before `p`; (iv), (v) the future
and the past end. -/
theorem statement [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ¬ HasClosedExtLeafIn A ε T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter) :
    ({x ∈ sTwo A | ExtRel A ε p x}.Finite ∧ {x ∈ sTwo A | ExtRel A ε x p}.Finite) ∧
    (∀ x ∈ T ∩ sTwo A, ¬ ExtRel A ε x x) ∧
    ((∀ q ∈ A.regDeSitter, ∀ w ∈ A.regDeSitter, ExtRel A ε p q → ExtRel A ε p w →
        ExtRel A ε q w ∨ ExtRel A ε w q) ∧
      ∀ q ∈ A.regDeSitter, ∀ w ∈ A.regDeSitter, ExtRel A ε q p → ExtRel A ε w p →
        ExtRel A ε q w ∨ ExtRel A ε w q) ∧
    (∃ z, IsEnd A T true z ∧ ExtFutureEnd A ε p z ∧ ∀ z', ExtFutureEnd A ε p z' → z' = z) ∧
    ∃ z, IsEnd A T false z ∧ ExtPastEnd A ε p z ∧ ∀ z', ExtPastEnd A ε p z' → z' = z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have hbox := sTwo_box (A := A) hε
  have refl : ∀ {q w : M}, q ∈ A.regDeSitter → (q = w ∨ ExtRel A ε q w ∨ ExtRel A ε w q) →
      ExtRel A ε q w ∨ ExtRel A ε w q := fun hq h =>
    h.elim (fun he => he ▸ Or.inl (.of_leaf (isoFutLeafRel_refl hq))) id
  exact ⟨⟨(finite_sTwo hA).subset fun x h => h.1, (finite_sTwo hA).subset fun x h => h.1⟩,
    (no_closed_iff hε hT).1 hx, ⟨fun q hq w _ h h' => refl hq (comparable hε hbox h h'),
      fun q hq w _ h h' => refl hq (comparable_past hε hbox h h')⟩,
    leaf_ends hA hε hT hc hx hs hpT (Or.inl hp)⟩

/-- **The limit sets of the two extended half-leaves**, under the hypotheses of `leaf_ends`: an end of `T` of sign `+` for
the future one, an end of sign `−` for the past one. -/
theorem limitSets [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ¬ HasClosedExtLeafIn A ε T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hpT : p ∈ T) (hp : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ z, IsEnd A T true z ∧ limitSet (ExtRel A ε) p = {z}) ∧
      ∃ z, IsEnd A T false z ∧ limitSet (fun x y => ExtRel A ε y x) p = {z} := by
  haveI := hA.1.t2Space
  obtain ⟨⟨z, hz, h, -⟩, z', hz', h', -⟩ := leaf_ends hA hε hT hc hx hs hpT hp
  exact ⟨⟨z, hz, ExtFutureEndOn.limitSet_eq hε (sTwo_box hε) h⟩,
    z', hz', ExtPastEndOn.limitSet_eq hε (sTwo_box hε) h'⟩

/-- A de Sitter region all of whose singular points are BTZ-like or in `S₂` has a regular point. -/
theorem exists_regular (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : ∃ p ∈ T, p ∈ A.regDeSitter := by
  haveI := hA.1.t2Space
  by_cases h : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x
  · exact LeafEndsNoTachyon.exists_regular hA hT h
  · push Not at h
    obtain ⟨x, hx, hxb⟩ := h
    haveI := hA.1.locallyConnectedSpace
    have hx2 := (hs x hx).resolve_left hxb
    obtain ⟨H, hH⟩ := sTwo_box (A := A) (one_pow 2) x hx2
    obtain ⟨⟨y, hy, h1, h2⟩, -⟩ := hH.exists_axis
    have e := hH.futureEnd (one_pow 2) hy h1 h2
    exact ⟨y, (mem_region_iff (one_pow 2) hT (.single (.enter hx2 e))).2 hx.1,
      mem_reg_of_futureEnd (one_pow 2) e⟩

/-- **(I3) at a region that satisfies the hypotheses of `leaf_ends`** for one `ε`. -/
theorem dsEndsAt [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : DSEndsAt A T := by
  obtain ⟨p, hpT, hp⟩ := exists_regular hA hT hs
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := leaf_ends hA hε hT hc hx hs hpT (Or.inl hp)
  exact dsEndsAt_iff.2 ⟨⟨z', hz'⟩, z, hz⟩

/-- **(I3) for a compact singular HS-surface all of whose de Sitter regions satisfy the hypotheses of `leaf_ends`** for some
`ε`, which may depend on the region. -/
theorem dsEnds [CompactSpace M] (hA : IsSingularHSSurface M A)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : ThierryAssembly.DSEnds A := fun T hT => by
  obtain ⟨hc, ⟨ε, hε, hx⟩, hs⟩ := h T hT
  exact dsEndsAt hA hε hT hc hx hs

/-- **The hypothesis « no closed extended `ε`-leaf in `T` » is necessary**: under the other hypotheses of
`leaf_ends`, it holds iff the extended future half-leaf of every regular point of `T` has an end. -/
theorem ends_iff_no_closed [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) :
    (∀ p ∈ T, p ∈ A.regDeSitter → ∃ z, ExtFutureEnd A ε p z) ↔ ¬ HasClosedExtLeafIn A ε T := by
  haveI := hA.1.t2Space
  constructor
  · rintro h ⟨y, hyT, hy, x, hx, h1, h2⟩
    exact no_end_of_closed hε (sTwo_box hε) hx (ExtRelOn.trans h2 h1) h2 (h y hyT hy)
  · intro hx p hpT hp
    obtain ⟨⟨z, -, hz, -⟩, -⟩ := leaf_ends hA hε hT hc hx hs hpT (Or.inl hp)
    exact ⟨z, hz⟩

end Region

/-! ## 3. The leaf that leaves an apex of a suspension -/

section Apex

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A path of `M` read in the charts, near each parameter, as `g · [σ + v(t) n]` with `v` strictly decreasing,
is a past leaf ray (the dual of `GX.LeafSinkExtreme.isLeafRay_of_read`). -/
theorem isLeafRay_of_read_past (hε : ε ^ 2 = 1) {c : ℝ → M} (hc : Continuous c) (hi : InjOn c (Ici 0))
    {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {v : ℝ → ℝ} (hv : StrictAntiOn v (Ici 0))
    (h : ∀ s, 0 ≤ s → ∃ δ > 0, ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∀ t, 0 ≤ t →
      |t - s| < δ → c t ∈ e.source ∧ e (c t) = g • isoCurve ε σ (v t)) :
    IsLeafRay A 1 ε c := by
  refine ⟨hc.continuousOn, hi, fun s hs => ?_⟩
  obtain ⟨δ, hδ, e, he, g, hr⟩ := h s hs
  have h0 := hr s hs (by simpa using hδ)
  refine ⟨e, he, h0.1, by rw [h0.2]; exact (HS.smul_mem_piece_iff g).2 (isoCurve_mem_deSitter hε hσ _),
    δ, hδ, fun t ht hts =>
      ⟨(hr t ht hts).1, ?_, fun t' htt hts' => ⟨fun h => by norm_num at h, fun _ => ?_⟩⟩⟩
  · rw [(hr t ht hts).2, h0.2, ← smul_isoLeaf hε g (isoCurve_mem_deSitter hε hσ _),
      isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ _)]
    exact ⟨_, isoCurve_mem_isoLeaf ε σ _, rfl⟩
  · rw [(hr t ht hts).2, (hr t' (ht.trans htt) hts').2, dsLe_smul_iff, dsLe_isoCurve_iff hε hσ]
    exact hv.antitoneOn ht (ht.trans htt) htt

/-- `[cos t p + sin t w]` at `t = arg (a + b i)`, `b > 0`, is `[a p + b w]`; and `0 < t < π`. -/
theorem arcPt_arg {p : HS 2} {w : 𝕄} (hw : tpMk p w ≠ 0) {a b : ℝ} (hb : 0 < b) :
    (0 < Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) ∧
      Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I) < Real.pi) ∧
      arcPt p w (Complex.arg ((a : ℂ) + (b : ℂ) * Complex.I)) =
        rayNormalize p (a • (p : 𝕄) + b • w) := by
  set z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have him : z.im = b := by simp [z]
  have hre : z.re = a := by simp [z]
  have hz : z ≠ 0 := fun h => by rw [h, Complex.zero_im] at him; linarith
  have hθ0 : 0 < Complex.arg z := lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (him ▸ hb.le))
    fun h => by have := (Complex.arg_eq_zero_iff.1 h.symm).2; rw [him] at this; linarith
  have hθπ : Complex.arg z < Real.pi := Complex.arg_lt_pi_iff.2 (Or.inr (by rw [him]; exact hb.ne'))
  have hv : arcVec p w (Complex.arg z) = ‖z‖⁻¹ • (a • (p : 𝕄) + b • w) := by
    rw [arcVec, Complex.cos_arg hz, Complex.sin_arg, hre, him, smul_add, smul_smul, smul_smul,
      div_eq_inv_mul, div_eq_inv_mul]
  have hne : a • (p : 𝕄) + b • w ≠ 0 := fun h => arcVec_ne_zero p hw _ (by rw [hv, h, smul_zero])
  exact ⟨⟨hθ0, hθπ⟩, by rw [arcPt, hv, rayNormalize_smul_of_pos p hne (inv_pos.2 (norm_pos_iff.2 hz))]⟩

/-- **The leaf that leaves an apex goes to a photon.** `φ` an HS-isomorphism of an open set of `M` onto a
whole suspension `𝔢(L)`, `L` over a point of `dS²`, of degree `≥ 1`, and `x` the point over `p̄`; `M` Hausdorff.
There is a regular `q` whose past half-leaf ends at `x` and whose future one ends at a regular photon `z` of `∂ℍ²₊`. -/
theorem exists_leaf_from_apex [T2Space M] (hε : ε ^ 2 = 1) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hφ : A.IsIso Δ.suspStructure φ) (htgt : φ.target = univ)
    (hx : x ∈ φ.source) (h0 : BiSusp.ht (φ x) = 0) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hk : 1 ≤ C.linkType.degree) :
    ∃ q z, PastEnd A ε q x ∧ FutureEnd A ε q z ∧ z ∉ A.sing ∧ z ∈ A.regPiece .bdPlus := by
  haveI := C.nonempty
  have hxs : x ∈ A.sing := (hφ.1 x hx).1 (Or.inl h0)
  -- the direction of `n`, the direction of the `ε`-leaf at `p`
  set n : 𝕄 := isoDir ε (C.pt : 𝕄) with hn
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  obtain ⟨t, ht⟩ := linkCover_surjective C.pt θ (dirOf C.pt n)
  set s₀ := H.symm t with hs₀
  have hd : dirOf C.pt (Δ.vlift s₀) = dirOf C.pt n := by
    rw [Δ.dirOf_vlift, ← hH, H.apply_symm_apply, ht]
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hnull := isIsoNull_isoDir hε hq
  have hn0 : tpMk C.pt n ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h
    have hr' : Causal.Flat.minkQ n = r ^ 2 * Causal.Flat.minkQ (C.pt : 𝕄) := by
      rw [← Causal.Flat.minkQ_smul, hr]
    rw [hnull.2.1] at hr'
    have hr0 : r = 0 := by
      by_contra hne
      have := mul_pos (pow_pos (abs_pos.2 hne) 2) hq
      rw [sq_abs] at this; linarith
    refine hnull.2.2.1 ?_
    rw [← hn, hr, hr0, zero_smul]
  have hw0 := Δ.tpMk_vlift_ne s₀
  set w := Δ.vlift s₀ with hwdef
  obtain ⟨a, b, hb, hw⟩ : ∃ a b : ℝ, 0 < b ∧ n = a • (C.pt : 𝕄) + b • w := by
    have h1 := congrArg (Subtype.val) hd
    rw [coe_dirOf _ hw0, coe_dirOf _ hn0] at h1
    set α := ‖tpMk C.pt n‖ with hα
    set β := ‖tpMk C.pt w‖ with hβ
    have hα0 : 0 < α := norm_pos_iff.2 hn0
    have hβ0 : 0 < β := norm_pos_iff.2 hw0
    have h2 : tpMk C.pt (n - (α * β⁻¹) • w) = 0 := by
      have e : tpMk C.pt (n - (α * β⁻¹) • w) = tpMk C.pt n - (α * β⁻¹) • tpMk C.pt w := rfl
      rw [e, mul_smul, h1, smul_smul, mul_inv_cancel₀ hα0.ne', one_smul, sub_self]
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h2
    exact ⟨r, α * β⁻¹, mul_pos hα0 (inv_pos.2 hβ0), by rw [← hr, sub_add_cancel]⟩
  -- the angle of `[(1 − u) p + u n]`
  set Θ : ℝ → ℝ := fun u => Complex.arg (((1 - u + u * a : ℝ) : ℂ) + ((u * b : ℝ) : ℂ) * Complex.I) with hΘ
  have hΘm : ∀ u, 0 < u → 0 < Θ u ∧ Θ u < Real.pi := fun u hu => (arcPt_arg hw0 (mul_pos hu hb)).1
  have hread : ∀ u, 0 < u → arcPt C.pt w (Θ u) = rayNormalize C.pt ((1 - u) • (C.pt : 𝕄) + u • n) :=
    fun u hu => by
      rw [(arcPt_arg hw0 (mul_pos hu hb)).2, hw]
      congr 1
      module
  have hread' : ∀ u, 0 < u → u < 1 → arcPt C.pt w (Θ u) = isoCurve ε C.pt (u / (1 - u)) := fun u h1 h2 => by
    have h3 : 0 < 1 - u := by linarith
    have e : (1 - u) • (C.pt : 𝕄) + u • n = (1 - u) • ((C.pt : 𝕄) + (u / (1 - u)) • n) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h3.ne']
    rw [hread u h1, e, rayNormalize_smul_of_pos _ (add_smul_isoDir_ne_zero hε hp _) h3]
    rfl
  have hΘc : ∀ u, 0 ≤ u → ContinuousAt Θ u := fun u hu => by
    have h1 : ContinuousAt (fun u : ℝ => ((1 - u + u * a : ℝ) : ℂ) + ((u * b : ℝ) : ℂ) * Complex.I) u := by
      fun_prop
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg ?_) h1
    rcases hu.eq_or_lt with rfl | hu
    · exact Or.inl (by simp)
    · exact Or.inr (by simpa using ⟨hu.ne', hb.ne'⟩)
  have hΘ0 : Θ 0 = 0 := by simp [Θ]
  have hin : ∀ s, conePt Δ s₀ s ∈ φ.target := fun s => by rw [htgt]; trivial
  have hsymm : Continuous φ.symm := by
    have := φ.continuousOn_symm; rw [htgt] at this; exact continuousOn_univ.1 this
  -- the two halves of the leaf, for a parameter `u r ∈ ]0, 1[`
  have ray : ∀ u : ℝ → ℝ, Continuous u → (∀ r, 0 < u r ∧ u r < 1) → InjOn u (Ici 0) →
      Continuous (fun r => φ.symm (conePt Δ s₀ (Θ (u r)))) ∧
      InjOn (fun r => φ.symm (conePt Δ s₀ (Θ (u r)))) (Ici 0) ∧
      ∀ s, 0 ≤ s → ∃ δ > 0, ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∀ t, 0 ≤ t → |t - s| < δ →
        φ.symm (conePt Δ s₀ (Θ (u t))) ∈ e.source ∧ e (φ.symm (conePt Δ s₀ (Θ (u t)))) =
          g • isoCurve ε C.pt (u t / (1 - u t)) := by
    intro u huc hu hinj
    have hTc : Continuous fun r => Θ (u r) := continuous_iff_continuousAt.2 fun r =>
      ContinuousAt.comp (hΘc _ (hu r).1.le) huc.continuousAt
    refine ⟨hsymm.comp (continuous_conePt Δ continuous_const hTc), fun r hr r' hr' he => ?_, fun s _ => ?_⟩
    · have h1 := congrArg BiSusp.ht (φ.symm.injOn (hin _) (hin _) he)
      have m := hΘm _ (hu r).1
      have m' := hΘm _ (hu r').1
      rw [ht_conePt Δ s₀ m.1 m.2, ht_conePt Δ s₀ m'.1 m'.2] at h1
      have h2 := (hread' _ (hu r).1 (hu r).2).symm.trans
        ((congrArg (arcPt C.pt w) h1).trans (hread' _ (hu r').1 (hu r').2))
      have h3 := isoCurve_injective hε hp h2
      have e1 : 0 < 1 - u r := by linarith [(hu r).2]
      have e2 : 0 < 1 - u r' := by linarith [(hu r').2]
      rw [div_eq_div_iff e1.ne' e2.ne'] at h3
      exact hinj hr hr' (by linarith)
    · obtain ⟨e, he, g, δ, hδ, h⟩ := exists_chart_path hφ (S := fun _ => s₀) (T := fun r => Θ (u r))
        continuous_const hTc (fun r => hΘm _ (hu r).1) (fun r => hin _) s
      exact ⟨δ, hδ, e, he, g, fun t _ hts =>
        ⟨(h t hts).1, by rw [(h t hts).2, ← hwdef, hread' _ (hu t).1 (hu t).2]⟩⟩
  have hden : ∀ r : ℝ, 0 < 1 + |r| := fun r => by positivity
  set u : ℝ → ℝ := fun r => 1 / 2 / (1 + |r|) with hu
  have huc : Continuous u := continuous_const.div (by fun_prop) fun r => (hden r).ne'
  have hu1 : ∀ r, 0 < u r ∧ u r ≤ 1 / 2 := fun r =>
    ⟨div_pos (by norm_num) (hden r), div_le_self (by norm_num) (by linarith [abs_nonneg r])⟩
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_abs_atTop_atTop)
  have hua : StrictAntiOn u (Ici 0) := fun r hr r' hr' h => by
    simp only [u, abs_of_nonneg (show (0 : ℝ) ≤ r from hr), abs_of_nonneg (show (0 : ℝ) ≤ r' from hr')]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [show (0 : ℝ) ≤ r from hr]) (by linarith)
  have hmono : ∀ {a b : ℝ}, a < b → b < 1 → a / (1 - a) < b / (1 - b) := fun {a b} h1 h2 => by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hu0 : u 0 = 1 / 2 := by simp [u]
  obtain ⟨c1, i1, r1⟩ := ray u huc (fun r => ⟨(hu1 r).1, by linarith [(hu1 r).2]⟩) hua.injOn
  obtain ⟨c2, i2, r2⟩ := ray (fun r => 1 - u r) (continuous_const.sub huc)
    (fun r => ⟨by linarith [(hu1 r).2], by linarith [(hu1 r).1]⟩)
    fun r hr r' hr' h => hua.injOn hr hr' (by simpa using h)
  have R1 := isLeafRay_of_read_past hε c1 i1 hp
    (fun r hr r' hr' h => hmono (hua hr hr' h) (by linarith [(hu1 r).2])) r1
  have R2 := LeafSinkExtreme.isLeafRay_of_read hε c2 i2 hp
    (fun r hr r' hr' h => hmono (show 1 - u r < 1 - u r' by linarith [hua hr hr' h])
      (by linarith [(hu1 r').1])) r2
  -- the end `z`
  have hz1 := hΘm 1 one_pos
  set z := φ.symm (conePt Δ s₀ (Θ 1)) with hz
  have hzs : z ∉ A.sing := fun h => by
    have := (hφ.1 z (φ.map_target (hin _))).2 h
    rw [hz, φ.right_inv (hin _)] at this
    exact conePt_notMem_poles Δ s₀ hz1.1 hz1.2 this
  have hzb : z ∈ A.regPiece .bdPlus := by
    obtain ⟨e, he, g, δ, hδ, h'⟩ := exists_chart_path hφ (S := fun _ => s₀) (T := fun _ => Θ 1)
      continuous_const continuous_const (fun _ => hz1) (fun r => hin _) 0
    obtain ⟨h1, h2⟩ := h' 0 (by simpa using hδ)
    refine ⟨e, he, h1, ?_⟩
    rw [h2, HS.smul_mem_piece_iff, ← hwdef, hread 1 one_pos, sub_self, zero_smul, zero_add, one_smul]
    exact isoField_mem_bdPlus hε hp
  have hzd := notMem_regDeSitter_of_bdPlus hzb
  have l1 : Tendsto (fun r => φ.symm (conePt Δ s₀ (Θ (u r)))) atTop (𝓝 x) := by
    refine tendsto_symm_conePt hx h0 (S := fun _ => s₀) (T := fun r => Θ (u r))
      (fun r => hΘm _ (hu1 r).1) ?_
    have := (hΘc 0 le_rfl).tendsto.comp hut
    rwa [hΘ0] at this
  have l2 : Tendsto (fun r => φ.symm (conePt Δ s₀ (Θ (1 - u r)))) atTop (𝓝 z) := by
    have h1 : Tendsto (fun r => Θ (1 - u r)) atTop (𝓝 (Θ 1)) := by
      have h2 : Tendsto (fun r => 1 - u r) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hut
      exact (hΘc 1 zero_le_one).tendsto.comp h2
    have h3 : Continuous fun s => φ.symm (conePt Δ s₀ s) :=
      hsymm.comp (continuous_conePt Δ (S := fun _ => s₀) (T := fun s => s) continuous_const continuous_id)
    exact (h3.tendsto _).comp h1
  have hxd : x ∉ (antipodal A).regDeSitter := by
    rw [regDeSitter_antipodal]; exact fun h => ((A.mem_regDeSitter_iff).1 h).1 hxs
  have E1 := (R1.antipodal hε).futureEnd (neg_sq_eq_one hε) l1 hxd
  have E2 := R2.futureEnd hε l2 hzd
  rw [← pastEnd_eq hε] at E1
  refine ⟨_, z, E1, ?_, hzs, hzb⟩
  have e : φ.symm (conePt Δ s₀ (Θ (u 0))) = φ.symm (conePt Δ s₀ (Θ (1 - u 0))) := by
    rw [hu0]; norm_num
  exact e ▸ E2

/-- **No extended leaf comes back to such an apex.** -/
theorem not_self_of_apex [T2Space M] (hε : ε ^ 2 = 1) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hφ : A.IsIso Δ.suspStructure φ) (htgt : φ.target = univ)
    (hx : x ∈ φ.source) (h0 : BiSusp.ht (φ x) = 0) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hk : C.linkType.degree = 2) : ¬ ExtRel A ε x x := by
  intro h
  obtain ⟨q, z, h1, h2, h3, -⟩ := exists_leaf_from_apex hε hφ htgt hx h0 hp (by omega)
  have hxS : x ∈ sTwo A := ⟨L, inferInstance, C, ⟨Δ, φ, hx, hφ, h0⟩, hp, hk⟩
  have hqd := mem_reg_of_futureEnd hε h2
  exact no_end_of_closed hε (sTwo_box hε) hxS h h
    ⟨z, fun h => h3 (sTwo_subset_sing h), q, hqd, .single (.leave hxS h1), h2⟩

end Apex

/-! ## 4. Instances -/

section Instances

/-- **The hypotheses of `leaf_ends` at every de Sitter region and for both `ε`**, together. -/
structure Hyps {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  no_ccc : ¬ A.HasCCC
  no_closed : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x ∈ sTwo A, ¬ ExtRel A ε x x
  sing : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x ∨ x ∈ sTwo A

/-- **The conclusions**: (I3), and at every de Sitter region `T` the hypotheses and the conclusion of
`leaf_ends`, for both `ε`. -/
theorem Hyps.conclusion {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} (h : Hyps A) :
    ThierryAssembly.DSEnds A ∧ ∀ T ∈ A.dsRegions,
      (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T ∧ ∀ p ∈ T, p ∈ A.regDeSitter ∪ sTwo A →
        (∃ z, IsEnd A T true z ∧ ExtFutureEnd A ε p z ∧ ∀ z', ExtFutureEnd A ε p z' → z' = z) ∧
          ∃ z, IsEnd A T false z ∧ ExtPastEnd A ε p z ∧ ∀ z', ExtPastEnd A ε p z' → z' = z := by
  haveI := h.compact
  have h1 : ∀ T : Set M, ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T :=
    fun _ ⟨γ, h', _⟩ => h.no_ccc ⟨γ, h'⟩
  have h2 : ∀ T ∈ A.dsRegions, ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun T hT x hx =>
    h.sing x hx.2 (PhotonSides.dsRegions_subset hT hx.1)
  have h3 : ∀ (T : Set M) (ε : ℝ), ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T :=
    fun T ε hε ⟨_, _, _, x, hx, h', h''⟩ => h.no_closed ε hε x hx (ExtRelOn.trans h'' h')
  exact ⟨dsEnds h.surface fun T hT => ⟨h1 T, ⟨1, one_pow 2, h3 T 1 (one_pow 2)⟩, h2 T hT⟩,
    fun T hT => ⟨h1 T, h2 T hT, fun ε hε => ⟨h3 T ε hε, fun p hpT hp =>
      leaf_ends h.surface hε hT (h1 T) (h3 T ε hε) (h2 T hT) hpT hp⟩⟩⟩

/-- **Some extended half-leaf passes through each point `x ∈ S₂`**: a de Sitter region contains `x` and regular points
`p`, `q` such that the future half-leaf of `p` in the regular part ends at `x` and `p ⇝ x ⇝ q`; the end of the extended
one is not `x`. -/
theorem Hyps.passes {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} (h : Hyps A) {x : M}
    (hx : x ∈ sTwo A) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ T ∈ A.dsRegions, x ∈ T ∧ ∃ p ∈ T, ∃ q ∈ T, p ∈ A.regDeSitter ∧ q ∈ A.regDeSitter ∧
      FutureEnd A ε p x ∧ ExtRel A ε p x ∧ ExtRel A ε x q ∧
      ∃ z, z ≠ x ∧ IsEnd A T true z ∧ ExtFutureEnd A ε p z := by
  haveI := h.compact
  haveI := h.surface.1.t2Space
  haveI := h.surface.1.locallyConnectedSpace
  have hxd := sTwo_subset_dsPart hx
  have hT : connectedComponentIn A.dsPart x ∈ A.dsRegions := ⟨x, hxd, rfl⟩
  have hxT := mem_connectedComponentIn hxd
  obtain ⟨H, hH⟩ := sTwo_box hε x hx
  obtain ⟨⟨y, hy, h1, h2⟩, y', hy', h1', h2'⟩ := hH.exists_axis
  have e := hH.futureEnd hε hy h1 h2
  have e' := hH.pastEnd hε hy' h1' h2'
  have r : ExtRel A ε y x := .single (.enter hx e)
  have r' : ExtRel A ε x y' := .single (.leave hx e')
  have hyT := (mem_region_iff hε hT r).2 hxT
  have hyd := mem_reg_of_futureEnd hε e
  obtain ⟨⟨z, hz, hz', -⟩, -⟩ := ((h.conclusion.2 _ hT).2.2 ε hε).2 y hyT (Or.inl hyd)
  exact ⟨_, hT, hxT, y, hyT, y', (mem_region_iff hε hT r').1 hxT, hyd, mem_reg_of_pastEnd hε e',
    e, r, r', z, fun he => hz'.1 (he ▸ hx), hz, hz'⟩

/-- **`HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular.** -/
theorem hyps_hsPt : Hyps hsPt ∧ sTwo hsPt = {isoBasePt} := by
  refine ⟨⟨inferInstance, isSingularHSSurface_declareAt rfl base_mem_reg, not_hasCCC_hsPt,
    fun ε hε x hx h => ?_, fun x hx _ => Or.inr ?_⟩, sTwo_hsPt⟩
  · obtain ⟨d, hd, h1, h2⟩ := head_of_mem (sTwo_box hε) h hx hε
    have hxd := ((Relation.reflTransGen_iff_eq_or_transGen.1 h2).resolve_left fun he =>
      notReg_of_box (sTwo_box hε) hx (he ▸ hd))
    have e1 := extRel_hsPt_lt (.single (.leave hx h1))
    have := e1.2 (le_antisymm e1.1 (extRel_hsPt_lt hxd).1)
    exact notReg_of_box (sTwo_box hε) hx (this ▸ hd)
  · rw [sTwo_hsPt]
    have : x ∈ (ofHSSurface (HS 2)).sing ∪ {isoBasePt} := hx
    exact this.resolve_left (notMem_empty x)

/-- **The suspension of a circle over a point of `dS²`, of degree `2`** (space-like of either sign, or with trivial
holonomy): both apices are in `S₂`, and all the hypotheses hold. -/
theorem hyps_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2) :
    Hyps Δ.suspStructure ∧
      sTwo Δ.suspStructure = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} := by
  haveI := C.nonempty
  obtain ⟨h1, -, h3, h4⟩ := susp_basic Δ
  haveI := h3.1.t2Space
  have hp' : C.antipode.pt ∈ HS.piece 2 .deSitter := by
    rw [GammaLinkCircle.antipode_pt]; exact neg_mem_deSitter_iff'.2 hp
  have hk' : C.antipode.linkType.degree = 2 := by
    rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, hk]
  have hS : sTwo Δ.suspStructure = {BiSusp.north L, BiSusp.south L} := by
    refine Subset.antisymm (sTwo_subset_sing.trans h4.subset) ?_
    rintro x (rfl | rfl)
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, hp, hk⟩
    · exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, hp', hk'⟩
  refine ⟨⟨h1, h3, Δ.not_hasCCC_of_deSitter_of_ne_misner hp fun h => by rw [h] at hk; exact absurd hk (by decide),
    fun ε hε x hx => ?_, fun x hx _ => Or.inr (by rw [hS, ← h4]; exact hx)⟩, hS⟩
  rw [hS] at hx
  rcases hx with rfl | rfl
  · exact not_self_of_apex hε (isIso_refl _) rfl trivial rfl hp hk
  · exact not_self_of_apex hε Δ.isIso_flip rfl trivial
      (by show BiSusp.ht (BiSusp.flip (BiSusp.south L)) = 0; rw [BiSusp.flip_south]; rfl) hp' hk'

/-- **The instances**: the suspension of a circle of each space-like type of degree `2`, of either sign `c`; every
hypothesis holds, and some extended half-leaf passes through each apex. -/
theorem instances_spacelike (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.spacelike c 2) ∧ Hyps Δ.suspStructure ∧
      sTwo Δ.suspStructure = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
      ∀ x ∈ sTwo Δ.suspStructure, ∀ ε : ℝ, ε ^ 2 = 1 →
        ∃ T ∈ Δ.suspStructure.dsRegions, x ∈ T ∧ ∃ p ∈ T, ∃ q ∈ T, p ∈ Δ.suspStructure.regDeSitter ∧
          q ∈ Δ.suspStructure.regDeSitter ∧ FutureEnd Δ.suspStructure ε p x ∧
          ExtRel Δ.suspStructure ε p x ∧ ExtRel Δ.suspStructure ε x q ∧
          ∃ z, z ≠ x ∧ IsEnd Δ.suspStructure T true z ∧ ExtFutureEnd Δ.suspStructure ε p z := by
  have hq := isoBasePt_mem
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 _ hq).2 c 1 le_rfl
  replace hC : C.HasType (.spacelike c 2) := by simpa using hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h, hS⟩ := hyps_susp Δ (hpt ▸ hq) (by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl)
  exact ⟨L, inferInstance, C, Δ, hC, h, hS, fun x hx ε hε => h.passes hx hε⟩

/-- **A continuous time function excludes the closed extended leaves**: if no point of `S` is regular, and `τ : M → ℝ` is continuous at the points of
`S`, and non-decreasing along the leaves of the regular part, strictly between distinct points, then `x ⇝ x` for no
`x ∈ S`. (The argument of `GX.LeafExtended.extRel_hsPt_lt`.) -/
theorem no_self_of_time {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set M} {ε : ℝ}
    {τ : M → ℝ} (hε : ε ^ 2 = 1) (hc : ∀ x ∈ S, ContinuousAt τ x) (hS : ∀ x ∈ S, x ∉ A.regDeSitter)
    (leaf : ∀ x y, A.IsoFutLeafRel ε x y → τ x ≤ τ y ∧ (τ x = τ y → x = y)) {x : M} (hx : x ∈ S) :
    ¬ ExtRelOn A S ε x x := by
  have step : ∀ {x y}, ExtStep A S ε x y → τ x ≤ τ y ∧ (x ∈ S → τ x < τ y) := by
    intro x y h
    cases h with
    | leaf h => exact ⟨(leaf _ _ h).1, fun hx => absurd (isoLeafRel_regDeSitter hε h.isoLeafRel).1 (hS _ hx)⟩
    | enter hx h =>
      exact ⟨(lt_of_convergesTo h (hc _ hx) leaf).le, fun hy => absurd (mem_reg_of_futureEnd hε h) (hS _ hy)⟩
    | leave hx h =>
      have h1 := neg_lt_neg_iff.1 (lt_of_convergesTo (τ := fun x => -τ x) h (hc _ hx).neg fun a b h =>
        ⟨neg_le_neg (leaf _ _ h).1, fun h' => ((leaf _ _ h).2 (neg_injective h').symm).symm⟩)
      exact ⟨h1.le, fun _ => h1⟩
  have mono : ∀ {x y}, Relation.ReflTransGen (ExtStep A S ε) x y → τ x ≤ τ y := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (step h).1
  intro h
  obtain ⟨d, h1, h2⟩ := Relation.TransGen.head'_iff.1 h
  exact absurd ((step h1).2 hx) (not_lt.2 (mono h2))

/-- On the double of a de Sitter triangle the time of the fold does not decrease along a future causal path, and is
constant only if the two ends agree. -/
theorem fold_time_futPathRel (t : DSTriangle) {x y : t.DSDouble} (h : t.dsDoubleStructure.FutPathRel x y) :
    (dsHat (t.fold x)).1 ≤ (dsHat (t.fold y)).1 ∧ ((dsHat (t.fold x)).1 = (dsHat (t.fold y)).1 → x = y) := by
  obtain ⟨γ, T, hT, hγ, h0, h1⟩ := h
  have hloc := t.fold_time_local hγ
  have hmon : Monotone fun s => (dsHat (t.fold (γ s))).1 := monotone_of_local fun s =>
    (hloc s).imp fun δ h => ⟨h.1, fun a ha b hb hab => (h.2 a ha b hb hab).1⟩
  have hx : ∀ s, (dsHat (t.fold x)).1 ≤ (dsHat (t.fold (γ s))).1 := fun s => by
    have := hmon (min_le_left s 0)
    beta_reduce at this
    rwa [show γ (min s 0) = x from h0 _ (min_le_right _ _)] at this
  have hy : ∀ s, (dsHat (t.fold (γ s))).1 ≤ (dsHat (t.fold y)).1 := fun s => by
    have := hmon (le_max_left s T)
    beta_reduce at this
    rwa [show γ (max s T) = y from h1 _ (le_max_right _ _)] at this
  refine ⟨(hx 0).trans (hy 0), fun he => ?_⟩
  have hconst : ∀ s, (dsHat (t.fold (γ s))).1 = (dsHat (t.fold x)).1 := fun s =>
    le_antisymm ((hy s).trans he.ge) (hx s)
  have hlc : IsLocallyConstant γ := by
    refine (IsLocallyConstant.iff_eventually_eq γ).2 fun s => ?_
    obtain ⟨δ, hδ, H⟩ := hloc s
    have hs : s ∈ Ioo (s - δ) (s + δ) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    rcases le_total a s with has | has
    · exact (H a ha s hs has).2 ((hconst a).trans (hconst s).symm)
    · exact ((H s hs a ha has).2 ((hconst s).trans (hconst a).symm)).symm
  rw [← h0 0 le_rfl, ← h1 T le_rfl]
  exact hlc.apply_eq_of_preconnectedSpace 0 T

/-- **Instances with BTZ-like points and a tachyon in one region**: the double of every de Sitter triangle with time-like sides. Every
hypothesis holds; the one de Sitter region is the whole surface; it contains a point of `S₂` with a link of type
`.spacelike false 2`; and for both `ε` and every `x ∈ S₂`, a half-leaf of the regular part ends at `x`, and the extended one
ends at a point of type `.btzFuture`. (There is a point of type `.btzPast` too: `Hyps.conclusion` at `T = univ`, whose frontier is empty.) -/
theorem hyps_dsDouble (t : DSTriangle) :
    Hyps t.dsDoubleStructure ∧ t.dsDoubleStructure.dsRegions = {univ} ∧
      (∃ x ∈ sTwo t.dsDoubleStructure, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        t.dsDoubleStructure.IsApexLink x C ∧ C.HasType (.spacelike false 2)) ∧
      ∀ x ∈ sTwo t.dsDoubleStructure, ∀ ε : ℝ, ε ^ 2 = 1 →
        ∃ p ∈ t.dsDoubleStructure.regDeSitter, FutureEnd t.dsDoubleStructure ε p x ∧
          ∃ z, ExtFutureEnd t.dsDoubleStructure ε p z ∧
            ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
              t.dsDoubleStructure.IsApexLink z C ∧ C.HasType .btzFuture := by
  have mem2 : ∀ {x : t.DSDouble} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L},
      t.dsDoubleStructure.IsApexLink x C → C.HasType (.spacelike false 2) → x ∈ sTwo t.dsDoubleStructure :=
    fun {x L _ C} hC h => ⟨L, inferInstance, C, hC, degree_two_types.2 (Or.inr (Or.inl h))⟩
  have h : Hyps t.dsDoubleStructure := by
    refine ⟨inferInstance, t.isSingularHSSurface_double.1, t.noCCC_double, fun ε hε x hx => ?_, ?_⟩
    · refine no_self_of_time (τ := fun y => (dsHat (t.fold y)).1) hε (fun y _ => ?_)
        (fun y hy => notReg_of_box (sTwo_box hε) hy) (fun y z h => fold_time_futPathRel t h.futPathRel) hx
      exact continuous_fst.continuousAt.comp ((continuousAt_dsHat (by
        obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 0 < r ∧ (t.fold y : 𝕄) = r • t.foldV y :=
          ⟨_, inv_pos.2 (norm_pos_iff.2 (t.foldV_ne_zero y)), DSTriangle.coe_ray (t.foldV_ne_zero y)⟩
        show 0 < Causal.Flat.minkQ (t.fold y : 𝕄)
        rw [e, Causal.Flat.minkQ_smul]
        exact mul_pos (pow_pos hr 2) (t.minkQ_pos_of_mem_T (t.foldV_mem_T y) (t.foldV_ne_zero y)))).comp
        t.continuous_fold.continuousAt)
    · rintro _ ⟨i, rfl⟩ -
      obtain ⟨L, _, C, hC, -, (h | h) | ⟨h, -⟩⟩ := t.exists_isApexLink i
      · exact Or.inl ⟨L, inferInstance, C, hC, Or.inr h⟩
      · exact Or.inl ⟨L, inferInstance, C, hC, Or.inl h⟩
      · exact Or.inr (mem2 hC h)
  refine ⟨h, t.dsRegions_double, ?_, fun x hx ε hε => ?_⟩
  · obtain ⟨i, L, _, C, hC, hs, -⟩ := t.exists_tachyon_double
    exact ⟨_, mem2 hC hs, L, inferInstance, C, hC, hs⟩
  · obtain ⟨T, hT, -, p, -, q, -, hp, -, h1, -, -, z, -, hz, hz'⟩ := h.passes hx hε
    rw [t.dsRegions_double, mem_singleton_iff] at hT
    subst hT
    refine ⟨p, hp, h1, z, hz', ?_⟩
    rcases hz with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · rw [frontier_univ] at h; exact h.elim

/-- **A non-compact surface where two extended half-leaves have no end**: `GX.LeafExtended.Parabolic.surf`, a singular
HS-surface, positive in the convention of record, without closed causal curve, all of whose singular points are in
`S₂`, has a regular de Sitter point neither of whose extended `1`-half-leaves has an end. -/
theorem parabolic_no_end :
    IsSingularHSSurface Parabolic.Ann Parabolic.surf ∧ ¬ CompactSpace Parabolic.Ann ∧
      Parabolic.surf.IsPositiveGlue ∧ ¬ Parabolic.surf.HasCCC ∧
      (∀ x ∈ Parabolic.surf.sing, x ∈ sTwo Parabolic.surf) ∧
      ∃ y ∈ Parabolic.surf.regDeSitter, (¬ ∃ z, ExtFutureEnd Parabolic.surf 1 y z) ∧
        ¬ ∃ z, ExtPastEnd Parabolic.surf 1 y z := by
  obtain ⟨h1, -, ⟨y, -, hy, x, hx, h2, h3⟩, h4⟩ := Parabolic.second_alternative
  refine ⟨h1, Parabolic.not_compactSpace_ann, Parabolic.isPositiveGlue_surf, h4, fun x hx => ?_, y, hy, ?_, ?_⟩
  · rw [Parabolic.sTwo_surf]
    have : x ∈ Parabolic.ann.sing ∪ {Parabolic.x₀} := hx
    rwa [Parabolic.ann_sing, empty_union] at this
  · exact no_end_of_closed (one_pow 2) (sTwo_box (one_pow 2)) hx (ExtRelOn.trans h3 h2) h3
  · exact no_pastEnd_of_closed (one_pow 2) (sTwo_box (one_pow 2)) hx (ExtRelOn.trans h3 h2) h2

end Instances

end GX.LeafEndsGeneral
