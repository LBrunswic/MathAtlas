import GX.BBS.HSLeafEndsGeneral
import GX.BBS.HSTachyonPassage
import GX.BBS.HSHyphypRegular

/-!
# The regions of `dS²(Σ)` beside a circle of photons, with space-like points of degree `2`: the product by the extended leaves

Research target `T-bbs-ext-leaf-product` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 §§ 3, 5), a step towards
`bbscor:de_sitter_region_homeomorphic` and `bbsprop:hyphyp` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039, l.2056–2149). **No label
is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk.
> (l.2036–2038)
>
> According to Corollary~\ref{cor.Lclosed} every leaf of $\cF_{1}$ or $\cF_{2}$ is a closed
> line joining the two boundary components of $T$. (l.2072–2073)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `S₂ = sTwo A` the points with a link at a point of `dS²`
of degree `2`, `p ⇝ q` the relation `ExtRel A ε p q`: the oriented `ε`-leaves continued through `S₂` (`GX.BBS.HSLeafExtended`); `b` is a sign,
`true` for the future. `ExtEndsAt A b ε p z`: `z` is the end of the extended `ε`-half-leaf of sign `b` of `p`, that is
`GX.LeafEndsGeneral.ExtFutureEnd A ε p z` for `b = true`, `ExtPastEnd A ε p z` for `b = false`. `IsBTZOfSign A b x`: `x` has a link of type
`.btzFuture`, resp. `.btzPast`. `T° = deBTZ A T`: `T` minus its BTZ-like points. The points of `S₂` are in `T°`.

* **The hypotheses (H)**, for one `ε`: `Σ` a compact singular HS-surface, no photon of degree `≥ 4`, `T ∈ A.dsRegions`, no closed causal
  curve contained in `T`, no closed extended `ε`-leaf in `T` (`¬ HasClosedExtLeafIn A ε T`), every point of `T ∩ 𝒮` BTZ-like or in `S₂`, `Z` a
  component of the non-isolated photons with a point of sign `b` in `closure T`. `Hypotheses A T Z b`: (H) for both `ε`.
* **The conclusion** `ExtRegionOver A T Z b ε`: every extended `ε`-half-leaf of sign `b` of a point of `T°` ends in `Z` (`ends`); every
  `z ∈ Z` is such an end, and the points of `Σ` whose end of sign `b` is `z` are in `T°` (`onto`); `T` has no BTZ-like point of sign `b`
  (`no_btz`), and at most one BTZ-like point, of the other sign (`btz`); there is `Ψ : T° ≃ₜ Z × ℝ` whose first component is the end of sign
  `b`, with `p ⇝ p′` iff `p ≠ p′` or `p ∉ S₂`, the first components agree and the second does not decrease from `p` to `p′` (`product`); if
  `Z ≃ₜ Circle`, `T°` is an open annulus (`annulus`).
* **The theorem** `extRegionOver`: (H) for `ε` gives `ExtRegionOver A T Z b ε`, for the same `ε`. `Hypotheses.over`: the statement of the
  roadmap, for both `ε`. `exists_sign`: when no photon has degree `≥ 4`, every component of the non-isolated photons that meets `closure T` has
  a point of some sign `b` in `closure T`.
* **Without a circle of photons.** `subsingleton_btz`: under (H) without its clauses on `Z` and on the degrees, `T` has at most one BTZ-like
  point of each sign. `extEndsAt_btz`: under the same hypotheses, if `x ∈ T` is BTZ-like of sign `b`, all the extended `ε`-half-leaves of
  sign `b` of `T°` end at `x`.
* **The order.** `Le A S ε`: `x = y` or `x ⇝ y`, with a set `S` in place of `S₂`; `Seg A S ε x y = {w | x ≤ w ≤ y}`. `Ordered A S ε U`: `U ⊆
  A.regDeSitter ∪ S` is a union of extended leaves, every point of `S` has arbitrarily small flow boxes, `⇝` is antisymmetric on `U`, and `x ⇝ x` for
  no `x ∈ U ∩ S`. `Ordered.seg_closed`: if moreover the future half-leaf of every regular point of `U` converges and `M` is Hausdorff, the segments
  `Seg A S ε p q`, `p ∈ U`, `p ≤ q`, are closed and connected.
* **Rectangles** (here and in the next two items `M` is Hausdorff). `Rect A S ε U Φ`: a chart `Φ = (label, height)` whose plaques are segments of extended leaves. `exists_rect_regular`,
  `rect_of_isFlowBox`: at the regular points of `U` (open), and at those of `S` from a flow box contained in `U`; in the latter the label is
  continuous across the leaf through the point of `S`.
* **No return.** `NoReturn A S ε y`: the segments whose ends are near `y` stay near `y`. `Rect.transport`: it passes from a point of a plaque to
  another one. `Ordered.noReturn`: it holds at every point of `U`, those of `S` included, if `U` is open and every extended future half-leaf of
  `U` has an end, away from `S`, with the sink property (`Ends`).
* **The product** `exists_product`, for `U` and `S` as above and a set `Z` of ends; `region_core`, the region in future form.
* **Instances.** `instance_hsPt`: `HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular, `T = dS²`, `Z = ∂ℍ²₊` or `∂ℍ²₋`, a circle, the
  declared point in `T ∩ S₂`. `instance_susp`: the suspension of every circle over a point of `dS²` of degree `2`: one region `T` contains both apices,
  which are in `S₂`, and for each `b` it has a `Z` with `Hypotheses A T Z b`; `instance_spacelike`: such circles of type `.spacelike c 2` exist, for
  both `c`. In all of them `T° = T`. `apices_one_region`: the two apices are in one region, for every circle over a point of `dS²` of degree `≥ 1`.
  `exists_hypotheses`: under `GX.LeafEndsGeneral.Hyps`, if `𝒮 ⊆ S₂`, every region has a `Z` with `Hypotheses A T Z b`, for each `b`.

## Proof

(1) `⇝` is antisymmetric on `T°`, and two points after, or before, a point are comparable (`GX.LeafEndsGeneral.eq_of_extRel_cycle`, `comparable`).
A segment is a finite chain of arcs, of half-leaves with their end in `S`, and of their duals, each closed and connected; so it is closed and
connected. (2) In a rectangle the segment between two points of a plaque is the piece of the plaque between them (`Rect.seg_plaque`): the piece is
connected, and the part of it before a point `w` of the segment and the part after `w` are closed, so `w` is on it. (3) « No return » holds at a
regular point whose half-leaf ends outside `S₂`, at a point with the sink property, by `GX.RegionAnnulus.label_local`. It is carried backwards by rectangles: let `y`, `y′` be on one
plaque and `u ≤ u′` near `y`, on the plaques `k`, `k′`; the points `v`, `v′` of these plaques at the height of `y′` are near `y′`. If `u′ ≤ v`, then `u′` is on the
plaque `k` by (2); if `v ≤ u′ ≤ v′`, the segment from `v` to `v′` returns near `y`, away from `y′`. The flow box at a point of `S₂` is such a rectangle, so the
passage through a tachyon needs no other argument. (4) So the label of a rectangle and the end determine each other near each point, and
`GX.RegionAnnulus.exists_lineBox_of_label` gives the boxes, at the points of `S₂` as at the regular ones. The end is continuous: the extended
half-leaves of the points near `p` come near the end `z` of that of `p` (`GX.LeafEndsGeneral.ExtFutureEndOn.eventually_near`), at a regular point, and `z` has the sink
property. `T°` is connected; so the ends which are photons are in one component, `Z`. (5) Two extended half-leaves with one end `z ∈ Z` contain half-leaves of
the regular part that end at `z`, which are on one leaf (`GX.RegionAnnulus.ends_at_circle_point`). The fibres are connected by (1), `T°` is Hausdorff:
`GX.LineFoliation.isOpenOrder_of_t2`, `exists_homeomorph_of_local`. (6) For the past, the antipodal structure, with the same set `S₂`.

## Hypothesis checklist

| roadmap (T-bbs-ext-leaf-product) / BBS | here |
|---|---|
| `A` a singular HS-surface on a compact `M`, `T ∈ A.dsRegions` | ✓ carried |
| no photon of degree `≥ 4` | ✓ carried; « one leaf ends at each point of `Z` » fails without it, already when `𝒮 ∩ T = ∅`: `GX.RegionAnnulus.degree_needed` |
| no closed causal curve contained in `T` (l.2044) | ✓ carried |
| `¬ HasClosedExtLeafIn A ε T` for `ε = 1` and `ε = −1` | ⚠ weakened in `extRegionOver`: only for the `ε` of the conclusion; **not printed**; necessary for the ends (`GX.LeafEndsGeneral.ends_iff_no_closed`) |
| every point of `T ∩ 𝒮` BTZ-like or in `S₂` | ✓ carried; it is not a clause of l.2022–2039 |
| `Z ∈ nonisolatedComponents A.photonPart` meeting `closure T`, of sign `b` | ✓ carried: `Z` has a point of sign `b` in `closure T`; `exists_sign` |
| no BTZ-like point of sign `b`, at most one of the other sign | ✓ `no_btz`, `btz` |
| `Ψ : T° ≃ₜ Z × ℝ`, for `ε = ±1` | ✓ `product` |
| `p ⇝ p′` iff `p ≠ p′` or `p ∉ S₂`, … | ✓ `product`; at `p = p′ ∈ S₂` both sides fail, at `p = p′` regular both hold |
| `Z` homeomorphic to `Circle` ⇒ `T°` an open annulus | ✓ `annulus` |
| not in the roadmap | added: `onto`; `extEndsAt_btz` |
| positive, causal, connected (l.1862, l.2022–2024) | ⚠ weakened: not used beyond the hypotheses above |
| the two instances | ✓ `instance_hsPt`, `instance_spacelike` |

## SCOPE (disclosed)

* **(a) Not `bbscor:de_sitter_region_homeomorphic`.** Only the regions beside a component of the non-isolated photons are treated, except in `subsingleton_btz` and `extEndsAt_btz`; the hypothesis that `T`
  contains no closed extended `ε`-leaf is added (it follows from the others if every point of `T ∩ S₂` is positive in the convention of record and has a link of non-trivial holonomy: `GX.TachyonCycle.extRegionOver_of_positive`); the Misner points, and the points of `T` over `dS²` of a degree
  other than `2` that are not BTZ-like, are excluded by hypothesis (this holds on a singular HS-surface if `T` contains no closed causal curve and no point of `T ∩ 𝒮` has degree `≥ 4`: `GX.MisnerNear.sing_of_region`); and when `T` has a BTZ-like point what is proved here is that `T°` is an annulus. (Under (H), if `Z` is a circle, `T` is then an open disc: `GX.RegionShapesTachyon.shape_of_adjacent`; the regions beside no such component:
  `GX.RegionShapesTachyon.dsShape`.)
* **(b) The circle.** That `Z` is homeomorphic to `Circle` is a hypothesis of `annulus`. It is proved for `instance_hsPt`; for the suspensions it is not proved here: for a circle over a point of `dS²` of degree `2` and the region that contains the north apex, `GX.TurnTachyon.exists_circle_of_hypotheses` gives, for each `Z` with `Hypotheses A T Z b`, one homeomorphic to `Circle` with the same `T` and `b`.
* **(c) The other end.** The end of the sign other than `b` is not described: nothing is said of its component when it is a photon. (Under (H) it is one BTZ-like or extreme BTZ-like point, the end of all of `T°`, or on a component of the non-isolated photons over which `T` is fibred too:
  `GX.RegionShapesTachyon.end_cases`.)
* **(d) `Ψ`** is not unique, and depends on `ε`; no relation between those of the two foliations is stated. Only the first component of `Ψ` is given by the leaves.
* **(e) Extended leaves.** `⇝` is a definition of the library after l.2027–2028. `S₂` contains the regular points declared singular (type `.trivialHolonomy 2`), as in
  `instance_hsPt`. « But not differentially » (l.2028) is not treated.
* **(f) The instances** have no BTZ-like point: none here has a BTZ-like point, a point of `S₂` and a circle of photons together. For BTZ-like points and
  `T ∩ S₂ = ∅` see `GX.RegionAnnulus.instance_btz`; for a region with BTZ-like points and points of `S₂`, but no photon,
  `GX.LeafEndsGeneral.hyps_dsDouble`, to which `subsingleton_btz` and `extEndsAt_btz` apply.
* **(g) Signs.** Nothing depends on the signs of the points of `S₂`, in either convention of positivity.
* **(h) Names.** `Hypotheses`, `EndData`, `endData_future`, `endData_past`, `region_core`, `exists_product`, `subsingleton_btz` exist also in `GX.RegionAnnulus`:
  qualify them in a file that opens both namespaces. `Hypotheses` exists also in `GX.RegionShapes`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSLeafEndsGeneral`, `GX.BBS.HSRegionAnnulus`,
`GX.Topology.LineFoliation`, `GX.BBS.HSTachyonPassage` (`read_in_chart` only) and `GX.BBS.HSHyphypRegular` (`parts_declareAt`, for `instance_hsPt`); lean-causal
only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSink GX.SingularHSStructure
  GX.ApexFlowBox GX.LeafExtended GX.LeafSinkLight GX.LeafEndsGeneral

namespace GX.ExtLeafProduct

/-! ## 1. The order on the extended leaves, and its segments -/

section Order

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U V : Set M} {ε : ℝ}
  {a b p q w x y z u v t : M}

/-- **The order of the extended `ε`-leaves**: `x = y` or `x ⇝ y`. -/
def Le (A : SingularHSStructure M) (S : Set M) (ε : ℝ) : M → M → Prop :=
  Relation.ReflTransGen (ExtStep A S ε)

/-- **The segment** `{w | x ≤ w ≤ y}` of an extended leaf. -/
def Seg (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (x y : M) : Set M :=
  {w | Le A S ε x w ∧ Le A S ε w y}

theorem le_iff : Le A S ε x y ↔ x = y ∨ ExtRelOn A S ε x y := by
  rw [eq_comm]; exact Relation.reflTransGen_iff_eq_or_transGen

theorem Le.of_rel (h : ExtRelOn A S ε x y) : Le A S ε x y := h.to_reflTransGen

/-- **A set `U` of points on which the extended leaves are ordered**: `U ⊆ A.regDeSitter ∪ S` is a union of extended
`ε`-leaves, every point of `S` has arbitrarily small flow boxes, `⇝` is antisymmetric on `U`, and `x ⇝ x` for no `x ∈ U ∩ S`. -/
structure Ordered (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (U : Set M) : Prop where
  sq : ε ^ 2 = 1
  small : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ∃ H, IsFlowBox A ε x H ∧ H.source ⊆ V
  dom : U ⊆ A.regDeSitter ∪ S
  sat : ∀ {p q}, ExtRelOn A S ε p q → (p ∈ U ↔ q ∈ U)
  anti : ∀ {p q}, p ∈ U → ExtRelOn A S ε p q → ExtRelOn A S ε q p → p = q
  irr : ∀ {x}, x ∈ U → x ∈ S → ¬ ExtRelOn A S ε x x

theorem Ordered.box (O : Ordered A S ε U) : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H := fun x hx =>
  (O.small x hx univ univ_mem).imp fun _ h => h.1

theorem le_antipodal (hε : ε ^ 2 = 1) : Le (antipodal A) S (-ε) x y ↔ Le A S ε y x := by
  rw [le_iff, le_iff, extRelOn_antipodal_iff hε, eq_comm]

theorem seg_antipodal (hε : ε ^ 2 = 1) : Seg (antipodal A) S (-ε) x y = Seg A S ε y x := by
  ext w
  simp only [Seg, mem_setOf_eq, le_antipodal hε]
  exact and_comm

/-- The antipodal structure has the reversed order. -/
theorem Ordered.antipodal (O : Ordered A S ε U) : Ordered (antipodal A) S (-ε) U where
  sq := neg_sq_eq_one O.sq
  small := fun x hx V hV => (O.small x hx V hV).elim fun _ h => ⟨_, isFlowBox_antipodal O.sq h.1, h.2⟩
  dom := by rw [regDeSitter_antipodal]; exact O.dom
  sat := fun h => (O.sat ((extRelOn_antipodal_iff O.sq).1 h)).symm
  anti := fun hp h h' => O.anti hp ((extRelOn_antipodal_iff O.sq).1 h') ((extRelOn_antipodal_iff O.sq).1 h)
  irr := fun hx hs h => O.irr hx hs ((extRelOn_antipodal_iff O.sq).1 h)

theorem Ordered.mem_iff (O : Ordered A S ε U) (h : Le A S ε p q) : p ∈ U ↔ q ∈ U := by
  rcases le_iff.1 h with rfl | h
  · exact Iff.rfl
  · exact O.sat h

theorem Ordered.antisymm (O : Ordered A S ε U) (hp : p ∈ U) (h : Le A S ε p q) (h' : Le A S ε q p) :
    p = q := by
  rcases le_iff.1 h with h | h
  · exact h
  · rcases le_iff.1 h' with h' | h'
    · exact h'.symm
    · exact O.anti hp h h'

/-- Two points after `p` are comparable. -/
theorem Ordered.total [T2Space M] (O : Ordered A S ε U) (h : Le A S ε p q) (h' : Le A S ε p w) :
    Le A S ε q w ∨ Le A S ε w q := by
  rcases le_iff.1 h with rfl | h
  · exact Or.inl h'
  · rcases le_iff.1 h' with rfl | h'
    · exact Or.inr (.of_rel h)
    · rcases comparable O.sq O.box h h' with rfl | h | h
      · exact Or.inl .refl
      · exact Or.inl (.of_rel h)
      · exact Or.inr (.of_rel h)

/-- Two points before `p` are comparable. -/
theorem Ordered.total_past [T2Space M] (O : Ordered A S ε U) (h : Le A S ε q p) (h' : Le A S ε w p) :
    Le A S ε q w ∨ Le A S ε w q := by
  have := O.antipodal.total ((le_antipodal O.sq).2 h) ((le_antipodal O.sq).2 h')
  simp only [le_antipodal O.sq] at this
  exact this.symm

theorem Ordered.notReg (O : Ordered A S ε U) (hx : x ∈ S) : x ∉ A.regDeSitter := notReg_of_box O.box hx

/-- On a half-leaf that converges, the segments are the arcs. -/
theorem Ordered.seg_leaf [T2Space M] (O : Ordered A S ε U) (hp : p ∈ U) {c : ℝ → M} (h0 : c 0 = p)
    (hle : ∀ s, 0 ≤ s → ∀ s', 0 ≤ s' → (A.IsoFutLeafRel ε (c s) (c s') ↔ s ≤ s'))
    (him : c '' Ici 0 = {w | A.IsoFutLeafRel ε p w}) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    Seg A S ε (c s) (c r) = c '' Icc s r := by
  have hr := hs.trans hsr
  have hps : A.IsoFutLeafRel ε p (c s) := h0 ▸ (hle 0 le_rfl s hs).2 hs
  have hsd := (isoLeafRel_regDeSitter O.sq hps.isoLeafRel).2
  have hsU : c s ∈ U := (O.sat (.of_leaf hps)).1 hp
  have hsr' := (hle s hs r hr).2 hsr
  have hrU : c r ∈ U := (O.sat (.of_leaf hsr')).1 hsU
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : A.IsoFutLeafRel ε (c s) w := by
      rcases le_iff.1 h1 with rfl | h1
      · exact isoFutLeafRel_refl hsd
      · rcases head_or O.sq O.box h1 hsd with h3 | ⟨x, hx, h3, h4⟩
        · exact h3
        · exfalso
          have h5 : ExtRelOn A S ε (c r) x := .single (.enter hx (RegionAnnulus.futureEnd_of_later h3 hsr'))
          exact O.irr ((O.sat h5).1 hrU) hx (of_refl_trans (h4.trans h2) h5)
    obtain ⟨u, hu, rfl⟩ : w ∈ c '' Ici 0 := him ▸ isoFutLeafRel_trans hps h3
    rcases le_total u r with hur | hur
    · exact ⟨u, ⟨(hle s hs u hu).1 h3, hur⟩, rfl⟩
    · exact ⟨r, ⟨hsr, le_rfl⟩, O.antisymm hrU (.of_rel (.of_leaf ((hle r hr u hu).2 hur))) h2⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨.of_rel (.of_leaf ((hle s hs u (hs.trans hu.1)).2 hu.1)),
      .of_rel (.of_leaf ((hle u (hs.trans hu.1) r hr).2 hu.2))⟩

/-- The segment from `p` to the end `x ∈ S` of its half-leaf. -/
theorem Ordered.seg_enter [T2Space M] (O : Ordered A S ε U) (hp : p ∈ U) (hx : x ∈ S)
    (h : FutureEnd A ε p x) : Seg A S ε p x = insert x {w | A.IsoFutLeafRel ε p w} := by
  have hpx : ExtRelOn A S ε p x := .single (.enter hx h)
  have hxU := (O.sat hpx).1 hp
  have hpd := mem_reg_of_futureEnd O.sq h
  ext w
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_iff.1 h1 with rfl | h1
    · exact Or.inr (isoFutLeafRel_refl hpd)
    · rcases head_or O.sq O.box h1 hpd with h3 | ⟨x', hx', h3, h4⟩
      · exact Or.inr h3
      · obtain rfl := h.unique h3
        exact Or.inl (O.antisymm hxU h4 h2).symm
  · rintro (rfl | hw)
    · exact ⟨.of_rel hpx, .refl⟩
    · exact ⟨.of_rel (.of_leaf hw), .of_rel (.single (.enter hx (RegionAnnulus.futureEnd_of_later h hw)))⟩

/-- **The segments are closed and connected.** `hF`: the future half-leaf of every regular point of `U` converges. -/
theorem Ordered.seg_closed [T2Space M] (O : Ordered A S ε U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hp : p ∈ U) (h : Le A S ε p q) :
    IsClosed (Seg A S ε p q) ∧ IsPreconnected (Seg A S ε p q) := by
  -- the half-leaf with its end
  have enter : ∀ {A : SingularHSStructure M} {ε : ℝ} {a x : M}, Ordered A S ε U → a ∈ U → x ∈ S →
      FutureEnd A ε a x → IsClosed (Seg A S ε a x) ∧ IsPreconnected (Seg A S ε a x) := by
    intro A ε a x O ha hx h
    have hcl := ConvergesTo.closure_eq h
    rw [O.seg_enter ha hx h]
    refine ⟨by rw [← hcl]; exact isClosed_closure, ?_⟩
    rw [← hcl]
    obtain ⟨c, hc, -, -, him, -⟩ := h
    rw [← him]
    exact (isPreconnected_Ici.image c hc).closure
  have step : ∀ {a b : M}, a ∈ U → ExtStep A S ε a b →
      IsClosed (Seg A S ε a b) ∧ IsPreconnected (Seg A S ε a b) := by
    intro a b ha h
    cases h with
    | leaf h =>
      obtain ⟨t, c, hc, h0, hle, him, -⟩ := hF a ha (isoLeafRel_regDeSitter O.sq h.isoLeafRel).1
      obtain ⟨r, hr, rfl⟩ : b ∈ c '' Ici 0 := him ▸ h
      have := O.seg_leaf ha h0 hle him le_rfl hr
      rw [h0] at this
      rw [this]
      have hc' := hc.mono (fun s hs => hs.1 : Icc 0 r ⊆ Ici 0)
      exact ⟨(isCompact_Icc.image_of_continuousOn hc').isClosed, isPreconnected_Icc.image c hc'⟩
    | enter hx h => exact enter O ha hx h
    | leave hx h =>
      rw [← seg_antipodal O.sq]
      refine enter O.antipodal ((O.sat (.single (.leave hx h))).1 ha) hx ?_
      rwa [futureEnd_antipodal O.sq]
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have : Seg A S ε q q = {q} := by
      ext w
      exact ⟨fun h => (O.antisymm hp h.1 h.2).symm, fun h => by rw [mem_singleton_iff.1 h]; exact ⟨.refl, .refl⟩⟩
    rw [this]
    exact ⟨isClosed_singleton, isPreconnected_singleton⟩
  | @head a b h h' ih =>
    have hb := (O.sat (.single h)).1 hp
    obtain ⟨h1, h2⟩ := ih hb
    obtain ⟨h3, h4⟩ := step hp h
    have hab : Le A S ε a b := .single h
    have : Seg A S ε a q = Seg A S ε a b ∪ Seg A S ε b q := by
      ext w
      constructor
      · rintro ⟨h5, h6⟩
        exact (O.total h5 hab).imp (fun h => ⟨h5, h⟩) fun h => ⟨h, h6⟩
      · rintro (⟨h5, h6⟩ | ⟨h5, h6⟩)
        · exact ⟨h5, h6.trans h'⟩
        · exact ⟨hab.trans h5, h6⟩
    rw [this]
    exact ⟨h3.union h1, h4.union b ⟨hab, .refl⟩ ⟨.refl, h'⟩ h2⟩

end Order

/-! ## 2. Rectangles: local charts whose horizontal plaques are segments of the extended leaves -/

section Rectangles

open LineFoliation

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U V : Set M} {ε : ℝ}
  {a b p q w x y z u v t : M} {K : Type*} [TopologicalSpace K] {Φ : OpenPartialHomeomorph M (K × ℝ)}

/-- **A rectangle**: a chart `Φ = (label, height)` of `M`, defined in `U`, whose target is convex in the height, such that two
points with one label are on one extended leaf, in the order of the heights, and that the two ends of a segment contained in
the domain have one label. -/
structure Rect (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (U : Set M)
    (Φ : OpenPartialHomeomorph M (K × ℝ)) : Prop where
  sub : Φ.source ⊆ U
  conv : ∀ {k : K} {s r t : ℝ}, (k, s) ∈ Φ.target → (k, t) ∈ Φ.target → s ≤ r → r ≤ t → (k, r) ∈ Φ.target
  le : ∀ {u v}, u ∈ Φ.source → v ∈ Φ.source → (Φ u).1 = (Φ v).1 → (Φ u).2 ≤ (Φ v).2 → Le A S ε u v
  lab : ∀ {u v}, u ∈ Φ.source → v ∈ Φ.source → Le A S ε u v → Seg A S ε u v ⊆ Φ.source → (Φ u).1 = (Φ v).1

/-- **The segment between two points of a plaque is the piece of the plaque between them.** -/
theorem Rect.seg_plaque [T2Space M] (R : Rect A S ε U Φ) (O : Ordered A S ε U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hu : u ∈ Φ.source) (hv : v ∈ Φ.source)
    (h1 : (Φ u).1 = (Φ v).1) (h2 : (Φ u).2 ≤ (Φ v).2) (hw : w ∈ Seg A S ε u v) :
    w ∈ Φ.source ∧ (Φ w).1 = (Φ u).1 ∧ (Φ u).2 ≤ (Φ w).2 ∧ (Φ w).2 ≤ (Φ v).2 := by
  set k := (Φ u).1 with hk
  have hut : (k, (Φ u).2) ∈ Φ.target := Φ.map_source hu
  have hvt : (k, (Φ v).2) ∈ Φ.target := by rw [h1]; exact Φ.map_source hv
  have ht : ∀ r ∈ Icc (Φ u).2 (Φ v).2, (k, r) ∈ Φ.target := fun r hr => R.conv hut hvt hr.1 hr.2
  set g : ℝ → M := fun r => Φ.symm (k, r) with hg
  have hgs : ∀ r ∈ Icc (Φ u).2 (Φ v).2, g r ∈ Φ.source ∧ Φ (g r) = (k, r) := fun r hr =>
    ⟨Φ.map_target (ht r hr), Φ.right_inv (ht r hr)⟩
  have hgu : g (Φ u).2 = u := Φ.left_inv hu
  have hgv : g (Φ v).2 = v := by show Φ.symm (k, _) = v; rw [h1]; exact Φ.left_inv hv
  have hug : ∀ r ∈ Icc (Φ u).2 (Φ v).2, Le A S ε u (g r) := fun r hr =>
    R.le hu (hgs r hr).1 (by rw [(hgs r hr).2]) (by rw [(hgs r hr).2]; exact hr.1)
  have hgvle : ∀ r ∈ Icc (Φ u).2 (Φ v).2, Le A S ε (g r) v := fun r hr =>
    R.le (hgs r hr).1 hv (by rw [(hgs r hr).2]; exact h1) (by rw [(hgs r hr).2]; exact hr.2)
  have hgc : ContinuousOn g (Icc (Φ u).2 (Φ v).2) := Φ.continuousOn_symm.comp (by fun_prop) ht
  have hG : IsPreconnected (g '' Icc (Φ u).2 (Φ v).2) := isPreconnected_Icc.image g hgc
  have huU := R.sub hu
  have hwU := (O.mem_iff hw.1).1 huU
  suffices h : w ∈ g '' Icc (Φ u).2 (Φ v).2 by
    obtain ⟨r, hr, rfl⟩ := h
    rw [(hgs r hr).2]
    exact ⟨(hgs r hr).1, rfl, hr.1, hr.2⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, h3, h4⟩ := isPreconnected_closed_iff.1 hG _ _ (O.seg_closed hF huU hw.1).1
    (O.seg_closed hF hwU hw.2).1
    (by
      rintro _ ⟨r, hr, rfl⟩
      exact (O.total (hug r hr) hw.1).imp (fun h => ⟨hug r hr, h⟩) fun h => ⟨h, hgvle r hr⟩)
    ⟨u, ⟨_, ⟨le_rfl, h2⟩, hgu⟩, .refl, hw.1⟩ ⟨v, ⟨_, ⟨h2, le_rfl⟩, hgv⟩, hw.2, .refl⟩
  exact ⟨r, hr, O.antisymm ((O.mem_iff (hug r hr)).1 huU) h3.2 h4.1⟩

/-- **No return near `y`**: for every neighbourhood `V` of `y`, the segments whose two ends are near `y` are in `V`. -/
def NoReturn (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (y : M) : Prop :=
  ∀ V ∈ 𝓝 y, ∃ N ∈ 𝓝 y, ∀ u ∈ N, ∀ v ∈ N, Le A S ε u v → Seg A S ε u v ⊆ V

/-- « No return » from « two points of one leaf near `y` have one label ». -/
theorem Rect.noReturn [T2Space M] (R : Rect A S ε U Φ) (O : Ordered A S ε U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hy : y ∈ Φ.source)
    (h : ∃ N ∈ 𝓝 y, ∀ u ∈ N, ∀ v ∈ N, Le A S ε u v → (Φ u).1 = (Φ v).1) : NoReturn A S ε y := by
  intro V hV
  obtain ⟨N, hN, h⟩ := h
  have hn : Φ.target ∩ Φ.symm ⁻¹' V ∈ 𝓝 (Φ y) := inter_mem (Φ.open_target.mem_nhds (Φ.map_source hy))
    ((Φ.continuousAt_symm (Φ.map_source hy)).preimage_mem_nhds (by rwa [Φ.left_inv hy]))
  rw [show Φ y = ((Φ y).1, (Φ y).2) from rfl, mem_nhds_prod_iff'] at hn
  obtain ⟨I, J, hI, hyI, hJ, hyJ, hIJ⟩ := hn
  obtain ⟨c, d, hcd, hJ'⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hJ.mem_nhds hyJ)
  have hbox : Φ ⁻¹' (I ×ˢ Ioo c d) ∈ 𝓝 y :=
    (Φ.continuousAt hy).preimage_mem_nhds ((hI.prod isOpen_Ioo).mem_nhds ⟨hyI, hcd⟩)
  refine ⟨_, inter_mem hN (inter_mem (Φ.open_source.mem_nhds hy) hbox), fun u hu v hv huv w hw => ?_⟩
  have hl := h u hu.1 v hv.1 huv
  have key : (Φ u).2 ≤ (Φ v).2 := by
    rcases le_total (Φ u).2 (Φ v).2 with h1 | h1
    · exact h1
    · rw [O.antisymm (R.sub hu.2.1) huv (R.le hv.2.1 hu.2.1 hl.symm h1)]
  obtain ⟨h1, h2, h3, h4⟩ := R.seg_plaque O hF hu.2.1 hv.2.1 hl key hw
  have hmem : Φ w ∈ I ×ˢ J := ⟨by rw [h2]; exact hu.2.2.1, hJ' ⟨hu.2.2.2.1.trans_le h3, h4.trans_lt hv.2.2.2.2⟩⟩
  have := (hIJ hmem).2
  rwa [mem_preimage, Φ.left_inv h1] at this

/-- **« No return » passes from one point of a plaque to another.** -/
theorem Rect.transport [T2Space M] (R : Rect A S ε U Φ) (O : Ordered A S ε U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hy : y ∈ Φ.source) (hx : x ∈ Φ.source)
    (hl : (Φ y).1 = (Φ x).1) (h : NoReturn A S ε x) : NoReturn A S ε y := by
  rcases eq_or_ne y x with rfl | hne
  · exact h
  have hh : (Φ y).2 ≠ (Φ x).2 := fun h' => hne (Φ.injOn hy hx (Prod.ext hl h'))
  obtain ⟨O₁, O₂, hO₁, hO₂, hy₁, hx₂, hd⟩ := t2_separation hne
  obtain ⟨N, hN, hNV⟩ := h O₂ (hO₂.mem_nhds hx₂)
  refine R.noReturn O hF hy ?_
  -- the point of the plaque of `u` at the height of `x`
  set m : M → M := fun u => Φ.symm ((Φ u).1, (Φ x).2) with hm
  have hxt : ((Φ y).1, (Φ x).2) ∈ Φ.target := by rw [hl]; exact Φ.map_source hx
  have hmy : m y = x := by show Φ.symm ((Φ y).1, _) = x; rw [hl]; exact Φ.left_inv hx
  have hc0 : ContinuousAt (fun u => ((Φ u).1, (Φ x).2)) y :=
    (continuousAt_fst.comp (Φ.continuousAt hy)).prodMk continuousAt_const
  have hmc : ContinuousAt m y := ContinuousAt.comp (g := Φ.symm) (Φ.continuousAt_symm hxt) hc0
  have h1 : ∀ᶠ u in 𝓝 y, m u ∈ N := hmc.eventually (by rw [hmy]; exact hN)
  have h2 : ∀ᶠ u in 𝓝 y, m u ∈ Φ.source ∧ Φ (m u) = ((Φ u).1, (Φ x).2) := by
    filter_upwards [hc0.preimage_mem_nhds (Φ.open_target.mem_nhds hxt)] with u hu
    exact ⟨Φ.map_target hu, Φ.right_inv hu⟩
  have h2c : ContinuousAt (fun u => (Φ u).2) y := continuousAt_snd.comp (Φ.continuousAt hy)
  rcases hh.lt_or_gt with hlt | hlt
  · refine ⟨_, inter_mem (inter_mem h1 h2) (inter_mem (Φ.open_source.mem_nhds hy)
      (inter_mem (hO₁.mem_nhds hy₁) (h2c.eventually (eventually_lt_nhds hlt)))),
      fun u ⟨⟨u1, u2⟩, u3, u4, u5⟩ v ⟨⟨v1, v2⟩, v3, v4, v5⟩ huv => ?_⟩
    have e1 : Le A S ε u (m u) := R.le u3 u2.1 (by rw [u2.2]) (by rw [u2.2]; exact le_of_lt u5)
    have e2 : Le A S ε v (m v) := R.le v3 v2.1 (by rw [v2.2]) (by rw [v2.2]; exact le_of_lt v5)
    rcases O.total huv e1 with h3 | h3
    · exact (R.seg_plaque O hF u3 u2.1 (by rw [u2.2]) (by rw [u2.2]; exact le_of_lt u5) ⟨huv, h3⟩).2.1.symm
    · exact absurd (hNV _ u1 _ v1 (h3.trans e2) ⟨h3, e2⟩) (Set.disjoint_left.1 hd v4)
  · refine ⟨_, inter_mem (inter_mem h1 h2) (inter_mem (Φ.open_source.mem_nhds hy)
      (inter_mem (hO₁.mem_nhds hy₁) (h2c.eventually (eventually_gt_nhds hlt)))),
      fun u ⟨⟨u1, u2⟩, u3, u4, u5⟩ v ⟨⟨v1, v2⟩, v3, v4, v5⟩ huv => ?_⟩
    have e1 : Le A S ε (m u) u := R.le u2.1 u3 (by rw [u2.2]) (by rw [u2.2]; exact le_of_lt u5)
    have e2 : Le A S ε (m v) v := R.le v2.1 v3 (by rw [v2.2]) (by rw [v2.2]; exact le_of_lt v5)
    rcases O.total_past huv e2 with h3 | h3
    · exact absurd (hNV _ u1 _ v1 (e1.trans h3) ⟨e1, h3⟩) (Set.disjoint_left.1 hd u4)
    · have := (R.seg_plaque O hF v2.1 v3 (by rw [v2.2]) (by rw [v2.2]; exact le_of_lt v5) ⟨h3, huv⟩).2.1
      rw [this, v2.2]

/-- **The rectangle at a regular point**, from a chart `e` of the atlas: the label is that of the `ε`-leaf of `dS²`. -/
theorem exists_rect_regular (O : Ordered A S ε U) (hU : IsOpen U) (hp : p ∈ U)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hpe : p ∈ e.source) (hpd : e p ∈ HS.piece 2 .deSitter) :
    ∃ Φ : OpenPartialHomeomorph M (HS.piece 2 .bdPlus × ℝ), Rect A S ε U Φ ∧ p ∈ Φ.source ∧
      ∀ u ∈ Φ.source, ∀ v ∈ Φ.source, e v ∈ isoLeaf ε (e u) → (Φ u).1 = (Φ v).1 := by
  have hε := O.sq
  haveI : Nonempty (HS.piece 2 .deSitter) := ⟨⟨e p, hpd⟩⟩
  set ιd := HS.isOpen_deSitter.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : HS.piece 2 .deSitter → HS 2) with hιd
  set Φ₀ : OpenPartialHomeomorph M (HS.piece 2 .bdPlus × ℝ) :=
    (e.trans ιd.symm).trans (DS.chart hε).toOpenPartialHomeomorph with hΦ₀
  have hsrc : ∀ x : M, x ∈ Φ₀.source ↔ x ∈ e.source ∧ e x ∈ HS.piece 2 .deSitter := fun x => by
    simp [hΦ₀, hιd]
  have hval : ∀ (x : M) (h : e x ∈ HS.piece 2 .deSitter), Φ₀ x = DS.chart hε ⟨e x, h⟩ := fun x h => by
    show DS.chart hε (ιd.symm (e x)) = _
    congr 1
    exact ιd.left_inv (x := ⟨e x, h⟩) (by simp [hιd])
  have hp₀ : p ∈ Φ₀.source := (hsrc p).2 ⟨hpe, hpd⟩
  have hN' : Φ₀.target ∩ Φ₀.symm ⁻¹' U ∈ 𝓝 (Φ₀ p) := by
    refine inter_mem (Φ₀.open_target.mem_nhds (Φ₀.map_source hp₀))
      ((Φ₀.continuousAt_symm (Φ₀.map_source hp₀)).preimage_mem_nhds ?_)
    rw [Φ₀.left_inv hp₀]
    exact hU.mem_nhds hp
  rw [show Φ₀ p = ((Φ₀ p).1, (Φ₀ p).2) from rfl, mem_nhds_prod_iff'] at hN'
  obtain ⟨I, J₀, hI, hpI, hJ₀, hpJ₀, hIJ₀⟩ := hN'
  obtain ⟨a, b, hab, habJ⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hJ₀.mem_nhds hpJ₀)
  have hbO : IsOpen (I ×ˢ Ioo a b) := hI.prod isOpen_Ioo
  have hIJ : I ×ˢ Ioo a b ⊆ Φ₀.target ∩ Φ₀.symm ⁻¹' U := (prod_mono_right habJ).trans hIJ₀
  set Φ := Φ₀.trans (OpenPartialHomeomorph.ofSet _ hbO) with hΦ
  have hΦs : ∀ x, x ∈ Φ.source ↔ x ∈ Φ₀.source ∧ Φ₀ x ∈ I ×ˢ Ioo a b := fun x => by
    rw [hΦ, OpenPartialHomeomorph.trans_source]; rfl
  have hΦv : ∀ x, Φ x = Φ₀ x := fun x => rfl
  have hΦt : Φ.target = I ×ˢ Ioo a b := by
    rw [hΦ, OpenPartialHomeomorph.trans_target]
    exact inter_eq_left.2 fun p hp => (hIJ hp).1
  have hbox : ∀ σ : HS.piece 2 .deSitter, DS.chart hε σ ∈ I ×ˢ Ioo a b → (σ : HS 2) ∈ e.target := by
    intro σ hσ
    have h1 := (hIJ hσ).1
    obtain ⟨h3, h4⟩ := (hsrc _).1 (Φ₀.map_target h1)
    have h5 := Φ₀.right_inv h1
    rw [hval _ h4] at h5
    rw [← (DS.chart hε).injective h5]
    exact e.map_source h3
  have hreg : Φ.source ⊆ A.regDeSitter := fun x hx => ⟨e, he, (hsrc x).1 ((hΦs x).1 hx).1⟩
  have hlab : ∀ u ∈ Φ.source, ∀ v ∈ Φ.source, e v ∈ isoLeaf ε (e u) → (Φ u).1 = (Φ v).1 := by
    intro u hu v hv h
    have hu4 := ((hsrc u).1 ((hΦs u).1 hu).1).2
    have hv4 := ((hsrc v).1 ((hΦs v).1 hv).1).2
    rw [hΦv, hΦv, hval u hu4, hval v hv4]
    exact ((mem_isoLeaf_iff_dsLabel hε ⟨e u, hu4⟩ ⟨e v, hv4⟩).1 h).symm
  refine ⟨Φ, ⟨fun x hx => ?_, fun {k s r t} hs ht h1 h2 => ?_, fun {x y} hx hy h1 h2 => ?_,
    fun {x y} hx hy h1 h2 => ?_⟩, (hΦs p).2 ⟨hp₀, hpI, hab⟩, hlab⟩
  · obtain ⟨h1, h2⟩ := (hΦs x).1 hx
    have := (hIJ h2).2
    rwa [mem_preimage, Φ₀.left_inv h1] at this
  · rw [hΦt] at hs ht ⊢
    exact ⟨hs.1, hs.2.1.trans_le h1, h2.trans_lt ht.2.2⟩
  · obtain ⟨hx1, hx2⟩ := (hΦs x).1 hx
    obtain ⟨hy1, hy2⟩ := (hΦs y).1 hy
    obtain ⟨hx3, hx4⟩ := (hsrc x).1 hx1
    obtain ⟨hy3, hy4⟩ := (hsrc y).1 hy1
    rw [hΦv, hΦv, hval x hx4, hval y hy4] at h1 h2
    rw [hval x hx4] at hx2
    rw [hval y hy4] at hy2
    have := RegionAnnulus.rel_of_box hε he ordConnected_Ioo hbox hx2 hy2 h1 h2
    simp only [e.left_inv hx3, e.left_inv hy3] at this
    exact .of_rel (.of_leaf this)
  · rcases le_iff.1 h1 with rfl | h1
    · rfl
    have h3 : A.IsoFutLeafRel ε x y := by
      refine (ExtRelOn.leaf_or hε (fun x hx => O.notReg hx) h1 (hreg hx) (hreg hy)).resolve_right ?_
      rintro ⟨z, hz, h4, h5⟩
      exact O.notReg hz (hreg (h2 ⟨.of_rel h4, .of_rel h5⟩))
    have h4 := chain_of_interval (S := Φ.source) hε h3 fun w hw hw' =>
      h2 ⟨.of_rel (.of_leaf hw), .of_rel (.of_leaf hw')⟩
    have hse : Φ.source ⊆ e.source := fun x hx => ((hsrc x).1 ((hΦs x).1 hx).1).1
    have step : ∀ {x y}, A.IsoFutArcIn ε Φ.source x y → (Φ x).1 = (Φ y).1 := by
      intro x y h
      have h5 := (TachyonPassage.read_in_chart hε he hse h).2.1
      obtain ⟨-, -, -, c, a', b', hab', -, rfl, rfl, -, -, hc⟩ := h
      exact hlab _ (hc ⟨le_rfl, hab'⟩) _ (hc ⟨hab', le_rfl⟩) h5
    have all : ∀ {y}, Relation.TransGen (A.IsoFutArcIn ε Φ.source) x y → (Φ x).1 = (Φ y).1 := fun h => by
      induction h with
      | single h => exact step h
      | tail _ h ih => exact ih.trans (step h)
    exact all h4

/-- **The rectangle at a point `x ∈ S`**: its flow box, with the two coordinates exchanged. The label `0` is that of the leaf
through `x`. -/
theorem rect_of_isFlowBox [T2Space M] (O : Ordered A S ε U) (hx : x ∈ S) {H : OpenPartialHomeomorph M (ℝ × ℝ)}
    (hH : IsFlowBox A ε x H) (hHU : H.source ⊆ U) :
    Rect A S ε U (H.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) := by
  have hε := O.sq
  have hxU := hHU hH.mem
  have hS : ∀ {z}, z ∈ H.source → z ∈ S → z = x := fun hz hzS => by
    by_contra h; exact O.notReg hzS (hH.reg _ hz h)
  refine ⟨hHU, fun {k s r t} hs ht h1 h2 => ?_, fun {u v} hu hv h1 h2 => ?_, fun {u v} hu hv h1 h2 => ?_⟩
  · replace hs := hH.mem_target.1 (show (s, k) ∈ H.target from hs)
    replace ht := hH.mem_target.1 (show (t, k) ∈ H.target from ht)
    exact hH.mem_target.2 ⟨⟨hs.1.1.trans_le h1, h2.trans_lt ht.1.2⟩, hs.2⟩
  · replace h1 : (H u).2 = (H v).2 := h1
    replace h2 : (H u).1 ≤ (H v).1 := h2
    replace hu : u ∈ H.source := hu
    replace hv : v ∈ H.source := hv
    by_cases hc : (H u).2 ≠ 0 ∨ 0 < (H u).1 * (H v).1
    · exact .of_rel (.of_leaf (isoFutLeafRel_of_chain (hH.chain hε hu hv h1.symm h2 hc)))
    · push Not at hc
      obtain ⟨hc1, hc2⟩ := hc
      have hc3 := h1.symm.trans hc1
      have hux : Le A S ε u x ∨ 0 < (H u).1 := by
        rcases lt_trichotomy (H u).1 0 with h | h | h
        · exact Or.inl (.of_rel (.single (.enter hx (hH.futureEnd hε hu h hc1))))
        · rw [hH.eq_center hu h hc1]; exact Or.inl .refl
        · exact Or.inr h
      have hxv : Le A S ε x v ∨ (H v).1 < 0 := by
        rcases lt_trichotomy (H v).1 0 with h | h | h
        · exact Or.inr h
        · rw [hH.eq_center hv h hc3]; exact Or.inl .refl
        · exact Or.inl (.of_rel (.single (.leave hx (hH.pastEnd hε hv h hc3))))
      rcases hux with hux | hux
      · rcases hxv with hxv | hxv
        · exact hux.trans hxv
        · nlinarith [mul_pos_of_neg_of_neg (h2.trans_lt hxv) hxv]
      · nlinarith [mul_pos hux (hux.trans_le h2)]
  · replace hu : u ∈ H.source := hu
    replace hv : v ∈ H.source := hv
    show (H u).2 = (H v).2
    replace h2 : Seg A S ε u v ⊆ H.source := h2
    -- a relation along a leaf, inside the box
    have leaf : ∀ {a b}, A.IsoFutLeafRel ε a b → (∀ w, A.IsoFutLeafRel ε a w → A.IsoFutLeafRel ε w b → w ∈ H.source) →
        (H b).2 = (H a).2 := fun h h' => (hH.of_chain hε (chain_of_interval hε h h')).1
    -- from a regular point that is not before `x`, or whose leaf ends at `x`
    have reg : ∀ {a}, a ∈ A.regDeSitter → a ∈ U → Le A S ε a v → Seg A S ε a v ⊆ H.source →
        (H a).2 = (H v).2 ∨ ((H a).2 = 0 ∧ FutureEnd A ε a x ∧ Le A S ε x v) := by
      intro a had haU hav hs
      rcases le_iff.1 hav with rfl | h
      · exact Or.inl rfl
      rcases head_or hε O.box h had with h3 | ⟨z, hz, h3, h4⟩
      · exact Or.inl (leaf h3 fun w hw hw' => hs ⟨.of_rel (.of_leaf hw), .of_rel (.of_leaf hw')⟩).symm
      · have haz : Le A S ε a z := .of_rel (.single (.enter hz h3))
        obtain rfl := hS (hs ⟨haz, h4⟩) hz
        obtain ⟨y, hy, -, hy2, hay⟩ := hH.exists_of_futureEnd hε h3
        refine Or.inr ⟨?_, h3, h4⟩
        rw [← leaf hay fun w hw hw' => hs ⟨.of_rel (.of_leaf hw), .of_rel (ExtRelOn.trans (.of_leaf hw')
          (of_trans_refl (.single (.enter hz (RegionAnnulus.futureEnd_of_later h3 hay))) h4))⟩, hy2]
    have fromx : Le A S ε x v → Seg A S ε x v ⊆ H.source → (H v).2 = 0 := by
      intro h h'
      rcases le_iff.1 h with rfl | h
      · rw [hH.center]
      obtain ⟨d, hd, h3, h4⟩ := head_of_mem O.box h hx hε
      obtain ⟨y, hy, hy1, hy2, hyd⟩ := hH.exists_of_pastEnd hε h3
      have hyr := (isoLeafRel_regDeSitter hε hyd.isoLeafRel).1
      have hyv : Le A S ε y v := .of_rel (of_trans_refl (.of_leaf hyd) h4)
      have hxy : ExtRelOn A S ε x y := .single (.leave hx ((hH.pastEnd_iff hε).2 ⟨y, hy, hy1, hy2,
        isoFutLeafRel_refl hyr⟩))
      rcases reg hyr ((O.sat hxy).1 hxU) hyv (fun w hw => h' ⟨.of_rel (of_trans_refl hxy hw.1), hw.2⟩) with h5 | ⟨-, h5, -⟩
      · rw [← h5, hy2]
      · exact absurd (hxy.trans (.single (.enter hx h5))) (O.irr hxU hx)
    by_cases hux : u = x
    · subst hux
      rw [hH.center, fromx h1 h2]
    · rcases reg (hH.reg _ hu hux) (hHU hu) h1 h2 with h3 | ⟨h3, h4, h5⟩
      · exact h3
      · rw [h3, fromx h5 fun w hw => h2 ⟨.of_rel (of_trans_refl (.single (.enter hx h4)) hw.1), hw.2⟩]

end Rectangles

/-! ## 3. No return, and the product -/

section Product

open LineFoliation RegionAnnulus

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U V Z : Set M} {ε : ℝ}
  {a b p q w x y z u v t : M}

/-- « No return » passes backwards along a leaf. -/
theorem Ordered.noReturn_of_leaf [T2Space M] (O : Ordered A S ε U) (hU : IsOpen U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (ha : a ∈ U) (h : A.IsoFutLeafRel ε a b)
    (hb : NoReturn A S ε b) : NoReturn A S ε a := by
  have hε := O.sq
  obtain ⟨t, c, hc, h0, hle, him, -⟩ := hF a ha (isoLeafRel_regDeSitter hε h.isoLeafRel).1
  have hcr : ∀ s, 0 ≤ s → A.IsoFutLeafRel ε a (c s) := fun s hs => h0 ▸ (hle 0 le_rfl s hs).2 hs
  obtain ⟨r, hr, rfl⟩ : b ∈ c '' Ici 0 := him ▸ h
  have key := (isPreconnected_Ici (a := (0 : ℝ))).induction₂
    (fun s s' => NoReturn A S ε (c s) ↔ NoReturn A S ε (c s')) (fun s hs => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) (x := 0) (y := r) self_mem_Ici hr
  · exact h0 ▸ key.2 hb
  have hs' := hcr s hs
  have hsU := (O.sat (.of_leaf hs')).1 ha
  obtain ⟨e, he, hpe, hpd⟩ := (isoLeafRel_regDeSitter hε hs'.isoLeafRel).2
  obtain ⟨Φ, R, hsΦ, -⟩ := exists_rect_regular O hU hsU he hpe hpd
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc s hs) (Φ.open_source.mem_nhds hsΦ))
  have hin : ∀ r₁, 0 ≤ r₁ → |r₁ - s| < δ → c r₁ ∈ Φ.source := fun r₁ h1 h2 =>
    hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], h1⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ)] with r₁ hr₁ hd
  rw [Metric.mem_ball, Real.dist_eq] at hd
  have hl : (Φ (c s)).1 = (Φ (c r₁)).1 := by
    rcases le_total s r₁ with h | h
    · refine R.lab hsΦ (hin r₁ hr₁ hd) (.of_rel (.of_leaf ((hle s hs r₁ hr₁).2 h))) ?_
      rw [O.seg_leaf ha h0 hle him hs h]
      rintro _ ⟨u, hu, rfl⟩
      refine hin u (le_trans hs hu.1) (lt_of_le_of_lt ?_ hd)
      rw [abs_of_nonneg (sub_nonneg.2 hu.1), abs_of_nonneg (sub_nonneg.2 h)]
      linarith [hu.2]
    · refine (R.lab (hin r₁ hr₁ hd) hsΦ (.of_rel (.of_leaf ((hle r₁ hr₁ s hs).2 h))) ?_).symm
      rw [O.seg_leaf ha h0 hle him hr₁ h]
      rintro _ ⟨u, hu, rfl⟩
      refine hin u (le_trans hr₁ hu.1) (lt_of_le_of_lt ?_ hd)
      rw [abs_of_nonpos (sub_nonpos.2 hu.2), abs_of_nonpos (sub_nonpos.2 h)]
      linarith [hu.1]
  exact ⟨R.transport O hF (hin r₁ hr₁ hd) hsΦ hl.symm, R.transport O hF hsΦ (hin r₁ hr₁ hd) hl⟩

/-- « No return » at a regular point whose half-leaf ends outside `S`, at a point with the sink property. -/
theorem Ordered.noReturn_of_end [T2Space M] (O : Ordered A S ε U) (hU : IsOpen U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hp : p ∈ U) (h : FutureEnd A ε p z)
    (hs : Sink A ε z) (hz : Sᶜ ∈ 𝓝 z) : NoReturn A S ε p := by
  have hε := O.sq
  obtain ⟨e, he, hpe, hpd⟩ := mem_of_futureEnd hε h
  obtain ⟨Φ, R, hpΦ, hlab⟩ := exists_rect_regular O hU hp he hpe hpd
  obtain ⟨N, hN, hNl⟩ := label_local hε h hs he hpe
  refine R.noReturn O hF hpΦ ⟨_, inter_mem hN (inter_mem (Φ.open_source.mem_nhds hpΦ)
    (eventually_end hε h hs hz)), fun u hu v hv huv => ?_⟩
  obtain ⟨z', hz', -, hE⟩ := hu.2.2
  have hlf : A.IsoFutLeafRel ε u v := by
    rcases le_iff.1 huv with rfl | h1
    · exact isoFutLeafRel_refl (mem_of_futureEnd hε hE)
    · exact leaf_of_futureEnd hε O.box hz' hE h1
  exact hlab u hu.2.1 v hv.2.1 (hNl u hu.1 v hv.1 hlf)

/-- **The data on the future ends** of the extended half-leaves of `U`: each has an end, outside the closed set `S`, with the
sink property. -/
def Ends (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, ∃ z, ExtFutureEndOn A S ε p z ∧ Sink A ε z ∧ Sᶜ ∈ 𝓝 z

/-- The half-leaf of a regular point converges, to a point of `S` or to the end. -/
theorem Ends.futureEnd [T2Space M] (O : Ordered A S ε U) (hE : Ends A S ε U) (hp : p ∈ U)
    (hpd : p ∈ A.regDeSitter) : ∃ t, FutureEnd A ε p t := by
  obtain ⟨z, ⟨hz, w, -, hw, hwz⟩, hs, -⟩ := hE p hp
  rcases head_or O.sq O.box hw hpd with h | ⟨x, -, h, -⟩
  · exact ⟨z, LeafSink.futureEnd_of_rel O.sq (LeafSink.notMem_regDeSitter_of_sink hs) h hwz⟩
  · exact ⟨x, h⟩

/-- **No return, at every point of `U`**, those of `S` included. -/
theorem Ordered.noReturn [T2Space M] (O : Ordered A S ε U) (hU : IsOpen U) (hE : Ends A S ε U) (hp : p ∈ U) :
    NoReturn A S ε p := by
  have hε := O.sq
  have hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t := fun p hp hpd => hE.futureEnd O hp hpd
  obtain ⟨z, ⟨hz, w, hwd, hw, hwz⟩, hs, hSz⟩ := hE p hp
  have hwN := O.noReturn_of_end hU hF ((O.sat hw).1 hp) hwz hs hSz
  replace hw : Le A S ε p w := .of_rel hw
  clear hwz
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl => exact hwN
  | @head a b h _ ih =>
    have hbU := (O.sat (.single h)).1 hp
    have hb := ih hbU
    cases h with
    | leaf h => exact O.noReturn_of_leaf hU hF hp h hb
    | enter hx h =>
      obtain ⟨H, hH, hHU⟩ := O.small _ hx U (hU.mem_nhds hbU)
      obtain ⟨y, hy, -, hy2, hay⟩ := hH.exists_of_futureEnd hε h
      refine O.noReturn_of_leaf hU hF hp hay ?_
      exact (rect_of_isFlowBox O hx hH hHU).transport O hF hy hH.mem
        (show (H y).2 = (H _).2 by rw [hy2, hH.center]) hb
    | leave hx h =>
      obtain ⟨H, hH, hHU⟩ := O.small _ hx U (hU.mem_nhds hp)
      obtain ⟨y, hy, -, hy2, hyb⟩ := hH.exists_of_pastEnd hε h
      exact (rect_of_isFlowBox O hx hH hHU).transport O hF hH.mem hy
        (show (H _).2 = (H y).2 by rw [hy2, hH.center]) (O.noReturn_of_leaf hU hF (hHU hy) hyb hb)

/-- **The end is continuous**: if `z` is the end after `p`, the extended half-leaves of the points near `p` end near `z`. -/
theorem eventually_extEnd [T2Space M] (hε : ε ^ 2 = 1) (hbox : ∀ x ∈ S, ∃ H, IsFlowBox A ε x H)
    (h : ExtFutureEndOn A S ε p z) (hs : Sink A ε z) (hSz : Sᶜ ∈ 𝓝 z) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 p, ∃ z' ∈ V, ExtFutureEndOn A S ε q z' := by
  filter_upwards [h.eventually_near hε hbox (hs _ (inter_mem hV hSz))] with q ⟨v, hv, hvd, hqv⟩
  obtain ⟨z', hz', -, hE, -⟩ := hv hvd
  exact ⟨z', hz'.1, hz'.2, v, hvd, hqv, hE⟩

/-- **A box of the end map at a point of a rectangle.** -/
theorem Rect.exists_lineBox [T2Space M] {K : Type*} [TopologicalSpace K] {Φ : OpenPartialHomeomorph M (K × ℝ)}
    (R : Rect A S ε U Φ) (O : Ordered A S ε U) (hU : IsOpen U) (hE : Ends A S ε U)
    {q : U → Z} (hq : Continuous q) (hsame : ∀ x y : U, Le A S ε x y → q x = q y)
    (huniq : ∀ x y : U, q x = q y → Le A S ε x y ∨ Le A S ε y x)
    (hK : ∀ k, LocallyRealAt K k) (hZ : ∀ z : Z, LocallyRealAt Z z) (p : U) (hp : (p : M) ∈ Φ.source) :
    ∃ β : LineBox q (fun x y : U => Le A S ε x y ∧ x ≠ y), p ∈ β.chart.source := by
  obtain ⟨N, hN, h⟩ := O.noReturn hU hE p.2 _ (Φ.open_source.mem_nhds hp)
  haveI : Nonempty U := ⟨p⟩
  set ιU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M) with hιU
  set Ψ : OpenPartialHomeomorph U (K × ℝ) := ιU.trans (Φ.restr N) with hΨ
  have hsrc : ∀ x : U, x ∈ Ψ.source ↔ (x : M) ∈ Φ.source ∧ (x : M) ∈ interior N := fun x => by
    simp [hΨ, hιU]
  have hval : ∀ x : U, Ψ x = Φ x := fun x => rfl
  have hlab : ∀ x ∈ Ψ.source, ∀ y ∈ Ψ.source, Le A S ε x y → (Φ x).1 = (Φ y).1 := fun x hx y hy hxy =>
    R.lab ((hsrc x).1 hx).1 ((hsrc y).1 hy).1 hxy
      (h x (interior_subset ((hsrc x).1 hx).2) y (interior_subset ((hsrc y).1 hy).2) hxy)
  have hl' : ∀ x ∈ Ψ.source, ∀ y ∈ Ψ.source, q x = q y → (Φ x).1 = (Φ y).1 := fun x hx y hy hxy =>
    (huniq x y hxy).elim (hlab x hx y hy) fun h => (hlab y hy x hx h).symm
  refine exists_lineBox_of_label hq Ψ (fun x hx y hy => ⟨fun h => ?_, hl' x hx y hy⟩)
    (fun x hx y hy hxy => ⟨fun h' => ?_, fun h' => ⟨?_, fun he => h'.ne (by rw [he])⟩⟩) hK hZ
    ((hsrc p).2 ⟨hp, mem_interior_iff_mem_nhds.2 hN⟩)
  · rw [hval, hval] at h
    rcases le_total (Φ x).2 (Φ y).2 with h' | h'
    · exact hsame x y (R.le ((hsrc x).1 hx).1 ((hsrc y).1 hy).1 h h')
    · exact (hsame y x (R.le ((hsrc y).1 hy).1 ((hsrc x).1 hx).1 h.symm h')).symm
  · by_contra hle
    rw [not_lt] at hle
    exact h'.2 (Subtype.ext (O.antisymm x.2 h'.1
      (R.le ((hsrc y).1 hy).1 ((hsrc x).1 hx).1 (hl' x hx y hy hxy).symm hle)))
  · exact R.le ((hsrc x).1 hx).1 ((hsrc y).1 hy).1 (hl' x hx y hy hxy) (le_of_lt h')

/-- **The product.** `M` Hausdorff and second countable; `U` open, ordered by the extended `ε`-leaves (`Ordered`); every
extended future half-leaf of `U` has its end in `Z`, at a point with the sink property and away from `S`; every point of `Z`
is such an end; two half-leaves of the regular part that end at one point of `Z` are on one leaf; `Z` is pseudo-metrizable and
locally homeomorphic to `ℝ`. Then `U ≃ₜ Z × ℝ`, the first component being the end, the second increasing along `⇝`. -/
theorem exists_product [T2Space M] [SecondCountableTopology M] (O : Ordered A S ε U) (hU : IsOpen U)
    (hend : ∀ p ∈ U, ∃ z ∈ Z, ExtFutureEndOn A S ε p z ∧ Sink A ε z ∧ Sᶜ ∈ 𝓝 z)
    (honto : ∀ z ∈ Z, ∃ p ∈ U, ExtFutureEndOn A S ε p z)
    (huniq : ∀ z ∈ Z, ∀ p p', FutureEnd A ε p z → FutureEnd A ε p' z →
      A.IsoFutLeafRel ε p p' ∨ A.IsoFutLeafRel ε p' p)
    [TopologicalSpace.PseudoMetrizableSpace Z] (hZ : ∀ z : Z, LocallyRealAt Z z) :
    ∃ Ψ : U ≃ₜ Z × ℝ, (∀ p : U, ExtFutureEndOn A S ε p (Ψ p).1) ∧
      ∀ p p' : U, Le A S ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  have hε := O.sq
  have hE : Ends A S ε U := fun p hp => (hend p hp).imp fun _ h => h.2
  have h1 : ∀ p : U, ∃ z : Z, ExtFutureEndOn A S ε p z ∧ Sink A ε z ∧ Sᶜ ∈ 𝓝 (z : M) := fun p => by
    obtain ⟨z, hz, h⟩ := hend p p.2; exact ⟨⟨z, hz⟩, h⟩
  choose q hq' using h1
  have hunq : ∀ (p : U) (z : M), ExtFutureEndOn A S ε p z → z = q p := fun p z h =>
    ExtFutureEndOn.unique hε O.box (hq' p).1 h
  have hq : Continuous q := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p V hV => ?_)
    have := (continuous_subtype_val (p := (· ∈ U))).continuousAt.eventually
      (eventually_extEnd hε O.box (hq' p).1 (hq' p).2.1 (hq' p).2.2 hV)
    show ∀ᶠ p' : U in 𝓝 p, (q p' : M) ∈ V
    filter_upwards [this] with p' ⟨z', hz', h⟩
    rw [← hunq p' z' h]; exact hz'
  have hsame : ∀ x y : U, Le A S ε x y → q x = q y := fun x y h => by
    rcases le_iff.1 h with h | h
    · rw [Subtype.ext h]
    · exact Subtype.ext (hunq y _ ((extFutureEndOn_iff hε O.box h).1 (hq' x).1))
  have hu : ∀ x y : U, q x = q y → Le A S ε x y ∨ Le A S ε y x := fun x y h => by
    obtain ⟨-, w, -, hw, hwz⟩ := (hq' x).1
    obtain ⟨-, w', -, hw', hwz'⟩ := (hq' y).1
    rw [← h] at hwz'
    rcases huniq _ (q x).2 w w' hwz hwz' with h1 | h1
    · exact O.total_past (.of_rel (hw.trans (.of_leaf h1))) (.of_rel hw')
    · exact O.total_past (.of_rel hw) (.of_rel (hw'.trans (.of_leaf h1)))
  set R : U → U → Prop := fun x y => Le A S ε x y ∧ x ≠ y with hRdef
  have hR : IsFibreOrder q R :=
    { fibre := fun h => hsame _ _ h.1
      irrefl := fun x h => h.2 rfl
      trans := fun {x y z} h h' => ⟨h.1.trans h'.1, fun he => by
        subst he; exact h.2 (Subtype.ext (O.antisymm x.2 h.1 h'.1))⟩
      total := fun {x y} h hne => (hu x y h).imp (fun h => ⟨h, hne⟩) fun h => ⟨h, hne.symm⟩ }
  have hbox : ∀ p : U, ∃ β : LineBox q R, p ∈ β.chart.source := fun p => by
    rcases O.dom p.2 with ⟨e, he, hpe, hpd⟩ | hpS
    · obtain ⟨Φ, HR, hpΦ, -⟩ := exists_rect_regular O hU p.2 he hpe hpd
      exact HR.exists_lineBox O hU hE hq hsame hu locallyRealAt_bdPlus hZ p hpΦ
    · obtain ⟨H, hH, hHU⟩ := O.small p hpS U (hU.mem_nhds p.2)
      exact (rect_of_isFlowBox O hpS hH hHU).exists_lineBox O hU hE hq hsame hu
        (fun k => ⟨univ, isOpen_univ, mem_univ k, ⟨Homeomorph.Set.univ ℝ⟩⟩) hZ p hH.mem
  have hsurj : Function.Surjective q := fun z => by
    obtain ⟨p, hp, h⟩ := honto z z.2
    exact ⟨⟨p, hp⟩, (Subtype.ext (hunq ⟨p, hp⟩ z h)).symm⟩
  have hconn : ∀ b, IsPreconnected (q ⁻¹' {b}) := by
    have key : ∀ x y : U, Le A S ε x y → ∃ t ⊆ q ⁻¹' {q x}, x ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
      intro x y h
      refine ⟨((↑) : U → M) ⁻¹' Seg A S ε x y, fun w hw => (hsame x w hw.1).symm, (⟨.refl, h⟩ : (x : M) ∈ Seg A S ε x y),
        (⟨h, .refl⟩ : (y : M) ∈ Seg A S ε x y), ?_⟩
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
      · exact (O.seg_closed (fun p hp hpd => hE.futureEnd O hp hpd) x.2 h).2
      · rw [Subtype.range_coe]; exact fun w hw => (O.mem_iff hw.1).1 x.2
    intro b
    refine isPreconnected_of_forall_pair fun x hx y hy => ?_
    have hx' : q x = b := hx
    have hy' : q y = b := hy
    rcases hu x y (hx'.trans hy'.symm) with h | h
    · obtain ⟨t, h1, h2, h3, h4⟩ := key x y h
      exact ⟨t, by rwa [hx'] at h1, h2, h3, h4⟩
    · obtain ⟨t, h1, h2, h3, h4⟩ := key y x h
      exact ⟨t, by rwa [hy'] at h1, h3, h2, h4⟩
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_homeomorph_of_local hR
    (isOpenOrder_of_t2 hR hq hbox hconn fun _ => inferInstance) hq hsurj hconn hbox
  refine ⟨Ψ, fun p => by rw [hΨ1]; exact (hq' p).1, fun p p' => ?_⟩
  rw [hΨ1, hΨ1]
  by_cases hne : p = p'
  · subst hne; exact ⟨fun _ => ⟨rfl, le_rfl⟩, fun _ => .refl⟩
  constructor
  · exact fun h => ⟨hsame p p' h, ((hΨ2 p p').1 ⟨h, hne⟩).2.le⟩
  · rintro ⟨h, hle⟩
    refine ((hΨ2 p p').2 ⟨h, lt_of_le_of_ne hle fun h' => hne (Ψ.injective (Prod.ext ?_ h'))⟩).1
    rw [hΨ1, hΨ1, h]

/-- **The data on the ends, with their kind**: the end has the sink property, is away from `S`, and is a photon or is the end of
all the half-leaves near it. -/
def EndData (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, ∃ z, ExtFutureEndOn A S ε p z ∧ Sink A ε z ∧ Sᶜ ∈ 𝓝 z ∧
    (z ∈ A.photonPart ∨ ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → FutureEnd A ε q z)

/-- **An end which is not a photon is the end of all of `U`**, if `U` is connected. -/
theorem end_const [T2Space M] (O : Ordered A S ε U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hE : EndData A S ε U) (hp : p ∈ U) (h : ExtFutureEndOn A S ε p z) (hz : z ∉ A.photonPart) :
    ∀ q ∈ U, ExtFutureEndOn A S ε q z := by
  have hε := O.sq
  have hO : IsOpen {p | p ∈ U ∧ ExtFutureEndOn A S ε p z} := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨hp, h⟩ => ?_
    obtain ⟨z', hz', -, -, hn⟩ := hE p hp
    obtain rfl := hz'.unique hε O.box h
    filter_upwards [hU.mem_nhds hp, h.eventually_near hε O.box (hn.resolve_left hz)] with q hq ⟨v, hv, hvd, hqv⟩
    exact ⟨hq, h.1, v, hvd, hqv, hv hvd⟩
  have hO' : IsOpen {p | p ∈ U ∧ ¬ ExtFutureEndOn A S ε p z} := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨hp, h⟩ => ?_
    obtain ⟨z', hz', hs, hS, -⟩ := hE p hp
    have hne : z' ≠ z := fun h' => h (h' ▸ hz')
    filter_upwards [hU.mem_nhds hp, eventually_extEnd hε O.box hz' hs hS (isOpen_ne.mem_nhds hne)]
      with q hq ⟨z'', hz'', h'⟩
    exact ⟨hq, fun h'' => hz'' (h'.unique hε O.box h'').symm⟩
  have := hUc.subset_left_of_subset_union hO hO' (Set.disjoint_left.2 fun p h h' => h'.2 h.2)
    (fun p hp => (em (ExtFutureEndOn A S ε p z)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩) ⟨p, hp, hp, h⟩
  exact fun q hq => (this hq).2

/-- **An end which is a photon**: all the ends of `U` are in its component of the photons, if `U` is connected. -/
theorem end_component [T2Space M] (O : Ordered A S ε U) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hE : EndData A S ε U) (hp : p ∈ U) (h : ExtFutureEndOn A S ε p z) (hz : z ∈ A.photonPart) :
    ∀ q ∈ U, ∃ z' ∈ connectedComponentIn A.photonPart z, ExtFutureEndOn A S ε q z' := by
  have hε := O.sq
  have hE' := hE
  choose! e he using hE
  have hP : ∀ q ∈ U, e q ∈ A.photonPart := fun q hq => by
    by_contra hn
    exact hn ((end_const O hU hUc hE' hq (he q hq).1 hn p hp).unique hε O.box h ▸ hz)
  have hc : ContinuousOn e U := fun q hq => ContinuousAt.continuousWithinAt fun V hV => by
    show ∀ᶠ q' in 𝓝 q, e q' ∈ V
    filter_upwards [hU.mem_nhds hq, eventually_extEnd hε O.box (he q hq).1 (he q hq).2.1 (he q hq).2.2.1 hV]
      with q' hq' ⟨z', hz', h'⟩
    rw [h'.unique hε O.box (he q' hq').1]; exact hz'
  have him := (hUc.image e hc).subset_connectedComponentIn (x := z) (F := A.photonPart)
    ⟨p, hp, h.unique hε O.box (he p hp).1⟩ (by rintro _ ⟨q, hq, rfl⟩; exact hP q hq)
  exact fun q hq => ⟨e q, him (mem_image_of_mem e hq), (he q hq).1⟩

/-- `p ⇝ q` in terms of the order: the pairs `(x, x)`, `x ∈ S`, are excluded. -/
theorem Ordered.rel_iff (O : Ordered A S ε U) (hp : p ∈ U) :
    ExtRelOn A S ε p q ↔ (p ≠ q ∨ p ∉ S) ∧ Le A S ε p q := by
  constructor
  · refine fun h => ⟨?_, .of_rel h⟩
    by_contra hn
    push Not at hn
    obtain ⟨rfl, hS⟩ := hn
    exact O.irr hp hS h
  · rintro ⟨h, h'⟩
    rcases le_iff.1 h' with rfl | h'
    · exact .of_leaf (isoFutLeafRel_refl ((O.dom hp).resolve_right (h.resolve_left fun h => h rfl)))
    · exact h'

end Product

/-! ## 4. The region over a circle of photons, future form -/

section Region

open RegionAnnulus

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U T Z : Set M} {ε : ℝ}

/-- **The region, future form, from the data on the ends.** `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a
de Sitter region; `U` open and connected, ordered by the extended `ε`-leaves (`Ordered`), containing the regular points of `T`, no
photon being in `S`; the data on the future ends of `U` (`EndData`); `Z` a component of the non-isolated photons, contained in `∂ℍ²₊(Σ)`, that
meets the closure of `T`. Then the ends of `U` are the points of `Z`, a point of `Σ` whose end is in `Z` is in `U`, and `U ≃ₜ Z × ℝ`, the first
component being the end and the second increasing along `⇝`. -/
theorem region_core [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (O : Ordered A S ε U) (hU : IsOpen U) (hUc : IsPreconnected U) (hTU : T ∩ A.regDeSitter ⊆ U)
    (hSP : ∀ x ∈ S, x ∉ A.photonPart) (hE : EndData A S ε U)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZT : (Z ∩ closure T).Nonempty)
    (hZb : Z ⊆ PhotonSides.bdPart A true) :
    (∀ p ∈ U, ∃ z ∈ Z, ExtFutureEndOn A S ε p z) ∧
      (∀ z ∈ Z, (∃ p ∈ U, ExtFutureEndOn A S ε p z) ∧ ∀ q, ExtFutureEndOn A S ε q z → q ∈ U) ∧
      ∃ Ψ : U ≃ₜ Z × ℝ, (∀ p : U, ExtFutureEndOn A S ε p (Ψ p).1) ∧
        ∀ p p' : U, Le A S ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  have hε := O.sq
  obtain ⟨b, H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ hZT
  obtain ⟨W, hWo, hZW, hWT, -⟩ := hS.collar
  obtain ⟨x₀, hx₀, hZx⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
  have hZP : Z ⊆ A.photonPart := hZx ▸ connectedComponentIn_subset _ _
  have hni : ∀ z ∈ Z, ¬ IsIsolatedPt A.photonPart z := fun z hz h => by
    obtain ⟨x, hx, rfl⟩ := hZ
    exact (connectedComponentIn_subset _ _ hz).2 ⟨hZP hz, h⟩
  have hhd' : ∀ z ∈ Z, ¬ A.HasHighDegreeAt z := fun z hz h => by
    obtain ⟨L, _, C, hC, h'⟩ := h
    exact hhd z hC.mem_sing (hZP hz) ⟨L, inferInstance, C, hC, h'⟩
  have hcirc := fun z hz => ends_at_circle_point hε hT (hS.closure_ds hz) (hZb hz) (hhd' z hz) (hni z hz)
  have honto : ∀ z ∈ Z, ∃ p ∈ U, ExtFutureEndOn A S ε p z := fun z hz => by
    obtain ⟨q, hqW, hqd, h⟩ := (hcirc z hz).1 W (hWo.mem_nhds (hZW hz))
    exact ⟨q, hTU ⟨hWT ⟨hqW, Or.inl hqd⟩, hqd⟩, fun h' => hSP z h' (hZP hz), q, hqd,
      .of_leaf (isoFutLeafRel_refl hqd), h⟩
  have hall : ∀ p ∈ U, ∃ z ∈ Z, ExtFutureEndOn A S ε p z := by
    obtain ⟨z₀, hz₀, -⟩ := hZT
    obtain ⟨p₀, hp₀, h₀⟩ := honto z₀ hz₀
    have h := end_component O hU hUc hE hp₀ h₀ (hZP hz₀)
    have : connectedComponentIn A.photonPart z₀ = Z := by
      rw [hZx]; exact (connectedComponentIn_eq (hZx ▸ hz₀)).symm
    rwa [this] at h
  refine ⟨hall, fun z hz => ⟨honto z hz, fun q ⟨_, w, _, hw, hwz⟩ => ?_⟩, ?_⟩
  · obtain ⟨p, hp, -, w', -, hw', hwz'⟩ := honto z hz
    have h1 := (O.sat hw').1 hp
    refine (O.sat hw).2 ?_
    rcases (hcirc z hz).2 w w' hwz hwz' with h | h
    · exact (O.sat (.of_leaf h)).2 h1
    · exact (O.sat (.of_leaf h)).1 h1
  · haveI : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
    refine exists_product O hU (fun p hp => ?_) honto (fun z hz p p' => (hcirc z hz).2 p p')
      ((hA.photonPart_global_topology hhd).2.2.2.2.2 Z hZ).2.2.2.2.2
    obtain ⟨z, hz, h⟩ := hall p hp
    obtain ⟨z', h', h1, h2, -⟩ := hE p hp
    obtain rfl := h.unique hε O.box h'
    exact ⟨_, hz, h, h1, h2⟩

/-! ## 5. The region over a circle of photons -/

/-- **The end of sign `b` of the extended `ε`-half-leaf of `p`**, continued through the points of `S₂`: the future one for
`b = true`, the past one for `b = false`. -/
def ExtEndsAt (A : SingularHSStructure M) (b : Bool) (ε : ℝ) (p z : M) : Prop :=
  cond b (ExtFutureEnd A ε p z) (ExtPastEnd A ε p z)

/-- **`x` is a BTZ-like point of sign `b`**: a link of type `.btzFuture` (`b = true`), `.btzPast` (`b = false`). -/
def IsBTZOfSign (A : SingularHSStructure M) (b : Bool) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.HasType (cond b .btzFuture .btzPast)

theorem isBTZLikeAt_iff {x : M} : A.IsBTZLikeAt x ↔ ∃ b, IsBTZOfSign A b x := by
  constructor
  · rintro ⟨L, _, C, hC, h | h⟩
    · exact ⟨false, L, inferInstance, C, hC, h⟩
    · exact ⟨true, L, inferInstance, C, hC, h⟩
  · rintro ⟨b, L, _, C, hC, h⟩
    cases b
    · exact ⟨L, inferInstance, C, hC, Or.inl h⟩
    · exact ⟨L, inferInstance, C, hC, Or.inr h⟩

/-- **`T°`**: the region minus its BTZ-like points. The points of `S₂` are kept. -/
def deBTZ (A : SingularHSStructure M) (T : Set M) : Set M := T \ {x | A.IsBTZLikeAt x}

/-- `T°` is the set of the points of `T` which are regular or in `S₂`. -/
theorem deBTZ_eq (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : deBTZ A T = T ∩ (A.regDeSitter ∪ sTwo A) := by
  ext x
  refine ⟨fun ⟨hx, hb⟩ => ⟨hx, ?_⟩, fun ⟨hx, hb⟩ => ⟨hx, fun h => ?_⟩⟩
  · by_cases hxs : x ∈ A.sing
    · exact Or.inr ((hs x ⟨hx, hxs⟩).resolve_left hb)
    · exact Or.inl ((PhotonSides.dsRegions_subset hT hx).resolve_right fun h => hxs (A.singPiece_subset_sing _ h))
  · obtain ⟨b, h⟩ := isBTZLikeAt_iff.1 h
    rcases hb with hb | hb
    · obtain ⟨L, _, C, hC, -⟩ := h
      exact (A.mem_regDeSitter_iff.1 hb).1 hC.mem_sing
    · exact IsEnd.notMem_sTwo hA hT (b := b) (Or.inl ⟨hx, h⟩) hb

/-- `T°` is open and connected. -/
theorem deBTZ_topology (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) :
    IsOpen (deBTZ A T) ∧ IsPreconnected (deBTZ A T) := by
  haveI := hA.2.1
  have hd : ∀ x ∈ {x | A.IsBTZLikeAt x}, ∃ W ∈ 𝓝 x, W ∩ {x | A.IsBTZLikeAt x} ⊆ {x} := fun x hx => by
    have hsub : ∀ {y}, A.IsBTZLikeAt y → y ∈ A.sing := fun ⟨_, _, _, hC, _⟩ => hC.mem_sing
    obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1
      ((isOpen_discrete ({⟨x, hsub hx⟩} : Set A.sing)).mem_nhds rfl)
    exact ⟨W, hW, fun y hy => congrArg Subtype.val (h (show (⟨y, hsub hy.2⟩ : A.sing) ∈ _ from hy.1))⟩
  have hTo := hA.isOpen_of_mem_dsRegions hT
  refine ⟨?_, isPreconnected_diff_of_discrete hA.1 hd hTo
    (SingularHSStructure.isConnected_of_mem_dsRegions hT).isPreconnected⟩
  haveI := hA.1.t2Space
  refine isOpen_iff_mem_nhds.2 fun x ⟨hx, hb⟩ => ?_
  have hcl : IsClosed A.sing := isOpen_compl_iff.1 A.isOpen_compl_sing
  by_cases hxs : x ∈ A.sing
  · obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨x, hxs⟩} : Set A.sing)).mem_nhds rfl)
    filter_upwards [hTo.mem_nhds hx, hW] with y hy hyW
    refine ⟨hy, fun hyb => hb ?_⟩
    have hys : y ∈ A.sing := by obtain ⟨_, _, _, hC, _⟩ := hyb; exact hC.mem_sing
    have : y = x := congrArg Subtype.val (h (show (⟨y, hys⟩ : A.sing) ∈ _ from hyW))
    exact this ▸ hyb
  · filter_upwards [hTo.mem_nhds hx, hcl.isOpen_compl.mem_nhds hxs] with y hy hys
    exact ⟨hy, fun ⟨_, _, _, hC, _⟩ => hys hC.mem_sing⟩

/-- **The extended leaves order `T°`**, if `T` contains neither a closed causal curve nor a closed extended `ε`-leaf. -/
theorem ordered_deBTZ (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : Ordered A (sTwo A) ε (deBTZ A T) := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  have he := deBTZ_eq hA hT hs
  refine ⟨hε, fun x hx V hV => exists_isFlowBox_of_mem_sTwo hε hx hV, by rw [he]; exact inter_subset_right,
    fun {p q} h => ?_, fun {p q} hp h h' => eq_of_extRel_cycle hε hT hc hx hp.1 h h',
    fun {x} hxT hxS => (no_closed_iff hε hT).1 hx x ⟨hxT.1, hxS⟩⟩
  rw [he]
  have hm := ExtRelOn.mem hε h
  exact ⟨fun h1 => ⟨(mem_region_iff hε hT h).1 h1.1, hm.2⟩, fun h1 => ⟨(mem_region_iff hε hT h).2 h1.1, hm.1⟩⟩

/-- A point of the frontier of a de Sitter region is a photon. -/
theorem photon_of_frontier (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) {z : M} (hz : z ∈ frontier T) :
    z ∈ A.photonPart := by
  haveI := hA.1.t2Space
  exact (LeafEndsNoTachyon.mem_or_photon_of_closure hT hz.1).resolve_left fun h' =>
    hz.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])

variable [CompactSpace M]

/-- **The data on the future ends** of `T°`. -/
theorem endData_future (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : EndData A (sTwo A) ε (deBTZ A T) := by
  haveI := hA.1.t2Space
  intro p hp
  rw [deBTZ_eq hA hT hs] at hp
  obtain ⟨⟨z, hz, h, -⟩, -⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs hp.1 hp.2
  have hS : (sTwo A)ᶜ ∈ 𝓝 z := (finite_sTwo hA).isClosed.isOpen_compl.mem_nhds h.1
  refine ⟨z, h, ?_⟩
  rcases hz with ⟨-, L, _, C, hC, ht⟩ | ⟨hzT, hz⟩
  · exact ⟨LeafSink.sink_btzFuture hC ht hε, hS, Or.inr
      ((LeafSink.futureEnd_near_btzFuture hC ht hε univ_mem).mono fun q hq hqd => (hq hqd).1)⟩
  · exact ⟨sink_photon hε hT hzT.1 hz, hS, Or.inl (photon_of_frontier hA hT hzT)⟩

/-- **The data on the past ends** of `T°`, for the antipodal structure. -/
theorem endData_past (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) :
    EndData (antipodal A) (sTwo A) (-ε) (deBTZ A T) := by
  haveI := hA.1.t2Space
  intro p hp
  rw [deBTZ_eq hA hT hs] at hp
  obtain ⟨-, ⟨z, hz, h, -⟩⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs hp.1 hp.2
  have hS : (sTwo A)ᶜ ∈ 𝓝 z := (finite_sTwo hA).isClosed.isOpen_compl.mem_nhds h.1
  replace h : ExtPastEndOn A (sTwo A) ε p z := h
  rw [extPastEndOn_eq hε] at h
  refine ⟨z, h, ?_⟩
  rcases hz with ⟨-, L, _, C, hC, ht⟩ | ⟨hzT, hz⟩
  · refine ⟨LeafSink.sink_antipodal hε (LeafSink.sink_btzPast hC ht hε), hS, Or.inr
      ((LeafSink.pastEnd_near_btzPast hC ht hε univ_mem).mono fun q hq hqd => ?_)⟩
    have := (hq (by rwa [regDeSitter_antipodal] at hqd)).1
    rwa [LeafSink.pastEnd_eq hε] at this
  · refine ⟨sink_photon_past hε hT hzT.1 hz, hS, Or.inl ?_⟩
    show z ∈ A.neg.photonPart
    rw [photonPart_neg]
    exact photon_of_frontier hA hT hzT

/-- A BTZ-like point of sign `b` in `T` is the end of sign `b` of a point of `T°`. -/
theorem exists_extEndsAt_btz (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) {b : Bool} {x : M} (hx : x ∈ T)
    (h : IsBTZOfSign A b x) : ∃ p ∈ deBTZ A T, ExtEndsAt A b ε p x := by
  obtain ⟨p, hp, hpd, hE⟩ := exists_endsAt_btz hA hT hx h hε
  have hx2 : x ∉ sTwo A := IsEnd.notMem_sTwo hA hT (b := b) (Or.inl ⟨hx, h⟩)
  have hr : ExtRel A ε p p := .of_leaf (isoFutLeafRel_refl hpd)
  refine ⟨p, by rw [deBTZ_eq hA hT hs]; exact ⟨hp, Or.inl hpd⟩, ?_⟩
  cases b
  · exact ⟨hx2, p, hpd, hr, hE⟩
  · exact ⟨hx2, p, hpd, hr, hE⟩

omit [CompactSpace M] in
theorem ExtEndsAt.unique (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) {b : Bool} {p z z' : M}
    (h : ExtEndsAt A b ε p z) (h' : ExtEndsAt A b ε p z') : z' = z := by
  haveI := hA.1.t2Space
  cases b
  · exact ExtPastEndOn.unique hε (sTwo_box hε) h h'
  · exact ExtFutureEndOn.unique hε (sTwo_box hε) h h'

/-- **A BTZ-like point of sign `b` in `T` is the end of sign `b` of all the extended half-leaves of `T°`.** -/
theorem extEndsAt_btz (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) {b : Bool} {x : M} (hxT : x ∈ T)
    (h : IsBTZOfSign A b x) : ∀ p ∈ deBTZ A T, ExtEndsAt A b ε p x := by
  haveI := hA.1.t2Space
  have O := ordered_deBTZ hA hε hT hc hx hs
  obtain ⟨hU, hUc⟩ := deBTZ_topology hA hT
  obtain ⟨p, hp, hE⟩ := exists_extEndsAt_btz hA hε hT hs hxT h
  have hxP : x ∉ A.photonPart := fun h' => h' (Or.inr (PhotonSides.dsRegions_subset hT hxT))
  cases b
  · intro q hq
    replace hE : ExtPastEndOn A (sTwo A) ε p x := hE
    rw [extPastEndOn_eq hε] at hE
    have := end_const O.antipodal hU hUc (endData_past hA hε hT hc hx hs) hp hE
      (by show x ∉ A.neg.photonPart; rwa [photonPart_neg]) q hq
    rwa [← extPastEndOn_eq hε] at this
  · exact end_const O hU hUc (endData_future hA hε hT hc hx hs) hp hE hxP

/-- **`T` has at most one BTZ-like point of each sign.** -/
theorem subsingleton_btz (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (b : Bool) :
    {x | x ∈ T ∧ IsBTZOfSign A b x}.Subsingleton := by
  rintro x ⟨hxT, h⟩ x' ⟨hxT', h'⟩
  obtain ⟨p, hp, hE⟩ := exists_extEndsAt_btz hA hε hT hs hxT h
  exact (hE.unique hA hε (extEndsAt_btz hA hε hT hc hx hs hxT' h' p hp)).symm

/-- **`T` is fibred over the circle of photons `Z` by the extended `ε`-leaves**, `Z` being its boundary component of sign `b`. -/
structure ExtRegionOver (A : SingularHSStructure M) (T Z : Set M) (b : Bool) (ε : ℝ) : Prop where
  /-- Every extended half-leaf of sign `b` of a point of `T°` ends in `Z`. -/
  ends : ∀ p ∈ deBTZ A T, ∃ z ∈ Z, ExtEndsAt A b ε p z
  /-- Every point of `Z` is such an end, and only of points of `T°`. -/
  onto : ∀ z ∈ Z, (∃ p ∈ deBTZ A T, ExtEndsAt A b ε p z) ∧ ∀ q, ExtEndsAt A b ε q z → q ∈ deBTZ A T
  /-- `T` has no BTZ-like point of sign `b`. -/
  no_btz : ∀ x ∈ T, ¬ IsBTZOfSign A b x
  /-- `T` has at most one BTZ-like point; it is of the other sign. -/
  btz : {x | x ∈ T ∧ A.IsBTZLikeAt x}.Subsingleton ∧ ∀ x ∈ T, A.IsBTZLikeAt x → IsBTZOfSign A (!b) x
  /-- `T°` is the product of `Z` and a line; the first component is the end, and `p ⇝ p′` iff `p` and `p′` are not one point of
  `S₂`, have one first component, and the second does not decrease from `p` to `p′`. -/
  product : ∃ Ψ : deBTZ A T ≃ₜ Z × ℝ, (∀ p : deBTZ A T, ExtEndsAt A b ε p (Ψ p).1) ∧
    ∀ p p' : deBTZ A T, ExtRel A ε p p' ↔
      (p ≠ p' ∨ (p : M) ∉ sTwo A) ∧ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2
  /-- If `Z` is homeomorphic to a circle, `T°` is an open annulus. -/
  annulus : Nonempty (Z ≃ₜ Circle) → IsOpenAnnulus (deBTZ A T)

/-- **The region over a circle of photons, with tachyons.** `Σ` a compact singular HS-surface, no photon of degree `≥ 4`;
`ε = ±1`; `T` a de Sitter region that contains neither a closed causal curve nor a closed extended `ε`-leaf, every singular
point of `T` BTZ-like or in `S₂`; `Z` a component of the non-isolated photons with a point of sign `b` in the closure of `T`.
Then `T` is fibred over `Z` by the extended `ε`-leaves: all the assertions of `ExtRegionOver`. -/
theorem extRegionOver (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (hZ : Z ∈ nonisolatedComponents A.photonPart)
    {b : Bool} (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : ExtRegionOver A T Z b ε := by
  haveI := hA.1.t2Space
  have O := ordered_deBTZ hA hε hT hc hx hs
  obtain ⟨hU, hUc⟩ := deBTZ_topology hA hT
  have hTU : T ∩ A.regDeSitter ⊆ deBTZ A T := by
    rw [deBTZ_eq hA hT hs]; exact inter_subset_inter_right _ subset_union_left
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, hz₀b⟩ := hz
  have hZP : Z ⊆ A.photonPart := by
    obtain ⟨x, hx, h⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
    exact h ▸ connectedComponentIn_subset _ _
  have hZb : Z ⊆ PhotonSides.bdPart A b := by
    obtain ⟨b', H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ ⟨z₀, hz₀, hz₀T⟩
    obtain rfl := PhotonSides.bdPart_sign_unique (hZP hz₀) (hS.sign hz₀) hz₀b
    exact hS.sign
  have hSP : ∀ x ∈ sTwo A, x ∉ A.photonPart := fun x hx h => h (Or.inr (sTwo_subset_dsPart hx))
  have core : (∀ p ∈ deBTZ A T, ∃ z ∈ Z, ExtEndsAt A b ε p z) ∧
      (∀ z ∈ Z, (∃ p ∈ deBTZ A T, ExtEndsAt A b ε p z) ∧ ∀ q, ExtEndsAt A b ε q z → q ∈ deBTZ A T) ∧
      ∃ Ψ : deBTZ A T ≃ₜ Z × ℝ, (∀ p : deBTZ A T, ExtEndsAt A b ε p (Ψ p).1) ∧
        ∀ p p' : deBTZ A T, Le A (sTwo A) ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
    cases b
    · have hpe : ∀ p z, ExtEndsAt A false ε p z ↔ ExtFutureEndOn A.neg (sTwo A) (-ε) p z := fun p z => by
        show ExtPastEndOn A (sTwo A) ε p z ↔ _
        rw [extPastEndOn_eq hε]; rfl
      obtain ⟨h1, h2, Ψ, h3, h4⟩ := region_core (A := A.neg) hA.neg (hhd_neg hhd)
        (by rw [SingularHSStructure.dsRegions_neg]; exact hT) O.antipodal hU hUc
        (by rw [SingularHSStructure.regDeSitter_neg]; exact hTU) (by rw [photonPart_neg]; exact hSP)
        (endData_past hA hε hT hc hx hs) (by rw [photonPart_neg]; exact hZ) ⟨z₀, hz₀, hz₀T⟩
        (by rw [bdPart_neg]; exact hZb)
      simp only [hpe]
      refine ⟨h1, h2, Ψ.trans ((Homeomorph.refl Z).prodCongr (Homeomorph.neg ℝ)), h3, fun p p' => ?_⟩
      rw [← le_antipodal hε]
      refine (h4 p' p).trans ?_
      show _ ↔ (Ψ p).1 = (Ψ p').1 ∧ -(Ψ p).2 ≤ -(Ψ p').2
      rw [neg_le_neg_iff, eq_comm]
    · exact region_core hA hhd hT O hU hUc hTU hSP (endData_future hA hε hT hc hx hs) hZ ⟨z₀, hz₀, hz₀T⟩ hZb
  obtain ⟨h1, h2, Ψ, h3, h4⟩ := core
  have hno : ∀ x ∈ T, ¬ IsBTZOfSign A b x := fun x hxT h => by
    obtain ⟨p, hp, hE⟩ := exists_extEndsAt_btz hA hε hT hs hxT h
    obtain ⟨z, hz, hE'⟩ := h1 p hp
    obtain rfl := hE.unique hA hε hE'
    exact hZP hz (Or.inr (PhotonSides.dsRegions_subset hT hxT))
  have hbtz : ∀ x ∈ T, A.IsBTZLikeAt x → IsBTZOfSign A (!b) x := fun x hxT h => by
    obtain ⟨b', h'⟩ := isBTZLikeAt_iff.1 h
    rcases eq_or_ne b' b with rfl | hne
    · exact absurd h' (hno x hxT)
    · rwa [show (!b) = b' by cases b <;> cases b' <;> simp_all]
  refine ⟨h1, h2, hno, ⟨fun x hx' x' hx'' => ?_, hbtz⟩, ⟨Ψ, h3, fun p p' => ?_⟩, fun ⟨e⟩ =>
    ⟨hU, ⟨Ψ.trans (e.prodCongr (Homeomorph.refl ℝ))⟩⟩⟩
  · exact subsingleton_btz hA hε hT hc hx hs (!b) ⟨hx'.1, hbtz x hx'.1 hx'.2⟩ ⟨hx''.1, hbtz x' hx''.1 hx''.2⟩
  · have := O.rel_iff (p := (p : M)) (q := p') p.2
    rw [h4] at this
    rw [Ne, Subtype.ext_iff]
    exact this

end Region

/-! ## 6. All the hypotheses together, and instances -/

section Instances

open RegionAnnulus

/-- **The hypotheses of the roadmap, together**: those of `extRegionOver`, for both `ε`. -/
structure Hypotheses {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (T Z : Set M) (b : Bool) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  no_closed : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T
  sing : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A
  component : Z ∈ nonisolatedComponents A.photonPart
  meets : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty

/-- **The statement of the roadmap**: under `Hypotheses`, `T` is fibred over `Z` by the extended `ε`-leaves, for both `ε`. -/
theorem Hypotheses.over {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool}
    (h : Hypotheses A T Z b) {ε : ℝ} (hε : ε ^ 2 = 1) : ExtRegionOver A T Z b ε := by
  haveI := h.compact
  exact extRegionOver h.surface h.degrees hε h.region h.no_ccc (h.no_closed ε hε) h.sing h.component h.meets

/-- **The sign is that of `Z`**: a component of the non-isolated photons that meets the closure of `T` has one, if no photon has
degree `≥ 4`. -/
theorem exists_sign {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M}
    (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hT : T ∈ A.dsRegions) (hZ : Z ∈ nonisolatedComponents A.photonPart) (hm : (Z ∩ closure T).Nonempty) :
    ∃ b, (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty := by
  obtain ⟨b, H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ hm
  obtain ⟨z, hz, hzT⟩ := hm
  exact ⟨b, z, ⟨hz, hzT⟩, hS.sign hz⟩

/-- **A region all of whose ends are photons.** If every singular point of the surface is in `S₂`, under `GX.LeafEndsGeneral.Hyps`
every de Sitter region has, for each sign `b`, a component `Z` with all the hypotheses; and `T° = T`. -/
theorem exists_hypotheses {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} (h : LeafEndsGeneral.Hyps A)
    (hS : A.sing ⊆ sTwo A) {T : Set M} (hT : T ∈ A.dsRegions) (b : Bool) :
    deBTZ A T = T ∧ ∃ Z, Hypotheses A T Z b := by
  haveI := h.compact
  obtain ⟨hc, hs, hx⟩ := h.conclusion.2 T hT
  have hnph : ∀ x ∈ A.sing, x ∉ A.photonPart := fun x hx h' => h' (Or.inr (sTwo_subset_dsPart (hS hx)))
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := fun x hx h' => absurd h' (hnph x hx)
  refine ⟨?_, ?_⟩
  · refine (deBTZ_eq h.surface hT hs).trans (inter_eq_left.2 fun x hxT => ?_)
    rcases PhotonSides.dsRegions_subset hT hxT with h' | h'
    · exact Or.inl h'
    · exact Or.inr (hS (A.singPiece_subset_sing _ h'))
  obtain ⟨p, hpT, hp⟩ := LeafEndsGeneral.exists_regular h.surface hT hs
  obtain ⟨h1, h2⟩ := (hx 1 (one_pow 2)).2 p hpT (Or.inl hp)
  have hend : ∃ z, LeafEndsNoTachyon.IsEnd A T b z ∧ z ∉ sTwo A := by
    cases b
    · obtain ⟨z, h3, h4, -⟩ := h2; exact ⟨z, h3, h4.1⟩
    · obtain ⟨z, h3, h4, -⟩ := h1; exact ⟨z, h3, h4.1⟩
  obtain ⟨z, hz, hz2⟩ := hend
  obtain ⟨hzT, hzb⟩ := hz.resolve_left fun ⟨_, _, _, _, hC, _⟩ => hz2 (hS hC.mem_sing)
  have hzP := photon_of_frontier h.surface hT hzT
  obtain ⟨b', -, hcase⟩ := ThierryAssembly.component_cases h.surface hhd hT hzP hzT.1
  have hZ := hcase.resolve_left fun ⟨_, _, _, _, _, hC, _⟩ => hnph z hC.mem_sing hzP
  exact ⟨_, h.compact, h.surface, hhd, hT, hc, fun ε hε => (hx ε hε).1, hs, hZ, z,
    ⟨mem_connectedComponentIn hzP, hzT.1⟩, hzb⟩

/-- **The instance `HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular**: `T = dS²`, `Z = ∂ℍ²₊` or `∂ℍ²₋`, a circle; the
declared point is in `T ∩ S₂`; so `T° = T` is an open annulus, fibred by the extended leaves of both foliations. -/
theorem instance_hsPt (b : Bool) :
    Hypotheses hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b ∧
      Nonempty (HS.piece 2 (bdPiece b) ≃ₜ Circle) ∧ isoBasePt ∈ HS.piece 2 .deSitter ∩ sTwo hsPt ∧
      deBTZ hsPt (HS.piece 2 .deSitter) = HS.piece 2 .deSitter ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ExtRegionOver hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b ε := by
  obtain ⟨-, -, h3, hS⟩ := PhotonSides.hs2_sides b
  obtain ⟨-, p2, p3⟩ := HyphypRegular.parts_declareAt (A := SingularHSStructure.ofHSSurface (HS 2)) rfl isoBasePt
  have hds : HS.piece 2 .deSitter ∈ hsPt.dsRegions := by
    have : HS.piece 2 .deSitter ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsRegions := hS.mem_ds
    show _ ∈ {U | ∃ x ∈ hsPt.dsPart, U = connectedComponentIn hsPt.dsPart x}
    rw [show hsPt.dsPart = _ from p2]; exact this
  have hsing : hsPt.sing ⊆ sTwo hsPt := by
    rw [sTwo_hsPt]; exact (empty_union _).subset
  obtain ⟨hT, Z', h'⟩ := exists_hypotheses hyps_hsPt.1 hsing hds b
  have hZ : HS.piece 2 (bdPiece b) ∈ nonisolatedComponents hsPt.photonPart := by
    rw [show hsPt.photonPart = _ from p3]; exact h3
  have hcirc : Nonempty (HS.piece 2 (bdPiece b) ≃ₜ Circle) := photonPart_global_hs2.2.2.2.2.2.2 _ h3
  have hm : (HS.piece 2 (bdPiece b) ∩ closure (HS.piece 2 .deSitter) ∩ PhotonSides.bdPart hsPt b).Nonempty := by
    obtain ⟨φ⟩ := id hcirc
    obtain ⟨σ, hσ⟩ : (HS.piece 2 (bdPiece b)).Nonempty := ⟨_, (φ.symm 1).2⟩
    refine ⟨σ, ⟨hσ, hS.closure_ds hσ⟩, Or.inl ?_⟩
    have hne : σ ∉ hsPt.sing := fun h => by
      have h1 : σ = isoBasePt := by have := hsing h; rwa [sTwo_hsPt] at this
      have h2 : σ ∈ HS.piece 2 .deSitter := h1 ▸ isoBasePt_mem
      exact Set.disjoint_left.1 (HS.pairwise_disjoint_piece (show bdPiece b ≠ .deSitter by cases b <;> decide)) hσ h2
    obtain ⟨e, he, hσe⟩ := hsPt.exists_chart hne
    exact ⟨e, he, hσe, by rw [hsPt_apply he]; exact hσ⟩
  have h : Hypotheses hsPt (HS.piece 2 .deSitter) (HS.piece 2 (bdPiece b)) b :=
    ⟨h'.compact, h'.surface, h'.degrees, hds, h'.no_ccc, h'.no_closed, h'.sing, hZ, hm⟩
  exact ⟨h, hcirc, ⟨isoBasePt_mem, by rw [sTwo_hsPt]; rfl⟩, hT, fun ε hε => h.over hε⟩

/-- **The two apices of the suspension of a circle over a point of `dS²`, of degree `≥ 1`, are in one de Sitter region**: the
meridian over a space-like direction orthogonal to `p` is in `dS²(𝔢(L))`. -/
theorem apices_one_region {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : 1 ≤ C.linkType.degree) :
    haveI := C.nonempty
    ∃ T ∈ Δ.suspStructure.dsRegions, BiSusp.north L ∈ T ∧ BiSusp.south L ∈ T := by
  haveI := C.nonempty
  have hpi := Real.pi_pos
  have hq : 0 < Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) := hp
  -- a space-like vector orthogonal to `p`
  obtain ⟨n, hn1, hn2⟩ : ∃ n : Causal.Minkowski 2, Causal.Flat.minkB (C.pt : Causal.Minkowski 2) n = 0 ∧
      0 < Causal.Flat.minkQ n := by
    refine ⟨mink3 0 (-(C.pt : Causal.Minkowski 2).2 1) ((C.pt : Causal.Minkowski 2).2 0), ?_, ?_⟩
    · rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
    · rw [minkQ_coords] at hq ⊢
      simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
      nlinarith [sq_nonneg (C.pt : Causal.Minkowski 2).1]
  have hn0 : tpMk C.pt n ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h
    rw [hr, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at hn1
    rcases mul_eq_zero.1 hn1 with h1 | h1
    · rw [hr, h1, Causal.Flat.minkQ_smul] at hn2
      norm_num at hn2
    · exact hq.ne' h1
  -- its direction in the link
  obtain ⟨θ, H, hH⟩ := exists_devHomeo Δ hk
  obtain ⟨t, ht⟩ := linkCover_surjective C.pt θ (dirOf C.pt n)
  set s₀ := H.symm t with hs₀
  have hd : dirOf C.pt (Δ.vlift s₀) = dirOf C.pt n := by
    rw [Δ.dirOf_vlift, ← hH, H.apply_symm_apply, ht]
  have hw0 := Δ.tpMk_vlift_ne s₀
  set w := Δ.vlift s₀ with hwdef
  obtain ⟨a, b, hb, hw⟩ : ∃ a b : ℝ, 0 < b ∧ w = a • (C.pt : Causal.Minkowski 2) + b • n := by
    have h1 := congrArg (Subtype.val) hd
    rw [coe_dirOf _ hw0, coe_dirOf _ hn0] at h1
    set α := ‖tpMk C.pt w‖ with hα
    set β := ‖tpMk C.pt n‖ with hβ
    have hα0 : 0 < α := norm_pos_iff.2 hw0
    have hβ0 : 0 < β := norm_pos_iff.2 hn0
    have h2 : tpMk C.pt (w - (α * β⁻¹) • n) = 0 := by
      have e : tpMk C.pt (w - (α * β⁻¹) • n) = tpMk C.pt w - (α * β⁻¹) • tpMk C.pt n := rfl
      rw [e, mul_smul, ← h1, smul_smul, mul_inv_cancel₀ hα0.ne', one_smul, sub_self]
    obtain ⟨r, hr⟩ := (tpMk_eq_zero_iff C.pt).1 h2
    exact ⟨r, α * β⁻¹, mul_pos hα0 (inv_pos.2 hβ0), by rw [← hr, sub_add_cancel]⟩
  have hbd : ∀ t, 0 < t → t < Real.pi → conePt Δ s₀ t ∈ Δ.suspStructure.regDeSitter := by
    intro t h0 hπ
    have e := coe_proj h0 hπ
    rw [conePt, LeafSinkExtreme.mk_mem_regDeSitter_iff Δ s₀ (by rw [e]; exact h0) (by rw [e]; exact hπ), e, ← hwdef]
    have hv := arcVec_ne_zero C.pt hw0 t
    show 0 < Causal.Flat.minkQ ((arcPt C.pt w t : HS 2) : Causal.Minkowski 2)
    rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul]
    refine mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2) ?_
    have h1 : arcVec C.pt w t = (Real.cos t + Real.sin t * a) • (C.pt : Causal.Minkowski 2) + (Real.sin t * b) • n := by
      rw [arcVec, hw]; module
    rw [h1, Causal.Flat.minkQ_add, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hn1,
      Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul]
    have h2 := mul_pos (pow_pos (mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) hb) 2) hn2
    have h3 := mul_nonneg (sq_nonneg (Real.cos t + Real.sin t * a)) hq.le
    linarith
  -- the two ends of the meridian
  have hN : BiSusp.north L ∈ Δ.suspStructure.dsPart := Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hp⟩
  have hSo : BiSusp.south L ∈ Δ.suspStructure.dsPart := Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, by
    rw [GammaLinkCircle.antipode_pt]; exact neg_mem_deSitter_iff'.2 hp⟩
  have e0 : conePt Δ s₀ 0 = BiSusp.north L := BiSusp.eq_north_of_ht (by
    rw [conePt, BiSusp.ht_mk, projIcc_of_mem _ (⟨le_rfl, hpi.le⟩ : (0 : ℝ) ∈ Icc 0 Real.pi)])
  have e1 : conePt Δ s₀ Real.pi = BiSusp.south L := by
    have h1 : BiSusp.ht (conePt Δ s₀ Real.pi) = Real.pi := by
      rw [conePt, BiSusp.ht_mk, projIcc_of_mem _ (⟨hpi.le, le_rfl⟩ : Real.pi ∈ Icc 0 Real.pi)]
    have h2 : conePt Δ s₀ Real.pi ∈ BiSusp.poles L := by
      by_contra h
      exact absurd (BiSusp.notMem_poles_iff.1 h).2 (by rw [h1]; exact lt_irrefl _)
    rw [BiSusp.poles_eq] at h2
    refine h2.resolve_left fun h => ?_
    rw [h] at h1
    exact hpi.ne h1
  have hpath : (fun t => conePt Δ s₀ t) '' Icc 0 Real.pi ⊆ Δ.suspStructure.dsPart := by
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with rfl | h0
    · show conePt Δ s₀ 0 ∈ _; rw [e0]; exact hN
    rcases ht.2.eq_or_lt with rfl | hπ
    · show conePt Δ s₀ Real.pi ∈ _; rw [e1]; exact hSo
    · exact Or.inl (hbd t h0 hπ)
  refine ⟨_, ⟨_, hN, rfl⟩, mem_connectedComponentIn hN, ?_⟩
  exact (isPreconnected_Icc.image _ (continuous_conePt Δ continuous_const continuous_id).continuousOn).subset_connectedComponentIn
    ⟨0, ⟨le_rfl, hpi.le⟩, e0⟩ hpath ⟨Real.pi, ⟨hpi.le, le_rfl⟩, e1⟩

/-- **The instance of the suspensions**: `C` a circle over a point of `dS²` of degree `2`, space-like of either sign or with
trivial holonomy. The region `T` of `p̄` contains both apices, which are in `S₂`; for each sign `b` it has a component `Z` of the
non-isolated photons with all the hypotheses; `T° = T`. -/
theorem instance_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hk : C.linkType.degree = 2) :
    haveI := C.nonempty
    ∃ T, {BiSusp.north L, BiSusp.south L} ⊆ T ∩ sTwo Δ.suspStructure ∧ deBTZ Δ.suspStructure T = T ∧
      ∀ b, ∃ Z, Hypotheses Δ.suspStructure T Z b ∧ ∀ ε : ℝ, ε ^ 2 = 1 → ExtRegionOver Δ.suspStructure T Z b ε := by
  haveI := C.nonempty
  obtain ⟨h, hS⟩ := hyps_susp Δ hp hk
  obtain ⟨T, hT, hN, hSo⟩ := apices_one_region Δ hp (by omega)
  have hsing : Δ.suspStructure.sing ⊆ sTwo Δ.suspStructure := by
    rw [hS]; exact (LeafEndsNoTachyon.susp_basic Δ).2.2.2.subset
  refine ⟨T, ?_, (exists_hypotheses h hsing hT true).1, fun b => ?_⟩
  · rw [hS]
    rintro x (rfl | rfl)
    · exact ⟨hN, Or.inl rfl⟩
    · exact ⟨hSo, Or.inr rfl⟩
  · obtain ⟨-, Z, hZ⟩ := exists_hypotheses h hsing hT b
    exact ⟨Z, hZ, fun ε hε => hZ.over hε⟩

/-- **The instance of the roadmap**: the suspension of a space-like circle of degree `2`, of either sign `c`. -/
theorem instance_spacelike (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.spacelike c 2) ∧ ∃ T, {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ⊆ T ∩ sTwo Δ.suspStructure ∧
        deBTZ Δ.suspStructure T = T ∧ ∀ b, ∃ Z, Hypotheses Δ.suspStructure T Z b ∧
          ∀ ε : ℝ, ε ^ 2 = 1 → ExtRegionOver Δ.suspStructure T Z b ε := by
  have hq := isoBasePt_mem
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 _ hq).2 c 1 le_rfl
  replace hC : C.HasType (.spacelike c 2) := by simpa using hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  exact ⟨L, inferInstance, C, Δ, hC, instance_susp Δ (hpt ▸ hq) (by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl)⟩

end Instances

end GX.ExtLeafProduct
