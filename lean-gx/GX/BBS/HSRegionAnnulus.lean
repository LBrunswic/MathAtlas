import GX.BBS.HSLeafEndsNoTachyon
import GX.BBS.HSLineFoliation
import GX.BBS.HSIsotropicApex
import GX.BBS.HSIsotropicTotal
import GX.SingularII.Unloopable

/-!
# The regions of `dS²(Σ)` with a boundary circle of photons: `T ∖ 𝒮` is a product `Z × ℝ`, an annulus

Research target `T-bbs-ds-region-annulus` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 3), first half of
the input (I1) of `bbsthm:thierry`, a step towards `bbscor:de_sitter_region_homeomorphic`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

**The circle.** That the component `Z` of the photons is homeomorphic to `Circle` is a **hypothesis** of the annulus
(`RegionOver.annulus`), or follows from the cited input `CompactOneManifoldInput` (DEC-295), itself a hypothesis
(`annulus_of_input`). Everything else, `T ∖ 𝒮 ≃ₜ Z × ℝ` included, is proved without it.

> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk.
> (l.2036–2038)
>
> An adequate selection of this annulus ensures that the leaf space of each of these foliations
> is homeomorphic to the circle - actually, there is a natural identification
> between this leaf space and $C$: the map associating to a leaf its extremity. (l.1910–1912)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `x →⁺ y` is `A.IsoFutLeafRel ε x y`, `b` a sign
(`true` future); `EndsAt A b ε p z`: the half-leaf of sign `b` of `p` converges to `z` (`FutureEnd`, `PastEnd`).

* **`RegionOver A T Z b`**, the conclusion, for both `ε`: every half-leaf of sign `b` of a regular point of `T` ends in `Z`
  (`ends`); for `z ∈ Z` the points of `Σ` whose half-leaf of sign `b` ends at `z` are one `ε`-leaf, contained in `T` (`leaves`);
  `T` has no BTZ-like point of sign `b` (`no_btz`); its singular points are BTZ-like of the other sign (`btz`) and there is at
  most one (`subsingleton`); `T ∖ 𝒮 ≃ₜ Z × ℝ`, the first component being the end and the second increasing to the future along the
  leaves (`product`); if `Z ≃ₜ Circle`, `T ∖ 𝒮` is an open annulus (`annulus`).
* **The theorem** `regionOver_of_end`: `Σ` compact, no photon of degree `≥ 4`, `T ∈ A.dsRegions` without closed causal curve, every
  point of `T ∩ 𝒮` BTZ-like, `Z` a component of the non-isolated photons, one half-leaf of sign `b` of a regular point of `T`, for one
  `ε`, ends on `Z`; then `RegionOver A T Z b`. `regionOver_of_adjacent`: the same if `Z` has a point of sign `b` in `closure T`.
* **One end component** `one_end_component`: under the hypotheses on `Σ` and `T`, for each `b`, the half-leaves of sign `b` of the regular
  points of `T`, for both `ε`, all end at one point of `T`, or all in one component of the photons through a point of `frontier T`.
  `subsingleton_btz`: `T` has at most one BTZ-like point of each sign.
* **Nearby leaves do not cross a small box twice**, `label_local`: the future half-leaf of `p` ends at a point with the sink
  property; for `q`, `q'` near `p`, if `q →⁺ q'`, then `q'` is on the plaque of `q` in the chart. Proof: the half-leaf of `q` follows
  that of `p` until a point after which it stays near the end, away from `p`; before that it is close to an arc of the half-leaf of `p`,
  which comes back near `p` only at its beginning. That `T` has no closed causal curve is not a hypothesis; no index is used.
* **The product from the ends** `exists_product`: for a set `U` of regular points, from the ends, the sink property and « one leaf per end ».
* **At the points of `Z`** (`ends_at_circle_point`): at a regular photon, and at a light-like point of degree `2`, trivial holonomy
  included (`apex_unique`), exactly one `ε`-leaf of `Σ` ends. By `GX.GammaLinkCircle.IsLiftedDev.ncard_chartFiber`: the direction of
  the leaf that ends at `p` is fixed by `Γ_p`, so developed at `k` points of a link of degree `2k`.
* **The degrees** `degree_needed`: for all `b`, `c`, on the suspension of some circle of type `.lightlike b c 4` all the hypotheses hold
  but the one on degrees, and for both `ε` two leaves of `T` end at `p̄ ∈ Z`; `RegionOver` fails. `apex_two`: two leaves in every degree `2k`, `k ≥ 2`.
* **Tools.** `eventually_end` (the end is continuous in the origin), `exists_localHomeo_of_injOn` (invariance of domain in dimension
  `1`), `exists_lineBox_of_label`, `isPreconnected_diff_of_discrete`, `isPreconnected_regDeSitter_susp`.
* **Instances**, for both `b`. `instance_hs2`: `HS²`, `T = dS²`. `instance_btz`: the suspension of every BTZ-like circle, `T ∩ 𝒮 = {p̄}`,
  `T ∖ {p̄}` an open annulus. In both `Z ≃ₜ Circle` is proved, without the cited input. `instance_singular_photon`: the types
  `.lightlike b c 2` and `.trivialHolonomy 2`, with the singular point `p̄` on `Z`.

## Hypothesis checklist

| roadmap (T-bbs-ds-region-annulus) / BBS | here |
|---|---|
| « the hypotheses of T-bbs-leaf-ends-no-tachyon »: `Σ` compact, `T` without CCC, `T ∩ 𝒮` BTZ-like | ✓ carried, as in `GX.LeafEndsNoTachyon.leaf_ends`; the last one is **not in the paper** |
| « no singular point of degree `≥ 4` », in the title of T-bbs-leaf-ends-no-tachyon and in « causal » (l.1116), not a hypothesis of `leaf_ends` | ⚠ weakened: asked of the photons only. Not droppable (`degree_needed`) |
| « one past half-leaf of `T` ends on a photon of a component `Z` of the non-isolated photons » | ✓ carried; also « `Z` has a point of that sign in `closure T` » |
| « `Z ≃ₜ Circle` through CompactOneManifoldInput (DEC-295), or as a hypothesis » | ✓ both; used for the annulus only |
| « the same with past and future exchanged » | ✓ the sign `b` |
| connected, positive (l.1862) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) What is missing from `bbscor:de_sitter_region_homeomorphic`.** The shape of the regions neither of whose two ends is on a circle of
  photons (for them only « at most two BTZ-like singularities » is proved, by `subsingleton_btz` for the two signs); for the others,
  that `T` is a disc when it has a BTZ-like point: proved here is that `T` minus this point is an annulus; the regions with a singular point
  in `T` that is not BTZ-like: space-like of degree `2`, of trivial holonomy, or a Misner point, which the paper excludes by causality
  (l.1116–1125). (For a `T` beside a component of the non-isolated photons, on a compact `Σ` no photon of which has degree `≥ 4`, every singular point of `T` being BTZ-like or over
  `dS²` of degree `2` (space-like, or of trivial holonomy): if `T` contains neither a closed causal curve nor a closed extended `ε`-leaf, the product by the extended `ε`-leaves is
  `GX.ExtLeafProduct.extRegionOver`.) If `T ∩ 𝒮 = ∅`, `T` itself is the annulus: with `Z ≃ₜ Circle` this is the first alternative of
  `GX.ThierryAssembly.DSShapes`, the form (I1) has in `GX.BBS.HSThierryAssembly`. The two others are not proved here for any class.
  In `GX.BBS.HSRegionShapes`, for the class of `one_end_component`: one end is always on a component of the non-isolated
  photons (`GX.RegionShapes.exists_regionOver`), and if these components are circles, `T` is an annulus without BTZ-like
  point or a disc with exactly one (`GX.RegionShapes.dsShape`).
* **(b)** `leaves` is about the leaves of the regular de Sitter part. The homeomorphism of the leaf space onto `Z` (l.1910–1912, for an
  annulus next to `C`) is not stated separately; it is the first component of `product`.
* **(c)** Whether `T ∖ 𝒮` is an annulus with photons of degree `≥ 4` is not decided; `degree_needed` refutes « exactly one leaf » only.
* **(d)** On the instances of `instance_singular_photon`, `Z ≃ₜ Circle` is not proved here; it is in `GX.DeSitterSide.instance_singular_photon`. `CompactOneManifoldInput` is not proved in the hub,
  so no instance satisfies all the hypotheses of `annulus_of_input`; its other hypotheses hold on the instances.
* **(e)** In `one_end_component` the component of the photons may be one extreme BTZ-like point; no product is proved here in that case, nor when
  the end is a point of `T`; the end of the other sign is then on a component of the non-isolated photons, which gives the
  product (`GX.RegionShapes.exists_regionOver`). That an end which is a point of `T` is BTZ-like of sign `b` is not in the statement; it follows from
  `GX.LeafEndsNoTachyon.leaf_ends`.
* **(f)** Positivity is not used, so neither convention (OQ-179) matters; OQ-176 is not touched.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLeafEndsNoTachyon`, `GX.BBS.HSLineFoliation`, `GX.BBS.HSIsotropicApex`, `GX.BBS.HSIsotropicTotal` and
`GX.SingularII.Unloopable`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight

namespace GX.RegionAnnulus

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The flow along the leaves, and the end as a function of the origin -/

section Flow

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p q y z w : M}

/-- **The sink property** of `z` for the future `ε`-half-leaves (the hypothesis of
`GX.LeafSink.futureEnd_of_sink`): for every neighbourhood `V` of `z`, every regular de Sitter point near
`z` has a future half-leaf contained in `V` that converges to a point of `V` outside `A.regDeSitter`. -/
def Sink (A : SingularHSStructure M) (ε : ℝ) (z : M) : Prop :=
  ∀ V ∈ 𝓝 z, ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter →
    ∃ z' ∈ V, z' ∉ A.regDeSitter ∧ FutureEnd A ε q z' ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V

/-- The points of a leaf reached from the points near `p` are near those reached from `p`. -/
theorem eventually_flow (hε : ε ^ 2 = 1) (h : A.IsoFutLeafRel ε p w) {N : Set M} (hN : N ∈ 𝓝 w) :
    ∀ᶠ q in 𝓝 p, ∃ w' ∈ N, A.IsoFutLeafRel ε q w' := by
  have step : ∀ {x y : M} {N : Set M}, A.IsoFutArc ε x y → N ∈ 𝓝 y →
      ∀ᶠ q in 𝓝 x, ∃ w' ∈ N, A.IsoFutLeafRel ε q w' := by
    intro x y N h hN
    obtain ⟨e, he, hxe, hxd, L, hL, hseg, rfl⟩ := read_from_start hε h
    obtain ⟨hc, hev⟩ := flow_near hε he hxe hxd (p := fun _ => L) continuousAt_const hseg
    filter_upwards [hc.preimage_mem_nhds hN, hev] with u hu hu'
    exact ⟨_, hu, Relation.TransGen.single (hu'.1 hL)⟩
  induction h generalizing N with
  | single h => exact step h hN
  | tail _ h ih =>
    filter_upwards [ih (eventually_mem_nhds_iff.2 (step h hN) |> fun h => h.mono fun _ h => mem_of_mem_nhds h)]
      with q ⟨w', hw', hq⟩
    obtain ⟨w'', h1, h2⟩ := hw'
    exact ⟨w'', h1, SingularHSStructure.isoFutLeafRel_trans hq h2⟩

/-- The origin of a half-leaf that converges is a regular de Sitter point. -/
theorem mem_of_futureEnd (hε : ε ^ 2 = 1) (h : FutureEnd A ε p z) : p ∈ A.regDeSitter := by
  obtain ⟨c, -, h0, hle, -, -⟩ := h
  have := (hle 0 le_rfl 0 le_rfl).2 le_rfl
  rw [h0] at this
  exact (SingularHSStructure.isoLeafRel_regDeSitter hε
    (show A.IsoFutLeafRel ε p p from this).isoLeafRel).1

/-- The half-leaf of a later point has the same end. -/
theorem futureEnd_of_later (h : FutureEnd A ε p z) (hw : A.IsoFutLeafRel ε p w) :
    FutureEnd A ε w z := by
  obtain ⟨c, hc, h0, hle, him, hz⟩ := h
  have hw' : w ∈ c '' Ici 0 := by rw [him]; exact hw
  obtain ⟨t, ht, rfl⟩ := hw'
  have ht0 : (0 : ℝ) ≤ t := ht
  refine ⟨fun s => c (t + s), hc.comp (by fun_prop) fun s hs => add_nonneg ht0 hs, by simp,
    fun s hs s' hs' => ?_, ?_, hz.comp (tendsto_atTop_add_const_left _ t tendsto_id)⟩
  · rw [hle _ (add_nonneg ht0 hs) _ (add_nonneg ht0 hs')]; exact add_le_add_iff_left t
  · ext v
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hle _ ht0 _ (add_nonneg ht0 hs)).2 (le_add_of_nonneg_right hs)
    · intro hv
      have hv' : v ∈ c '' Ici 0 := by
        rw [him]; exact SingularHSStructure.isoFutLeafRel_trans hw hv
      obtain ⟨s, hs, rfl⟩ := hv'
      have := (hle _ ht0 _ hs).1 hv
      exact ⟨s - t, sub_nonneg.2 this, by simp⟩

/-- Two points of one leaf have the same end. -/
theorem futureEnd_iff_of_rel [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∉ A.regDeSitter)
    (h : A.IsoFutLeafRel ε p w) : FutureEnd A ε p z ↔ FutureEnd A ε w z :=
  ⟨fun h' => futureEnd_of_later h' h, fun h' => LeafSink.futureEnd_of_rel hε hz h h'⟩

/-- **The end depends continuously on the origin**: if the future half-leaf of `p` ends at `z`, a point
with the sink property, those of the points near `p` end near `z`. -/
theorem eventually_end [T2Space M] (hε : ε ^ 2 = 1) (h : FutureEnd A ε p z) (hs : Sink A ε z)
    {V : Set M} (hV : V ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 p, ∃ z' ∈ V, z' ∉ A.regDeSitter ∧ FutureEnd A ε q z' := by
  obtain ⟨w, hw, hwV⟩ := ConvergesTo.eventually h SingularHSStructure.isoFutLeafRel_trans
    (inter_mem (eventually_mem_nhds_iff.2 (hs V hV)) univ_mem)
  have hw' := (SingularHSStructure.isoLeafRel_regDeSitter hε
    (show A.IsoFutLeafRel ε p w from hw).isoLeafRel).2
  filter_upwards [eventually_flow hε hw
    (inter_mem (hwV w (SingularHSStructure.isoFutLeafRel_refl hw')).1
      (A.isOpen_regDeSitter.mem_nhds hw'))] with q ⟨w', ⟨h1, h2⟩, h3⟩
  obtain ⟨z', hz', hzd, hE, -⟩ := h1 h2
  exact ⟨z', hz', hzd, LeafSink.futureEnd_of_rel hε hzd h3 hE⟩

/-- `(u, s) ↦ [e u + s n]`, read back in `M`, is continuous. -/
theorem continuousAt_flow (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} (hye : y ∈ e.source)
    (hyd : e y ∈ HS.piece 2 .deSitter) {s : ℝ} (hs : isoCurve ε (e y) s ∈ e.target) :
    ContinuousAt (fun u : M × ℝ => e.symm (isoCurve ε (e u.1) u.2)) (y, s) := by
  obtain ⟨d, hdc, hdy, hd⟩ := exists_reading hye hyd
  have h1 : ContinuousAt (fun u : M × ℝ => isoCurve ε (d u.1 : HS 2) u.2) (y, s) :=
    ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve ε (v.1 : HS 2) v.2)
      (f := fun u : M × ℝ => (d u.1, u.2)) (continuous_isoCurve_uncurry hε).continuousAt
      ((ContinuousAt.comp (f := Prod.fst) (x := (y, s)) hdc continuousAt_fst).prodMk continuousAt_snd)
  have h2 : ContinuousAt e.symm (isoCurve ε (d y : HS 2) s) := by
    rw [hdy]; exact e.continuousAt_symm hs
  refine (ContinuousAt.comp (g := e.symm) (f := fun u : M × ℝ => isoCurve ε (d u.1 : HS 2) u.2)
    (x := (y, s)) h2 h1).congr ?_
  filter_upwards [continuousAt_fst.eventually hd] with u hu
  simp only [Function.comp_apply, hu.2]

/-- **The future half-leaf of the origin of an arc** is the arc and the half-leaf of its end point `q`,
if this one converges. -/
theorem mem_arc_or [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∉ A.regDeSitter)
    {e : OpenPartialHomeomorph M (HS 2)} {σ : HS 2} {L : ℝ} (hstd : A.IsoStdArc ε e σ L)
    (hq : FutureEnd A ε (e.symm (isoCurve ε σ L)) z)
    (hw : A.IsoFutLeafRel ε (e.symm (isoCurve ε σ 0)) w) :
    (∃ s ∈ Icc 0 L, e.symm (isoCurve ε σ s) = w) ∨
      A.IsoFutLeafRel ε (e.symm (isoCurve ε σ L)) w := by
  have hL0 := hstd.2.2.1
  have hcl := ConvergesTo.closure_eq hq
  have hqd := mem_of_futureEnd hε hq
  set q := e.symm (isoCurve ε σ L) with hqdef
  have hqq : A.IsoFutLeafRel ε q q := SingularHSStructure.isoFutLeafRel_refl hqd
  set γ : ℝ → M := fun s => e.symm (isoCurve ε σ s) with hγ
  have hγc : ContinuousOn γ (Icc 0 L) :=
    e.continuousOn_symm.comp (continuous_isoCurve hε hstd.2.1).continuousOn hstd.2.2.2
  refine RightOpen.stable hε (K := γ '' Icc 0 L ∪ {w | A.IsoFutLeafRel ε q w}) ?_ ?_
    (Or.inl ⟨0, ⟨le_rfl, hL0⟩, rfl⟩) hw
  · rintro u (⟨t, ht, rfl⟩ | hu)
    · rcases ht.2.lt_or_eq with htL | rfl
      · obtain ⟨k, hk, hka⟩ := exists_isoCurve_add hε hstd.2.1 t
        have key : ∀ r ∈ Icc 0 (k * (L - t)), t + r / k ∈ Icc t L ∧
            isoCurve ε (isoCurve ε σ t) r = isoCurve ε σ (t + r / k) := fun r hr => by
          refine ⟨⟨by linarith [div_nonneg hr.1 hk.le], ?_⟩, ?_⟩
          · have : r / k ≤ L - t := (div_le_iff₀ hk).2 (by linarith [hr.2])
            linarith
          · rw [hka, mul_div_cancel₀ _ hk.ne']
        have h0t : 0 ≤ t := ht.1
        refine ⟨e, isoCurve ε σ t, k * (L - t), mul_pos hk (sub_pos.2 htL),
          ⟨hstd.1, isoCurve_mem_deSitter hε hstd.2.1 _, (mul_pos hk (sub_pos.2 htL)).le,
            fun r hr => ?_⟩, by rw [isoCurve_zero], fun r hr => Or.inl ?_⟩
        · rw [(key r hr).2]
          exact hstd.2.2.2 _ ⟨h0t.trans (key r hr).1.1, (key r hr).1.2⟩
        · rw [(key r hr).2]
          exact ⟨_, ⟨ht.1.trans (key r hr).1.1, (key r hr).1.2⟩, rfl⟩
      · obtain ⟨e', σ', L', h1, h2, h3, h4⟩ := LeafSink.rightOpen_future hε q _ hqq
        exact ⟨e', σ', L', h1, h2, h3, fun r hr => Or.inr (h4 r hr)⟩
    · obtain ⟨e', σ', L', h1, h2, h3, h4⟩ := LeafSink.rightOpen_future hε q u hu
      exact ⟨e', σ', L', h1, h2, h3, fun r hr => Or.inr (h4 r hr)⟩
  · rintro u ⟨hu, hud⟩
    have hcomp : IsClosed (γ '' Icc 0 L) := (isCompact_Icc.image_of_continuousOn hγc).isClosed
    rw [closure_union, hcomp.closure_eq, hcl] at hu
    rcases hu with hu | rfl | hu
    · exact Or.inl hu
    · exact absurd hud hz
    · exact Or.inr hu

/-- Near a point, the leaves read in two charts are the same. -/
theorem eventually_isoLeaf_iff (hε : ε ^ 2 = 1) {e e' : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (he' : e' ∈ A.atlas) (hp : p ∈ A.regDeSitter) (hpe : p ∈ e.source)
    (hpe' : p ∈ e'.source) : ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∀ q' ∈ N,
      e q' ∈ isoLeaf ε (e q) → e' q' ∈ isoLeaf ε (e' q) := by
  obtain ⟨g, hg⟩ := A.exists_isoField_chart_change hε he he' hpe hpe' hp
  have hd := (A.mem_regDeSitter_iff.1 hp).2 e he hpe
  refine ⟨_, inter_mem hg ((e.continuousAt hpe).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hd)),
    fun q hq q' hq' h => ?_⟩
  rw [hq.1.1, hq'.1.1, ← smul_isoLeaf hε g hq.2]
  exact mem_image_of_mem _ h

/-- **Nearby leaves do not cross a small box twice.** Let the future half-leaf of `p` end at `z`, a point
with the sink property, and let `e` be a chart at `p`. For `q`, `q'` near `p`, if `q'` is on the future
half-leaf of `q`, it is on the plaque of `q` in the chart. -/
theorem label_local [T2Space M] (hε : ε ^ 2 = 1) (hp : FutureEnd A ε p z) (hs : Sink A ε z)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hpe : p ∈ e.source) :
    ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∀ q' ∈ N, A.IsoFutLeafRel ε q q' → e q' ∈ isoLeaf ε (e q) := by
  have hpd := mem_of_futureEnd hε hp
  have hzd := LeafSink.notMem_regDeSitter_of_sink hs
  -- along the half-leaf of `p`
  have key : ∀ y, A.IsoFutLeafRel ε p y → ∀ N₁ ∈ 𝓝 y, ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∃ y' ∈ N₁,
      A.IsoFutLeafRel ε q y' ∧ ∀ q' ∈ N, A.IsoFutLeafRel ε q q' →
        A.IsoFutLeafRel ε y' q' ∨ e q' ∈ isoLeaf ε (e q) := by
    -- one arc
    have step : ∀ y y₁, A.IsoFutLeafRel ε p y → A.IsoFutArc ε y y₁ →
        (y ≠ p → ∀ N₁ ∈ 𝓝 y, ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∃ y' ∈ N₁,
          A.IsoFutLeafRel ε q y' ∧ ∀ q' ∈ N, A.IsoFutLeafRel ε q q' →
            A.IsoFutLeafRel ε y' q' ∨ e q' ∈ isoLeaf ε (e q)) →
        ∀ N₁ ∈ 𝓝 y₁, ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∃ y' ∈ N₁,
          A.IsoFutLeafRel ε q y' ∧ ∀ q' ∈ N, A.IsoFutLeafRel ε q q' →
            A.IsoFutLeafRel ε y' q' ∨ e q' ∈ isoLeaf ε (e q) := by
      intro y y₁ hy h ih N₁ hN₁
      obtain ⟨e₁, he₁, hye, hyd, L, hL, hseg, rfl⟩ := read_from_start hε h
      have hT : ∀ s ∈ Icc 0 L, isoCurve ε (e₁ y) s ∈ e₁.target := fun s hs => by
        rcases hL.eq_or_lt with h0 | h0
        · have h1 : s = 0 := le_antisymm (hs.2.trans h0.symm.le) hs.1
          have := hseg 0 ⟨le_rfl, zero_le_one⟩
          rwa [zero_mul, ← h1] at this
        · have := hseg (s / L) ⟨div_nonneg hs.1 hL, (div_le_one h0).2 hs.2⟩
          rwa [div_mul_cancel₀ _ h0.ne'] at this
      obtain ⟨hc, hev⟩ := flow_near hε he₁ hye hyd (p := fun _ => L) continuousAt_const hseg
      have hy₁ : FutureEnd A ε (e₁.symm (isoCurve ε (e₁ y) L)) z :=
        futureEnd_of_later hp (SingularHSStructure.isoFutLeafRel_trans hy (Relation.TransGen.single h))
      -- the arcs from the points near `y` stay in the chart
      have htube : ∀ᶠ u in 𝓝 y, ∀ s ∈ Icc 0 L, isoCurve ε (e₁ u) s ∈ e₁.target := by
        obtain ⟨d, hdc, hdy, hd⟩ := exists_reading hye hyd
        have : ∀ᶠ u in 𝓝 y, ∀ s ∈ Icc 0 L, isoCurve ε (d u : HS 2) s ∈ e₁.target := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
          have h1 : ContinuousAt (fun u : M × ℝ => isoCurve ε (d u.1 : HS 2) u.2) (y, s) :=
            ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve ε (v.1 : HS 2) v.2)
              (f := fun u : M × ℝ => (d u.1, u.2)) (continuous_isoCurve_uncurry hε).continuousAt
              ((ContinuousAt.comp (f := Prod.fst) (x := (y, s)) hdc continuousAt_fst).prodMk
                continuousAt_snd)
          exact h1.preimage_mem_nhds (e₁.open_target.mem_nhds (by
            show isoCurve ε (d y : HS 2) s ∈ _; rw [hdy]; exact hT s hs))
        filter_upwards [this, hd] with u h1 h2
        rwa [h2.2] at h1
      have hdS : ∀ᶠ u in 𝓝 y, u ∈ e₁.source ∧ e₁ u ∈ HS.piece 2 .deSitter :=
        (show ∀ᶠ u in 𝓝 y, u ∈ e₁.source from e₁.open_source.mem_nhds hye).and
          ((e₁.continuousAt hye).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hyd))
      -- the half-leaf of `u` near `y`: the arc, then the half-leaf of its end
      have hfwd : ∀ᶠ u in 𝓝 y, e₁.symm (isoCurve ε (e₁ u) L) ∈ N₁ ∧
          A.IsoFutLeafRel ε u (e₁.symm (isoCurve ε (e₁ u) L)) ∧ ∀ q', A.IsoFutLeafRel ε u q' →
            (∃ s ∈ Icc 0 L, e₁.symm (isoCurve ε (e₁ u) s) = q') ∨
              A.IsoFutLeafRel ε (e₁.symm (isoCurve ε (e₁ u) L)) q' := by
        filter_upwards [htube, hdS, hc.preimage_mem_nhds hN₁, hev,
          hc.eventually (eventually_end hε hy₁ hs univ_mem)] with u h1 h2 h3 h4 ⟨z', _, h5, h6⟩
        refine ⟨h3, Relation.TransGen.single (h4.1 hL), fun q' hq' => ?_⟩
        refine mem_arc_or hε h5 ⟨he₁, h2.2, hL, h1⟩ h6 ?_
        rwa [isoCurve_zero, e₁.left_inv h2.1]
      by_cases hyp : y = p
      · subst hyp
        obtain ⟨N₂, hN₂, hN₂'⟩ := eventually_isoLeaf_iff hε he₁ he hpd hye hpe
        refine ⟨_, inter_mem hN₂ (hfwd.and (hdS.and htube)), fun q hq => ⟨_, hq.2.1.1, hq.2.1.2.1, ?_⟩⟩
        intro q' hq' h'
        refine (hq.2.1.2.2 q' h').symm.imp_right ?_
        rintro ⟨s, hs', rfl⟩
        refine hN₂' q hq.1 _ hq'.1 ?_
        rw [e₁.right_inv (hq.2.2.2 s hs')]
        exact isoCurve_mem_isoLeaf ε _ s
      · -- the arcs from the points near `y` do not come near `p`
        have hoff : ∀ᶠ v : M × M in 𝓝 (y, p), ∀ s ∈ Icc 0 L,
            e₁.symm (isoCurve ε (e₁ v.1) s) ≠ v.2 := by
          refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs' => ?_
          have hne : e₁.symm (isoCurve ε (e₁ y) s) ≠ p := fun h' => hyp (by
            have h1 : A.IsoFutLeafRel ε y p := by
              have hstd : A.IsoStdArc ε e₁ (e₁ y) L := ⟨he₁, hyd, hL, hT⟩
              have := hstd.isoFutArc hε ⟨le_rfl, hL⟩ hs' hs'.1
              rw [isoCurve_zero, e₁.left_inv hye, h'] at this
              exact Relation.TransGen.single this
            exact ConvergesTo.eq_of_cycle hp hy h1)
          have h1 : ContinuousAt (fun v : (M × M) × ℝ => (e₁.symm (isoCurve ε (e₁ v.1.1) v.2), v.1.2))
              ((y, p), s) :=
            (ContinuousAt.comp (g := fun u : M × ℝ => e₁.symm (isoCurve ε (e₁ u.1) u.2))
              (f := fun v : (M × M) × ℝ => (v.1.1, v.2)) (x := ((y, p), s))
              (continuousAt_flow hε hye hyd (hT s hs')) (by fun_prop)).prodMk (by fun_prop)
          exact h1.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
        rw [nhds_prod_eq] at hoff
        obtain ⟨N₃, hN₃, N₄, hN₄, hoff'⟩ := Filter.eventually_prod_iff.1 hoff
        obtain ⟨N, hN, h'⟩ := ih hyp _ (inter_mem hfwd hN₃)
        refine ⟨_, inter_mem hN hN₄, fun q hq => ?_⟩
        obtain ⟨u, ⟨⟨h1, h2, h3⟩, hu₃⟩, h4, h5⟩ := h' q hq.1
        refine ⟨_, h1, SingularHSStructure.isoFutLeafRel_trans h4 h2, fun q' hq' hr => ?_⟩
        rcases h5 q' hq'.1 hr with h6 | h6
        · rcases h3 q' h6 with ⟨s, hs', h7⟩ | h7
          · exact absurd h7 (hoff' hu₃ hq'.2 s hs')
          · exact Or.inl h7
        · exact Or.inr h6
    intro y hy
    induction hy with
    | single h =>
      exact step p _ (SingularHSStructure.isoFutLeafRel_refl hpd) h fun h' => absurd rfl h'
    | tail h1 h2 ih => exact step _ _ h1 h2 fun _ => ih
  -- a neighbourhood of `z` whose half-leaves do not come near `p`
  have hpz : p ≠ z := fun h => hzd (h ▸ hpd)
  obtain ⟨U, V, hU, hV, hpU, hzV, hUV⟩ := t2_separation hpz
  obtain ⟨y, hy, hyV⟩ := ConvergesTo.eventually hp SingularHSStructure.isoFutLeafRel_trans
    (eventually_mem_nhds_iff.2 (hs V (hV.mem_nhds hzV)))
  have hyd := (SingularHSStructure.isoLeafRel_regDeSitter hε
    (show A.IsoFutLeafRel ε p y from hy).isoLeafRel).2
  obtain ⟨N, hN, h⟩ := key y hy _ (inter_mem (hyV y (SingularHSStructure.isoFutLeafRel_refl hyd))
    (A.isOpen_regDeSitter.mem_nhds hyd))
  refine ⟨_, inter_mem hN (hU.mem_nhds hpU), fun q hq q' hq' hr => ?_⟩
  obtain ⟨y', ⟨h1, h2⟩, -, h3⟩ := h q hq.1
  refine (h3 q' hq'.1 hr).resolve_left fun h4 => ?_
  obtain ⟨-, -, -, -, h5⟩ := h1 h2
  exact Set.disjoint_left.1 hUV hq'.2 (h5 h4)

end Flow

/-! ## 2. The sink property at the ends of a region -/

section Sinks

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p q x y z : M}

/-- **Near a regular photon `y` of `∂ℍ²₊(Σ)`** a chart reads the whole future half-leaf of each regular de
Sitter point `q`, and its end. -/
theorem regular_core [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) {V : Set M}
    (hV : V ∈ 𝓝 y) : ∃ e ∈ A.atlas, y ∈ e.source ∧ e y ∈ HS.piece 2 .bdPlus ∧ ∀ᶠ q in 𝓝 y,
      q ∈ e.source ∧ (q ∈ A.regDeSitter → e q ∈ HS.piece 2 .deSitter ∧
        (∀ s, 0 ≤ s → isoCurve ε (e q) s ∈ e.target) ∧ isoField ε (e q) ∈ e.target ∧
        e.symm (isoField ε (e q)) ∈ V ∧ e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus ∧
        FutureEnd A ε q (e.symm (isoField ε (e q))) ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V) := by
  obtain ⟨e, he, hye, hyb⟩ := hy
  refine ⟨e, he, hye, hyb, ?_⟩
  have hV' : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hye))
      ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds ?_)
    rwa [e.left_inv hye]
  filter_upwards [e.open_source.mem_nhds hye,
    (e.continuousAt hye).eventually (eventually_isoCurve_mem hε hyb hV')] with q hqe hq
  refine ⟨hqe, fun hqd => ?_⟩
  have hd : e q ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 hqd).2 e he hqe
  obtain ⟨h1, h2⟩ := hq hd
  have hzb : e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus :=
    ⟨e, he, e.map_target h2.1, by rw [e.right_inv h2.1]; exact isoField_mem_bdPlus hε hd⟩
  have hlim : Tendsto (fun s => e.symm (isoCurve ε (e q) s)) atTop (𝓝 (e.symm (isoField ε (e q)))) :=
    (e.continuousAt_symm h2.1).tendsto.comp (tendsto_isoCurve_atTop hε hd)
  have hq0 : e.symm (isoCurve ε (e q) 0) = q := by rw [isoCurve_zero, e.left_inv hqe]
  have hread : ReadsLeaf A ε (e q) fun s => e.symm (isoCurve ε (e q) s) :=
    ⟨hd, e.continuousOn_symm.comp (continuous_isoCurve hε hd).continuousOn fun s hs => (h1 s hs).1,
      fun r _ => ⟨e, he, 1, 1, one_pos, fun r' hr' _ =>
        ⟨e.map_target (h1 r' hr').1, by rw [e.right_inv (h1 r' hr').1, one_smul]⟩⟩⟩
  have hE := hread.futureEnd hε hlim (notMem_regDeSitter_of_bdPlus hzb)
  rw [hq0] at hE
  refine ⟨hd, fun s hs => (h1 s hs).1, h2.1, h2.2, hzb, hE.1, ?_⟩
  rw [hE.2]
  rintro _ ⟨s, hs, rfl⟩
  exact (h1 s hs).2

/-- The sink property at a regular photon of `∂ℍ²₊(Σ)`. -/
theorem sink_regular [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) : Sink A ε y :=
  fun V hV => by
    obtain ⟨e, -, -, -, h⟩ := regular_core hε hy hV
    filter_upwards [h] with q hq hqd
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := hq.2 hqd
    exact ⟨_, h1, notMem_regDeSitter_of_bdPlus h2, h3, h4⟩

/-- **The sink property at a photon of `∂ℍ²₊(Σ)` in the closure of a de Sitter region.** -/
theorem sink_photon [T2Space M] (hε : ε ^ 2 = 1) {T : Set M} (hT : T ∈ A.dsRegions)
    (hzT : z ∈ closure T) (hz : z ∈ PhotonSides.bdPart A true) : Sink A ε z := by
  rcases LeafEndsNoTachyon.photon_types hT hzT hz with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
  · exact sink_regular hε h
  · exact fun V hV => (LeafSinkExtreme.futureEnd_near hC h hε hV).mono fun q hq hqd =>
      ⟨z, mem_of_mem_nhds hV, fun h => (A.mem_regDeSitter_iff.1 h).1 hC.mem_sing, hq hqd⟩
  · exact fun V hV => (future_sink hε hC hp (by omega) hV).mono fun q hq hqd => by
      obtain ⟨z', h1, h2, h3, h4, -⟩ := hq hqd
      exact ⟨z', h1, h2, h3, h4⟩

/-- **The sink property at a photon of `∂ℍ²₋(Σ)` in the closure of a de Sitter region**, for the past
half-leaves: it is the sink property for the antipodal structure. -/
theorem sink_photon_past [T2Space M] (hε : ε ^ 2 = 1) {T : Set M} (hT : T ∈ A.dsRegions)
    (hzT : z ∈ closure T) (hz : z ∈ PhotonSides.bdPart A false) : Sink (antipodal A) (-ε) z := by
  rcases LeafEndsNoTachyon.photon_types hT hzT hz with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, -⟩⟩
  · exact sink_regular (neg_sq_eq_one hε) (by rw [regPiece_bdPlus_antipodal]; exact h)
  · exact LeafSink.sink_antipodal hε fun V hV =>
      (LeafSinkExtreme.pastEnd_near hC h hε hV).mono fun q hq hqd =>
        ⟨z, mem_of_mem_nhds hV, fun h => (A.mem_regDeSitter_iff.1 h).1 hC.mem_sing, hq hqd⟩
  · exact LeafSink.sink_antipodal hε fun V hV =>
      (past_sink hε hC hp (by omega) hV).mono fun q hq hqd => by
        obtain ⟨z', h1, h2, h3, h4, -⟩ := hq hqd
        exact ⟨z', h1, h2, h3, h4⟩

end Sinks

/-! ## 3. The half-leaves that end at a given point of a circle of photons -/

section Unique

variable {p σ σ' : HS 2} {ε : ℝ}

/-- **The points of the `ε`-leaf that ends at `p ∈ ∂ℍ²₊` have one direction at `p`.** -/
theorem dirOf_leaf_eq (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .bdPlus)
    (hσ : σ ∈ HS.piece 2 .deSitter) (hσ' : σ' ∈ HS.piece 2 .deSitter) (h : isoField ε σ = p)
    (h' : isoField ε σ' = p) : dirOf p (σ' : 𝕄) = dirOf p (σ : 𝕄) := by
  have hq : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  have hm : σ' ∈ isoLeaf ε σ := (mem_isoLeaf_iff' hε hσ).2 ⟨hσ', h'.trans h.symm⟩
  rw [isoLeaf_eq_range_isoCurve] at hm
  obtain ⟨r, rfl⟩ := hm
  have hn := coe_isoField' hε (mem_closedDS_of_mem_deSitter hσ)
  rw [h] at hn
  have h0 := add_smul_isoDir_ne_zero hε hσ r
  have hne : tpMk p ((σ : 𝕄) + r • isoDir ε (σ : 𝕄)) ≠ 0 := by
    have := tpMk_leaf_ne_zero hq hε hσ one_pos r
    rwa [one_smul] at this
  rw [isoCurve, coe_rayNormalize _ h0, dirOf_smul_of_pos p hne (inv_pos.2 (norm_pos_iff.2 h0))]
  exact dirOf_congr p ((tpMk_eq_tpMk_iff p).2 ⟨r, by rw [hn]⟩)

/-- **That direction is fixed by `Γ_p`.** -/
theorem smul_dirOf_leaf (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .bdPlus)
    (hσ : σ ∈ HS.piece 2 .deSitter) (h : isoField ε σ = p) (B : GammaP p) :
    B • dirOf p (σ : 𝕄) = dirOf p (σ : 𝕄) := by
  have hq : Causal.Flat.minkQ (p : 𝕄) = 0 := hp.1
  have hne : tpMk p (σ : 𝕄) ≠ 0 := by
    have := tpMk_leaf_ne_zero hq hε hσ one_pos 0
    rwa [one_smul, zero_smul, add_zero] at this
  obtain ⟨c, hc, hcB⟩ := HS.exists_coe_smul (B : Causal.Flat.lorentz 2) σ
  rw [← dirOf_gammaP p B hne, ← dirOf_smul_of_pos p (tpMk_gammaP_ne_zero B hne) hc]
  have h1 := dirOf_leaf_eq hε hp hσ ((HS.smul_mem_piece_iff (B : Causal.Flat.lorentz 2)).2 hσ) h
    (by rw [isoField_smul hε _ hσ, h, gammaP_smul_pt])
  rw [hcB] at h1
  exact h1

/-- **In degree `2`** a direction fixed by `Γ_p` is developed at exactly one point of the link. -/
theorem ncard_chartFiber_of_degree {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {k : ℕ}
    (hk : 1 ≤ k) (hC : C.linkType.degree = 2 * k) {σ : Link C.pt}
    (hσ : ∀ B : GammaP C.pt, B • σ = σ) : (C.chartFiber σ).ncard = k := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ (by rw [hC]; omega)
  rw [hC] at hfg
  rw [hfg] at h
  exact h.ncard_chartFiber hk hg hσ

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x y : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Two half-leaves that end at a regular photon** `y` of `∂ℍ²₊(Σ)`, with origins near `y`, are one in the
other. -/
theorem regular_unique [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) :
    ∃ W ∈ 𝓝 y, ∀ q ∈ W, ∀ q' ∈ W, FutureEnd A ε q y → FutureEnd A ε q' y →
      A.IsoFutLeafRel ε q q' ∨ A.IsoFutLeafRel ε q' q := by
  obtain ⟨e, he, hye, -, hW⟩ := regular_core hε hy univ_mem
  refine ⟨_, hW, ?_⟩
  -- the case where `e q'` is after `e q`
  have key : ∀ q ∈ {q | q ∈ e.source ∧ (q ∈ A.regDeSitter → e q ∈ HS.piece 2 .deSitter ∧
        (∀ s, 0 ≤ s → isoCurve ε (e q) s ∈ e.target) ∧ isoField ε (e q) ∈ e.target ∧
        e.symm (isoField ε (e q)) ∈ (univ : Set M) ∧ e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus ∧
        FutureEnd A ε q (e.symm (isoField ε (e q))) ∧ {w | A.IsoFutLeafRel ε q w} ⊆ univ)},
      ∀ q' ∈ e.source, q ∈ A.regDeSitter → e q' ∈ isoLeaf ε (e q) → DSLe (e q) (e q') →
        A.IsoFutLeafRel ε q q' := by
    intro q hq q' hq' hqd hl hle
    obtain ⟨h1, h2, -⟩ := hq.2 hqd
    rw [isoLeaf_eq_range_isoCurve] at hl
    obtain ⟨s, hs⟩ := hl
    have hs0 : 0 ≤ s := by
      rw [← hs] at hle
      nth_rewrite 1 [← isoCurve_zero ε (e q)] at hle
      exact (dsLe_isoCurve_iff hε h1).1 hle
    have := isoFutArc_of_isoCurve hε he h1 hs0 fun t ht => h2 t ht.1
    rw [isoCurve_zero, e.left_inv hq.1, hs, e.left_inv hq'] at this
    exact Relation.TransGen.single this
  have hend : ∀ q ∈ {q | q ∈ e.source ∧ (q ∈ A.regDeSitter → e q ∈ HS.piece 2 .deSitter ∧
        (∀ s, 0 ≤ s → isoCurve ε (e q) s ∈ e.target) ∧ isoField ε (e q) ∈ e.target ∧
        e.symm (isoField ε (e q)) ∈ (univ : Set M) ∧ e.symm (isoField ε (e q)) ∈ A.regPiece .bdPlus ∧
        FutureEnd A ε q (e.symm (isoField ε (e q))) ∧ {w | A.IsoFutLeafRel ε q w} ⊆ univ)},
      FutureEnd A ε q y → e q ∈ HS.piece 2 .deSitter ∧ isoField ε (e q) = e y := fun q hq hE => by
    obtain ⟨h1, -, h3, -, -, h4, -⟩ := hq.2 (mem_of_futureEnd hε hE)
    have : y = e.symm (isoField ε (e q)) :=
      ConvergesTo.unique h4 hE SingularHSStructure.isoFutLeafRel_trans
    exact ⟨h1, by rw [this, e.right_inv h3]⟩
  intro q hq q' hq' hE hE'
  obtain ⟨h1, h2⟩ := hend q hq hE
  obtain ⟨h1', h2'⟩ := hend q' hq' hE'
  have hl : e q' ∈ isoLeaf ε (e q) := (mem_isoLeaf_iff' hε h1).2 ⟨h1', h2'.trans h2.symm⟩
  have hl' : e q ∈ isoLeaf ε (e q') := (mem_isoLeaf_iff' hε h1').2 ⟨h1, h2.trans h2'.symm⟩
  rcases dsLe_total_of_mem_isoLeaf hε h1 (mem_isoLeaf_self ε (e q)) hl with h | h
  · exact Or.inl (key q hq q' hq'.1 (mem_of_futureEnd hε hE) hl h)
  · exact Or.inr (key q' hq' q hq.1 (mem_of_futureEnd hε hE') hl' h)

/-- A regular photon of `∂ℍ²₊(Σ)` is the end of a half-leaf with origin in any neighbourhood. -/
theorem regular_exists [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) {V : Set M}
    (hV : V ∈ 𝓝 y) : ∃ q ∈ V, q ∈ A.regDeSitter ∧ FutureEnd A ε q y := by
  obtain ⟨e, he, hye, hyb, hW⟩ := regular_core hε hy univ_mem
  have hN : e.target ∩ e.symm ⁻¹' (V ∩ _) ∈ 𝓝 (e y) := inter_mem (e.open_target.mem_nhds (e.map_source hye))
    ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds
      (by rw [e.left_inv hye]; exact inter_mem hV hW))
  obtain ⟨⟨σ, ⟨hσt, hσV, hσW⟩, hσ, hσy⟩, -⟩ := exists_near_both hε hyb hN
  have hqd : e.symm σ ∈ A.regDeSitter :=
    ⟨e, he, e.map_target hσt, by rw [e.right_inv hσt]; exact hσ⟩
  obtain ⟨-, -, -, -, -, h, -⟩ := hσW.2 hqd
  rw [e.right_inv hσt, hσy, e.left_inv hye] at h
  exact ⟨_, hσV, hqd, h⟩

/-- **The representation of the regular de Sitter points near an apex over `∂ℍ²₊`**, `V ∈ 𝓝 x`, `W ∈ 𝓝 p`:
the points near `x` are over `[E s, t]`, `0 ≤ s ≤ 1`, `0 < t < δ`, and all the `[cos t p + sin t w(s)]` with such
`s`, `t` are in `W`, all the points of `M` over the `[E s, t]`, `0 < t < δ`, in `V`. -/
theorem exists_rep {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)} (hx : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) {V : Set M} (hV : V ∈ 𝓝 x)
    {W : Set (HS 2)} (hW : W ∈ 𝓝 C.pt) :
    ∃ δ > 0, δ ≤ Real.pi ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t < δ → arcPt C.pt (Δ.vlift s) t ∈ W) ∧
      (∀ s t, 0 < t → t < δ → conePt Δ s t ∈ φ.target ∧ φ.symm (conePt Δ s t) ∈ V) ∧
      ∀ᶠ q in 𝓝 x, q ∉ A.sing → ∃ s ∈ Icc (0 : ℝ) 1, ∃ t, 0 < t ∧ t < δ ∧
        φ.symm (conePt Δ s t) = q := by
  haveI := C.nonempty
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ₁, hδ₁, hδW⟩ := exists_height_of_nhds Δ 0 1 hW
  obtain ⟨δ₂, hδ₂, hδπ, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hN]
    exact φ.image_mem_nhds hx (inter_mem hV (φ.open_source.mem_nhds hx)))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_right _ _).trans hδπ.le,
    fun s hs t h1 h2 => hδW s hs t h1 (h2.trans_le (min_le_left _ _)), fun s t h1 h2 => ?_, ?_⟩
  · have h3 := h2.trans_le (min_le_right δ₁ δ₂)
    obtain ⟨y, hy, he⟩ := hsub (show BiSusp.ht (conePt Δ s t) < δ₂ by
      rw [ht_conePt Δ s h1 (h3.trans hδπ)]; exact h3)
    rw [← he, φ.left_inv hy.2]
    exact ⟨φ.map_source hy.2, hy.1⟩
  have hopen : {q | BiSusp.ht q < min δ₁ δ₂} ∈ 𝓝 (φ x) :=
    (isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
      show BiSusp.ht (φ x) < _; rw [h0]; exact lt_min hδ₁ hδ₂)
  filter_upwards [φ.open_source.mem_nhds hx, (φ.continuousAt hx).preimage_mem_nhds hopen]
    with q hq hqt hqs
  have hnp : φ q ∉ BiSusp.poles L := fun h => hqs ((hφ.1 q hq).1 h)
  obtain ⟨ht0, htπ⟩ := BiSusp.notMem_poles_iff.1 hnp
  obtain ⟨σ, t, hmk⟩ := BiSusp.mk_surjective (φ q)
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem 0 s
  rw [← hmk, BiSusp.ht_mk] at ht0 htπ
  have htlt : (t : ℝ) < min δ₁ δ₂ := by
    have : BiSusp.ht (φ q) < min δ₁ δ₂ := hqt
    rwa [← hmk, BiSusp.ht_mk] at this
  refine ⟨s + n, ⟨hn.1, by linarith [hn.2]⟩, t, ht0, htlt, ?_⟩
  rw [conePt, projIcc_val, Δ.periodic.add_int, hmk, φ.left_inv hq]

/-- **The half-leaf of a point over `[E s, t]`** whose half-leaf `[σ + r n]` in `dS²` ends at `p`: it is read over the
half-line `{[E s, u]}`, at a continuous height `T r`. -/
theorem cone_path (hε : ε ^ 2 = 1) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hφ : A.IsIso Δ.suspStructure φ)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) {δ : ℝ} (hδπ : δ ≤ Real.pi)
    (htgt : ∀ s t, 0 < t → t < δ → conePt Δ s t ∈ φ.target) {s t : ℝ} (ht : 0 < t ∧ t < δ)
    (hσ : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter)
    (hE : isoField ε (arcPt C.pt (Δ.vlift s) t) = C.pt)
    (hlow : ∀ r, 0 ≤ r → ∀ u, 0 < u → u < Real.pi →
      arcPt C.pt (Δ.vlift s) u = isoCurve ε (arcPt C.pt (Δ.vlift s) t) r → u < δ) :
    ∃ T : ℝ → ℝ, (∀ r, 0 < T r ∧ T r < δ) ∧ T 0 = t ∧
      (∀ r, 0 ≤ r → arcPt C.pt (Δ.vlift s) (T r) = isoCurve ε (arcPt C.pt (Δ.vlift s) t) r) ∧
      ReadsLeaf A ε (arcPt C.pt (Δ.vlift s) t) fun r => φ.symm (conePt Δ s (T r)) := by
  set w := Δ.vlift s with hw
  set σ := arcPt C.pt w t with hσd
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  have hw0 := Δ.tpMk_vlift_ne s
  have hds := fun r => isoCurve_mem_deSitter hε hσ r
  have hne : ∀ r, tpMk C.pt (isoCurve ε σ r : 𝕄) ≠ 0 := fun r => by
    have := tpMk_leaf_ne_zero hq hε (hds r) one_pos 0
    rwa [one_smul, zero_smul, add_zero] at this
  have hfield : ∀ r, isoField ε (isoCurve ε σ r) = C.pt := fun r =>
    ((mem_isoLeaf_iff' hε hσ).1 (isoCurve_mem_isoLeaf ε σ r)).2.trans hE
  have hdir : ∀ r, dirOf C.pt (isoCurve ε σ r : 𝕄) = dirOf C.pt w := fun r => by
    rw [dirOf_leaf_eq hε hp hσ (hds r) hE (hfield r), hσd,
      dirOf_arcPt C.pt hw0 ht.1 (ht.2.trans_le hδπ)]
  set T : ℝ → ℝ := fun r => arcAngle C.pt (isoCurve ε σ (max r 0) : 𝕄) w with hT
  have hTm : ∀ r, 0 < T r ∧ T r < Real.pi := fun r => arcAngle_mem C.pt (hne _) hw0
  have hTr : ∀ r, arcPt C.pt w (T r) = isoCurve ε σ (max r 0) := fun r =>
    arcPt_arcAngle C.pt (hne _) hw0 (hdir _)
  have hTδ : ∀ r, T r < δ := fun r =>
    hlow _ (le_max_right r 0) (T r) (hTm r).1 (hTm r).2 (hTr r)
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun r => by
    have h1 : Continuous fun r => ((isoCurve ε σ (max r 0) : HS 2) : 𝕄) :=
      continuous_subtype_val.comp ((continuous_isoCurve hε hσ).comp (by fun_prop))
    exact ContinuousAt.comp (g := fun v : 𝕄 × 𝕄 => arcAngle C.pt v.1 v.2)
      (f := fun r => (((isoCurve ε σ (max r 0) : HS 2) : 𝕄), w))
      (continuousAt_arcAngle C.pt (hne _) hw0) (h1.prodMk continuous_const).continuousAt
  refine ⟨T, fun r => ⟨(hTm r).1, hTδ r⟩, ?_, fun r hr => by rw [hTr, max_eq_left hr], hσ,
    (φ.symm.continuousOn.comp_continuous (continuous_conePt Δ continuous_const hTc)
      fun r => htgt _ _ (hTm r).1 (hTδ r)).continuousOn, fun r _ => ?_⟩
  · simp only [hT, max_self, isoCurve_zero]
    exact arcAngle_arcPt C.pt hw0 ht.1 (ht.2.trans_le hδπ)
  · obtain ⟨e, he, g, η, hη, h⟩ := exists_chart_path hφ (S := fun _ => s) continuous_const hTc hTm
      (fun r => htgt _ _ (hTm r).1 (hTδ r)) r
    refine ⟨e, he, g, η, hη, fun r' hr' hd => ?_⟩
    have := h r' hd
    rwa [hTr, max_eq_left hr'] at this

/-- **Two points over one half-line `{[E s, t]}`** whose half-leaves in `dS²` end at `p`: the later is on the
future half-leaf of the earlier. -/
theorem cone_rel (hε : ε ^ 2 = 1) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hφ : A.IsIso Δ.suspStructure φ)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) {δ : ℝ} (hδπ : δ ≤ Real.pi)
    (htgt : ∀ s t, 0 < t → t < δ → conePt Δ s t ∈ φ.target) {s t t' : ℝ} (ht : 0 < t ∧ t < δ)
    (ht' : 0 < t' ∧ t' < δ) (hσ : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter)
    (hσ' : arcPt C.pt (Δ.vlift s) t' ∈ HS.piece 2 .deSitter)
    (hE : isoField ε (arcPt C.pt (Δ.vlift s) t) = C.pt)
    (hE' : isoField ε (arcPt C.pt (Δ.vlift s) t') = C.pt)
    (hlow : ∀ r, 0 ≤ r → ∀ u, 0 < u → u < Real.pi →
      arcPt C.pt (Δ.vlift s) u = isoCurve ε (arcPt C.pt (Δ.vlift s) t) r → u < δ)
    (hle : DSLe (arcPt C.pt (Δ.vlift s) t) (arcPt C.pt (Δ.vlift s) t')) :
    A.IsoFutLeafRel ε (φ.symm (conePt Δ s t)) (φ.symm (conePt Δ s t')) := by
  obtain ⟨T, hT, hT0, hTr, hread⟩ := cone_path hε hφ hp hδπ htgt ht hσ hE hlow
  have hw0 := Δ.tpMk_vlift_ne s
  -- `[cos t′ p + sin t′ w]` is on the half-leaf
  have hl : arcPt C.pt (Δ.vlift s) t' ∈ isoLeaf ε (arcPt C.pt (Δ.vlift s) t) :=
    (mem_isoLeaf_iff' hε hσ).2 ⟨hσ', hE'.trans hE.symm⟩
  rw [isoLeaf_eq_range_isoCurve] at hl
  obtain ⟨r, hr⟩ := hl
  have hr0 : 0 ≤ r := by
    rw [← hr] at hle
    nth_rewrite 1 [← isoCurve_zero ε (arcPt C.pt (Δ.vlift s) t)] at hle
    exact (dsLe_isoCurve_iff hε hσ).1 hle
  have h1 := hread.mono hε le_rfl hr0
  have e1 : T r = t' := by
    rw [← arcAngle_arcPt C.pt hw0 (hT r).1 ((hT r).2.trans_le hδπ), hTr r hr0, hr]
    exact arcAngle_arcPt C.pt hw0 ht'.1 (ht'.2.trans_le hδπ)
  simp only [hT0, e1] at h1
  exact h1

/-- **At a light-like apex of degree `2k`, `k ≥ 2`,** two half-leaves end that are not on one leaf (`∂ℍ²₊`, both `ε`,
trivial holonomy included). -/
theorem apex_two [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) {k : ℕ} (hk : 2 ≤ k) (hC : C.linkType.degree = 2 * k) :
    ∃ q q', FutureEnd A ε q x ∧ FutureEnd A ε q' x ∧ ¬ A.IsoFutLeafRel ε q q' ∧
      ¬ A.IsoFutLeafRel ε q' q := by
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  have hxs := h.mem_sing
  have hxd : x ∉ A.regDeSitter := fun h => (A.mem_regDeSitter_iff.1 h).1 hxs
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨W₁, hW₁, hcore⟩ :=
    exists_nhds_core (ε := ε) hε hx hφ h0 hp (by rw [hC]; omega) (univ_mem (f := 𝓝 x)) 0 1
  obtain ⟨δ₀, hδ₀, hδ₀π, -, htgt₀, -⟩ := exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) hW₁
  have hW₂ := eventually_isoCurve_mem hε hp (eventually_height_lt Δ 0 1 hδ₀)
  -- a point of the leaf of `dS²` that ends at `p`, and two points of the link over its direction
  obtain ⟨⟨σ, ⟨hσ1, hσ2⟩, hσ, hσp⟩, -⟩ := exists_near_both hε hp (inter_mem hW₁ hW₂)
  have hfix := smul_dirOf_leaf hε hp hσ hσp
  have hfib := Δ.dev.preimage_chartFiber hfix
  have hcard := ncard_chartFiber_of_degree (by omega) hC hfix
  obtain ⟨a, b, ha, hb, hab⟩ := (Set.one_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).1
    (show 1 < (C.chartFiber (dirOf C.pt (σ : 𝕄))).ncard by omega)
  have hσ0 : tpMk C.pt (σ : 𝕄) ≠ 0 := by
    have := tpMk_leaf_ne_zero hq hε hσ one_pos 0
    rwa [one_smul, zero_smul, add_zero] at this
  -- the point of `M` over each of them
  have key : ∀ a ∈ C.chartFiber (dirOf C.pt (σ : 𝕄)), ∃ s t, Δ.E s = a ∧ (0 < t ∧ t < δ₀) ∧
      FutureEnd A ε (φ.symm (conePt Δ s t)) x ∧
      ∀ w, A.IsoFutLeafRel ε (φ.symm (conePt Δ s t)) w → ∃ u, (0 < u ∧ u < δ₀) ∧ w = φ.symm (conePt Δ s u) := by
    intro a ha
    obtain ⟨s', rfl⟩ := Δ.periodic.surjective a
    obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem 0 s'
    set s := s' + n with hs
    have hEs : Δ.E s = Δ.E s' := Δ.periodic.add_int s' n
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hn.1, by linarith [hn.2]⟩
    have hds : Δ.d s = dirOf C.pt (σ : 𝕄) := hfib.superset (show Δ.E s ∈ C.chartFiber _ by rw [hEs]; exact ha)
    obtain ⟨ht0, htπ⟩ := arcAngle_mem C.pt hσ0 (Δ.tpMk_vlift_ne s)
    have he := arcPt_arcAngle C.pt hσ0 (Δ.tpMk_vlift_ne s) (by rw [Δ.dirOf_vlift, hds])
    set t := arcAngle C.pt (σ : 𝕄) (Δ.vlift s) with ht
    have hcur := (hσ2 hσ).1
    have htδ : t < δ₀ := hcur 0 le_rfl s hsI t ht0 htπ (by rw [he, isoCurve_zero])
    obtain ⟨T, hT, hT0, hTr, hread⟩ := cone_path (s := s) (t := t) hε hφ hp hδ₀π
      (fun s t h h' => (htgt₀ s t h h').1) ⟨ht0, htδ⟩ (by rw [he]; exact hσ) (by rw [he]; exact hσp)
      (fun r hr u hu huπ h => hcur r hr s hsI u hu huπ (by rwa [he] at h))
    have hTlim : Tendsto T atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ρ hρ => ?_
      have hY := tendsto_isoCurve_atTop hε hσ
      rw [hσp] at hY
      filter_upwards [hY.eventually (eventually_height_lt Δ 0 1 hρ), eventually_ge_atTop 0] with r h1 h2
      rw [Real.dist_eq, sub_zero, abs_of_pos (hT r).1]
      exact h1 s hsI (T r) (hT r).1 ((hT r).2.trans_le hδ₀π) (by rw [hTr r h2, he])
    have hlim := tendsto_symm_conePt (Δ := Δ) (S := fun _ => s) hx h0 (fun r => ⟨(hT r).1, (hT r).2.trans_le hδ₀π⟩) hTlim
    obtain ⟨h1, h2⟩ := hread.futureEnd hε hlim hxd
    simp only [hT0] at h1 h2
    refine ⟨s, t, hEs, ⟨ht0, htδ⟩, h1, fun w hw => ?_⟩
    have hw' : w ∈ {w | A.IsoFutLeafRel ε (φ.symm (conePt Δ s t)) w} := hw
    rw [h2] at hw'
    obtain ⟨r, -, rfl⟩ := hw'
    exact ⟨T r, hT r, rfl⟩
  have hne : ∀ s t s' t', (0 < t ∧ t < δ₀) → (0 < t' ∧ t' < δ₀) → Δ.E s ≠ Δ.E s' →
      φ.symm (conePt Δ s t) ≠ φ.symm (conePt Δ s' t') := fun s t s' t' ht ht' hE he => by
    have h1 := φ.symm.injOn (htgt₀ s t ht.1 ht.2).1 (htgt₀ s' t' ht'.1 ht'.2).1 he
    have e1 := coe_proj ht.1 (ht.2.trans_le hδ₀π)
    exact hE (BiSusp.eq_of_mk_eq_mk_of_pos (by rw [e1]; exact ht.1)
      (by rw [e1]; exact ht.2.trans_le hδ₀π) h1).1
  obtain ⟨s, t, hs, ht, hE, hfut⟩ := key a ha
  obtain ⟨s', t', hs', ht', hE', hfut'⟩ := key b hb
  refine ⟨_, _, hE, hE', fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, he⟩ := hfut _ h
    exact hne s' t' s u ht' hu (by rw [hs, hs']; exact hab.symm) he
  · obtain ⟨u, hu, he⟩ := hfut' _ h
    exact hne s t s' u ht hu (by rw [hs, hs']; exact hab) he

/-- **Two half-leaves that end at a light-like apex of degree `2`** over `∂ℍ²₊`, trivial holonomy included, with
origins near the apex, are one in the other. -/
theorem apex_unique [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsApexLink x C)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) (hk : C.linkType.degree = 2) :
    ∃ W ∈ 𝓝 x, ∀ q ∈ W, ∀ q' ∈ W, FutureEnd A ε q x → FutureEnd A ε q' x →
      A.IsoFutLeafRel ε q q' ∨ A.IsoFutLeafRel ε q' q := by
  haveI := C.nonempty
  have hxs := h.mem_sing
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := h
  obtain ⟨W₁, hW₁, hcore⟩ :=
    exists_nhds_core (ε := ε) hε hx hφ h0 hp (by rw [hk]; norm_num) (univ_mem (f := 𝓝 x)) 0 1
  obtain ⟨δ₀, hδ₀, hδ₀π, -, htgt₀, -⟩ := exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) hW₁
  have hW₂ := eventually_isoCurve_mem hε hp (eventually_height_lt Δ 0 1 hδ₀)
  obtain ⟨δ, hδ, hδπ, hδW, htgt, hrep⟩ :=
    exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) (inter_mem hW₁ hW₂)
  -- the origins of the half-leaves that end at `x`
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t < δ → FutureEnd A ε (φ.symm (conePt Δ s t)) x →
      arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter ∧
        isoField ε (arcPt C.pt (Δ.vlift s) t) = C.pt := by
    intro s hs t ht0 htδ hE
    have hd := (mem_regPiece_conePt (P := .deSitter) hφ ht0 (htδ.trans_le hδπ) (htgt s t ht0 htδ).1).1
      (mem_of_futureEnd hε hE)
    refine ⟨hd, ?_⟩
    obtain ⟨-, -, z, -, -, hEz, -, hz⟩ := hcore s hs t ht0 (htδ.trans_le hδπ) (hδW s hs t ht0 htδ).1 hd
    have hxz : x = z := ConvergesTo.unique hEz hE SingularHSStructure.isoFutLeafRel_trans
    rcases hz with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact h1
    · exact absurd hxs (A.regPiece_subset_compl_sing _ (hxz ▸ h1))
  -- the later of two points over one half-line
  have hrel : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', 0 < t → t < δ → 0 < t' → t' < δ →
      FutureEnd A ε (φ.symm (conePt Δ s t)) x → FutureEnd A ε (φ.symm (conePt Δ s t')) x →
      DSLe (arcPt C.pt (Δ.vlift s) t) (arcPt C.pt (Δ.vlift s) t') →
        A.IsoFutLeafRel ε (φ.symm (conePt Δ s t)) (φ.symm (conePt Δ s t')) := by
    intro s hs t t' ht htδ ht' htδ' hE hE' hle
    obtain ⟨h1, h2⟩ := key s hs t ht htδ hE
    obtain ⟨h1', h2'⟩ := key s hs t' ht' htδ' hE'
    have hW := (hδW s hs t ht htδ).2 h1
    have hW' := (hδW s hs t' ht' htδ').2 h1'
    refine cone_rel hε hφ hp hδ₀π (fun s t h h' => (htgt₀ s t h h').1) ⟨ht, ?_⟩ ⟨ht', ?_⟩ h1 h1' h2 h2'
      (fun r hr u hu huπ he => hW.1 r hr s hs u hu huπ he) hle
    · exact hW.1 0 le_rfl s hs t ht (htδ.trans_le hδπ) (isoCurve_zero _ _).symm
    · exact hW'.1 0 le_rfl s hs t' ht' (htδ'.trans_le hδπ) (isoCurve_zero _ _).symm
  refine ⟨_, hrep, fun q hq q' hq' hE hE' => ?_⟩
  obtain ⟨s, hs, t, ht, htδ, rfl⟩ := hq (A.mem_regDeSitter_iff.1 (mem_of_futureEnd hε hE)).1
  obtain ⟨s', hs', t', ht', htδ', rfl⟩ := hq' (A.mem_regDeSitter_iff.1 (mem_of_futureEnd hε hE')).1
  obtain ⟨h1, h2⟩ := key s hs t ht htδ hE
  obtain ⟨h1', h2'⟩ := key s' hs' t' ht' htδ' hE'
  -- the two half-lines are the same: one point of the link has the direction of the leaf
  have hd : ∀ s t, 0 < t → t < δ → Δ.d s = dirOf C.pt (arcPt C.pt (Δ.vlift s) t : 𝕄) := fun s t ht htδ => by
    rw [dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s) ht (htδ.trans_le hδπ), Δ.dirOf_vlift]
  have hfix := smul_dirOf_leaf hε hp h1 h2
  have hcard := ncard_chartFiber_of_degree (k := 1) le_rfl (by rw [hk]; norm_num) hfix
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hcard
  have hfib := Δ.dev.preimage_chartFiber hfix
  have hsa : Δ.E s = a := by
    have : s ∈ Δ.E ⁻¹' C.chartFiber _ := hfib.subset (hd s t ht htδ)
    rw [ha] at this; exact this
  have hsa' : Δ.E s' = a := by
    have : s' ∈ Δ.E ⁻¹' C.chartFiber _ :=
      hfib.subset ((hd s' t' ht' htδ').trans (dirOf_leaf_eq hε hp h1 h1' h2 h2'))
    rw [ha] at this; exact this
  have hcp : conePt Δ s' t' = conePt Δ s t' := by rw [conePt, conePt, hsa, hsa']
  rw [hcp] at hE' ⊢
  obtain ⟨h3, h4⟩ := key s hs t' ht' htδ' hE'
  have hl : arcPt C.pt (Δ.vlift s) t' ∈ isoLeaf ε (arcPt C.pt (Δ.vlift s) t) :=
    (mem_isoLeaf_iff' hε h1).2 ⟨h3, h4.trans h2.symm⟩
  rcases dsLe_total_of_mem_isoLeaf hε h1 (mem_isoLeaf_self ε _) hl with h | h
  · exact Or.inl (hrel s hs t t' ht htδ ht' htδ' hE hE' h)
  · exact Or.inr (hrel s hs t' t ht' htδ' ht htδ hE' hE h)

end Unique

/-! ## 4. Boxes from a local label of the leaves -/

section Box

/-- `B` is locally homeomorphic to `ℝ` at `b`. -/
def LocallyRealAt (B : Type*) [TopologicalSpace B] (b : B) : Prop :=
  ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ Nonempty (U ≃ₜ ℝ)

/-- An injective continuous map `ℝ → ℝ` is open. -/
theorem isOpenMap_of_injective {g : ℝ → ℝ} (hg : Continuous g) (hi : Function.Injective g) :
    IsOpenMap g := by
  have key : ∀ {g : ℝ → ℝ}, Continuous g → StrictMono g → IsOpenMap g := by
    intro g hg hm
    refine IsOpenMap.of_nhds_le fun x S hS => ?_
    obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 (mem_map.1 hS)
    obtain ⟨a', ha1, ha2⟩ := exists_between ha
    obtain ⟨b', hb1, hb2⟩ := exists_between hb
    refine mem_of_superset (Ioo_mem_nhds (hm ha2) (hm hb1)) fun y hy => ?_
    obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc (ha2.trans hb1).le hg.continuousOn (Ioo_subset_Icc_self hy)
    exact hab ⟨ha1.trans_le hc.1, hc.2.trans_lt hb2⟩
  rcases hg.strictMono_of_inj hi with h | h
  · exact key hg h
  · have := key (g := fun x => -g x) hg.neg fun x y hxy => neg_lt_neg (h hxy)
    have h2 := (Homeomorph.neg ℝ).isOpenMap.comp this
    have : (Homeomorph.neg ℝ) ∘ (fun x => -g x) = g := by ext x; simp
    rwa [this] at h2

/-- **Invariance of domain in dimension `1`**: a map between spaces locally homeomorphic to `ℝ`,
continuous and injective on an open set, is a local homeomorphism there. -/
theorem exists_localHomeo_of_injOn {K B : Type*} [TopologicalSpace K] [TopologicalSpace B] {F : K → B}
    {I : Set K} (hI : IsOpen I) (hF : ContinuousOn F I) (hinj : InjOn F I) {k : K} (hk : k ∈ I)
    (hK : LocallyRealAt K k) (hB : LocallyRealAt B (F k)) :
    ∃ f : OpenPartialHomeomorph K B, k ∈ f.source ∧ f.source ⊆ I ∧ ∀ x ∈ f.source, f x = F x := by
  obtain ⟨U, hU, hkU, ⟨u⟩⟩ := hK
  obtain ⟨V, hV, hbV, ⟨v⟩⟩ := hB
  set κ : ℝ → K := fun t => (u.symm t : K) with hκ
  have hκo : IsOpenEmbedding κ := hU.isOpenEmbedding_subtypeVal.comp u.symm.isOpenEmbedding
  set β : ℝ → B := fun t => (v.symm t : B) with hβ
  have hβo : IsOpenEmbedding β := hV.isOpenEmbedding_subtypeVal.comp v.symm.isOpenEmbedding
  set t₀ := u ⟨k, hkU⟩ with ht₀
  have hκ0 : κ t₀ = k := by simp [hκ, ht₀]
  have hJ : κ ⁻¹' (I ∩ F ⁻¹' V) ∈ 𝓝 t₀ := by
    refine hκo.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hκ0]
    exact inter_mem (hI.mem_nhds hk) ((hF.continuousAt (hI.mem_nhds hk)).preimage_mem_nhds (hV.mem_nhds hbV))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hJ
  set j := OpenPartialHomeomorph.univBall (E := ℝ) t₀ r with hj
  have hjo : IsOpenEmbedding j := j.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source t₀ r)
  have hj0 : j 0 = t₀ := OpenPartialHomeomorph.univBall_apply_zero t₀ r
  have hjm : ∀ t, κ (j t) ∈ I ∧ F (κ (j t)) ∈ V := fun t => hball (by
    rw [← OpenPartialHomeomorph.univBall_target t₀ hr]
    exact j.map_source (by rw [OpenPartialHomeomorph.univBall_source]; exact mem_univ t))
  have hFc : Continuous fun t => F (κ (j t)) :=
    hF.comp_continuous (hκo.continuous.comp hjo.continuous) fun t => (hjm t).1
  set g : ℝ → ℝ := fun t => v ⟨F (κ (j t)), (hjm t).2⟩ with hg
  have hgc : Continuous g := v.continuous.comp (hFc.subtype_mk _)
  have hgi : Function.Injective g := fun t t' h => by
    have h1 := congrArg Subtype.val (v.injective h)
    exact hjo.injective (hκo.injective (hinj (hjm t).1 (hjm t').1 h1))
  have hgo : IsOpenEmbedding g := .of_continuous_injective_isOpenMap hgc hgi (isOpenMap_of_injective hgc hgi)
  have hβg : ∀ t, β (g t) = F (κ (j t)) := fun t => by simp [hβ, hg]
  set a := (hκo.comp hjo).toOpenPartialHomeomorph (κ ∘ j) with ha
  set b := (hβo.comp hgo).toOpenPartialHomeomorph (β ∘ g) with hb
  have hsrc : ∀ x ∈ (a.symm.trans b).source, ∃ t, x = κ (j t) := fun x hx => by
    have : x ∈ a.target := by simpa [ha, hb] using hx
    obtain ⟨t, ht⟩ : x ∈ range (κ ∘ j) := by simpa [ha] using this
    exact ⟨t, ht.symm⟩
  have hsymm : ∀ t, a.symm (κ (j t)) = t := fun t => a.left_inv (x := t) (by simp [ha])
  refine ⟨a.symm.trans b, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, by simp [hb]⟩
    show k ∈ a.target
    rw [show k = a 0 by show k = κ (j 0); rw [hj0, hκ0]]
    exact a.map_source (by simp [ha])
  · obtain ⟨t, rfl⟩ := hsrc x hx
    exact (hjm t).1
  · obtain ⟨t, rfl⟩ := hsrc x hx
    show β (g (a.symm (κ (j t)))) = _
    rw [hsymm, hβg]

open LineFoliation in
/-- **A box from a local label**: `Φ` a local chart `E ⇀ K × ℝ` in which two points have the same first
component exactly when they have the same `q`, the second component being increasing for `R` on the fibres;
`K` and `B` locally homeomorphic to `ℝ`. Then every point of the domain is in a box of `(q, R)`. -/
theorem exists_lineBox_of_label {E K B : Type*} [TopologicalSpace E] [TopologicalSpace K]
    [TopologicalSpace B] {q : E → B} {R : E → E → Prop} (hq : Continuous q)
    (Φ : OpenPartialHomeomorph E (K × ℝ))
    (hlab : ∀ y ∈ Φ.source, ∀ y' ∈ Φ.source, (Φ y).1 = (Φ y').1 ↔ q y = q y')
    (hlt : ∀ y ∈ Φ.source, ∀ y' ∈ Φ.source, q y = q y' → (R y y' ↔ (Φ y).2 < (Φ y').2))
    (hK : ∀ k, LocallyRealAt K k) (hB : ∀ b, LocallyRealAt B b) {x : E} (hx : x ∈ Φ.source) :
    ∃ β : LineBox q R, x ∈ β.chart.source := by
  have hn := Φ.open_target.mem_nhds (Φ.map_source hx)
  rw [show Φ x = ((Φ x).1, (Φ x).2) from rfl, mem_nhds_prod_iff'] at hn
  obtain ⟨I, J, hI, hxI, hJ, hxJ, hIJ⟩ := hn
  set t₀ := (Φ x).2 with ht₀
  have hT : ∀ k ∈ I, (k, t₀) ∈ Φ.target := fun k hk => hIJ ⟨hk, hxJ⟩
  set F : K → B := fun k => q (Φ.symm (k, t₀)) with hF
  have hFc : ContinuousOn F I := hq.comp_continuousOn
    (Φ.continuousOn_symm.comp (by fun_prop) fun k hk => hT k hk)
  have hFi : InjOn F I := fun k hk k' hk' h => by
    have := (hlab _ (Φ.map_target (hT k hk)) _ (Φ.map_target (hT k' hk'))).2 h
    rwa [Φ.right_inv (hT k hk), Φ.right_inv (hT k' hk')] at this
  obtain ⟨f, hxf, hfI, hfF⟩ := exists_localHomeo_of_injOn hI hFc hFi hxI (hK _) (hB _)
  have hsrc : ∀ y ∈ (Φ.trans (f.prod (OpenPartialHomeomorph.refl ℝ))).source,
      y ∈ Φ.source ∧ (Φ y).1 ∈ f.source := fun y hy => by
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact ⟨hy.1, hy.2.1⟩
  have hval : ∀ y, Φ.trans (f.prod (OpenPartialHomeomorph.refl ℝ)) y = (f (Φ y).1, (Φ y).2) :=
    fun y => rfl
  refine exists_lineBox_of_chart (Φ.trans (f.prod (OpenPartialHomeomorph.refl ℝ))) (fun y hy => ?_)
    (fun y hy y' hy' h => ?_) (x := x) ?_
  · obtain ⟨h1, h2⟩ := hsrc y hy
    rw [hval]
    show f (Φ y).1 = q y
    rw [hfF _ h2]
    refine (hlab _ (Φ.map_target (hT _ (hfI h2))) _ h1).1 ?_
    rw [Φ.right_inv (hT _ (hfI h2))]
  · rw [hval, hval]
    exact hlt y (hsrc y hy).1 y' (hsrc y' hy').1 h
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, hxf, mem_univ _⟩

/-- Local homeomorphy to `ℝ` is carried by a homeomorphism. -/
theorem LocallyRealAt.of_homeomorph {K B : Type*} [TopologicalSpace K] [TopologicalSpace B] (h : K ≃ₜ B)
    {k : K} (hB : LocallyRealAt B (h k)) : LocallyRealAt K k := by
  obtain ⟨U, hU, hk, ⟨u⟩⟩ := hB
  exact ⟨h ⁻¹' U, hU.preimage h.continuous, hk, ⟨(h.sets (s := h ⁻¹' U) (t := U) rfl).trans u⟩⟩

/-- `∂ℍ²₊` is locally homeomorphic to `ℝ`. -/
theorem locallyRealAt_bdPlus (k : HS.piece 2 .bdPlus) : LocallyRealAt (HS.piece 2 .bdPlus) k :=
  LocallyRealAt.of_homeomorph (HS.bdPlusHomeomorph.trans circleToPenrose.symm)
    (circle_locally_real.2.2.2 _)

end Box

/-! ## 5. The region as a product -/

section Product

open LineFoliation

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {U Z : Set M}

/-- **In a product box of `(label, time)` contained in the target of a chart**, the later point of a leaf is on
the future half-leaf of the earlier. -/
theorem rel_of_box (hε : ε ^ 2 = 1) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    {I : Set (HS.piece 2 .bdPlus)} {J : Set ℝ} (hJ : J.OrdConnected)
    (hbox : ∀ σ : HS.piece 2 .deSitter, DS.chart hε σ ∈ I ×ˢ J → (σ : HS 2) ∈ e.target)
    {σ σ' : HS.piece 2 .deSitter} (h : DS.chart hε σ ∈ I ×ˢ J) (h' : DS.chart hε σ' ∈ I ×ˢ J)
    (hl : DS.leafEnd hε σ = DS.leafEnd hε σ') (ht : (DS.chart hε σ).2 ≤ (DS.chart hε σ').2) :
    A.IsoFutLeafRel ε (e.symm σ) (e.symm σ') := by
  have hmono : StrictMono fun s => (DS.chart hε (isoCurvePt hε σ s)).2 := fun s s' hs => by
    refine (orderIsoIooNegOneOne ℝ).symm.lt_iff_lt.2 ?_
    exact strictMono_isoCurveTime hε σ hs
  have hlab : ∀ s, (DS.chart hε (isoCurvePt hε σ s)).1 = (DS.chart hε σ).1 := fun s =>
    dsLabel_neg_isoCurvePt hε σ s
  have h0 : isoCurvePt hε σ 0 = σ := Subtype.ext (isoCurve_zero ε σ)
  have hm : (σ' : HS 2) ∈ isoLeaf ε σ := (mem_isoLeaf_iff_dsLabel hε σ σ').2 hl.symm
  rw [isoLeaf_eq_range_isoCurve] at hm
  obtain ⟨r, hr⟩ := hm
  have hr' : isoCurvePt hε σ r = σ' := Subtype.ext hr
  have hr0 : 0 ≤ r := by
    rw [← hr'] at ht
    nth_rewrite 1 [← h0] at ht
    exact hmono.le_iff_le.1 ht
  have := isoFutArc_of_isoCurve hε he σ.2 hr0 fun s hs => hbox (isoCurvePt hε σ s) ⟨by
      rw [hlab]; exact h.1, hJ.out h.2 h'.2 ⟨by
        have := hmono.monotone hs.1
        simp only [h0] at this
        exact this, by
        have := hmono.monotone hs.2
        simp only [hr'] at this
        exact this⟩⟩
  rw [isoCurve_zero, hr] at this
  exact Relation.TransGen.single this

/-- **The boxes.** `U` open in `A.regDeSitter`, `q : U → Z` continuous, `q p` the end of the future half-leaf of
`p`, a point with the sink property; two points of `U` with the same end are on one leaf. Then every point of
`U` is in a box of `q` for the strict order of the leaves. -/
theorem exists_lineBox [T2Space M] (hε : ε ^ 2 = 1) (hU : IsOpen U) (hUd : U ⊆ A.regDeSitter)
    {q : U → Z} (hq : Continuous q) (hE : ∀ p : U, FutureEnd A ε p (q p) ∧ Sink A ε (q p))
    (huniq : ∀ p p' : U, q p = q p' → A.IsoFutLeafRel ε p p' ∨ A.IsoFutLeafRel ε p' p)
    (hZ : ∀ z : Z, LocallyRealAt Z z) (p : U) :
    ∃ β : LineBox q (fun x y : U => A.IsoFutLeafRel ε x y ∧ x ≠ y), p ∈ β.chart.source := by
  have hsame : ∀ x y : U, A.IsoFutLeafRel ε x y → q x = q y := fun x y h =>
    Subtype.ext (ConvergesTo.unique (hE y).1 (futureEnd_of_later (hE x).1 h)
      SingularHSStructure.isoFutLeafRel_trans)
  obtain ⟨e, he, hpe, hpd⟩ := hUd p.2
  obtain ⟨N, hN, hNl⟩ := label_local hε (hE p).1 (hE p).2 he hpe
  haveI : Nonempty U := ⟨p⟩
  haveI : Nonempty (HS.piece 2 .deSitter) := ⟨⟨e p, hpd⟩⟩
  -- the chart of `U` with values in `∂ℍ²₊ × ℝ`
  set ιU := hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : U → M) with hιU
  set ιd := HS.isOpen_deSitter.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : HS.piece 2 .deSitter → HS 2) with hιd
  set Φ₀ : OpenPartialHomeomorph U (HS.piece 2 .bdPlus × ℝ) :=
    (ιU.trans (e.trans ιd.symm)).trans (DS.chart hε).toOpenPartialHomeomorph with hΦ₀
  have hsrc : ∀ x : U, x ∈ Φ₀.source ↔ (x : M) ∈ e.source ∧ e x ∈ HS.piece 2 .deSitter := fun x => by
    simp [hΦ₀, hιU, hιd]
  have hval : ∀ (x : U) (h : e x ∈ HS.piece 2 .deSitter), Φ₀ x = DS.chart hε ⟨e x, h⟩ := fun x h => by
    show DS.chart hε (ιd.symm (e x)) = _
    congr 1
    exact ιd.left_inv (x := ⟨e x, h⟩) (by simp [hιd])
  have hp₀ : p ∈ Φ₀.source := (hsrc p).2 ⟨hpe, hpd⟩
  -- a product box in the image of `N`
  have hN' : Φ₀.target ∩ Φ₀.symm ⁻¹' ((↑) ⁻¹' N) ∈ 𝓝 (Φ₀ p) := by
    refine inter_mem (Φ₀.open_target.mem_nhds (Φ₀.map_source hp₀))
      ((Φ₀.continuousAt_symm (Φ₀.map_source hp₀)).preimage_mem_nhds ?_)
    rw [Φ₀.left_inv hp₀]
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds hN
  rw [show Φ₀ p = ((Φ₀ p).1, (Φ₀ p).2) from rfl, mem_nhds_prod_iff'] at hN'
  obtain ⟨I, J₀, hI, hpI, hJ₀, hpJ₀, hIJ₀⟩ := hN'
  obtain ⟨a, b, hab, habJ⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hJ₀.mem_nhds hpJ₀)
  have hbO : IsOpen (I ×ˢ Ioo a b) := hI.prod isOpen_Ioo
  have hIJ : I ×ˢ Ioo a b ⊆ Φ₀.target ∩ Φ₀.symm ⁻¹' ((↑) ⁻¹' N) :=
    (prod_mono_right habJ).trans hIJ₀
  set Φ := Φ₀.trans (OpenPartialHomeomorph.ofSet _ hbO) with hΦ
  have hΦs : ∀ x, x ∈ Φ.source ↔ x ∈ Φ₀.source ∧ Φ₀ x ∈ I ×ˢ Ioo a b := fun x => by
    rw [hΦ, OpenPartialHomeomorph.trans_source]; rfl
  have hΦv : ∀ x, Φ x = Φ₀ x := fun x => rfl
  have hNx : ∀ x ∈ Φ.source, (x : M) ∈ N := fun x hx => by
    obtain ⟨h1, h2⟩ := (hΦs x).1 hx
    have := (hIJ h2).2
    rwa [mem_preimage, Φ₀.left_inv h1] at this
  have hbox : ∀ σ : HS.piece 2 .deSitter, DS.chart hε σ ∈ I ×ˢ Ioo a b → (σ : HS 2) ∈ e.target := by
    intro σ hσ
    have h1 := (hIJ hσ).1
    have h2 := Φ₀.map_target h1
    obtain ⟨h3, h4⟩ := (hsrc _).1 h2
    have h5 := Φ₀.right_inv h1
    rw [hval _ h4] at h5
    rw [← (DS.chart hε).injective h5]
    exact e.map_source h3
  -- two points of the box with one label
  have hrel : ∀ x ∈ Φ.source, ∀ y ∈ Φ.source, (Φ x).1 = (Φ y).1 → (Φ x).2 ≤ (Φ y).2 →
      A.IsoFutLeafRel ε x y := by
    intro x hx y hy h1 h2
    obtain ⟨hx1, hx2⟩ := (hΦs x).1 hx
    obtain ⟨hy1, hy2⟩ := (hΦs y).1 hy
    obtain ⟨hx3, hx4⟩ := (hsrc x).1 hx1
    obtain ⟨hy3, hy4⟩ := (hsrc y).1 hy1
    rw [hΦv, hΦv, hval x hx4, hval y hy4] at h1 h2
    rw [hval x hx4] at hx2
    rw [hval y hy4] at hy2
    have := rel_of_box hε he ordConnected_Ioo hbox hx2 hy2 h1 h2
    simp only [e.left_inv hx3, e.left_inv hy3] at this
    exact this
  -- the points of one leaf in the box have one label
  have hlabel : ∀ x ∈ Φ.source, ∀ y ∈ Φ.source, A.IsoFutLeafRel ε x y → (Φ x).1 = (Φ y).1 := by
    intro x hx y hy h
    obtain ⟨hx3, hx4⟩ := (hsrc x).1 ((hΦs x).1 hx).1
    obtain ⟨hy3, hy4⟩ := (hsrc y).1 ((hΦs y).1 hy).1
    have h1 := hNl x (hNx x hx) y (hNx y hy) h
    rw [hΦv, hΦv, hval x hx4, hval y hy4]
    exact ((mem_isoLeaf_iff_dsLabel hε ⟨e x, hx4⟩ ⟨e y, hy4⟩).1 h1).symm
  refine exists_lineBox_of_label hq Φ (fun x hx y hy => ⟨fun h => ?_, fun h => ?_⟩)
    (fun x hx y hy h => ⟨fun h' => ?_, fun h' => ?_⟩) locallyRealAt_bdPlus hZ
    ((hΦs p).2 ⟨hp₀, hpI, hab⟩)
  · rcases le_total (Φ x).2 (Φ y).2 with h' | h'
    · exact hsame x y (hrel x hx y hy h h')
    · exact (hsame y x (hrel y hy x hx h.symm h')).symm
  · rcases huniq x y h with h' | h'
    · exact hlabel x hx y hy h'
    · exact (hlabel y hy x hx h').symm
  · by_contra hle
    rw [not_lt] at hle
    have h1 := hrel y hy x hx (hlabel x hx y hy h'.1).symm hle
    exact h'.2 (Subtype.ext (ConvergesTo.eq_of_cycle (hE x).1 h'.1 h1).symm)
  · have hl : (Φ x).1 = (Φ y).1 := by
      rcases huniq x y h with h1 | h1
      · exact hlabel x hx y hy h1
      · exact (hlabel y hy x hx h1).symm
    exact ⟨hrel x hx y hy hl h'.le, fun h1 => h'.ne (by rw [h1])⟩

/-- **The product.** `M` Hausdorff and second countable, `U` open in `A.regDeSitter` and a union of
`ε`-leaves; every future `ε`-half-leaf of a point of `U` ends in `Z`, at a point with the sink property; every
point of `Z` is such an end, and two half-leaves that end at one point of `Z` are on one leaf; `Z` is
pseudo-metrizable and locally homeomorphic to `ℝ`. Then `U ≃ₜ Z × ℝ`, the first component being the end and the
second increasing along the leaves. -/
theorem exists_product [T2Space M] [SecondCountableTopology M] (hε : ε ^ 2 = 1) (hU : IsOpen U)
    (hUd : U ⊆ A.regDeSitter) (hsat : ∀ p ∈ U, ∀ w, A.IsoFutLeafRel ε p w → w ∈ U)
    (hend : ∀ p ∈ U, ∃ z ∈ Z, FutureEnd A ε p z ∧ Sink A ε z)
    (honto : ∀ z ∈ Z, ∃ p ∈ U, FutureEnd A ε p z)
    (huniq : ∀ z ∈ Z, ∀ p ∈ U, ∀ p' ∈ U, FutureEnd A ε p z → FutureEnd A ε p' z →
      A.IsoFutLeafRel ε p p' ∨ A.IsoFutLeafRel ε p' p)
    [TopologicalSpace.PseudoMetrizableSpace Z] (hZ : ∀ z : Z, LocallyRealAt Z z) :
    ∃ Ψ : U ≃ₜ Z × ℝ, (∀ p : U, FutureEnd A ε p (Ψ p).1) ∧
      ∀ p p' : U, A.IsoFutLeafRel ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  have h1 : ∀ p : U, ∃ z : Z, FutureEnd A ε p z ∧ Sink A ε z := fun p => by
    obtain ⟨z, hz, h⟩ := hend p p.2; exact ⟨⟨z, hz⟩, h⟩
  choose q hE using h1
  have hunq : ∀ (p : U) (z : M), FutureEnd A ε p z → z = q p := fun p z h =>
    ConvergesTo.unique (hE p).1 h SingularHSStructure.isoFutLeafRel_trans
  have hq : Continuous q := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p V hV => ?_)
    have := (continuous_subtype_val (p := (· ∈ U))).continuousAt.eventually
      (eventually_end hε (hE p).1 (hE p).2 hV)
    show ∀ᶠ p' : U in 𝓝 p, (q p' : M) ∈ V
    filter_upwards [this] with p' ⟨z', hz', _, h⟩
    rw [← hunq p' z' h]; exact hz'
  have hsame : ∀ x y : U, A.IsoFutLeafRel ε x y → q x = q y := fun x y h =>
    Subtype.ext (hunq y _ (futureEnd_of_later (hE x).1 h))
  have hu : ∀ p p' : U, q p = q p' → A.IsoFutLeafRel ε p p' ∨ A.IsoFutLeafRel ε p' p :=
    fun p p' h => huniq (q p) (q p).2 p p.2 p' p'.2 (hE p).1 (h ▸ (hE p').1)
  set R : U → U → Prop := fun x y => A.IsoFutLeafRel ε x y ∧ x ≠ y with hRdef
  have hcyc : ∀ x y : U, A.IsoFutLeafRel ε x y → A.IsoFutLeafRel ε y x → x = y := fun x y h h' =>
    Subtype.ext (ConvergesTo.eq_of_cycle (hE x).1 h h').symm
  have hR : IsFibreOrder q R :=
    { fibre := fun h => hsame _ _ h.1
      irrefl := fun x h => h.2 rfl
      trans := fun {x y z} h h' => ⟨SingularHSStructure.isoFutLeafRel_trans h.1 h'.1, fun he => by
        subst he; exact h.2 (hcyc _ _ h.1 h'.1)⟩
      total := fun {x y} h hne => (hu x y h).imp (fun h => ⟨h, hne⟩) fun h => ⟨h, hne.symm⟩ }
  have hbox := exists_lineBox hε hU hUd hq hE hu hZ
  have hsurj : Function.Surjective q := fun z => by
    obtain ⟨p, hp, h⟩ := honto z z.2
    exact ⟨⟨p, hp⟩, (Subtype.ext (hunq ⟨p, hp⟩ z h)).symm⟩
  have hconn : ∀ b, IsPreconnected (q ⁻¹' {b}) := by
    have key : ∀ x y : U, A.IsoFutLeafRel ε x y → ∃ t ⊆ q ⁻¹' {q x}, x ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
      intro x y h
      obtain ⟨c, hc, h0, hle, him, -⟩ := (hE x).1
      have hy : (y : M) ∈ c '' Ici 0 := by rw [him]; exact h
      obtain ⟨r, hr, hry⟩ := hy
      have hcx : ∀ s, 0 ≤ s → A.IsoFutLeafRel ε x (c s) := fun s hs => by
        have := (hle 0 le_rfl s hs).2 hs
        rwa [h0] at this
      refine ⟨(↑) ⁻¹' (c '' Icc 0 r), ?_, ⟨0, ⟨le_rfl, hr⟩, h0⟩, ⟨r, ⟨hr, le_rfl⟩, hry⟩, ?_⟩
      · rintro w ⟨s, hs, hsw⟩
        exact (hsame x w (hsw ▸ hcx s hs.1)).symm
      · rw [← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
        · exact isPreconnected_Icc.image _ (hc.mono fun s hs => hs.1)
        · rintro _ ⟨s, hs, rfl⟩
          rw [Subtype.range_coe]
          exact hsat x x.2 _ (hcx s hs.1)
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
  refine ⟨Ψ, fun p => by rw [hΨ1]; exact (hE p).1, fun p p' => ?_⟩
  rw [hΨ1, hΨ1]
  constructor
  · intro h
    refine ⟨hsame p p' h, ?_⟩
    by_cases hne : p = p'
    · rw [hne]
    · exact ((hΨ2 p p').1 ⟨h, hne⟩).2.le
  · rintro ⟨h, hle⟩
    by_cases hne : p = p'
    · rw [hne]; exact SingularHSStructure.isoFutLeafRel_refl (hUd p'.2)
    · refine ((hΨ2 p p').2 ⟨h, lt_of_le_of_ne hle fun h' => hne (Ψ.injective (Prod.ext ?_ h'))⟩).1
      rw [hΨ1, hΨ1, h]

end Product

/-! ## 6. One end component -/

section OneEnd

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {U T Z : Set M}

/-- In a topological surface, a discrete set does not disconnect a connected open set. -/
theorem isPreconnected_diff_of_discrete (hM : IsTopologicalSurface M) {S : Set M}
    (hS : ∀ x ∈ S, ∃ W ∈ 𝓝 x, W ∩ S ⊆ {x}) (hT : IsOpen T) (hTc : IsPreconnected T) :
    IsPreconnected (T \ S) := by
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hTc
  have key : IsPreconnected (((↑) : T → M) ⁻¹' S)ᶜ := by
    refine isPreconnected_compl_of_forall_nhds_isConnected_diff fun x hx U hU => ?_
    obtain ⟨W, hW, hWS⟩ := hS x hx
    obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 hU
    obtain ⟨e, he⟩ := hM.exists_chart x
    have hn : (V ∩ W) ∩ T ∈ 𝓝 (x : M) := inter_mem (inter_mem hV hW) (hT.mem_nhds x.2)
    obtain ⟨O, hOn, hO, hxO⟩ := mem_nhds_iff.1 hn
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (e.isOpen_image_source_inter hO) (e x) ⟨x, ⟨he, hxO⟩, rfl⟩
    have hball : Metric.ball (e x) r ⊆ e.target := fun z hz => by
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hrO hz
      exact e.map_source hw
    set B : Set M := e.source ∩ e ⁻¹' Metric.ball (e x) r with hB
    have hBO : B ⊆ O := fun z hz => by
      obtain ⟨u, ⟨hu, huO⟩, hu'⟩ := hrO hz.2
      exact (e.injOn hu hz.1 hu') ▸ huO
    have hBo : IsOpen B := e.isOpen_inter_preimage Metric.isOpen_ball
    have hxB : (x : M) ∈ B := ⟨he, Metric.mem_ball_self hr⟩
    have hBS : B \ S = B \ {(x : M)} := by
      ext z
      refine and_congr_right fun hz => not_congr ⟨fun h => hWS ⟨(hOn (hBO hz)).1.2, h⟩, fun h => ?_⟩
      rw [mem_singleton_iff.1 h]; exact hx
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    have himg : B \ {(x : M)} = e.symm '' (Metric.ball (e x) r \ {e x}) := by
      ext z
      constructor
      · rintro ⟨⟨hzs, hzb⟩, hzv⟩
        exact ⟨e z, ⟨hzb, fun h => hzv (e.injOn hzs he h)⟩, e.left_inv hzs⟩
      · rintro ⟨w, ⟨hwb, hwx⟩, rfl⟩
        have hwt := hball hwb
        refine ⟨⟨e.map_target hwt, by rw [mem_preimage, e.right_inv hwt]; exact hwb⟩, fun h => hwx ?_⟩
        rw [mem_singleton_iff] at h ⊢
        rw [← h, e.right_inv hwt]
    have hc : IsConnected (B \ S) := by
      rw [hBS, himg]
      refine IsConnected.image ⟨?_, isPreconnected_ball_diff_singleton hrank _ r⟩ _
        (e.continuousOn_symm.mono (sdiff_subset.trans hball))
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 := exists_ne 0
      refine ⟨e x + (r / 2 / ‖v‖) • v, ?_, fun h => ?_⟩
      · have hv0 := norm_pos_iff.2 hv
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ hv0.ne']
        linarith
      · have hv0 := norm_pos_iff.2 hv
        have h1 : (r / 2 / ‖v‖) • v = 0 := by simpa using h
        rcases smul_eq_zero.1 h1 with h2 | h2
        · have : 0 < r / 2 / ‖v‖ := by positivity
          exact this.ne' h2
        · exact hv h2
    refine ⟨((↑) : T → M) ⁻¹' B, fun y hy => hVU (hOn (hBO hy)).1.1, hBo.preimage continuous_subtype_val, hxB, ?_⟩
    have hBT : B \ S ⊆ T := fun z hz => (hOn (hBO hz.1)).2
    have he : ((↑) : T → M) '' ((↑) ⁻¹' B \ (↑) ⁻¹' S) = B \ S := by
      rw [← preimage_sdiff, image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hBT)]
    refine ⟨?_, ?_⟩
    · obtain ⟨z, hz⟩ := hc.nonempty
      exact ⟨⟨z, hBT hz⟩, hz⟩
    · rw [← IsInducing.subtypeVal.isPreconnected_image, he]
      exact hc.isPreconnected
  have := key.image _ continuous_subtype_val.continuousOn
  rwa [← preimage_compl, image_preimage_eq_inter_range, Subtype.range_coe, inter_comm,
    ← Set.sdiff_eq] at this

/-- **The data on the ends of the future `ε`-half-leaves of `U`**: each converges, to a point with the sink
property which is a photon or is the end of all the half-leaves near it, for both foliations. -/
def EndData (A : SingularHSStructure M) (ε : ℝ) (U : Set M) : Prop :=
  ∀ p ∈ U, ∃ z, FutureEnd A ε p z ∧ Sink A ε z ∧
    (z ∈ A.photonPart ∨
      ∀ ε' : ℝ, ε' ^ 2 = 1 → ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → FutureEnd A ε' q z)

/-- **One end component.** `U` connected and open in `A.regDeSitter`, with the data on the ends. If one half-leaf of `U`
ends at `z₀`, then either `z₀` is not a photon and all the half-leaves of `U` end at `z₀`, or `z₀` is a photon and they
all end in the connected component of the photons through `z₀`. -/
theorem one_end [T2Space M] (hε : ε ^ 2 = 1) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hE : EndData A ε U) {p₀ z₀ : M} (hp₀ : p₀ ∈ U)
    (h₀ : FutureEnd A ε p₀ z₀) :
    (z₀ ∉ A.photonPart ∧ ∀ p ∈ U, FutureEnd A ε p z₀) ∨
      (z₀ ∈ A.photonPart ∧ ∀ p ∈ U, ∃ z ∈ connectedComponentIn A.photonPart z₀, FutureEnd A ε p z) := by
  have hunq : ∀ {p z z'}, FutureEnd A ε p z → FutureEnd A ε p z' → z' = z := fun h h' =>
    ConvergesTo.unique h h' SingularHSStructure.isoFutLeafRel_trans
  -- an end which is not a photon is the end of all the half-leaves
  have key : ∀ p₁ ∈ U, ∀ z₁, FutureEnd A ε p₁ z₁ → z₁ ∉ A.photonPart → ∀ p ∈ U, FutureEnd A ε p z₁ := by
    intro p₁ hp₁ z₁ h₁ hz₁
    have hO : IsOpen {p | p ∈ U ∧ FutureEnd A ε p z₁} := by
      refine isOpen_iff_mem_nhds.2 fun p ⟨hp, h⟩ => ?_
      obtain ⟨z, hz, hs, hn⟩ := hE p hp
      obtain rfl := hunq h hz
      have hn' := hn.resolve_left hz₁ ε hε
      obtain ⟨w, hw, hwV⟩ := ConvergesTo.eventually h SingularHSStructure.isoFutLeafRel_trans
        (eventually_mem_nhds_iff.2 hn')
      have hwd := (SingularHSStructure.isoLeafRel_regDeSitter hε
        (show A.IsoFutLeafRel ε p w from hw).isoLeafRel).2
      filter_upwards [hU.mem_nhds hp, eventually_flow hε hw
        (inter_mem (hwV w (SingularHSStructure.isoFutLeafRel_refl hwd))
          (A.isOpen_regDeSitter.mem_nhds hwd))] with q hq ⟨w', ⟨h1, h2⟩, h3⟩
      exact ⟨hq, LeafSink.futureEnd_of_rel hε (LeafSink.notMem_regDeSitter_of_sink hs) h3 (h1 h2)⟩
    have hO' : IsOpen {p | p ∈ U ∧ ¬ FutureEnd A ε p z₁} := by
      refine isOpen_iff_mem_nhds.2 fun p ⟨hp, h⟩ => ?_
      obtain ⟨z, hz, hs, -⟩ := hE p hp
      have hne : z ≠ z₁ := fun h' => h (h' ▸ hz)
      filter_upwards [hU.mem_nhds hp, eventually_end hε hz hs (isOpen_ne.mem_nhds hne)]
        with q hq ⟨z', hz', _, h'⟩
      exact ⟨hq, fun h'' => hz' (hunq h'' h')⟩
    have := hUc.subset_left_of_subset_union hO hO'
      (Set.disjoint_left.2 fun p h h' => h'.2 h.2)
      (fun p hp => (em (FutureEnd A ε p z₁)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩) ⟨p₁, hp₁, hp₁, h₁⟩
    exact fun p hp => (this hp).2
  by_cases hz₀ : z₀ ∈ A.photonPart
  · refine Or.inr ⟨hz₀, ?_⟩
    have hP : ∀ p ∈ U, ∀ z, FutureEnd A ε p z → z ∈ A.photonPart := fun p hp z h => by
      by_contra hz
      exact hz (hunq h₀ (key p hp z h hz p₀ hp₀) ▸ hz₀)
    choose! q hq using hE
    have hc : ContinuousOn q U := fun p hp => ContinuousAt.continuousWithinAt fun V hV => by
      show ∀ᶠ p' in 𝓝 p, q p' ∈ V
      filter_upwards [hU.mem_nhds hp, eventually_end hε (hq p hp).1 (hq p hp).2.1 hV]
        with p' hp' ⟨z', hz', _, h⟩
      rw [← hunq (hq p' hp').1 h]; exact hz'
    have him := (hUc.image q hc).subset_connectedComponentIn (x := z₀) (F := A.photonPart)
      ⟨p₀, hp₀, (hunq (hq p₀ hp₀).1 h₀).symm⟩ (by
        rintro _ ⟨p, hp, rfl⟩; exact hP p hp _ (hq p hp).1)
    exact fun p hp => ⟨q p, him (mem_image_of_mem q hp), (hq p hp).1⟩
  · exact Or.inl ⟨hz₀, key p₀ hp₀ z₀ h₀ hz₀⟩

end OneEnd

/-! ## 7. The region, future form -/

section Region

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {T Z : Set M}

/-- The regular points of a de Sitter region are its non-singular points. -/
theorem diff_sing_eq (hT : T ∈ A.dsRegions) : T \ A.sing = T ∩ A.regDeSitter := by
  ext x
  refine ⟨fun h => ⟨h.1, (PhotonSides.dsRegions_subset hT h.1).resolve_right fun h' =>
    h.2 (A.singPiece_subset_sing _ h')⟩, fun h => ⟨h.1, (A.mem_regDeSitter_iff.1 h.2).1⟩⟩

/-- `T` minus its singular points is open and connected. -/
theorem region_diff (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) :
    IsOpen (T \ A.sing) ∧ IsPreconnected (T \ A.sing) := by
  have hTo := hA.isOpen_of_mem_dsRegions hT
  refine ⟨by rw [diff_sing_eq hT]; exact hTo.inter A.isOpen_regDeSitter,
    isPreconnected_diff_of_discrete hA.1 (fun x hx => ?_) hTo
      (SingularHSStructure.isConnected_of_mem_dsRegions hT).isPreconnected⟩
  haveI := hA.2.1
  obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨x, hx⟩} : Set A.sing)).mem_nhds rfl)
  exact ⟨W, hW, fun y hy => congrArg Subtype.val (h (show (⟨y, hy.2⟩ : A.sing) ∈ _ from hy.1))⟩

/-- The antipodal structure has the same photons. -/
theorem photonPart_neg : A.neg.photonPart = A.photonPart := by
  unfold SingularHSStructure.photonPart
  rw [SingularHSStructure.hypPart_neg, SingularHSStructure.hypPart_neg, SingularHSStructure.dsPart_neg]
  show (A.hypPart false ∪ A.hypPart true ∪ A.dsPart)ᶜ = _
  rw [union_comm (A.hypPart false)]

/-- `∂ℍ²₊` of the antipodal structure is `∂ℍ²₋`. -/
theorem bdPart_neg : PhotonSides.bdPart A.neg true = PhotonSides.bdPart A false := by
  have h1 : A.neg.regPiece .bdPlus = A.regPiece .bdMinus := regPiece_bdPlus_antipodal
  have h2 : A.neg.singPiece .bdPlus = A.singPiece .bdMinus := by
    ext x
    constructor
    · rintro ⟨L, _, C, hC, hp⟩
      exact ⟨L, inferInstance, C.neg, hC.of_neg, by
        have := neg_mem_bdPlus_iff'.1 (show -(-C.pt) ∈ HS.piece 2 .bdPlus by rwa [neg_neg])
        exact this⟩
    · rintro ⟨L, _, C, hC, hp⟩
      exact ⟨L, inferInstance, C.neg, hC.neg, neg_mem_bdPlus_iff'.2 hp⟩
  show A.neg.regPiece .bdPlus ∪ A.neg.singPiece .bdPlus = A.regPiece .bdMinus ∪ A.singPiece .bdMinus
  rw [h1, h2]

/-- **The data on the future ends** of a region as in `GX.LeafEndsNoTachyon.leaf_ends`. -/
theorem endData_future [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : EndData A ε (T \ A.sing) := by
  haveI := hA.1.t2Space
  intro p hp
  rw [diff_sing_eq hT] at hp
  obtain ⟨⟨z, hz, h, -⟩, -⟩ := LeafEndsNoTachyon.leaf_ends hA hε hT hc hs hp.1 hp.2
  refine ⟨z, h, ?_⟩
  rcases hz with ⟨-, L, _, C, hC, ht⟩ | ⟨hzT, hz⟩
  · exact ⟨LeafSink.sink_btzFuture hC ht hε, Or.inr fun ε' hε' =>
      (LeafSink.futureEnd_near_btzFuture hC ht hε' univ_mem).mono fun q hq hqd => (hq hqd).1⟩
  · refine ⟨sink_photon hε hT hzT.1 hz, Or.inl ?_⟩
    exact (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT.1).resolve_left fun h' =>
      hzT.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])

/-- **The data on the past ends**, as the data on the future ends of the antipodal structure. -/
theorem endData_past [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : EndData A.neg (-ε) (T \ A.sing) := by
  haveI := hA.1.t2Space
  intro p hp
  rw [diff_sing_eq hT] at hp
  obtain ⟨-, ⟨z, hz, h, -⟩⟩ := LeafEndsNoTachyon.leaf_ends hA hε hT hc hs hp.1 hp.2
  rw [LeafSink.pastEnd_eq hε] at h
  refine ⟨z, h, ?_⟩
  rcases hz with ⟨-, L, _, C, hC, ht⟩ | ⟨hzT, hz⟩
  · refine ⟨LeafSink.sink_antipodal hε (LeafSink.sink_btzPast hC ht hε), Or.inr fun ε' hε' =>
      (LeafSink.pastEnd_near_btzPast hC ht (neg_sq_eq_one hε') univ_mem).mono fun q hq hqd => ?_⟩
    have := (hq (by rwa [SingularHSStructure.regDeSitter_neg] at hqd)).1
    rwa [LeafSink.pastEnd_eq (neg_sq_eq_one hε'), neg_neg] at this
  · refine ⟨sink_photon_past hε hT hzT.1 hz, Or.inl ?_⟩
    have := (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT.1).resolve_left fun h' =>
      hzT.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])
    rwa [photonPart_neg]

/-- **The half-leaves near a point `z` of a circle of photons of `∂ℍ²₊(Σ)`**, of no degree `≥ 4`, in the closure
of `T`: `z` is the end of a future `ε`-half-leaf with origin in any neighbourhood, and two half-leaves of `Σ`
that end at `z` are on one leaf. -/
theorem ends_at_circle_point [T2Space M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) {z : M}
    (hzT : z ∈ closure T) (hz : z ∈ PhotonSides.bdPart A true) (hhd : ¬ A.HasHighDegreeAt z)
    (hni : ¬ IsIsolatedPt A.photonPart z) :
    (∀ V ∈ 𝓝 z, ∃ q ∈ V, q ∈ A.regDeSitter ∧ FutureEnd A ε q z) ∧
      ∀ p p', FutureEnd A ε p z → FutureEnd A ε p' z →
        A.IsoFutLeafRel ε p p' ∨ A.IsoFutLeafRel ε p' p := by
  have hloc : (∀ V ∈ 𝓝 z, ∃ q ∈ V, q ∈ A.regDeSitter ∧ FutureEnd A ε q z) ∧
      ∃ W ∈ 𝓝 z, ∀ q ∈ W, ∀ q' ∈ W, FutureEnd A ε q z → FutureEnd A ε q' z →
        A.IsoFutLeafRel ε q q' ∨ A.IsoFutLeafRel ε q' q := by
    rcases LeafEndsNoTachyon.photon_types hT hzT hz with h | ⟨L, _, C, hC, hp, h | ⟨k, -, hk, hd, hk2, -⟩⟩
    · exact ⟨fun V hV => regular_exists hε h hV, regular_unique hε h⟩
    · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h) hni
    · have hd2 : C.linkType.degree = 2 := hd.trans (hk2 hhd)
      exact ⟨fun V hV => (future_both hε hC hp (by omega) hV).1, apex_unique hε hC hp hd2⟩
  refine ⟨hloc.1, fun p p' h h' => ?_⟩
  obtain ⟨W, hW, hWu⟩ := hloc.2
  obtain ⟨w, hw, hwW⟩ := ConvergesTo.eventually h SingularHSStructure.isoFutLeafRel_trans hW
  obtain ⟨w', hw', hwW'⟩ := ConvergesTo.eventually h' SingularHSStructure.isoFutLeafRel_trans hW
  replace hw : A.IsoFutLeafRel ε p w := hw
  replace hw' : A.IsoFutLeafRel ε p' w' := hw'
  have hwd := (SingularHSStructure.isoLeafRel_regDeSitter hε hw.isoLeafRel).2
  have hwd' := (SingularHSStructure.isoLeafRel_regDeSitter hε hw'.isoLeafRel).2
  have hpd := mem_of_futureEnd hε h
  have h1 : w' ∈ A.isoFolLeaf ε w := by
    rcases hWu w (hwW w (SingularHSStructure.isoFutLeafRel_refl hwd)) w'
      (hwW' w' (SingularHSStructure.isoFutLeafRel_refl hwd')) (futureEnd_of_later h hw)
      (futureEnd_of_later h' hw') with h1 | h1
    · exact h1.isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm hε h1.isoLeafRel
  have h2 : A.IsoLeafRel ε p p' :=
    Relation.TransGen.trans (Relation.TransGen.trans hw.isoLeafRel h1)
      (SingularHSStructure.isoLeafRel_symm hε hw'.isoLeafRel)
  exact SingularHSStructure.isoFutLeafRel_total hε (SingularHSStructure.mem_isoFolLeaf_self hpd) h2

/-- A compact surface is second countable. -/
theorem secondCountable_of_compact [CompactSpace M] (h : IsTopologicalSurface M) :
    SecondCountableTopology M := by
  choose e he using h.exists_chart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (e x).source)
    (fun x => (e x).open_source) fun x _ => mem_iUnion.2 ⟨x, he x⟩
  haveI : ∀ x : t, SecondCountableTopology (e x).source := fun x =>
    (e x).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := fun x : t => (e x).source)
    (fun x => (e x).open_source) ?_
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩

/-- **The region, future form, from the data on the ends.** `Σ` a compact singular HS-surface, no photon of
degree `≥ 4`; `T` a de Sitter region; `Z` a component of the non-isolated photons, contained in `∂ℍ²₊(Σ)`, that
meets the closure of `T`. For `ε = ±1`, with the data on the ends of the future `ε`-half-leaves of `T ∖ 𝒮`:
* they all end in `Z`;
* the half-leaves that end at a given `z ∈ Z` are those of the points of one `ε`-leaf, contained in `T`;
* `T ∖ 𝒮 ≃ₜ Z × ℝ`, the first component being the end and the second increasing along the leaves. -/
theorem region_core [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hE : EndData A ε (T \ A.sing)) (hZ : Z ∈ nonisolatedComponents A.photonPart)
    (hZT : (Z ∩ closure T).Nonempty) (hZb : Z ⊆ PhotonSides.bdPart A true) :
    (∀ p ∈ T \ A.sing, ∃ z ∈ Z, FutureEnd A ε p z) ∧
      (∀ z ∈ Z, ∃ p ∈ T \ A.sing, A.isoFolLeaf ε p ⊆ T ∧ {q | FutureEnd A ε q z} = A.isoFolLeaf ε p) ∧
      ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ, (∀ p : ↥(T \ A.sing), FutureEnd A ε p (Ψ p).1) ∧
        ∀ p p' : ↥(T \ A.sing), A.IsoFutLeafRel ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  obtain ⟨hUo, hUc⟩ := region_diff hA hT
  have hUeq := diff_sing_eq hT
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
  -- every point of `Z` is an end
  have honto : ∀ z ∈ Z, ∃ p ∈ T \ A.sing, FutureEnd A ε p z := fun z hz => by
    obtain ⟨q, hqW, hqd, h⟩ := (hcirc z hz).1 W (hWo.mem_nhds (hZW hz))
    exact ⟨q, by rw [hUeq]; exact ⟨hWT ⟨hqW, Or.inl hqd⟩, hqd⟩, h⟩
  -- every end is in `Z`
  have hall : ∀ p ∈ T \ A.sing, ∃ z ∈ Z, FutureEnd A ε p z := by
    obtain ⟨z₀, hz₀, -⟩ := hZT
    obtain ⟨p₀, hp₀, h₀⟩ := honto z₀ hz₀
    rcases one_end hε hUo hUc hE hp₀ h₀ with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (hZP hz₀) h
    · have : connectedComponentIn A.photonPart z₀ = Z := by
        rw [hZx]; exact (connectedComponentIn_eq (hZx ▸ hz₀)).symm
      rwa [this] at h
  have hleaf : ∀ p ∈ T \ A.sing, A.isoFolLeaf ε p ⊆ T := fun p hp q hq => by
    rcases SingularHSStructure.isoFutLeafRel_total hε
      (SingularHSStructure.mem_isoFolLeaf_self (hUeq ▸ hp).2) hq with h | h
    · exact future_subset hε hT hp.1 h
    · exact past_subset hε hT hp.1 h
  have hend : ∀ p ∈ T \ A.sing, ∃ z ∈ Z, FutureEnd A ε p z ∧ Sink A ε z := fun p hp => by
    obtain ⟨z, hz, h⟩ := hall p hp
    exact ⟨z, hz, h, sink_photon hε hT (hS.closure_ds hz) (hZb hz)⟩
  refine ⟨hall, fun z hz => ?_, ?_⟩
  · obtain ⟨p, hp, h⟩ := honto z hz
    have hzd := LeafSink.notMem_regDeSitter_of_sink (sink_photon hε hT (hS.closure_ds hz) (hZb hz))
    refine ⟨p, hp, hleaf p hp, ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
    · rcases (hcirc z hz).2 p q h hq with h1 | h1
      · exact h1.isoLeafRel
      · exact SingularHSStructure.isoLeafRel_symm hε h1.isoLeafRel
    · rcases SingularHSStructure.isoFutLeafRel_total hε
        (SingularHSStructure.mem_isoFolLeaf_self (hUeq ▸ hp).2) hq with h1 | h1
      · exact futureEnd_of_later h h1
      · exact LeafSink.futureEnd_of_rel hε hzd h1 h
  · haveI : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
    refine exists_product hε hUo (by rw [hUeq]; exact inter_subset_right) (fun p hp w hw => ?_) hend honto
      (fun z hz p _ p' _ h h' => (hcirc z hz).2 p p' h h')
      ((hA.photonPart_global_topology hhd).2.2.2.2.2 Z hZ).2.2.2.2.2
    rw [hUeq] at hp ⊢
    exact ⟨future_subset hε hT hp.1 hw, (SingularHSStructure.isoLeafRel_regDeSitter hε hw.isoLeafRel).2⟩

/-- **One end component, future form, from the data on the ends** (for both foliations): `K = {z₀}` with `z₀ ∈ T`, or
`K` is the component of the photons through a point of `frontier T`. -/
theorem one_component_core [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hE : ∀ ε : ℝ, ε ^ 2 = 1 → EndData A ε (T \ A.sing)) (hne : (T \ A.sing).Nonempty) :
    ∃ K : Set M, (∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T \ A.sing, ∃ z ∈ K, FutureEnd A ε p z) ∧
      ((∃ x ∈ T, K = {x}) ∨ ∃ z ∈ frontier T ∩ A.photonPart, K = connectedComponentIn A.photonPart z) := by
  haveI := hA.1.t2Space
  obtain ⟨hUo, hUc⟩ := region_diff hA hT
  have hUeq := diff_sing_eq hT
  obtain ⟨p₀, hp₀⟩ := hne
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  obtain ⟨z₀, h₀, hs₀, hn₀⟩ := hE 1 h1 p₀ hp₀
  have hzcl : z₀ ∈ closure {w | A.IsoFutLeafRel 1 p₀ w} := by
    rw [ConvergesTo.closure_eq h₀]; exact mem_insert _ _
  have hzT : z₀ ∈ closure T := closure_mono (future_subset h1 hT (hUeq ▸ hp₀).1) hzcl
  -- points of `T ∖ 𝒮` near `z₀`
  have hnear : ∀ V ∈ 𝓝 z₀, ∃ q ∈ V, q ∈ T \ A.sing := fun V hV => by
    obtain ⟨q, hq, hq'⟩ := mem_closure_iff_nhds.1 hzcl V hV
    refine ⟨q, hq, ?_⟩
    rw [hUeq]
    exact ⟨future_subset h1 hT (hUeq ▸ hp₀).1 hq', (SingularHSStructure.isoLeafRel_regDeSitter h1
      (show A.IsoFutLeafRel 1 p₀ q from hq').isoLeafRel).2⟩
  by_cases hz₀ : z₀ ∈ A.photonPart
  · refine ⟨connectedComponentIn A.photonPart z₀, fun ε hε => ?_, Or.inr ⟨z₀,
      ⟨mem_frontier hT hzT hz₀, hz₀⟩, rfl⟩⟩
    have hb : z₀ ∈ PhotonSides.bdPart A true := by
      obtain ⟨b, hb⟩ := PhotonSides.exists_mem_bdPart hA hz₀
      cases b
      · exact absurd hzcl (LeafEndsNoTachyon.past_at_photon h1 hT hzT hb p₀).2
      · exact hb
    obtain ⟨b, hbs, h⟩ := ThierryAssembly.component_cases hA hhd hT hz₀ hzT
    have hzz := mem_connectedComponentIn hz₀
    obtain rfl := PhotonSides.bdPart_sign_unique hz₀ (hbs hzz) hb
    rcases h with ⟨-, -, L, _, C, hC, ht⟩ | hN
    · obtain ⟨q, hq, hqU⟩ := hnear _ (LeafSinkExtreme.futureEnd_near hC ht hε univ_mem)
      rcases one_end hε hUo hUc (hE ε hε) hqU (hq (hUeq ▸ hqU).2).1 with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd hz₀ h
      · exact h
    · exact (region_core hA hhd hε hT (hE ε hε) hN ⟨z₀, hzz, hzT⟩ hbs).1
  · refine ⟨{z₀}, fun ε hε => ?_, Or.inl ⟨z₀,
      (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT).resolve_right hz₀, rfl⟩⟩
    obtain ⟨q, hq, hqU⟩ := hnear _ (hn₀.resolve_left hz₀ ε hε)
    rcases one_end hε hUo hUc (hE ε hε) hqU (hq (hUeq ▸ hqU).2) with ⟨-, h⟩ | ⟨h, -⟩
    · exact fun p hp => ⟨z₀, rfl, h p hp⟩
    · exact absurd h hz₀

end Region

/-! ## 8. The region over a circle of photons -/

section Main

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M}

/-- **The end of sign `b` of the `ε`-half-leaf of `p`**: the future one for `b = true`, the past one for
`b = false`. -/
def EndsAt (A : SingularHSStructure M) (b : Bool) (ε : ℝ) (p z : M) : Prop :=
  cond b (FutureEnd A ε p z) (PastEnd A ε p z)

/-- **`T` is fibred over the circle of photons `Z`**, its boundary component of sign `b`. -/
structure RegionOver (A : SingularHSStructure M) (T Z : Set M) (b : Bool) : Prop where
  /-- Every half-leaf of sign `b` of a regular point of `T`, for both `ε`, ends in `Z`. -/
  ends : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, p ∈ A.regDeSitter → ∃ z ∈ Z, EndsAt A b ε p z
  /-- Each point of `Z` is the end of exactly one `ε`-leaf of `Σ`, and this leaf is in `T`. -/
  leaves : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ z ∈ Z, ∃ p ∈ T, p ∈ A.regDeSitter ∧ A.isoFolLeaf ε p ⊆ T ∧
    {q | EndsAt A b ε q z} = A.isoFolLeaf ε p
  /-- `T` has no BTZ-like point of sign `b`. -/
  no_btz : ∀ x ∈ T, ¬ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.HasType (cond b .btzFuture .btzPast)
  /-- Every singular point of `T` is BTZ-like of the other sign. -/
  btz : ∀ x ∈ T ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
    C.HasType (cond b .btzPast .btzFuture)
  /-- `T` has at most one singular point. -/
  subsingleton : (T ∩ A.sing).Subsingleton
  /-- `T ∖ 𝒮` is the product of `Z` and a line, the first component being the end, and the second increasing to the
  future along the leaves. -/
  product : ∀ ε : ℝ, ε ^ 2 = 1 → ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ,
    (∀ p : ↥(T \ A.sing), EndsAt A b ε p (Ψ p).1) ∧
      ∀ p p' : ↥(T \ A.sing), A.IsoFutLeafRel ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2
  /-- If `Z` is homeomorphic to a circle, `T ∖ 𝒮` is an open annulus. -/
  annulus : Nonempty (Z ≃ₜ Circle) → IsOpenAnnulus (T \ A.sing)

/-- The hypotheses on the photons pass to the antipodal structure. -/
theorem hhd_neg (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) :
    ∀ x ∈ A.neg.sing, x ∈ A.neg.photonPart → ¬ A.neg.HasHighDegreeAt x := fun x hx hx' => by
  rw [SingularHSStructure.hasHighDegreeAt_neg_iff]
  rw [photonPart_neg] at hx'
  exact hhd x hx hx'

/-- **One end component** (N64 § 3: « there is one past end for all of `T°`, and one future end »). Under the
hypotheses of `GX.LeafEndsNoTachyon.leaf_ends`, with no photon of degree `≥ 4`: for each sign `b` the half-leaves of
sign `b` of the regular points of `T`, for both `ε`, all end at one point `x ∈ T`, or all end in one connected component of the
photons, through a point of `frontier T`. -/
theorem one_end_component [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (b : Bool) :
    ∃ K : Set M, (∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T, p ∈ A.regDeSitter → ∃ z ∈ K, EndsAt A b ε p z) ∧
      ((∃ x ∈ T, K = {x}) ∨ ∃ z ∈ frontier T ∩ A.photonPart, K = connectedComponentIn A.photonPart z) := by
  have hUeq := diff_sing_eq hT
  have hne : (T \ A.sing).Nonempty := by
    obtain ⟨p, hp, hpd⟩ := LeafEndsNoTachyon.exists_regular hA hT hs
    exact ⟨p, by rw [hUeq]; exact ⟨hp, hpd⟩⟩
  cases b
  · obtain ⟨K, h1, h2⟩ := one_component_core (A := A.neg) hA.neg (hhd_neg hhd)
      (by rw [SingularHSStructure.dsRegions_neg]; exact hT)
      (fun ε hε => by
        have := endData_past hA (neg_sq_eq_one hε) hT hc hs
        rwa [neg_neg] at this) hne
    refine ⟨K, fun ε hε p hp hpd => ?_, by rwa [photonPart_neg] at h2⟩
    obtain ⟨z, hz, h⟩ := h1 (-ε) (neg_sq_eq_one hε) p (hUeq ▸ ⟨hp, hpd⟩ : p ∈ T \ A.sing)
    exact ⟨z, hz, by show PastEnd A ε p z; rw [LeafSink.pastEnd_eq hε]; exact h⟩
  · obtain ⟨K, h1, h2⟩ := one_component_core hA hhd hT (fun ε hε => endData_future hA hε hT hc hs) hne
    exact ⟨K, fun ε hε p hp hpd => h1 ε hε p (hUeq ▸ ⟨hp, hpd⟩ : p ∈ T \ A.sing), h2⟩

/-- A BTZ-like point of sign `b` in `T` is the end of a half-leaf of sign `b` of a regular point of `T`. -/
theorem exists_endsAt_btz [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) {b : Bool}
    {x : M} (hx : x ∈ T) (h : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.HasType (cond b .btzFuture .btzPast)) {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ p ∈ T, p ∈ A.regDeSitter ∧ EndsAt A b ε p x := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  obtain ⟨L, _, C, hC, ht⟩ := h
  cases b
  · obtain ⟨p, hpd, hE, hcl⟩ := LeafSink.exists_pastEnd_btzPast hC ht hε
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hcl T (hTo.mem_nhds hx)
    exact ⟨p, future_subset hε hT hw hw', hpd, hE⟩
  · obtain ⟨p, hpd, hE, hcl⟩ := LeafSink.exists_futureEnd_btzFuture hC ht hε
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hcl T (hTo.mem_nhds hx)
    exact ⟨p, past_subset hε hT hw hw', hpd, hE⟩

/-- One half-leaf has one end. -/
theorem EndsAt.unique [T2Space M] {b : Bool} {ε : ℝ} {p z z' : M} (h : EndsAt A b ε p z)
    (h' : EndsAt A b ε p z') : z' = z := by
  cases b
  · exact ConvergesTo.unique (show PastEnd A ε p z from h) (show PastEnd A ε p z' from h')
      fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁
  · exact ConvergesTo.unique (show FutureEnd A ε p z from h) (show FutureEnd A ε p z' from h')
      SingularHSStructure.isoFutLeafRel_trans

/-- **`T` has at most one BTZ-like point of each sign.** -/
theorem subsingleton_btz [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (b : Bool) :
    {x | x ∈ T ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.HasType (cond b .btzFuture .btzPast)}.Subsingleton := by
  haveI := hA.1.t2Space
  obtain ⟨K, hK, hK'⟩ := one_end_component hA hhd hT hc hs b
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have key : ∀ x ∈ T, (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.HasType (cond b .btzFuture .btzPast)) → K = {x} := fun x hx h => by
    obtain ⟨p, hp, hpd, hE⟩ := exists_endsAt_btz hA hT hx h h1
    obtain ⟨z, hz, hE'⟩ := hK 1 h1 p hp hpd
    obtain rfl := hE.unique hE'
    rcases hK' with ⟨x', -, rfl⟩ | ⟨z', -, rfl⟩
    · rw [mem_singleton_iff.1 hz]
    · exact absurd (Or.inr (PhotonSides.dsRegions_subset hT hx)) (connectedComponentIn_subset _ _ hz)
  intro x hx x' hx'
  have := (key x hx.1 hx.2).symm.trans (key x' hx'.1 hx'.2)
  exact singleton_injective this

/-- **The region over a circle of photons.** `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a de
Sitter region that contains no closed causal curve, every singular point of `T` BTZ-like; `Z` a component of the
non-isolated photons that has a point of sign `b` in the closure of `T`. Then `T` is fibred over `Z`: all the assertions
of `RegionOver`. -/
theorem regionOver_of_adjacent [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : RegionOver A T Z b := by
  haveI := hA.1.t2Space
  have hUeq := diff_sing_eq hT
  have hTo := hA.isOpen_of_mem_dsRegions hT
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, hz₀b⟩ := hz
  have hZP : Z ⊆ A.photonPart := by
    obtain ⟨x, hx, h⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
    exact h ▸ connectedComponentIn_subset _ _
  have hZb : Z ⊆ PhotonSides.bdPart A b := by
    obtain ⟨b', H, hS⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ ⟨z₀, hz₀, hz₀T⟩
    obtain rfl := PhotonSides.bdPart_sign_unique (hZP hz₀) (hS.sign hz₀) hz₀b
    exact hS.sign
  have core : ∀ ε : ℝ, ε ^ 2 = 1 → (∀ p ∈ T \ A.sing, ∃ z ∈ Z, EndsAt A b ε p z) ∧
      (∀ z ∈ Z, ∃ p ∈ T \ A.sing, A.isoFolLeaf ε p ⊆ T ∧ {q | EndsAt A b ε q z} = A.isoFolLeaf ε p) ∧
      ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ, (∀ p : ↥(T \ A.sing), EndsAt A b ε p (Ψ p).1) ∧
        ∀ p p' : ↥(T \ A.sing), A.IsoFutLeafRel ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
    intro ε hε
    cases b
    · have hε' := neg_sq_eq_one hε
      have hrel : ∀ p p', A.neg.IsoFutLeafRel (-ε) p p' ↔ A.IsoFutLeafRel ε p' p := fun p p' =>
        isoFutLeafRel_antipodal_iff hε
      have hpe : ∀ p z, EndsAt A false ε p z ↔ FutureEnd A.neg (-ε) p z := fun p z => by
        show PastEnd A ε p z ↔ _
        rw [LeafSink.pastEnd_eq hε]; rfl
      have hfl : ∀ p ∈ T \ A.sing, A.neg.isoFolLeaf (-ε) p = A.isoFolLeaf ε p := fun p hp => by
        have hpd := (hUeq ▸ hp).2
        have hpd' : p ∈ A.neg.regDeSitter := by rw [SingularHSStructure.regDeSitter_neg]; exact hpd
        ext q
        constructor
        · intro h
          rcases SingularHSStructure.isoFutLeafRel_total hε'
            (SingularHSStructure.mem_isoFolLeaf_self hpd') h with h | h
          · exact SingularHSStructure.isoLeafRel_symm hε ((hrel _ _).1 h).isoLeafRel
          · exact ((hrel _ _).1 h).isoLeafRel
        · intro h
          rcases SingularHSStructure.isoFutLeafRel_total hε
            (SingularHSStructure.mem_isoFolLeaf_self hpd) h with h | h
          · exact SingularHSStructure.isoLeafRel_symm hε' ((hrel _ _).2 h).isoLeafRel
          · exact ((hrel _ _).2 h).isoLeafRel
      obtain ⟨h1, h2, Ψ, h3, h4⟩ := region_core (A := A.neg) hA.neg (hhd_neg hhd) hε'
        (by rw [SingularHSStructure.dsRegions_neg]; exact hT) (endData_past hA hε hT hc hs)
        (by rw [photonPart_neg]; exact hZ) ⟨z₀, hz₀, hz₀T⟩ (by rw [bdPart_neg]; exact hZb)
      refine ⟨fun p hp => ?_, fun z hz => ?_,
        Ψ.trans ((Homeomorph.refl Z).prodCongr (Homeomorph.neg ℝ)), fun p => (hpe _ _).2 (h3 p),
        fun p p' => ?_⟩
      · obtain ⟨z, hz, h⟩ := h1 p hp
        exact ⟨z, hz, (hpe _ _).2 h⟩
      · obtain ⟨p, hp, h5, h6⟩ := h2 z hz
        rw [hfl p hp] at h5 h6
        exact ⟨p, hp, h5, by rw [← h6]; ext q; exact hpe q z⟩
      · rw [← hrel, h4]
        show _ ↔ (Ψ p).1 = (Ψ p').1 ∧ -(Ψ p).2 ≤ -(Ψ p').2
        rw [neg_le_neg_iff, eq_comm]
    · exact region_core hA hhd hε hT (endData_future hA hε hT hc hs) hZ ⟨z₀, hz₀, hz₀T⟩ hZb
  have hno : ∀ x ∈ T, ¬ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.HasType (cond b .btzFuture .btzPast) := fun x hx h => by
    obtain ⟨p, hp, hpd, hE⟩ := exists_endsAt_btz hA hT hx h (one_pow 2)
    obtain ⟨z, hz, hE'⟩ := (core 1 (one_pow 2)).1 p (hUeq ▸ ⟨hp, hpd⟩ : p ∈ T \ A.sing)
    obtain rfl := hE.unique hE'
    exact hZP hz (Or.inr (PhotonSides.dsRegions_subset hT hx))
  have hbtz : ∀ x ∈ T ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C ∧ C.HasType (cond b .btzPast .btzFuture) := fun x hx => by
    obtain ⟨L, _, C, hC, h⟩ := hs x hx
    have hn := hno x hx.1
    cases b
    · exact ⟨L, inferInstance, C, hC, h.resolve_left fun h => hn ⟨L, inferInstance, C, hC, h⟩⟩
    · exact ⟨L, inferInstance, C, hC, h.resolve_right fun h => hn ⟨L, inferInstance, C, hC, h⟩⟩
  refine ⟨fun ε hε p hp hpd => (core ε hε).1 p (hUeq ▸ ⟨hp, hpd⟩ : p ∈ T \ A.sing), fun ε hε z hz => ?_, hno, hbtz,
    fun x hx x' hx' => ?_, fun ε hε => (core ε hε).2.2, fun ⟨e⟩ => ?_⟩
  · obtain ⟨p, hp, h⟩ := (core ε hε).2.1 z hz
    exact ⟨p, hp.1, (hUeq ▸ hp).2, h⟩
  · have := subsingleton_btz hA hhd hT hc hs (!b)
    cases b
    · exact this ⟨hx.1, hbtz x hx⟩ ⟨hx'.1, hbtz x' hx'⟩
    · exact this ⟨hx.1, hbtz x hx⟩ ⟨hx'.1, hbtz x' hx'⟩
  · obtain ⟨Ψ, -⟩ := (core 1 (one_pow 2)).2.2
    exact ⟨(region_diff hA hT).1, ⟨Ψ.trans (e.prodCongr (Homeomorph.refl ℝ))⟩⟩

/-- **The statement of the roadmap** (`T-bbs-ds-region-annulus`): the same when one half-leaf of sign `b` of a
regular point of `T`, for one `ε`, ends on `Z`. -/
theorem regionOver_of_end [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (h : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∃ p ∈ T, p ∈ A.regDeSitter ∧ ∃ z ∈ Z, EndsAt A b ε p z) :
    RegionOver A T Z b := by
  haveI := hA.1.t2Space
  obtain ⟨ε, hε, p, hp, hpd, z, hz, hE⟩ := h
  have hzP : z ∈ A.photonPart := by
    obtain ⟨x, hx, h⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
    exact connectedComponentIn_subset _ _ (h ▸ hz)
  have key : LeafEndsNoTachyon.IsEnd A T b z := by
    obtain ⟨⟨z₁, h1, h2, h3⟩, z₂, h4, h5, h6⟩ := LeafEndsNoTachyon.leaf_ends hA hε hT hc hs hp hpd
    cases b
    · exact h6 z hE ▸ h4
    · exact h3 z hE ▸ h1
  rcases key with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd (Or.inr (PhotonSides.dsRegions_subset hT h1)) hzP
  · exact regionOver_of_adjacent hA hhd hT hc hs hZ ⟨z, ⟨hz, h1.1⟩, h2⟩

/-- **The annulus**, with the cited classification of compact connected 1-manifolds. -/
theorem annulus_of_input [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (h : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∃ p ∈ T, p ∈ A.regDeSitter ∧ ∃ z ∈ Z, EndsAt A b ε p z)
    (hI : CompactOneManifoldInput.{u}) : IsOpenAnnulus (T \ A.sing) :=
  (regionOver_of_end hA hhd hT hc hs hZ h).annulus ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2

end Main

/-! ## 9. Instances -/

section Instances

/-- **The hypotheses of `regionOver_of_end`**, together, and that `Z` is a circle. -/
structure Hypotheses {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (T Z : Set M) (b : Bool) :
    Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  btz : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x
  component : Z ∈ nonisolatedComponents A.photonPart
  half_leaf : ∃ ε : ℝ, ε ^ 2 = 1 ∧ ∃ p ∈ T, p ∈ A.regDeSitter ∧ ∃ z ∈ Z, EndsAt A b ε p z

theorem Hypotheses.regionOver {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M}
    {b : Bool} (h : Hypotheses A T Z b) : RegionOver A T Z b := by
  haveI := h.compact
  exact regionOver_of_end h.surface h.degrees h.region h.no_ccc h.btz h.component h.half_leaf

/-- The hypotheses from those with « `Z` has a point of sign `b` in the closure of `T` ». -/
theorem hypotheses_of_adjacent {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M}
    {b : Bool} (h : LeafEndsNoTachyon.Hyps A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hZ : Z ∈ nonisolatedComponents A.photonPart)
    (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : Hypotheses A T Z b := by
  haveI := h.compact
  have hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h', _⟩ => h.no_ccc ⟨γ, h'⟩
  have hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun x hx =>
    h.btz x hx.2 (PhotonSides.dsRegions_subset hT hx.1)
  refine ⟨h.compact, h.surface, hhd, hT, hc, hs, hZ, 1, one_pow 2, ?_⟩
  obtain ⟨p, hp, hpd⟩ := LeafEndsNoTachyon.exists_regular h.surface hT hs
  obtain ⟨z, hz, h'⟩ := (regionOver_of_adjacent h.surface hhd hT hc hs hZ hz).ends 1 (one_pow 2) p hp hpd
  exact ⟨p, hp, hpd, z, hz, h'⟩

/-- **The instance `HS²`**: `T = dS²`, `Z = ∂ℍ²₊` or `∂ℍ²₋`, a circle; no singular point. -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    let Z := HS.piece 2 (bdPiece b)
    Hypotheses A T Z b ∧ Nonempty (Z ≃ₜ Circle) ∧ RegionOver A T Z b ∧ T \ A.sing = T ∧ IsOpenAnnulus T := by
  intro A T Z
  obtain ⟨-, hhd, hZ, hS⟩ := PhotonSides.hs2_sides b
  obtain ⟨-, -, -, -, -, -, hcirc⟩ := photonPart_global_hs2
  obtain ⟨σ, hσ⟩ := HS.piece_nonempty (d := 2) (by norm_num) (bdPiece b)
  have h := hypotheses_of_adjacent LeafEndsNoTachyon.hyps_hs2.1 hhd hS.mem_ds hZ
    ⟨σ, ⟨hσ, hS.closure_ds hσ⟩, hS.sign hσ⟩
  have he : T \ A.sing = T := sdiff_empty
  exact ⟨h, hcirc Z hZ, h.regionOver, he, he ▸ h.regionOver.annulus (hcirc Z hZ)⟩

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The instance of the BTZ-like circles**: the suspension of every BTZ-like circle, of type `.btzPast` for `b = true`
(`Z ⊆ ∂ℍ²₊(Σ)`), `.btzFuture` for `b = false`. `T` is the region of `p̄`, its one singular point is `p̄`, `Z` is a circle
(no cited input), and `T ∖ {p̄}` is an open annulus. -/
theorem instance_btz (Δ : C.DevData) {b : Bool} (hC : C.HasType (cond b .btzPast .btzFuture)) :
    haveI := C.nonempty
    ∃ T Z : Set (BiSusp L), Hypotheses Δ.suspStructure T Z b ∧ Nonempty (Z ≃ₜ Circle) ∧
      RegionOver Δ.suspStructure T Z b ∧ T ∩ Δ.suspStructure.sing = {BiSusp.north L} ∧
      IsOpenAnnulus (T \ {BiSusp.north L}) := by
  haveI := C.nonempty
  have hC' : C.HasType (GammaLinkCircle.btzType b) := by cases b <;> exact hC
  obtain ⟨-, -, T, H, Z, hyp, ⟨hH, -⟩, ⟨-, hN, -⟩, -⟩ := HyphypNonPositive.btz_hyphyp Δ hC'
  have hH' : H ∈ Δ.suspStructure.hypRegions b := by rw [hH]; rfl
  have hA := hyp.surface.isSingularHSSurface
  have hhd := PhotonSides.not_highDegree_of_isCausal hyp.surface.isCausal
  have hS := PhotonSides.sides_of_isAdjacentAlong hA hhd hyp.mem_dsRegions hH' hyp.adjacent
  obtain ⟨z, hz, hZz⟩ := hyp.adjacent.component
  have hzZ : z ∈ Z := hZz ▸ mem_connectedComponentIn hz
  have hZ := RegionGraph.mem_nonisolatedComponents_of_sides hA hhd hyp.adjacent.component hS
  have h := hypotheses_of_adjacent (LeafEndsNoTachyon.hyps_susp Δ (by
    rw [GammaLinkCircle.hasType_iff.1 hC]; cases b <;> simp)) hhd hyp.mem_dsRegions hZ
    ⟨z, ⟨hzZ, hS.closure_ds hzZ⟩, hS.sign hzZ⟩
  have hR := h.regionOver
  have hs : T ∩ Δ.suspStructure.sing = {BiSusp.north L} :=
    hR.subsingleton.eq_singleton_of_mem ⟨hN, Δ.isApexLink_north.mem_sing⟩
  refine ⟨T, Z, h, hyp.adjacent.circle, hR, hs, ?_⟩
  have := hR.annulus hyp.adjacent.circle
  rwa [← sdiff_inter_self_eq_sdiff, inter_comm, hs] at this

/-- **Instances with a singular point on `Z`**: for the types `.lightlike b c 2`, both `c`, and `.trivialHolonomy 2`
over `∂ℍ²±`, a circle of that type whose suspension satisfies the hypotheses with `p̄ ∈ Z`. That `Z` is homeomorphic to
a circle is not claimed here. -/
theorem instance_singular_photon (b : Bool) (t : LinkType)
    (ht : (∃ c, t = .lightlike b c 2) ∨ t = .trivialHolonomy 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧
      ∃ T Z : Set (BiSusp L), Hypotheses Δ.suspStructure T Z b ∧ @BiSusp.north L C.nonempty ∈ Z ∧
        RegionOver Δ.suspStructure T Z b := by
  obtain ⟨L, _, C, Δ, hC, -, hH, h⟩ := LeafEndsNoTachyon.instances b t (Or.inr (Or.inr ht))
  haveI := C.nonempty
  have hty := GammaLinkCircle.hasType_iff.1 hC
  have hnh : ¬ C.linkType.IsHighDegree := by
    rw [LinkType.isHighDegree_iff, hty]
    rcases ht with ⟨c, rfl⟩ | rfl <;> simp [LinkType.degree]
  have hhd : ∀ x ∈ Δ.suspStructure.sing, x ∈ Δ.suspStructure.photonPart →
      ¬ Δ.suspStructure.HasHighDegreeAt x := fun x hx _ => Δ.not_hasHighDegreeAt hnh x hx
  have hN := Δ.isApexLink_north
  obtain ⟨T, hT, hE, -⟩ := h 1 (one_pow 2)
  obtain ⟨hzT, hz⟩ := hE.resolve_left fun ⟨_, L', _, C', hC', h'⟩ => by
    have e := hN.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 h', hty] at e
    rcases ht with ⟨c, rfl⟩ | rfl <;> cases b <;> cases e
  have hzP := (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT.1).resolve_left fun h => hzT.2 (by
    rwa [(hH.surface.isOpen_of_mem_dsRegions hT).interior_eq])
  obtain ⟨b', -, hcase⟩ := ThierryAssembly.component_cases hH.surface hhd hT hzP hzT.1
  have hZ := hcase.resolve_left fun ⟨_, _, L', _, C', hC', h'⟩ => by
    have e := hN.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 h', hty] at e
    rcases ht with ⟨c, rfl⟩ | rfl <;> cases e
  have hyp := hypotheses_of_adjacent hH hhd hT hZ ⟨_, ⟨mem_connectedComponentIn hzP, hzT.1⟩, hz⟩
  exact ⟨L, inferInstance, C, Δ, hC, T, _, hyp, mem_connectedComponentIn hzP, hyp.regionOver⟩

/-! ### The hypothesis on the degrees -/

/-- **The regular de Sitter part of the suspension of a light-like circle is connected** (any degree). -/
theorem isPreconnected_regDeSitter_susp (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) :
    IsPreconnected Δ.suspStructure.regDeSitter := by
  haveI := C.nonempty
  set p := C.pt with hpdef
  have hQ : ∀ v : 𝕄, v.1 = 0 → v ≠ 0 → 0 < Causal.Flat.minkQ v := by
    intro v h0 hv
    have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h0 h)
    have := norm_pos_iff.2 h2
    rw [Causal.Flat.minkQ, h0]
    positivity
  have hp0 : (p : 𝕄).1 ≠ 0 := fun h => (hQ _ h (raySphere_ne_zero p)).ne' hp
  -- the height at which `[cos t p + sin t w(s)]` has time coordinate `0`
  set τ : ℝ → ℝ := fun s => Real.pi / 2 + Real.arctan ((Δ.vlift s).1 / (p : 𝕄).1) with hτ
  have hτm : ∀ s, 0 < τ s ∧ τ s < Real.pi := fun s => by
    have h1 := Real.neg_pi_div_two_lt_arctan ((Δ.vlift s).1 / (p : 𝕄).1)
    have h2 := Real.arctan_lt_pi_div_two ((Δ.vlift s).1 / (p : 𝕄).1)
    constructor <;> simp only [hτ] <;> linarith
  have hτc : Continuous τ := continuous_const.add (Real.continuous_arctan.comp
    ((continuous_fst.comp Δ.continuous_vlift).div_const _))
  -- `arcPt` is in `dS²` iff its vector is space-like
  have hds : ∀ s t, 0 < t → t < Real.pi →
      (arcPt p (Δ.vlift s) t ∈ HS.piece 2 .deSitter ↔ 0 < Causal.Flat.minkQ (arcVec p (Δ.vlift s) t)) := by
    intro s t _ _
    have hv := arcVec_ne_zero p (Δ.tpMk_vlift_ne s) t
    show 0 < Causal.Flat.minkQ ((arcPt p (Δ.vlift s) t : HS 2) : 𝕄) ↔ _
    rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul]
    exact mul_pos_iff_of_pos_left (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2)
  have hτd : ∀ s, 0 < Causal.Flat.minkQ (arcVec p (Δ.vlift s) (τ s)) := by
    intro s
    refine hQ _ ?_ (arcVec_ne_zero p (Δ.tpMk_vlift_ne s) _)
    set a := Real.arctan ((Δ.vlift s).1 / (p : 𝕄).1) with ha
    have hcos := Real.cos_arctan_pos ((Δ.vlift s).1 / (p : 𝕄).1)
    have hsin : Real.sin a = Real.cos a * ((Δ.vlift s).1 / (p : 𝕄).1) := by
      rw [← Real.tan_mul_cos hcos.ne', Real.tan_arctan, mul_comm]
    have e1 : Real.cos (τ s) = -Real.sin a := by
      show Real.cos (Real.pi / 2 + a) = _
      rw [add_comm, Real.cos_add_pi_div_two]
    have e2 : Real.sin (τ s) = Real.cos a := by
      show Real.sin (Real.pi / 2 + a) = _
      rw [add_comm, Real.sin_add_pi_div_two]
    rw [arcVec, Prod.fst_add, Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul, e1, e2, hsin]
    field_simp
    ring
  have hreg : ∀ s t, 0 < t → t < Real.pi →
      (conePt Δ s t ∈ Δ.suspStructure.regDeSitter ↔ 0 < Causal.Flat.minkQ (arcVec p (Δ.vlift s) t)) := by
    intro s t h0 hπ
    have e := coe_proj h0 hπ
    rw [conePt, LeafSinkExtreme.mk_mem_regDeSitter_iff Δ s (by rw [e]; exact h0) (by rw [e]; exact hπ), e,
      hds s t h0 hπ]
  refine isPreconnected_of_forall (conePt Δ 0 (τ 0)) fun y hy => ?_
  obtain ⟨s, t, ht0, htπ, -, rfl⟩ := LeafSinkExtreme.exists_rep Δ hy
  have hy' : BiSusp.mk (Δ.E s) t = conePt Δ s t := by rw [conePt, projIcc_val]
  rw [hy'] at hy ⊢
  have hpos := (hreg s t ht0 htπ).1 hy
  -- the vertical segment from `t` to `τ s`
  have hseg : ∀ u ∈ uIcc (t : ℝ) (τ s), conePt Δ s u ∈ Δ.suspStructure.regDeSitter := by
    set g : ℝ → ℝ := fun u => 2 * Real.cos u * Causal.Flat.minkB (p : 𝕄) (Δ.vlift s) +
      Real.sin u * Causal.Flat.minkQ (Δ.vlift s) with hg
    have hgp : ∀ u, 0 < u → u < Real.pi →
        (0 < Causal.Flat.minkQ (arcVec p (Δ.vlift s) u) ↔ 0 < g u) := fun u h0 hπ => by
      rw [minkQ_arcVec_of_null hp]
      exact mul_pos_iff_of_pos_left (Real.sin_pos_of_pos_of_lt_pi h0 hπ)
    have hbet : ∀ a b u : ℝ, 0 < a → b < Real.pi → a ≤ u → u ≤ b → 0 < g a → 0 < g b → 0 < g u := by
      intro a b u ha hb hau hub hga hgb
      rcases (hau.trans hub).eq_or_lt with h | h
      · rwa [show u = a by linarith]
      have h1 : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have h2 : 0 ≤ Real.sin (b - u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have h3 : 0 ≤ Real.sin (u - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have e : g u * Real.sin (b - a) = g a * Real.sin (b - u) + g b * Real.sin (u - a) := by
        simp only [hg, Real.sin_sub]
        ring
      have h4 : 0 < g a * Real.sin (b - u) + g b * Real.sin (u - a) := by
        rcases hau.eq_or_lt with h' | h'
        · subst h'
          have := mul_pos hga h1
          have := mul_nonneg hgb.le h3
          linarith
        · have h5 : 0 < Real.sin (u - a) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have := mul_pos hgb h5
          have := mul_nonneg hga.le h2
          linarith
      rw [← e] at h4
      exact pos_of_mul_pos_left h4 h1.le
    intro u hu
    have hga := (hgp t ht0 htπ).1 hpos
    have hgb := (hgp (τ s) (hτm s).1 (hτm s).2).1 (hτd s)
    rcases le_total (t : ℝ) (τ s) with h | h
    · rw [uIcc_of_le h] at hu
      have h0 := ht0.trans_le hu.1
      have hπ := hu.2.trans_lt (hτm s).2
      exact (hreg s u h0 hπ).2 ((hgp u h0 hπ).2 (hbet _ _ u ht0 (hτm s).2 hu.1 hu.2 hga hgb))
    · rw [uIcc_of_ge h] at hu
      have h0 := (hτm s).1.trans_le hu.1
      have hπ := hu.2.trans_lt htπ
      exact (hreg s u h0 hπ).2 ((hgp u h0 hπ).2 (hbet _ _ u (hτm s).1 htπ hu.1 hu.2 hgb hga))
  refine ⟨range (fun s => conePt Δ s (τ s)) ∪ conePt Δ s '' uIcc (t : ℝ) (τ s), ?_,
    Or.inl ⟨0, rfl⟩, Or.inr ⟨t, left_mem_uIcc, rfl⟩, ?_⟩
  · rintro _ (⟨s', rfl⟩ | ⟨u, hu, rfl⟩)
    · exact (hreg s' _ (hτm s').1 (hτm s').2).2 (hτd s')
    · exact hseg u hu
  · refine IsPreconnected.union (conePt Δ s (τ s)) ⟨s, rfl⟩ ⟨τ s, right_mem_uIcc, rfl⟩
      (isPreconnected_range (continuous_conePt Δ continuous_id hτc)) ?_
    exact isPreconnected_uIcc.image _
      (continuous_conePt Δ continuous_const continuous_id).continuousOn

/-- **Two leaves that end at an apex of degree `2k`, `k ≥ 2`**, both signs, both `ε`. -/
theorem apex_two_sign {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} [T2Space M] {x : M}
    {ε : ℝ} (hε : ε ^ 2 = 1) (h : A.IsApexLink x C) {b : Bool} (hp : C.pt ∈ HS.piece 2 (bdPiece b)) {k : ℕ}
    (hk : 2 ≤ k) (hC : C.linkType.degree = 2 * k) :
    ∃ q ∈ A.regDeSitter, ∃ q' ∈ A.regDeSitter, EndsAt A b ε q x ∧ EndsAt A b ε q' x ∧
      q' ∉ A.isoFolLeaf ε q := by
  cases b
  · have hε' := neg_sq_eq_one hε
    obtain ⟨q, q', h1, h2, h3, h4⟩ := apex_two (A := A.neg) hε' h.neg (neg_mem_bdPlus_iff'.2 hp) hk
      (by rw [GammaLinkCircle.linkType_degree_neg (by rw [hC]; omega)]; exact hC)
    have hq := mem_of_futureEnd hε' h1
    have hq' := mem_of_futureEnd hε' h2
    rw [SingularHSStructure.regDeSitter_neg] at hq hq'
    refine ⟨q, hq, q', hq', ?_, ?_, fun h' => ?_⟩
    · show PastEnd A ε q x
      rw [LeafSink.pastEnd_eq hε]; exact h1
    · show PastEnd A ε q' x
      rw [LeafSink.pastEnd_eq hε]; exact h2
    · rcases SingularHSStructure.isoFutLeafRel_total hε (SingularHSStructure.mem_isoFolLeaf_self hq) h' with h' | h'
      · exact h4 ((isoFutLeafRel_antipodal_iff hε).2 h')
      · exact h3 ((isoFutLeafRel_antipodal_iff hε).2 h')
  · obtain ⟨q, q', h1, h2, h3, h4⟩ := apex_two hε h hp hk hC
    refine ⟨q, mem_of_futureEnd hε h1, q', mem_of_futureEnd hε h2, h1, h2, fun h' => ?_⟩
    rcases SingularHSStructure.isoFutLeafRel_total hε
      (SingularHSStructure.mem_isoFolLeaf_self (mem_of_futureEnd hε h1)) h' with h' | h'
    · exact h3 h'
    · exact h4 h'

/-- **The hypothesis on the degrees cannot be dropped.** For both signs `b`, `c`, there is a circle of type
`.lightlike b c 4` whose suspension satisfies all the hypotheses of `regionOver_of_end` but that one, with `T` and `Z ∋ p̄`,
and where, for both `ε`, two half-leaves of `T` that end at `p̄` are not on one `ε`-leaf. So « each point of `Z` is the end of
exactly one » is false there. -/
theorem degree_needed (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.lightlike b c 4) ∧ LeafEndsNoTachyon.Hyps Δ.suspStructure ∧
      ∃ T ∈ Δ.suspStructure.dsRegions, ∃ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart,
        @BiSusp.north L C.nonempty ∈ Z ∧ (∀ ε : ℝ, ε ^ 2 = 1 → ∃ q ∈ T, q ∈ Δ.suspStructure.regDeSitter ∧
          ∃ q' ∈ T, q' ∈ Δ.suspStructure.regDeSitter ∧
          EndsAt Δ.suspStructure b ε q (@BiSusp.north L C.nonempty) ∧
          EndsAt Δ.suspStructure b ε q' (@BiSusp.north L C.nonempty) ∧
          q' ∉ Δ.suspStructure.isoFolLeaf ε q) ∧ ¬ RegionOver Δ.suspStructure T Z b := by
  obtain ⟨L, _, C, Δ, hC, hq, -, hni⟩ := exists_lightlike_photon_arcs b c 2 (by norm_num)
  replace hC : C.HasType (.lightlike b c 4) := by simpa using hC
  haveI := C.nonempty
  have hdeg : C.linkType.degree = 2 * (2 : ℕ) := by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
  have hp : C.pt ∈ HS.piece 2 (bdPiece b) := by
    refine HS.mem_piece_iff_region.2 ?_
    obtain ⟨θ, -, E, D, f, -, hT⟩ := id hC
    cases c <;> exact hT.1
  have hH := LeafEndsNoTachyon.hyps_susp Δ (Or.inl hq.le)
  haveI := hH.surface.1.t2Space
  have hN := Δ.isApexLink_north
  obtain ⟨T, hT, hE, p, hpT, hpd, -⟩ := LeafEndsNoTachyon.exists_end_north Δ
    (Or.inr (Or.inr ⟨hp, by rw [hdeg]; norm_num⟩)) (one_pow (M := ℝ) 2)
  obtain ⟨hzT, hz⟩ := hE.resolve_left fun ⟨_, L', _, C', hC', h'⟩ => by
    have e := hN.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 h', GammaLinkCircle.hasType_iff.1 hC] at e
    cases b <;> cases e
  have hzP := (LeafEndsNoTachyon.mem_or_photon_of_closure hT hzT.1).resolve_left fun h => hzT.2 (by
    rwa [(hH.surface.isOpen_of_mem_dsRegions hT).interior_eq])
  have hzn : BiSusp.north L ∈ Δ.suspStructure.photonPart \ isolatedPts Δ.suspStructure.photonPart := by
    refine ⟨hzP, fun h => ?_⟩
    obtain ⟨U, hU, hU'⟩ := h.2
    obtain ⟨q, hq, hne⟩ := hni U hU
    rw [hU'] at hq
    exact hne hq
  -- all the regular de Sitter points are in `T`
  have hall : Δ.suspStructure.regDeSitter ⊆ T := by
    obtain ⟨y, -, rfl⟩ := hT
    rw [connectedComponentIn_eq hpT]
    exact (isPreconnected_regDeSitter_susp Δ hq).subset_connectedComponentIn hpd subset_union_left
  have htwo : ∀ ε : ℝ, ε ^ 2 = 1 → ∃ q ∈ T, q ∈ Δ.suspStructure.regDeSitter ∧
      ∃ q' ∈ T, q' ∈ Δ.suspStructure.regDeSitter ∧ EndsAt Δ.suspStructure b ε q (BiSusp.north L) ∧
        EndsAt Δ.suspStructure b ε q' (BiSusp.north L) ∧ q' ∉ Δ.suspStructure.isoFolLeaf ε q := fun ε hε => by
    obtain ⟨q, hq, q', hq', h⟩ := apex_two_sign hε hN hp le_rfl hdeg
    exact ⟨q, hall hq, hq, q', hall hq', hq', h⟩
  have hzz := mem_connectedComponentIn hzn
  refine ⟨L, inferInstance, C, Δ, hC, hH, T, hT, _, ⟨_, hzn, rfl⟩, hzz, htwo, fun hR => ?_⟩
  obtain ⟨p', -, -, -, he⟩ := hR.leaves 1 (one_pow 2) _ hzz
  obtain ⟨q, -, -, q', -, -, h1, h2, h3⟩ := htwo 1 (one_pow 2)
  have h4 : q ∈ Δ.suspStructure.isoFolLeaf 1 p' := he ▸ h1
  have h5 : q' ∈ Δ.suspStructure.isoFolLeaf 1 p' := he ▸ h2
  exact h3 (Relation.TransGen.trans (SingularHSStructure.isoLeafRel_symm (one_pow 2) h4) h5)

end Instances

end GX.RegionAnnulus
