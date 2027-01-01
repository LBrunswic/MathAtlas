import GX.BBS.HSTachyonCycle
import GX.BBS.HSRegionShapes
import GX.BBS.HSAnnulusFill

/-!
# The shapes of the de Sitter regions with space-like points of degree `2`: annulus, disc or sphere

Research target `T-bbs-ds-shapes-tachyon` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 3, N66 § 5): the input (I1) of `bbsthm:thierry` with tachyons, a step
towards `bbscor:de_sitter_region_homeomorphic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk.
> (l.2036–2038)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `S₂ = sTwo A` the points with a link at a point of `dS²` of degree `2`, `⇝` the relation `ExtRel A ε` of the
oriented `ε`-leaves continued through `S₂`, `b` a sign (`true` future), `T° = GX.ExtLeafProduct.deBTZ A T` the region minus its BTZ-like points. An **isolated end** of `T` of sign `b` (`IsIsolatedEnd A T b z`) is a point
of `closure T` with a link at `p̄` of type BTZ-like or extreme BTZ-like of sign `b`; it is in `T` if and only if it is BTZ-like, not extreme (`IsIsolatedEnd.mem_iff`): an extreme point is a photon
of the frontier, and is not in `T`.

**(H)**, for one `ε`: `Σ` a compact singular HS-surface, `T ∈ A.dsRegions`, no closed causal curve contained in `T`, **no closed extended `ε`-leaf in `T`** (`¬ HasClosedExtLeafIn A ε T`; for this one `ε` only; not
printed), every point of `T ∩ 𝒮` BTZ-like or in `S₂`.

* **(A) The ends.** `end_cases`: (H) and no photon of degree `≥ 4`. For each sign `b`, either there is an isolated end of sign `b`, which is the end of sign `b` of all of `T°`, or a component `Z ⊆ frontier T` of the non-isolated
  photons has `GX.ExtLeafProduct.ExtRegionOver A T Z b ε`. `IsIsolatedEnd.ends`: the first clause, for any isolated end, under (H) alone.
* **(B) The level and the product.** `exists_trap`: `M` Hausdorff; in every neighbourhood of an isolated end `z` of sign `+` there are an open set `D` and a circle `K` of regular de Sitter points, disjoint, with `D ∪ {z}` a neighbourhood of `z`,
  `closure D ⊆ D ∪ K ∪ {z}`, and such that a future `ε`-half-leaf from `D ∪ K` is in `D`, its origin excepted (`Trap`); for the sign `−`, the same for the past half-leaves. In the proof `K` is a level of the gauge of `p`.
  `Trap.exists_cross`, `Trap.unique`, `Trap.eventually_cross`: an extended leaf that ends at `z` and begins elsewhere crosses `K`, at one point only, and the crossing point is continuous; `Trap.product`: the product `U ≃ₜ Circle × ℝ`, under the hypotheses written there. `product_of_isolated`, `annulus_of_isolated`: under (H),
  if one end of `T`, of either sign, is isolated, `T° ≃ₜ Circle × ℝ`, the extended `ε`-leaves being the lines `{θ} × ℝ`.
* **(C) Two isolated ends**, `x` past and `y` future, under (H). `two_isolated`: `T° ∪ {x, y} = closure T°` is open and is a sphere. `shapes_two_isolated`: if moreover `M` is connected, `M` is a sphere, `T ∪ {x, y} = M`, and `T` is an open annulus if `x` and `y` are both extreme, an open
  disc if exactly one is, and `M` if none is.
* **(D) The shapes.** `HasShape A T`: an open annulus without BTZ-like point; or an open disc with exactly one; or closed, homeomorphic to the sphere, with exactly two, one past and one future. `shape_of_btz`: under (H), if `T` has a BTZ-like point, the second or
  the third. `dsShape`: under (H), `HasShape A T`, if moreover, **in the case where no end of `T` is isolated**, no photon has degree `≥ 4` and the components of the non-isolated photons in `frontier T` are circles.
  `shape_of_adjacent`: under (H), if no photon has degree `≥ 4` and one component `Z` that meets `closure T` is a circle, the first or the second; nothing is asked of the other components.
* **(E) (I1).** `dsShapes_of_circles`, `dsShapes`: `M` compact and connected, no photon of degree `≥ 4`, (H) for every de Sitter region with an `ε` that may depend on it, and the components of the non-isolated photons circles, resp. the cited
  `CompactOneManifoldInput` (DEC-295); then `GX.ThierryAssembly.DSShapes A`, the form that `GX.ThierryAssembly.thierry_of_inputs` asks, and `GX.ThierryAssembly.DSShapesPrinted A`, that of l.2036–2038.
  `dsShapes_of_positive`: the same for `Σ` closed, connected, causal, positive in the convention of record, every singular point in `dS²(Σ)` BTZ-like or in `S₂`, the points of `S₂` of non-trivial holonomy, given the cited input; the condition on
  closed extended leaves is then a theorem (`GX.TachyonCycle.hyps_of_positive`). `thierry_of_hyphyp`: an implication, for `M` compact and connected, no photon of degree `≥ 4`, under `GX.LeafEndsGeneral.Hyps A`, with `bbsprop:hyphyp` on `A` and the cited input as hypotheses.
* **(F) Instances**, all the hypotheses together. `instance_hsPt`: `HS²` with a point of `dS²` declared singular, the annulus. `instance_dsDouble`: the double of every de Sitter triangle with time-like sides, the kite included, the sphere; it has also all the hypotheses of
  `dsShapes_of_positive` but the cited input. `instance_btz`: the suspensions of the BTZ-like circles, the disc, without point of `S₂`. `instance_extreme`: those of the extreme BTZ-like circles, an annulus with an extreme end, without singular point.

**The cited input.** `CompactOneManifoldInput` is not used in (A), (B), (C) nor in `shape_of_btz`, so for none of the regions with an isolated end: two BTZ-like ends, one BTZ-like and one extreme, two extreme, or one isolated end and one on a component of the non-isolated photons. It serves only for the
regions neither end of which is isolated.

## Proof

(1) Let `z` be an isolated end of sign `+` and `y = [cos t p + sin t w]`. With `P = Q(p) ≥ 0` and `D = B(p, w)² − P Q(w)`, the gauge `g = B(ŷ, p)` has `g² = P + sin² t · D / Q(cos t p + sin t w)`; it is `> √P` near `z`, so `D > 0`, and `g` increases with `t` (`gauge_lt`), at a BTZ-like and at an
extreme point alike. So, for `c` close to `√P`, `{g = c}` is the graph of a continuous function on the link (`exists_level`), a circle. (2) `g` decreases to the future near `z` (`GX.RegionShapes.apex_sign`), so a future half-leaf from `{g ≤ c}` enters `{g < c}` and stays there
(`forward_of_down`); it never meets `S₂` again. The gauge is used only close to `z`, before any tachyon: `S₂` is finite. (3) The segment of an extended leaf from a point near its past end to a point near `z` is connected
(`GX.ExtLeafProduct.Ordered.seg_closed`), so it meets `K`; twice is impossible by (2). (4) Continuity at a leaf through `k ∈ K`: take on it a point just before `k`, outside `closure D`, and one just after, in `D`. The leaves near it pass near both, and
their segments between the two are near `k` by « no return » (`Ordered.noReturn`), so they cross `K` near `k`. (5) The crossing point is a continuous label that separates the leaves: `product_of_label`, by the boxes of `Rect.exists_lineBox`. (6) An isolated end of sign `−` is one of
sign `+` for the antipodal structure. (7) The ends are filled by `GX.AnnulusFill`: `T°` contains a punctured neighbourhood of each isolated end (`IsIsolatedEnd.near`).

## Hypothesis checklist

| roadmap (T-bbs-ds-shapes-tachyon) / BBS | here |
|---|---|
| `A` a singular HS-surface on a compact `M`, `T ∈ A.dsRegions` | ✓ carried |
| `M` connected | ⚠ weakened: only in `shapes_two_isolated` and in (E), for `T = M`; without it the third shape is « closed, homeomorphic to the sphere » |
| no photon of degree `≥ 4` (l.1116) | ⚠ weakened: in `dsShape` only if no end of `T` is isolated |
| no closed causal curve contained in `T` (l.2044) | ✓ carried |
| no closed extended `ε`-leaf in `T` for `ε = 1` | ✓ carried, for one `ε`, `1` or `−1`; **not printed**; a theorem for `dsShapes_of_positive` |
| every point of `T ∩ 𝒮` BTZ-like or in `S₂` | ✓ carried; it is not a clause of l.2022–2039; a theorem for a causal `Σ` (`GX.MisnerNear.sing_of_isCausal`, in `GX.BBS.HSMisnerNear`, not used here) |
| `CompactOneManifoldInput` | ⚠ weakened: in `dsShape`, circles as a hypothesis, only if no end of `T` is isolated; the input in `dsShapes`, `dsShapes_of_positive`, `thierry_of_hyphyp` |
| an open annulus without BTZ-like point, or an open disc with exactly one, or `T = M` with exactly two (then `M ≃ₜ S²`) | ✓ `HasShape`, `dsShapes_of_circles`; the signs of the two points are added |
| positive (l.2022–2024) | ⚠ weakened: only in `dsShapes_of_positive`, in the convention of record |
| the two instances | ✓ `instance_hsPt`, `instance_dsDouble` |

## SCOPE (disclosed)

* **(a) Not `bbscor:de_sitter_region_homeomorphic`.** What separates `dsShapes_of_positive` from it: `CompactOneManifoldInput` is a hypothesis, proved in `GX.CompactOneManifold.compactOneManifoldInput`; « positive » is
  `IsPositiveGlue` (the author, OQ-179, DEC-388), and it is used only to exclude the closed extended leaves (whether the « CCC » of the text includes them is OQ-193, closed without an answer (DEC-388 (g)): if it does, `dsShapes` needs no positivity). The points of `S₂` are of non-trivial
  holonomy, which is the statement of record by DEC-323 (b). The clause « every singular point in `dS²(Σ)` is BTZ-like or in `S₂` » is a hypothesis here; for a causal `Σ` it is `GX.MisnerNear.sing_of_isCausal`.
* **(b) The index formula** (l.2031) is not used and not proved.
* **(c) Closed extended leaves.** For one `ε` only. Without positivity of record it is a hypothesis: `dsShape` says nothing of a region with a closed extended leaf for both `ε`.
* **(d) Regions with one isolated end** and the other on a component `Z` of the non-isolated photons: that `T` is a disc or an annulus is proved, not that `Z` is a circle.
* **(e) Instances.** None has two extreme ends, nor one BTZ-like and one extreme: these clauses of `shapes_two_isolated` have no compiled instance; its hypotheses hold together on `instance_dsDouble`. No instance of the disc has a point of `S₂`. For the suspension of a space-like circle of
  degree `2` the hypotheses (H) hold (`GX.ExtLeafProduct.instance_spacelike`), but that the components of its photons are circles is not proved in this file; it follows from `GX.CompactOneManifold.nonisolatedComponents_circle`. `CompactOneManifoldInput` is proved in `GX.CompactOneManifold.compactOneManifoldInput`.
* **(f) `S₂`** contains the regular points declared singular, as in `instance_hsPt`, which is outside the statement of record (DEC-323).
* **(g) `Ψ`** in `product_of_isolated` depends on `ε` and is not unique; its circle is a level of the gauge at the isolated end, not a set of ends.
* **(h) `thierry_of_hyphyp`** does not prove `bbsthm:thierry`: it assumes `bbsprop:hyphyp` on the surface, `GX.ThierryAssembly.HyphypHolds A`, which is a theorem if the surface is closed, connected, causal, `IsPositiveGlue`, and every point of `S₂` has a link of non-trivial holonomy (`GX.HyphypTachyon.hyphypHolds`).
* **(i) Names.** `Hypotheses`, `dsShape`, `dsShapes`, `region_hyps`, `thierry_of_hyphyp`, `instance_btz` exist also in `GX.RegionShapes`: qualify them in a file that opens both namespaces.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSExtLeafProduct`, `GX.BBS.HSRegionShapes`, `GX.BBS.HSTachyonCycle` and `GX.BBS.HSAnnulusFill`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSink GX.SingularHSStructure
  GX.LeafExtended GX.LeafSinkLight GX.LeafEndsGeneral GX.ExtLeafProduct GX.RegionShapes

namespace GX.RegionShapesTachyon

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The level of a function on `L × ]0, t₀[` that increases in `t` -/

/-- **The level**: `L` compact, `F l t` continuous on `L × ]0, t₀[`, strictly increasing in `t`, `> r`, and tending to `r` with
`t`, uniformly in `l`. Then for some `t₁`, as small as wished, and some `c > r`, `{F = c, t ≤ t₁}` is the graph of a continuous
`τ : L → ]0, t₁[`. -/
theorem exists_level {L : Type*} [TopologicalSpace L] [CompactSpace L] [Nonempty L] {F : L → ℝ → ℝ} {t₀ r : ℝ}
    (h0 : 0 < t₀) (hr : ∀ l t, 0 < t → t < t₀ → r < F l t)
    (hm : ∀ l t t', 0 < t → t < t' → t' < t₀ → F l t < F l t')
    (hF : ∀ l t, 0 < t → t < t₀ → ContinuousAt (fun q : L × ℝ => F q.1 q.2) (l, t))
    (hs : ∀ c > r, ∃ δ > 0, ∀ l t, 0 < t → t < δ → F l t < c) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ t₁ c : ℝ, 0 < t₁ ∧ t₁ < t₀ ∧ t₁ < δ₀ ∧ r < c ∧ ∃ τ : L → ℝ, Continuous τ ∧ ∀ l, 0 < τ l ∧ τ l < t₁ ∧
      ∀ t, 0 < t → t ≤ t₁ → (F l t < c ↔ t < τ l) ∧ (F l t = c ↔ t = τ l) := by
  obtain ⟨t₁, h1, h1'⟩ := exists_between (lt_min h0 hδ)
  have ht1 := h1'.trans_le (min_le_left _ _)
  have hc1 : Continuous fun l => F l t₁ := continuous_iff_continuousAt.2 fun l =>
    ContinuousAt.comp (f := fun l => (l, t₁)) (hF l t₁ h1 ht1) (by fun_prop)
  obtain ⟨l₀, -, hl₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := L)) hc1.continuousOn
  obtain ⟨c, hc, hc'⟩ := exists_between (hr l₀ t₁ h1 ht1)
  have hct : ∀ l, c < F l t₁ := fun l => hc'.trans_le (hl₀ (mem_univ l))
  obtain ⟨δ, hδ0, hδF⟩ := hs c hc
  have key : ∀ l, ∃ t, 0 < t ∧ t < t₁ ∧ F l t = c := fun l => by
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hδ0 h1)
    have hat := ha'.trans_le (min_le_right _ _)
    have hcl : ContinuousOn (F l) (Icc a t₁) := fun t ht => ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := fun q : L × ℝ => F q.1 q.2) (f := fun t => (l, t))
        (hF l t (ha.trans_le ht.1) (ht.2.trans_lt ht1)) (by fun_prop))
    obtain ⟨t, ht, h⟩ := intermediate_value_Ioo hat.le hcl ⟨hδF l a ha (ha'.trans_le (min_le_left _ _)), hct l⟩
    exact ⟨t, ha.trans ht.1, ht.2, h⟩
  choose τ hτ0 hτ1 hτ using key
  have hlt : ∀ l t, 0 < t → t ≤ t₁ → (F l t < c ↔ t < τ l) ∧ (c < F l t ↔ τ l < t) := fun l t ht ht' => by
    have a1 := fun h => hm l t (τ l) ht h ((hτ1 l).trans ht1)
    have a2 := fun h => hm l (τ l) t (hτ0 l) h (ht'.trans_lt ht1)
    rw [hτ l] at a1 a2
    refine ⟨⟨fun h => ?_, a1⟩, ⟨fun h => ?_, a2⟩⟩
    · by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h' | h'
      · rw [← h', hτ l] at h; exact lt_irrefl _ h
      · exact lt_asymm h (a2 h')
    · by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h' | h'
      · rw [h', hτ l] at h; exact lt_irrefl _ h
      · exact lt_asymm h (a1 h')
  refine ⟨t₁, c, h1, ht1, h1'.trans_le (min_le_right _ _), hc, τ, ?_, fun l => ⟨hτ0 l, hτ1 l, fun t ht ht' =>
    ⟨(hlt l t ht ht').1, fun h => ?_, fun h => h ▸ hτ l⟩⟩⟩
  · refine continuous_iff_continuousAt.2 fun l => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · obtain ⟨b, hb, hb'⟩ := exists_between (max_lt ha (hτ0 l))
      have hb0 := (le_max_right _ _).trans_lt hb
      have hb1 := (hb'.trans (hτ1 l)).le
      have hcb : ContinuousAt (fun l => F l b) l := ContinuousAt.comp (g := fun q : L × ℝ => F q.1 q.2)
        (f := fun l => (l, b)) (hF l b hb0 (hb1.trans_lt ht1)) (by fun_prop)
      filter_upwards [hcb.eventually (gt_mem_nhds (((hlt l b hb0 hb1).1).2 hb'))] with l' hl'
      exact ((le_max_left _ _).trans_lt hb).trans (((hlt l' b hb0 hb1).1).1 hl')
    · obtain ⟨b, hb, hb'⟩ := exists_between (lt_min ha (hτ1 l))
      have hb0 := (hτ0 l).trans hb
      have hb1 := (hb'.trans_le (min_le_right _ _)).le
      have hcb : ContinuousAt (fun l => F l b) l := ContinuousAt.comp (g := fun q : L × ℝ => F q.1 q.2)
        (f := fun l => (l, b)) (hF l b hb0 (hb1.trans_lt ht1)) (by fun_prop)
      filter_upwards [hcb.eventually (lt_mem_nhds (((hlt l b hb0 hb1).2).2 hb))] with l' hl'
      exact (((hlt l' b hb0 hb1).2).1 hl').trans (hb'.trans_le (min_le_left _ _))
  · obtain ⟨a1, a2⟩ := hlt l t ht ht'
    exact le_antisymm (not_lt.1 fun h' => absurd (a2.2 h') (by rw [h]; exact lt_irrefl _))
      (not_lt.1 fun h' => absurd (a1.2 h') (by rw [h]; exact lt_irrefl _))

/-! ## 2. The gauge at an isolated end increases with the height -/

section Band

/-- **The gauge of `p` increases along the half projective lines from `p`**, where it is `> √Q(p)`, `Q(p) ≥ 0`. -/
theorem gauge_lt {p : HS 2} {w : 𝕄} (hw : tpMk p w ≠ 0) (hP : 0 ≤ Causal.Flat.minkQ (p : 𝕄)) {t t' : ℝ} (h0 : 0 < t)
    (htt : t < t') (hπ : t' < Real.pi) (hd : arcPt p w t ∈ HS.piece 2 .deSitter)
    (hd' : arcPt p w t' ∈ HS.piece 2 .deSitter)
    (hg : Real.sqrt (Causal.Flat.minkQ (p : 𝕄)) < gz (p : 𝕄) (arcPt p w t))
    (hg' : 0 < gz (p : 𝕄) (arcPt p w t')) :
    gz (p : 𝕄) (arcPt p w t) < gz (p : 𝕄) (arcPt p w t') := by
  set P := Causal.Flat.minkQ (p : 𝕄) with hPdef
  set a := Causal.Flat.minkB (p : 𝕄) w with ha
  set q := Causal.Flat.minkQ w with hq
  have key : ∀ u, arcPt p w u ∈ HS.piece 2 .deSitter →
      0 < Causal.Flat.minkQ (arcVec p w u) ∧
      Causal.Flat.minkQ (arcVec p w u) = Real.cos u ^ 2 * P + 2 * Real.sin u * Real.cos u * a + Real.sin u ^ 2 * q ∧
      gz (p : 𝕄) (arcPt p w u) ^ 2 * Causal.Flat.minkQ (arcVec p w u) = (Real.cos u * P + Real.sin u * a) ^ 2 ∧
      (0 < gz (p : 𝕄) (arcPt p w u) → 0 < Real.cos u * P + Real.sin u * a) := by
    intro u hu
    set V := arcVec p w u with hV
    have hV0 : V ≠ 0 := arcVec_ne_zero p hw u
    have hn : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV0)
    have hc : ((arcPt p w u : HS 2) : 𝕄) = ‖V‖⁻¹ • V := coe_rayNormalize p hV0
    have hQV : 0 < Causal.Flat.minkQ V := by
      have h1 : 0 < Causal.Flat.minkQ ((arcPt p w u : HS 2) : 𝕄) := hu
      rw [hc, Causal.Flat.minkQ_smul] at h1
      exact pos_of_mul_pos_right h1 (sq_nonneg _)
    have hB : Causal.Flat.minkB V (p : 𝕄) = Real.cos u * P + Real.sin u * a := by
      rw [hV, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkB_comm w]
    have hg : gz (p : 𝕄) (arcPt p w u) =
        (Real.sqrt (Causal.Flat.minkQ V))⁻¹ * (Real.cos u * P + Real.sin u * a) := by
      rw [gz, dsHat_of_coe_eq hn hc, Causal.Flat.minkB_smul_left, hB]
    refine ⟨hQV, ?_, ?_, fun h => ?_⟩
    · rw [hV, arcVec, Causal.Flat.minkQ_eq_minkB]
      simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
        Causal.Flat.minkB_smul_right]
      rw [Causal.Flat.minkB_comm w (p : 𝕄), ← Causal.Flat.minkQ_eq_minkB, ← Causal.Flat.minkQ_eq_minkB]
      ring
    · rw [hg, mul_pow, inv_pow, Real.sq_sqrt hQV.le]
      field_simp
    · rw [hg] at h
      exact (mul_pos_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 hQV))).1 h
  have hg0 : 0 < gz (p : 𝕄) (arcPt p w t) := (Real.sqrt_nonneg _).trans_lt hg
  obtain ⟨k1, k2, k3, k4⟩ := key t hd
  obtain ⟨l1, l2, l3, l4⟩ := key t' hd'
  replace k4 := k4 hg0
  replace l4 := l4 hg'
  set G := gz (p : 𝕄) (arcPt p w t)
  set G' := gz (p : 𝕄) (arcPt p w t')
  set Q := Causal.Flat.minkQ (arcVec p w t)
  set Q' := Causal.Flat.minkQ (arcVec p w t')
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 (htt.trans hπ)
  have hs' : 0 < Real.sin t' := Real.sin_pos_of_pos_of_lt_pi (h0.trans htt) hπ
  have hdiff : 0 < Real.sin t' * Real.cos t - Real.cos t' * Real.sin t := by
    rw [← Real.sin_sub]; exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 htt) (by linarith)
  have hGP : P < G ^ 2 := by
    have := pow_lt_pow_left₀ hg (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt hP] at this
  have hD : 0 < a ^ 2 - P * q := by
    have h1 : 0 < (G ^ 2 - P) * Q := mul_pos (sub_pos.2 hGP) k1
    have h2 : (G ^ 2 - P) * Q = Real.sin t ^ 2 * (a ^ 2 - P * q) := by rw [sub_mul, k3, k2]; ring
    rw [h2] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  have h1 : (G' ^ 2 - G ^ 2) * (Q * Q') = (a ^ 2 - P * q) *
      ((Real.sin t' * Real.cos t - Real.cos t' * Real.sin t) *
        (Real.sin t' * (Real.cos t * P + Real.sin t * a) + Real.sin t * (Real.cos t' * P + Real.sin t' * a))) := by
    have : (G' ^ 2 - G ^ 2) * (Q * Q') = (G' ^ 2 * Q') * Q - (G ^ 2 * Q) * Q' := by ring
    rw [this, k3, l3, k2, l2]; ring
  have h2 : 0 < (G' ^ 2 - G ^ 2) * (Q * Q') := by rw [h1]; positivity
  have h3 := pos_of_mul_pos_left h2 (mul_pos k1 l1).le
  exact lt_of_pow_lt_pow_left₀ 2 hg'.le (sub_pos.1 h3)

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {ε : ℝ}

/-- **The band of an isolated end**, uniform for the BTZ-like and the extreme types: near `p̄` the points are in `dS²` and the gauge
of `p` is `> √Q(p)`; it tends to `√Q(p)` with the height. -/
theorem band (Δ : C.DevData) {b : Bool} (hC : IsolatedType C b) : 0 ≤ Causal.Flat.minkQ (C.pt : 𝕄) ∧
    (∃ t₀ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → x ∈ Δ.suspStructure.regDeSitter ∧
      Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) < LeafSinkExtreme.photonGauge Δ x) ∧
    ∀ c > Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)), ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ →
      LeafSinkExtreme.photonGauge Δ x < c := by
  rcases hC with hC | hC
  · have hp : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := (GammaLinkCircle.btz_data (by
      cases b
      · exact Or.inl hC
      · exact Or.inr hC)).1
    obtain ⟨t₀, hb⟩ : ∃ t₀, Δ.IsGaugeBand (sgn b) t₀ := by
      cases b
      · exact Δ.exists_isGaugeBand_btzPast hC
      · exact Δ.exists_isGaugeBand_btzFuture hC
    have hsq := Real.sqrt_pos.2 hp
    have key : ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ →
        LeafSinkExtreme.photonGauge Δ x = Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) * Δ.btzGauge x := fun x h0 h1 => by
      obtain ⟨e, he, hx, -⟩ := hb.regDeSitter x h0 h1
      rw [Δ.btzGauge_eq_of_mem he hx, LeafSinkExtreme.photonGauge_eq_of_mem Δ he hx, dsGauge]
      show _ = _ * Causal.Flat.minkB _ ((Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)))⁻¹ • (C.pt : 𝕄))
      rw [Causal.Flat.minkB_smul_right, mul_inv_cancel_left₀ hsq.ne']
      rfl
    refine ⟨hp.le, ⟨t₀, hb.pos, fun x h0 h1 => ⟨hb.regDeSitter x h0 h1, ?_⟩⟩, fun c hc => ?_⟩
    · rw [key x h0 h1]
      exact lt_mul_of_one_lt_right hsq (hb.one_lt x h0 h1)
    · obtain ⟨δ, hδ, h⟩ := hb.lt_one_add (c / Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) - 1)
        (sub_pos.2 ((one_lt_div hsq).2 hc))
      refine ⟨min δ t₀, lt_min hδ hb.pos, fun x h0 h1 => ?_⟩
      have h2 := h x h0 (h1.trans_le (min_le_left _ _))
      rw [add_sub_cancel, lt_div_iff₀ hsq] at h2
      rw [key x h0 (h1.trans_le (min_le_right _ _)), mul_comm]; exact h2
  · have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
    obtain ⟨h1, ⟨t₀, ht₀, h2⟩, -, h4⟩ := LeafSinkExtreme.photonGauge_apex Δ hC
    rw [hp, Real.sqrt_zero]
    exact ⟨le_rfl, ⟨t₀, ht₀, fun x h0 h1' => ⟨h2 x h0 h1', h1 x (h2 x h0 h1')⟩⟩, h4⟩

/-- `[l, t]`, for `l ∈ L` and `t` real. -/
def pt (l : L) (t : ℝ) : BiSusp L := BiSusp.mk l (projIcc 0 Real.pi Real.pi_pos.le t)

theorem ht_pt (l : L) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) : BiSusp.ht (pt l t) = t := by
  rw [pt, BiSusp.ht_mk, coe_proj h0 hπ]

theorem continuous_pt : Continuous fun q : L × ℝ => pt q.1 q.2 :=
  BiSusp.continuous_mk'.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))

theorem exists_eq_pt {x : BiSusp L} (h0 : 0 < BiSusp.ht x) : ∃ l, x = pt l (BiSusp.ht x) := by
  obtain ⟨l, t, rfl⟩ := BiSusp.mk_surjective x
  exact ⟨l, by rw [pt, BiSusp.ht_mk, projIcc_val]⟩

theorem pt_injective {l l' : L} {t t' : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) (h : pt l t = pt l' t') : l = l' := by
  rcases BiSusp.mk_eq_mk.1 h with h | ⟨h, -⟩ | ⟨h, -⟩
  · exact h.1
  · rw [coe_proj h0 hπ] at h; exact absurd h h0.ne'
  · rw [coe_proj h0 hπ] at h; exact absurd h hπ.ne

/-- **The level of the gauge in `𝔢(L)`.** -/
theorem exists_level_susp (Δ : C.DevData) {b : Bool} (hC : IsolatedType C b) {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ t₁ c : ℝ, 0 < t₁ ∧ t₁ < Real.pi ∧ t₁ < δ₀ ∧ ∃ τ : L → ℝ, Continuous τ ∧ (∀ l, 0 < τ l ∧ τ l < t₁ ∧
      ∀ t, 0 < t → t ≤ t₁ → (LeafSinkExtreme.photonGauge Δ (pt l t) < c ↔ t < τ l) ∧
        (LeafSinkExtreme.photonGauge Δ (pt l t) = c ↔ t = τ l)) ∧
      ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ → LeafSinkExtreme.photonGauge Δ x < c := by
  haveI := C.nonempty
  haveI : CompactSpace L := C.isCircle.some.symm.compactSpace
  obtain ⟨hP, ⟨t₀, ht₀, h1⟩, h2⟩ := band Δ hC
  have hπ := Real.pi_pos
  have hht : ∀ (l : L) t, 0 < t → t < min t₀ Real.pi → BiSusp.ht (pt l t) = t := fun l t h h' =>
    ht_pt l h (h'.trans_le (min_le_right _ _))
  have h1' : ∀ (l : L) t, 0 < t → t < min t₀ Real.pi → pt l t ∈ Δ.suspStructure.regDeSitter ∧
      Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)) < LeafSinkExtreme.photonGauge Δ (pt l t) := fun l t h h' =>
    h1 _ (by rw [hht l t h h']; exact h) (by rw [hht l t h h']; exact h'.trans_le (min_le_left _ _))
  obtain ⟨t₁, c, a1, a2, a3, a4, τ, a5, a6⟩ := exists_level (L := L) (r := Real.sqrt (Causal.Flat.minkQ (C.pt : 𝕄)))
    (F := fun l t => LeafSinkExtreme.photonGauge Δ (pt l t)) (lt_min ht₀ hπ) (fun l t h h' => (h1' l t h h').2)
    (fun l t t' h h' h'' => by
      obtain ⟨s, rfl⟩ := Δ.periodic.surjective l
      have e : ∀ u, 0 < u → u < min t₀ Real.pi → LeafSinkExtreme.photonGauge Δ (pt (Δ.E s) u) =
          gz (C.pt : 𝕄) (arcPt C.pt (Δ.vlift s) u) ∧ arcPt C.pt (Δ.vlift s) u ∈ HS.piece 2 .deSitter := fun u h0 h1 => by
        have ec := coe_proj h0 (h1.trans_le (min_le_right _ _))
        have := (LeafSinkExtreme.mk_mem_regDeSitter_iff Δ s (by rw [ec]; exact h0)
          (by rw [ec]; exact h1.trans_le (min_le_right _ _))).1 (h1' _ u h0 h1).1
        rw [ec] at this
        refine ⟨?_, this⟩
        rw [pt, LeafSinkExtreme.photonGauge_mk Δ s (by rw [ec]; exact h0)
          (by rw [ec]; exact h1.trans_le (min_le_right _ _)), ec]
        rfl
      have k := h1' (Δ.E s) t h (h'.trans h'')
      have k' := h1' (Δ.E s) t' (h.trans h') h''
      rw [(e t h (h'.trans h'')).1] at k
      rw [(e t' (h.trans h') h'').1] at k'
      show LeafSinkExtreme.photonGauge Δ (pt (Δ.E s) t) < LeafSinkExtreme.photonGauge Δ (pt (Δ.E s) t')
      rw [(e t h (h'.trans h'')).1, (e t' (h.trans h') h'').1]
      exact gauge_lt (Δ.tpMk_vlift_ne s) hP h h' (h''.trans_le (min_le_right _ _)) (e t h (h'.trans h'')).2
        (e t' (h.trans h') h'').2 k.2 ((Real.sqrt_nonneg _).trans_lt k'.2))
    (fun l t h h' => by
      obtain ⟨e, he, hx, hd⟩ := (h1' l t h h').1
      have : ContinuousAt (LeafSinkExtreme.photonGauge Δ) (pt l t) := by
        refine ContinuousAt.congr (f := fun x => gz (C.pt : 𝕄) (e x)) ?_ ?_
        · have h2 : ContinuousAt (gz (C.pt : 𝕄)) (e (pt l t)) := by
            have : Continuous fun v : 𝕄 => Causal.Flat.minkB v (C.pt : 𝕄) := by
              simp only [minkB_coords]; fun_prop
            exact this.continuousAt.comp (continuousAt_dsHat hd)
          exact h2.comp (e.continuousAt hx)
        · filter_upwards [e.open_source.mem_nhds hx] with y hy
          exact (LeafSinkExtreme.photonGauge_eq_of_mem Δ he hy).symm
      exact ContinuousAt.comp (x := (l, t)) (g := LeafSinkExtreme.photonGauge Δ) (f := fun q : L × ℝ => pt q.1 q.2) this
        continuous_pt.continuousAt)
    (fun c hc => by
      obtain ⟨δ, hδ, h⟩ := h2 c hc
      refine ⟨min δ Real.pi, lt_min hδ hπ, fun l t h0 h1 => h _ ?_ ?_⟩ <;>
        rw [ht_pt l h0 (h1.trans_le (min_le_right _ _))]
      exacts [h0, h1.trans_le (min_le_left _ _)]) hδ
  exact ⟨t₁, c, a1, a2.trans_le (min_le_right _ _), a3, τ, a5, a6, h2 c a4⟩

end Band

/-! ## 3. The level around an isolated end, in `Σ` -/

section Level

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U : Set M} {ε : ℝ} {x y z a w p q : M}

/-- **A trap at `z`**: `D` is an open set of regular de Sitter points that contains a punctured neighbourhood of `z`, `K` is a circle of regular
de Sitter points disjoint from `D`, `D ∪ K ∪ {z}` contains the closure of `D`, and a future `ε`-half-leaf from a point of `D ∪ K` is in `D`, its origin excepted. -/
structure Trap (A : SingularHSStructure M) (ε : ℝ) (z : M) (D K : Set M) : Prop where
  isOpen : IsOpen D
  reg : D ∪ K ⊆ A.regDeSitter
  disj : Disjoint D K
  closure_sub : closure D ⊆ insert z (D ∪ K)
  closed : IsClosed (insert z (D ∪ K))
  near : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ D
  circle : Nonempty (K ≃ₜ Circle)
  forward : ∀ a ∈ D ∪ K, ∀ w, A.IsoFutLeafRel ε a w → w = a ∨ w ∈ D

/-- `Down` for the antipodal structure: a gauge that is positive and increases to the future. -/
theorem down_antipodal {f : M → ℝ} {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    (hy : y ∈ e.source) (hd : e y ∈ HS.piece 2 .deSitter) {v : 𝕄} (h : f =ᶠ[𝓝 y] fun u => gz v (e u))
    (h0 : 0 < gz v (e y)) (h1 : 0 < Causal.Flat.minkB (isoDir ε ((e y : HS 2) : 𝕄)) v) :
    Down (antipodal A) (-ε) f y := by
  have hgz : ∀ σ : HS 2, gz (-v) (-σ) = gz v σ := fun σ => by
    have : dsHat (-σ) = -dsHat σ := by
      rw [dsHat, dsHat, coe_neg_sphere, smul_neg]
      congr 4
      rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkQ_eq_minkB]
      simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
    rw [gz, gz, this]
    simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
  have hdir : isoDir (-ε) (((-(e y) : HS 2) : 𝕄)) = isoDir ε ((e y : HS 2) : 𝕄) := by
    unfold isoDir
    rw [coe_neg_sphere, Prod.snd_neg, norm_neg, smul_neg, neg_neg]
    have := nullDir_neg (-ε) (‖((e y : HS 2) : 𝕄).2‖⁻¹ • ((e y : HS 2) : 𝕄))
    rwa [neg_neg] at this
  refine ⟨_, ⟨e, he, rfl⟩, by simpa using hy, neg_mem_deSitter_iff'.2 hd, -v, ?_, ?_, ?_⟩
  · filter_upwards [h] with u hu
    rw [hu]; exact (hgz _).symm
  · show 0 < gz (-v) (-(e y)); rw [hgz]; exact h0
  · show Causal.Flat.minkB (isoDir (-ε) ((-(e y) : HS 2) : 𝕄)) (-v) < 0
    rw [hdir]
    have : Causal.Flat.minkB (isoDir ε ((e y : HS 2) : 𝕄)) (-v) = -Causal.Flat.minkB (isoDir ε ((e y : HS 2) : 𝕄)) v := by
      simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
    rw [this]; linarith

/-- **The gauge near an isolated end of sign `b`**, read in `Σ`: at a point of small positive height it is locally a gauge, positive, decreasing to
the future for `b = true` and increasing for `b = false`. -/
theorem gauge_near {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool} (hC : IsolatedType C b)
    (hε : ε ^ 2 = 1) {φ : OpenPartialHomeomorph M (BiSusp L)} (hφ : A.IsIso Δ.suspStructure φ) :
    ∃ t₀ > 0, ∀ u ∈ φ.source, 0 < BiSusp.ht (φ u) → BiSusp.ht (φ u) < t₀ → u ∈ A.regDeSitter ∧
      cond b (Down A ε (fun u => LeafSinkExtreme.photonGauge Δ (φ u)) u)
        (Down (antipodal A) (-ε) (fun u => LeafSinkExtreme.photonGauge Δ (φ u)) u) := by
  obtain ⟨t₀, ht₀, h⟩ := apex_sign Δ hC
  refine ⟨min t₀ Real.pi, lt_min ht₀ Real.pi_pos, fun u hu hu0 hut => ?_⟩
  have hφu : φ u ∉ Δ.suspStructure.sing := BiSusp.notMem_poles_iff.2 ⟨hu0, hut.trans_le (min_le_right _ _)⟩
  have hus : u ∉ A.sing := fun h' => hφu ((hφ.1 u hu).2 h')
  obtain ⟨e, he, hue⟩ := A.exists_chart hus
  obtain ⟨e', he', hue'⟩ := Δ.suspStructure.exists_chart hφu
  obtain ⟨g, hg⟩ := hφ.2 u hu hus e he hue e' he' hue'
  obtain ⟨h1, h2, h3⟩ := h (φ u) hu0 (hut.trans_le (min_le_left _ _)) e' he' hue'
  have hgu := hg.self_of_nhds
  have hed : e u ∈ HS.piece 2 .deSitter := by rw [hgu] at h1; exact (HS.smul_mem_piece_iff g).1 h1
  refine ⟨⟨e, he, hue, hed⟩, ?_⟩
  set v : 𝕄 := (g : 𝕄 ≃ₗ[ℝ] 𝕄).symm (C.pt : 𝕄) with hv
  have hgv : (g : 𝕄 ≃ₗ[ℝ] 𝕄) v = (C.pt : 𝕄) := LinearEquiv.apply_symm_apply _ _
  have k1 : (fun u => LeafSinkExtreme.photonGauge Δ (φ u)) =ᶠ[𝓝 u] fun u => gz v (e u) := by
    filter_upwards [hg, (φ.continuousAt hu).eventually (e'.open_source.mem_nhds hue'),
      (e.continuousAt hue).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hed)] with y h4 h5 h6
    show LeafSinkExtreme.photonGauge Δ (φ y) = _
    rw [LeafSinkExtreme.photonGauge_eq_of_mem Δ he' h5, h4, ← gz_smul g h6, hgv]
    rfl
  have k2 : 0 < gz v (e u) := by rwa [← gz_smul g hed, hgv, ← hgu]
  obtain ⟨c, hc, h4⟩ := slope_smul hε hed g v
  have h5 := h3 ε hε
  rw [hgv, ← hgu] at h4
  cases b
  · refine down_antipodal he hue hed k1 k2 ?_
    rw [sgn, cond_false, one_mul] at h5
    rw [h4]; exact mul_pos hc h5
  · refine ⟨e, he, hue, hed, v, k1, k2, ?_⟩
    rw [sgn, cond_true] at h5
    rw [h4]; exact mul_neg_of_pos_of_neg hc (by linarith)

/-- **A sublevel is a trap.** On the open set `W`, `D = {h < c}` and `K = {h = c}`, `h` being locally a gauge, positive and decreasing to the
future at the points of `D ∪ K`; `D ∪ K ∪ {z}` is closed, `z` not regular. Then a future half-leaf from `D ∪ K` is in `D`, its origin excepted. -/
theorem forward_of_down (hε : ε ^ 2 = 1) {h : M → ℝ} {c : ℝ} {D K W : Set M} (hW : IsOpen W) (hDW : D ∪ K ⊆ W)
    (hD : ∀ u ∈ W, u ∈ D ↔ h u < c) (hK : ∀ u ∈ W, u ∈ K ↔ h u = c) (hcl : IsClosed (insert z (D ∪ K)))
    (hz : z ∉ A.regDeSitter) (hdown : ∀ u ∈ D ∪ K, Down A ε h u) :
    ∀ a ∈ D ∪ K, ∀ w, A.IsoFutLeafRel ε a w → w = a ∨ w ∈ D := by
  have arc : ∀ a ∈ D ∪ K, ∀ w, A.IsoFutArc ε a w → w = a ∨ w ∈ D := by
    intro a ha w haw
    obtain ⟨e, he, hae, had, l, hl, hseg, rfl⟩ := read_from_start hε haw
    rcases hl.eq_or_lt with rfl | hl
    · left; rw [isoCurve_zero, e.left_inv hae]
    right
    set σ := e a with hσ
    set γ : ℝ → M := fun s => e.symm (isoCurve ε σ (s * l)) with hγ
    have hγc : ContinuousOn γ (Icc 0 1) := e.continuousOn_symm.comp
      ((continuous_isoCurve hε had).comp (by fun_prop)).continuousOn hseg
    have hγe : ∀ s ∈ Icc (0 : ℝ) 1, e (γ s) = isoCurve ε σ (s * l) := fun s hs => e.right_inv (hseg s hs)
    have hγs : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ e.source := fun s hs => e.map_target (hseg s hs)
    have hγr : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ A.regDeSitter := fun s hs =>
      ⟨e, he, hγs s hs, by rw [hγe s hs]; exact isoCurve_mem_deSitter hε had _⟩
    -- the gauge is strictly decreasing near each parameter whose point is in `D ∪ K`
    have hloc : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ D ∪ K → ∃ m < 0, ∀ᶠ r in 𝓝[Icc 0 1] s,
        γ r ∈ W ∧ h (γ r) = h (γ s) + (r - s) * m := by
      intro s hs hsD
      obtain ⟨v, h1, -, h3⟩ := (hdown _ hsD).chart hε he (hγs s hs)
      obtain ⟨k, hk, h5⟩ := exists_isoDir_isoCurve hε had (s * l)
      rw [hγe s hs] at h3
      have h6 : Causal.Flat.minkB (isoDir ε (σ : 𝕄)) v < 0 := by
        rw [h5, Causal.Flat.minkB_smul_left]; exact mul_neg_of_pos_of_neg hk h3
      have hq := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter had))
      refine ⟨(Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * (l * Causal.Flat.minkB (isoDir ε (σ : 𝕄)) v),
        mul_neg_of_pos_of_neg hq (mul_neg_of_pos_of_neg hl h6), ?_⟩
      filter_upwards [(hγc s hs).eventually h1, (hγc s hs).eventually (hW.mem_nhds (hDW hsD)), self_mem_nhdsWithin]
        with r h7 h8 hr
      refine ⟨h8, ?_⟩
      rw [h7, h1.self_of_nhds]
      show gz v (e (γ r)) = gz v (e (γ s)) + _
      rw [hγe r hr, hγe s hs, gz_isoCurve hε had, gz_isoCurve hε had]
      ring
    have h0 : γ 0 = a := by simp only [hγ, zero_mul, isoCurve_zero]; exact e.left_inv hae
    have hall : Icc (0 : ℝ) 1 ⊆ {s | γ s ∈ D ∪ K} := by
      refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (show γ 0 ∈ D ∪ K by rw [h0]; exact ha) fun s ⟨hs, hsI⟩ y hy => ?_
      · have : {s | γ s ∈ D ∪ K} ∩ Icc 0 1 = Icc 0 1 ∩ γ ⁻¹' insert z (D ∪ K) := by
          ext s
          constructor
          · exact fun ⟨h1, h2⟩ => ⟨h2, Or.inr h1⟩
          · rintro ⟨h2, h1 | h1⟩
            · exact absurd (h1 ▸ hγr s h2) hz
            · exact ⟨h1, h2⟩
        rw [this]
        exact hγc.preimage_isClosed_of_isClosed isClosed_Icc hcl
      · obtain ⟨m, hm, hev⟩ := hloc s ⟨hsI.1, hsI.2.le⟩ hs
        have h1 : Ioo s (min y 1) ⊆ Icc 0 1 := fun r hr => ⟨hsI.1.trans hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
        have h2 : (𝓝[Ioo s (min y 1)] s).NeBot := left_nhdsWithin_Ioo_neBot (lt_min hy hsI.2)
        obtain ⟨r, ⟨hrW, hr⟩, hrI⟩ := ((hev.filter_mono (nhdsWithin_mono _ h1)).and self_mem_nhdsWithin).exists
        refine ⟨r, Or.inl ((hD _ hrW).2 ?_), hrI.1, hrI.2.le.trans (min_le_left _ _)⟩
        have h3 : h (γ s) ≤ c := hs.elim (fun h' => ((hD _ (hDW hs)).1 h').le) fun h' => ((hK _ (hDW hs)).1 h').le
        rw [hr]
        nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 hrI.1) hm]
    have h1 : γ 1 = e.symm (isoCurve ε σ l) := by simp only [hγ, one_mul]
    rw [← h1]
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    refine (hall hI1).resolve_right fun hK1 => ?_
    obtain ⟨m, hm, hev⟩ := hloc 1 hI1 (hall hI1)
    have h2 : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := right_nhdsWithin_Ioo_neBot one_pos
    obtain ⟨r, ⟨hrW, hr⟩, hrI⟩ := ((hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)).and self_mem_nhdsWithin).exists
    rw [(hK _ (hDW (hall hI1))).1 hK1] at hr
    have h3 : h (γ r) ≤ c := (hall (Ioo_subset_Icc_self hrI)).elim (fun h' => ((hD _ hrW).1 h').le) fun h' => ((hK _ hrW).1 h').le
    nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 hrI.2) hm]
  intro a ha w haw
  induction haw with
  | single h => exact arc a ha _ h
  | tail _ h ih =>
    rcases ih with rfl | ih
    · exact arc _ ha _ h
    · rcases arc _ (Or.inl ih) _ h with rfl | h'
      · exact Or.inr ih
      · exact Or.inr h'

/-- **The level at an isolated end.** `Σ` Hausdorff, `z` an isolated end of sign `b` (BTZ-like or extreme): in every neighbourhood of `z` there is a trap
at `z`, for the future `ε`-leaves if `b = true`, for the past ones (those of the antipodal structure) if `b = false`. -/
theorem exists_trap [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b : Bool} (hz : A.IsApexLink z C)
    (hC : IsolatedType C b) (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∃ D K, D ∪ K ⊆ V ∧ cond b (Trap A ε z D K) (Trap (antipodal A) (-ε) z D K) := by
  have hzr := LeafSink.notMem_regDeSitter_of_isApexLink hz
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := hz
  haveI := C.nonempty
  haveI : CompactSpace L := C.isCircle.some.symm.compactSpace
  have hπ := Real.pi_pos
  have hN : φ z = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ₁, hδ₁, hδπ, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hN]
    exact φ.image_mem_nhds hx (inter_mem hV (φ.open_source.mem_nhds hx)))
  obtain ⟨t₀, ht₀, hg⟩ := gauge_near (A := A) Δ hC hε hφ
  obtain ⟨t₁, c, a1, a2, a3, τ, hτc, hτ, δ, hδ, hδc⟩ := exists_level_susp Δ hC (lt_min hδ₁ ht₀)
  have hsmall : ∀ y, BiSusp.ht y ≤ t₁ → y ∈ φ.target ∧ φ.symm y ∈ V := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hsub (show BiSusp.ht y < δ₁ from hy.trans_lt (a3.trans_le (min_le_left _ _)))
    rw [φ.left_inv hu.2]
    exact ⟨φ.map_source hu.2, hu.1⟩
  set h : M → ℝ := fun u => LeafSinkExtreme.photonGauge Δ (φ u) with hh
  set W : Set M := φ.source ∩ φ ⁻¹' {y | 0 < BiSusp.ht y ∧ BiSusp.ht y < t₁} with hWdef
  have hWo : IsOpen W := φ.isOpen_inter_preimage
    ((isOpen_lt continuous_const BiSusp.continuous_ht).inter (isOpen_lt BiSusp.continuous_ht continuous_const))
  have hWd : ∀ u ∈ W, u ∈ A.regDeSitter ∧ cond b (Down A ε h u) (Down (antipodal A) (-ε) h u) := fun u hu =>
    hg u hu.1 hu.2.1 (hu.2.2.trans (a3.trans_le (min_le_right _ _)))
  have hhc : ContinuousOn h W := fun u hu => by
    have : ∃ B : SingularHSStructure M, GaugeAt B h u := by
      have := (hWd u hu).2
      cases b
      · exact ⟨_, Down.gaugeAt this⟩
      · exact ⟨_, Down.gaugeAt this⟩
    obtain ⟨B, e, he, hue, hed, v, hv⟩ := this
    have h2 : ContinuousAt (gz v) (e u) := by
      have : Continuous fun v' : 𝕄 => Causal.Flat.minkB v' v := by
        simp only [minkB_coords]; fun_prop
      exact this.continuousAt.comp (continuousAt_dsHat hed)
    exact ((ContinuousAt.comp (g := gz v) h2 (e.continuousAt hue)).congr hv.symm).continuousWithinAt
  -- the points of height `≤ t₁`
  set m : L → ℝ → M := fun l t => φ.symm (pt l t) with hm
  have hmt : ∀ l t, 0 ≤ t → t ≤ t₁ → pt l t ∈ φ.target ∧ m l t ∈ V := fun l t h1 h2 => hsmall _ (by
    rw [pt, BiSusp.ht_mk, coe_projIcc_of_mem ⟨h1, h2.trans a2.le⟩]; exact h2)
  have hφm : ∀ l t, 0 ≤ t → t ≤ t₁ → φ (m l t) = pt l t := fun l t h1 h2 => φ.right_inv (hmt l t h1 h2).1
  have hmW : ∀ l t, 0 < t → t < t₁ → m l t ∈ W := fun l t h1 h2 => by
    refine ⟨φ.map_target (hmt l t h1.le h2.le).1, ?_⟩
    show 0 < BiSusp.ht (φ (m l t)) ∧ BiSusp.ht (φ (m l t)) < t₁
    rw [hφm l t h1.le h2.le, ht_pt l h1 (h2.trans a2)]; exact ⟨h1, h2⟩
  have hWm : ∀ u ∈ W, ∃ l t, 0 < t ∧ t < t₁ ∧ u = m l t := fun u hu => by
    obtain ⟨l, hl⟩ := exists_eq_pt hu.2.1
    exact ⟨l, _, hu.2.1, hu.2.2, by rw [hm]; show u = φ.symm (pt l _); rw [← hl, φ.left_inv hu.1]⟩
  have hhm : ∀ l t, 0 < t → t < t₁ → (h (m l t) < c ↔ t < τ l) ∧ (h (m l t) = c ↔ t = τ l) := fun l t h1 h2 => by
    have : h (m l t) = LeafSinkExtreme.photonGauge Δ (pt l t) := by rw [hh]; show LeafSinkExtreme.photonGauge Δ (φ _) = _; rw [hφm l t h1.le h2.le]
    rw [this]; exact (hτ l).2.2 t h1 h2.le
  have hmz : ∀ l, m l 0 = z := fun l => by
    have : pt l 0 = BiSusp.north L := BiSusp.eq_north_of_ht (by
      rw [pt, BiSusp.ht_mk, coe_projIcc_of_mem ⟨le_rfl, hπ.le⟩])
    rw [hm]; show φ.symm (pt l 0) = z; rw [this, ← hN, φ.left_inv hx]
  set D : Set M := {u | u ∈ W ∧ h u < c} with hD
  set K : Set M := {u | u ∈ W ∧ h u = c} with hK
  have hDK : D ∪ K ⊆ W := by rintro u (hu | hu) <;> exact hu.1
  have hE : insert z (D ∪ K) = (fun q : L × ℝ => m q.1 (q.2 * τ q.1)) '' (univ ×ˢ Icc 0 1) := by
    ext u
    constructor
    · rintro (rfl | hu)
      · exact ⟨(Classical.arbitrary L, 0), ⟨trivial, le_rfl, zero_le_one⟩, by simp only [zero_mul]; exact hmz _⟩
      · obtain ⟨l, t, h1, h2, rfl⟩ := hWm u (hDK hu)
        have h3 : t ≤ τ l := by
          rcases hu with hu | hu
          · exact ((hhm l t h1 h2).1.1 hu.2).le
          · exact ((hhm l t h1 h2).2.1 hu.2).le
        refine ⟨(l, t / τ l), ⟨trivial, div_nonneg h1.le (hτ l).1.le, (div_le_one (hτ l).1).2 h3⟩, ?_⟩
        show m l (t / τ l * τ l) = m l t
        rw [div_mul_cancel₀ _ (hτ l).1.ne']
    · rintro ⟨⟨l, r⟩, ⟨-, hr0, hr1⟩, rfl⟩
      show m l (r * τ l) ∈ _
      rcases hr0.eq_or_lt with rfl | hr0
      · rw [zero_mul, hmz]; exact mem_insert _ _
      have h1 := mul_pos hr0 (hτ l).1
      have h3 : r * τ l ≤ τ l := mul_le_of_le_one_left (hτ l).1.le hr1
      have h2 := h3.trans_lt (hτ l).2.1
      refine Or.inr (h3.lt_or_eq.imp (fun h' => ⟨hmW l _ h1 h2, (hhm l _ h1 h2).1.2 h'⟩) fun h' => ⟨hmW l _ h1 h2, (hhm l _ h1 h2).2.2 h'⟩)
  have hcl : IsClosed (insert z (D ∪ K)) := by
    rw [hE]
    refine IsCompact.isClosed ((isCompact_univ.prod isCompact_Icc).image_of_continuousOn ?_)
    refine φ.continuousOn_symm.comp (f := fun q : L × ℝ => pt q.1 (q.2 * τ q.1)) ?_ fun q hq => (hmt q.1 _
      (mul_nonneg hq.2.1 (hτ q.1).1.le) ((mul_le_of_le_one_left (hτ q.1).1.le hq.2.2).trans (hτ q.1).2.1.le)).1
    exact (continuous_pt.comp (f := fun q : L × ℝ => (q.1, q.2 * τ q.1)) (by fun_prop)).continuousOn
  have hDo : IsOpen D := by
    have : D = W ∩ h ⁻¹' Iio c := rfl
    rw [this]; exact hhc.isOpen_inter_preimage hWo isOpen_Iio
  have hcirc : Nonempty (K ≃ₜ Circle) := by
    have hc1 : Continuous fun l => m l (τ l) := by
      refine continuousOn_univ.1 (φ.continuousOn_symm.comp (f := fun l => pt l (τ l)) ?_ fun l _ => (hmt l _ (hτ l).1.le (hτ l).2.1.le).1)
      exact (continuous_pt.comp (f := fun l => (l, τ l)) (by fun_prop)).continuousOn
    have hinj : Function.Injective fun l => m l (τ l) := fun l l' h' => by
      have := congrArg φ h'
      simp only [] at this
      rw [hφm l _ (hτ l).1.le (hτ l).2.1.le, hφm l' _ (hτ l').1.le (hτ l').2.1.le] at this
      exact pt_injective (hτ l).1 ((hτ l).2.1.trans a2) this
    have hr : range (fun l => m l (τ l)) = K := by
      ext u
      constructor
      · rintro ⟨l, rfl⟩
        exact ⟨hmW l _ (hτ l).1 (hτ l).2.1, (hhm l _ (hτ l).1 (hτ l).2.1).2.2 rfl⟩
      · rintro ⟨hu, huc⟩
        obtain ⟨l, t, h1, h2, rfl⟩ := hWm u hu
        exact ⟨l, by show m l (τ l) = m l t; rw [← (hhm l t h1 h2).2.1 huc]⟩
    exact ⟨((Homeomorph.setCongr hr.symm).trans (hc1.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm).trans C.isCircle.some⟩
  have hnear : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ D := by
    have : ∀ᶠ q in 𝓝 z, BiSusp.ht (φ q) < min t₁ δ :=
      (BiSusp.continuous_ht.continuousAt.comp (φ.continuousAt hx)).eventually_lt continuousAt_const
        (by show BiSusp.ht (φ z) < _; rw [h0]; exact lt_min a1 hδ)
    filter_upwards [φ.open_source.mem_nhds hx, this] with q hq hqt hqz
    have hq0 : 0 < BiSusp.ht (φ q) := lt_of_le_of_ne (BiSusp.ht_mem _).1 fun h' =>
      hqz (φ.injOn hq hx (by rw [hN, BiSusp.eq_north_of_ht h'.symm]))
    exact ⟨⟨hq, hq0, hqt.trans_le (min_le_left _ _)⟩, hδc _ hq0 (hqt.trans_le (min_le_right _ _))⟩
  have hdisj : Disjoint D K := Set.disjoint_left.2 fun u h1 h2 => h1.2.ne h2.2
  have hsubc : closure D ⊆ insert z (D ∪ K) := closure_minimal (subset_union_left.trans (subset_insert _ _)) hcl
  refine ⟨D, K, fun u hu => ?_, ?_⟩
  · obtain ⟨l, t, h1, h2, rfl⟩ := hWm u (hDK hu)
    exact (hmt l t h1.le h2.le).2
  have hreg : D ∪ K ⊆ A.regDeSitter := fun u hu => (hWd u (hDK hu)).1
  have hDi : ∀ u ∈ W, u ∈ D ↔ h u < c := fun u hu => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  have hKi : ∀ u ∈ W, u ∈ K ↔ h u = c := fun u hu => ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  cases b
  · refine ⟨hDo, by rw [regDeSitter_antipodal]; exact hreg, hdisj, hsubc, hcl, hnear, hcirc, ?_⟩
    exact forward_of_down (neg_sq_eq_one hε) hWo hDK hDi hKi hcl (by rwa [regDeSitter_antipodal]) fun u hu => (hWd u (hDK hu)).2
  · refine ⟨hDo, hreg, hdisj, hsubc, hcl, hnear, hcirc, ?_⟩
    exact forward_of_down hε hWo hDK hDi hKi hcl hzr fun u hu => (hWd u (hDK hu)).2

end Level

/-! ## 4. The crossing of the level, and the product -/

section Cross

open LineFoliation RegionAnnulus

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S U D K : Set M} {ε : ℝ} {x z a b c p v w : M}

/-- `a` and `b` are on one extended leaf. -/
def Comp (A : SingularHSStructure M) (S : Set M) (ε : ℝ) (a b : M) : Prop := Le A S ε a b ∨ Le A S ε b a

theorem Comp.symm (h : Comp A S ε a b) : Comp A S ε b a := Or.symm h

theorem Comp.trans [T2Space M] (O : Ordered A S ε U) (h : Comp A S ε a b) (h' : Comp A S ε b c) : Comp A S ε a c := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact O.total_past h h'
  · exact O.total h h'
  · exact Or.inr (h'.trans h)

/-- Openness along the extended leaves, in both directions. -/
theorem Comp.eventually [T2Space M] (O : Ordered A S ε U) (h : Comp A S ε p v) (hv : v ∈ A.regDeSitter) {N : Set M}
    (hN : N ∈ 𝓝 v) : ∀ᶠ p' in 𝓝 p, ∃ v' ∈ N, Comp A S ε p' v' := by
  rcases h with h | h
  · rcases le_iff.1 h with rfl | h
    · filter_upwards [hN] with p' hp' using ⟨p', hp', Or.inl .refl⟩
    · filter_upwards [eventually_extRelOn O.sq O.box h hv hN] with p' ⟨v', h1, _, h2⟩ using ⟨v', h1, Or.inl (.of_rel h2)⟩
  · rcases le_iff.1 h with rfl | h
    · filter_upwards [hN] with p' hp' using ⟨p', hp', Or.inl .refl⟩
    · filter_upwards [eventually_extRelOn O.antipodal.sq O.antipodal.box ((extRelOn_antipodal_iff O.sq).2 h)
        (by rwa [regDeSitter_antipodal]) hN] with p' ⟨v', h1, _, h2⟩
      exact ⟨v', h1, Or.inr (.of_rel ((extRelOn_antipodal_iff O.sq).1 h2))⟩

/-- **The trap holds for the extended leaves**: they do not meet `S` after a point of `D ∪ K`. -/
theorem Trap.forward_le [T2Space M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hz : z ∉ S) (ha : a ∈ D ∪ K)
    (h : Le A S ε a b) : b = a ∨ b ∈ D := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail b c _ h ih =>
    have hb : b ∈ D ∪ K := ih.elim (fun h => h ▸ ha) Or.inl
    have hc : c = b ∨ c ∈ D := by
      cases h with
      | leaf h => exact tr.forward b hb _ h
      | enter hx h =>
        exfalso
        have h1 : c ∈ closure {w | A.IsoFutLeafRel ε b w} := by
          rw [ConvergesTo.closure_eq h]; exact mem_insert _ _
        have h2 : {w | A.IsoFutLeafRel ε b w} ⊆ insert z (D ∪ K) := fun w hw =>
          Or.inr ((tr.forward b hb w hw).elim (fun h => h ▸ hb) Or.inl)
        rcases closure_minimal h2 tr.closed h1 with h3 | h3
        · exact hz (h3 ▸ hx)
        · exact O.notReg hx (tr.reg h3)
      | leave hx h => exact absurd (tr.reg hb) (O.notReg hx)
    rcases hc with rfl | hc
    · exact ih
    · exact Or.inr hc

theorem Trap.unique [T2Space M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hz : z ∉ S) (ha : a ∈ K) (hb : b ∈ K)
    (h : Comp A S ε a b) : a = b := by
  rcases h with h | h
  · exact ((tr.forward_le O hz (Or.inr ha) h).resolve_right fun h' => Set.disjoint_left.1 tr.disj h' hb).symm
  · exact (tr.forward_le O hz (Or.inr hb) h).resolve_right fun h' => Set.disjoint_left.1 tr.disj h' ha

/-- **A segment from outside to inside crosses the level.** -/
theorem Trap.cross [T2Space M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hzU : z ∉ U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hv : v ∈ U) (h : Le A S ε v w) (hw : w ∈ D)
    (hvD : v ∉ closure D) : ∃ k ∈ K, k ∈ Seg A S ε v w := by
  by_contra hn
  push Not at hn
  obtain ⟨y, -, h1, h2⟩ := (O.seg_closed hF hv h).2 D (closure D)ᶜ tr.isOpen isClosed_closure.isOpen_compl (fun y hy => by
      by_cases hyD : y ∈ closure D
      · rcases tr.closure_sub hyD with h1 | h1 | h1
        · exact absurd ((O.mem_iff hy.1).1 hv) (h1 ▸ hzU)
        · exact Or.inl h1
        · exact absurd hy (hn y h1)
      · exact Or.inr hyD) ⟨w, ⟨h, .refl⟩, hw⟩ ⟨v, ⟨.refl, h⟩, hvD⟩
  exact h2 (subset_closure h1)

/-- **Every leaf crosses the level**, if it ends at `z` and begins elsewhere, outside `U`. -/
theorem Trap.exists_cross [T2Space M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hzU : z ∉ U) (hzr : z ∉ A.regDeSitter)
    (hDU : D ∪ K ⊆ U)
    (hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t) (hp : p ∈ U) (h : ExtFutureEndOn A S ε p z)
    (h' : ExtPastEndOn A S ε p x) (hxz : x ≠ z) (hxU : x ∉ U) : ∃ k ∈ K, Comp A S ε p k := by
  obtain ⟨w, hwd, hpw, hw⟩ := h.eventually O.sq O.box tr.near
  have hwD : w ∈ D := hw w (.of_leaf (isoFutLeafRel_refl hwd)) fun h => hzr (h ▸ hwd)
  have hxD : x ∉ closure D := fun h1 => (tr.closure_sub h1).elim hxz fun h2 => hxU (hDU h2)
  rw [extPastEndOn_eq O.sq] at h'
  obtain ⟨v, hvd, hpv, hv⟩ := h'.eventually O.antipodal.sq O.antipodal.box (isClosed_closure.isOpen_compl.mem_nhds hxD)
  have hvD := hv v (.of_leaf (isoFutLeafRel_refl hvd))
  replace hpv := (extRelOn_antipodal_iff O.sq).1 hpv
  obtain ⟨k, hk, h1, h2⟩ := tr.cross O hzU hF ((O.sat hpv).2 hp) (.of_rel (hpv.trans hpw)) hwD hvD
  exact ⟨k, hk, Comp.trans O (Or.inr (.of_rel hpv)) (Or.inl h1)⟩

/-- Near a regular point `k` there are points of its leaf strictly before and strictly after it. -/
theorem exists_before_after (O : Ordered A S ε U) (hU : IsOpen U) {k : M} (hk : k ∈ U) (hkd : k ∈ A.regDeSitter)
    {N : Set M} (hN : N ∈ 𝓝 k) : (∃ v ∈ N, v ≠ k ∧ Le A S ε v k) ∧ ∃ v ∈ N, v ≠ k ∧ Le A S ε k v := by
  obtain ⟨e, he, hke, hed⟩ := hkd
  obtain ⟨Φ, R, hkΦ, -⟩ := exists_rect_regular O hU hk he hke hed
  have ht := Φ.map_source hkΦ
  have hc0 : ContinuousAt (fun r : ℝ => ((Φ k).1, (Φ k).2 + r)) 0 := by fun_prop
  have h00 : ((Φ k).1, (Φ k).2 + 0) = Φ k := by rw [add_zero]
  have hc : ContinuousAt (fun r : ℝ => Φ.symm ((Φ k).1, (Φ k).2 + r)) 0 :=
    ContinuousAt.comp (g := Φ.symm) (f := fun r : ℝ => ((Φ k).1, (Φ k).2 + r)) (by rw [h00]; exact Φ.continuousAt_symm ht) hc0
  have h1 : ∀ᶠ r : ℝ in 𝓝 0, Φ.symm ((Φ k).1, (Φ k).2 + r) ∈ N :=
    hc.eventually (by simp only [add_zero, Prod.mk.eta, Φ.left_inv hkΦ]; exact hN)
  have h2 : ∀ᶠ r : ℝ in 𝓝 0, ((Φ k).1, (Φ k).2 + r) ∈ Φ.target :=
    hc0.eventually (by simp only [add_zero, Prod.mk.eta]; exact Φ.open_target.mem_nhds ht)
  have key : ∀ r : ℝ, r ≠ 0 → ((Φ k).1, (Φ k).2 + r) ∈ Φ.target → Φ.symm ((Φ k).1, (Φ k).2 + r) ≠ k := fun r hr h3 h4 => by
    have := Φ.right_inv h3
    rw [h4] at this
    have := congrArg Prod.snd this
    simp only [] at this
    exact hr (by linarith)
  constructor
  · obtain ⟨r, ⟨h3, h4⟩, hr⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    refine ⟨_, h3, key r (ne_of_lt hr) h4, R.le (Φ.map_target h4) hkΦ (by rw [Φ.right_inv h4]) ?_⟩
    rw [Φ.right_inv h4]
    show (Φ k).2 + r ≤ _
    linarith [show r < 0 from hr]
  · obtain ⟨r, ⟨h3, h4⟩, hr⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    refine ⟨_, h3, key r (ne_of_gt hr) h4, R.le hkΦ (Φ.map_target h4) (by rw [Φ.right_inv h4]) ?_⟩
    rw [Φ.right_inv h4]
    show _ ≤ (Φ k).2 + r
    linarith [show 0 < r from hr]

/-- **The crossing point is continuous.** `E p k`: `k ∈ K` is on the leaf of `p`. -/
theorem Trap.eventually_cross [T2Space M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hU : IsOpen U) (hE : Ends A S ε U)
    (hzU : z ∉ U) (hzS : z ∉ S) (hDU : D ∪ K ⊆ U) {k : M} (hk : k ∈ K) (hpk : Comp A S ε p k) {V : Set M}
    (hV : V ∈ 𝓝 k) : ∀ᶠ p' in 𝓝 p, ∃ k' ∈ K, k' ∈ V ∧ Comp A S ε p' k' := by
  have hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t := fun p hp hpd => hE.futureEnd O hp hpd
  have hkU := hDU (Or.inr hk)
  have hkd := tr.reg (Or.inr hk)
  obtain ⟨N, hN, hNV⟩ := O.noReturn hU hE hkU V hV
  have hN' : interior N ∩ A.regDeSitter ∩ U ∈ 𝓝 k :=
    inter_mem (inter_mem (interior_mem_nhds.2 hN) (A.isOpen_regDeSitter.mem_nhds hkd)) (hU.mem_nhds hkU)
  obtain ⟨⟨v, hv, hvk, h1⟩, w, hw, hwk, h2⟩ := exists_before_after O hU hkU hkd hN'
  have hwD : w ∈ D := (tr.forward_le O hzS (Or.inr hk) h2).resolve_left hwk
  have hvD : v ∉ closure D := fun h => by
    have hv' : v ∈ D ∪ K := (tr.closure_sub h).resolve_left fun h => hzU (h ▸ hv.2)
    rcases tr.forward_le O hzS hv' h1 with h3 | h3
    · exact hvk h3.symm
    · exact Set.disjoint_left.1 tr.disj h3 hk
  filter_upwards [(hpk.trans O (Or.inr h1)).eventually O hv.1.2 (inter_mem (inter_mem (isOpen_interior.mem_nhds hv.1.1)
      (isClosed_closure.isOpen_compl.mem_nhds hvD)) (hU.mem_nhds hv.2)),
    (hpk.trans O (Or.inl h2)).eventually O hw.1.2 (inter_mem (isOpen_interior.mem_nhds hw.1.1) (tr.isOpen.mem_nhds hwD))]
    with p' ⟨v', ⟨⟨hv1, hv2⟩, hv3⟩, h3⟩ ⟨w', ⟨hw1, hw2⟩, h4⟩
  have h5 : Le A S ε v' w' := by
    refine (h3.symm.trans O h4).resolve_right fun h => ?_
    rcases tr.forward_le O hzS (Or.inl hw2) h with h6 | h6
    · exact hv2 (h6 ▸ subset_closure hw2)
    · exact hv2 (subset_closure h6)
  obtain ⟨k', hk', h6⟩ := tr.cross O hzU hF hv3 h5 hw2 hv2
  exact ⟨k', hk', hNV _ (interior_subset hv1) _ (interior_subset hw1) h5 h6, h3.trans O (Or.inl h6.1)⟩

/-- **The product, from a continuous label.** `GX.ExtLeafProduct.exists_product` for any label in place of the end: `q : U → Z` continuous and onto,
constant on the extended leaves and separating them. -/
theorem product_of_label [T2Space M] [SecondCountableTopology M] {Z : Set M} (O : Ordered A S ε U) (hU : IsOpen U)
    (hE : Ends A S ε U) [TopologicalSpace.PseudoMetrizableSpace Z] (hZ : ∀ z : Z, LocallyRealAt Z z) {q : U → Z}
    (hq : Continuous q) (hsurj : Function.Surjective q) (hsame : ∀ x y : U, Le A S ε x y → q x = q y)
    (hu : ∀ x y : U, q x = q y → Le A S ε x y ∨ Le A S ε y x) :
    ∃ Ψ : U ≃ₜ Z × ℝ, (∀ p : U, (Ψ p).1 = q p) ∧
      ∀ p p' : U, Le A S ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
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
  refine ⟨Ψ, hΨ1, fun p p' => ?_⟩
  rw [hΨ1, hΨ1]
  by_cases hne : p = p'
  · subst hne; exact ⟨fun _ => ⟨rfl, le_rfl⟩, fun _ => .refl⟩
  constructor
  · exact fun h => ⟨hsame p p' h, ((hΨ2 p p').1 ⟨h, hne⟩).2.le⟩
  · rintro ⟨h, hle⟩
    refine ((hΨ2 p p').2 ⟨h, lt_of_le_of_ne hle fun h' => hne (Ψ.injective (Prod.ext ?_ h'))⟩).1
    rw [hΨ1, hΨ1, h]

/-- The circle is locally homeomorphic to `ℝ`. -/
theorem locallyRealAt_of_circle {X : Type*} [TopologicalSpace X] (h : Nonempty (X ≃ₜ Circle)) (x : X) : LocallyRealAt X x :=
  LocallyRealAt.of_homeomorph h.some (circle_locally_real.2.2.2 _)

/-- **The product around an isolated end.** `M` Hausdorff and second countable; `U` open, ordered by the extended `ε`-leaves; the data on the
future ends of `U` (`Ends`); all the extended future half-leaves of `U` end at `z`, and each extended past half-leaf has an end, other than `z`; a trap at `z`,
contained in `U`; `z ∉ U`, `z ∉ S`, `z` not regular. Then `U ≃ₜ Circle × ℝ`, the leaves being the lines `{θ} × ℝ`. -/
theorem Trap.product [T2Space M] [SecondCountableTopology M] (tr : Trap A ε z D K) (O : Ordered A S ε U) (hU : IsOpen U)
    (hE : Ends A S ε U) (hzU : z ∉ U) (hzS : z ∉ S) (hzr : z ∉ A.regDeSitter) (hDU : D ∪ K ⊆ U)
    (hz : ∀ p ∈ U, ExtFutureEndOn A S ε p z) (hx : ∀ p ∈ U, ∃ x, x ≠ z ∧ x ∉ U ∧ ExtPastEndOn A S ε p x) :
    ∃ Ψ : U ≃ₜ Circle × ℝ, ∀ p p' : U, Le A S ε p p' ↔ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  have hF : ∀ p ∈ U, p ∈ A.regDeSitter → ∃ t, FutureEnd A ε p t := fun p hp hpd => hE.futureEnd O hp hpd
  have h1 : ∀ p : U, ∃ k : K, Comp A S ε p k := fun p => by
    obtain ⟨x, h1, h2, h3⟩ := hx p p.2
    obtain ⟨k, hk, h⟩ := tr.exists_cross O hzU hzr hDU hF p.2 (hz p p.2) h3 h1 h2
    exact ⟨⟨k, hk⟩, h⟩
  choose q hq' using h1
  have hunq : ∀ (p : U) (k : K), Comp A S ε p k → k = q p := fun p k h =>
    Subtype.ext (tr.unique O hzS k.2 (q p).2 (h.symm.trans O (hq' p)))
  have hq : Continuous q := by
    refine continuous_induced_rng.2 (continuous_iff_continuousAt.2 fun p V hV => ?_)
    have := (continuous_subtype_val (p := (· ∈ U))).continuousAt.eventually
      (tr.eventually_cross O hU hE hzU hzS hDU (q p).2 (hq' p) hV)
    show ∀ᶠ p' : U in 𝓝 p, (q p' : M) ∈ V
    filter_upwards [this] with p' ⟨k', hk', h1, h2⟩
    rw [← hunq p' ⟨k', hk'⟩ h2]; exact h1
  obtain ⟨φ⟩ := id tr.circle
  haveI : TopologicalSpace.PseudoMetrizableSpace K := φ.isEmbedding.isInducing.pseudoMetrizableSpace
  obtain ⟨Ψ, -, hΨ⟩ := product_of_label O hU hE (locallyRealAt_of_circle tr.circle) hq
    (fun k => ⟨⟨k, hDU (Or.inr k.2)⟩, (hunq ⟨k, hDU (Or.inr k.2)⟩ k (Or.inl .refl)).symm⟩)
    (fun x y h => hunq y (q x) (Comp.trans O (Or.inr h) (hq' x)))
    (fun x y h => (hq' x).trans O (h ▸ (hq' y).symm))
  refine ⟨Ψ.trans (φ.prodCongr (Homeomorph.refl ℝ)), fun p p' => ?_⟩
  rw [hΨ]
  show _ ↔ φ (Ψ p).1 = φ (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2
  rw [φ.injective.eq_iff]

end Cross

/-! ## 5. The isolated ends of a de Sitter region -/

section Isolated

open RegionAnnulus LeafEndsNoTachyon

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {ε : ℝ} {b : Bool} {x z p : M}

/-- **An isolated end of `T` of sign `b`**: a BTZ-like point of sign `b`, extreme or not, in the closure of `T`. If it is not extreme it is in `T`,
if it is extreme it is a photon of the frontier. -/
def IsIsolatedEnd (A : SingularHSStructure M) (T : Set M) (b : Bool) (z : M) : Prop :=
  z ∈ closure T ∧ cond b (A.IsFutureBTZLikeAt z) (A.IsPastBTZLikeAt z)

theorem IsIsolatedEnd.link (h : IsIsolatedEnd A T b z) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink z C ∧ IsolatedType C b := by
  cases b <;> exact h.2

/-- An isolated end is an end in the sense of `GX.LeafEndsNoTachyon.IsEnd`. -/
theorem IsIsolatedEnd.isEnd (hT : T ∈ A.dsRegions) (h : IsIsolatedEnd A T b z) : IsEnd A T b z := by
  obtain ⟨L, _, C, hC, ht⟩ := h.link
  rcases ht with ht | ht
  · refine Or.inl ⟨(mem_or_photon_of_closure hT h.1).resolve_right fun h' => ?_, L, inferInstance, C, hC, ht⟩
    refine PhotonSides.notMem_dsPart_of_photon h' (ThierryAssembly.mem_dsPart_of_isBTZLikeAt ⟨L, inferInstance, C, hC, ?_⟩)
    cases b
    · exact Or.inl ht
    · exact Or.inr ht
  · obtain ⟨h1, h2, -⟩ := PhotonSides.extremeBTZ_germ hC ht
    refine Or.inr ⟨⟨h.1, fun h' => ?_⟩, h2⟩
    exact PhotonSides.notMem_dsPart_of_photon h1 (PhotonSides.dsRegions_subset hT (interior_subset h'))

/-- The isolated end is in `T` exactly when it is BTZ-like and not extreme. -/
theorem IsIsolatedEnd.mem_iff (hT : T ∈ A.dsRegions) (h : IsIsolatedEnd A T b z) : z ∈ T ↔ IsBTZOfSign A b z := by
  obtain ⟨L, _, C, hC, ht⟩ := h.link
  constructor
  · intro hz
    rcases ht with ht | ht
    · exact ⟨L, inferInstance, C, hC, ht⟩
    · exact absurd (PhotonSides.dsRegions_subset hT hz) (PhotonSides.notMem_dsPart_of_photon (PhotonSides.extremeBTZ_germ hC ht).1)
  · intro hz
    exact (mem_or_photon_of_closure hT h.1).resolve_right fun h' => PhotonSides.notMem_dsPart_of_photon h'
      (ThierryAssembly.mem_dsPart_of_isBTZLikeAt (isBTZLikeAt_iff.2 ⟨b, hz⟩))

theorem isIsolatedEnd_of_btz (hx : x ∈ T) (h : IsBTZOfSign A b x) : IsIsolatedEnd A T b x := by
  obtain ⟨L, _, C, hC, ht⟩ := h
  refine ⟨subset_closure hx, ?_⟩
  cases b
  · exact ⟨L, inferInstance, C, hC, Or.inl ht⟩
  · exact ⟨L, inferInstance, C, hC, Or.inl ht⟩

/-- An end has one sign. -/
theorem isEnd_sign (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : IsEnd A T true z) (h' : IsEnd A T false z) :
    False := by
  have hf := (hA.isOpen_of_mem_dsRegions hT).frontier_eq
  rcases h with ⟨h1, L, _, C, hC, ht⟩ | ⟨h1, h2⟩ <;> rcases h' with ⟨h1', L', _, C', hC', ht'⟩ | ⟨h1', h2'⟩
  · exact ThierryAssembly.not_past_and_future ⟨L', inferInstance, C', hC', Or.inl ht'⟩ ⟨L, inferInstance, C, hC, Or.inl ht⟩
  · rw [hf] at h1'; exact h1'.2 h1
  · rw [hf] at h1; exact h1.2 h1'
  · exact absurd (PhotonSides.bdPart_sign_unique (photon_of_frontier hA hT h1) h2 h2') (by decide)

theorem isEnd_ne (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : IsEnd A T b z) (h' : IsEnd A T (!b) x) : x ≠ z := by
  rintro rfl
  cases b
  · exact isEnd_sign hA hT h' h
  · exact isEnd_sign hA hT h h'

/-- An end is not in `T°`. -/
theorem isEnd_notMem (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : IsEnd A T b z) : z ∉ deBTZ A T := by
  rcases h with ⟨-, L, _, C, hC, ht⟩ | ⟨h1, -⟩
  · exact fun h => h.2 (isBTZLikeAt_iff.2 ⟨b, L, inferInstance, C, hC, ht⟩)
  · rw [(hA.isOpen_of_mem_dsRegions hT).frontier_eq] at h1
    exact fun h => h1.2 h.1

/-- **`T°` contains a punctured neighbourhood of each isolated end.** -/
theorem IsIsolatedEnd.near (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : IsIsolatedEnd A T b z) :
    ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ deBTZ A T := by
  haveI := hA.2.1
  obtain ⟨L, _, C, hC, ht⟩ := h.link
  have hzT : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ T := by
    rcases ht with ht | ht
    · have := (h.mem_iff hT).2 ⟨L, inferInstance, C, hC, ht⟩
      filter_upwards [(hA.isOpen_of_mem_dsRegions hT).mem_nhds this] with q hq _ using hq
    · obtain ⟨-, D, hD, hP⟩ := PhotonSides.extremeBTZ_puncturedIn hC ht
      obtain rfl := hP.ds_unique T hT h.1
      obtain ⟨V, hV, hzV, -, hVT⟩ := hP.nhds
      filter_upwards [hV.mem_nhds hzV] with q hq hqz using hVT ⟨hq, hqz⟩
  obtain ⟨W, hW, hW'⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨z, hC.mem_sing⟩} : Set A.sing)).mem_nhds rfl)
  filter_upwards [hzT, hW] with q hq hqW hqz
  refine ⟨hq hqz, fun ⟨_, _, _, hC', _⟩ => hqz ?_⟩
  exact congrArg Subtype.val (hW' (show (⟨q, hC'.mem_sing⟩ : A.sing) ∈ _ from hqW))

/-- A point of a surface is not isolated. -/
theorem singleton_notOpen_of_surface (h : IsTopologicalSurface M) (x : M) : ¬ IsOpen ({x} : Set M) := fun ho => by
  obtain ⟨e, he⟩ := h.exists_chart x
  have := e.isOpen_image_of_subset_source ho (singleton_subset_iff.2 he)
  rw [image_singleton] at this
  exact not_isOpen_singleton _ this

theorem mem_closure_of_near (h : IsTopologicalSurface M) {U : Set M} (hU : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ U) : z ∈ closure U := by
  by_contra hn
  refine singleton_notOpen_of_surface h z (isOpen_singleton_iff_nhds_eq_pure z |>.2 (le_antisymm ?_ (pure_le_nhds z)))
  refine le_pure_iff.2 ?_
  filter_upwards [hU, isClosed_closure.isOpen_compl.mem_nhds hn] with q hq hq'
  by_contra hqz
  exact hq' (subset_closure (hq hqz))

theorem isOpen_insert_of_near {U : Set M} (hUo : IsOpen U) (hU : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ U) : IsOpen (insert z U) := by
  refine isOpen_iff_mem_nhds.2 fun q hq => ?_
  rcases hq with rfl | hq
  · filter_upwards [hU] with w hw
    exact (em (w = q)).imp id hw
  · exact mem_of_superset (hUo.mem_nhds hq) (subset_insert _ _)

theorem extEndsAt_false (hε : ε ^ 2 = 1) : ExtEndsAt A false ε p z ↔ ExtFutureEndOn (antipodal A) (sTwo A) (-ε) p z := by
  show ExtPastEndOn A (sTwo A) ε p z ↔ _
  rw [extPastEndOn_eq hε]

variable [CompactSpace M]

/-- **An isolated end is the end of all of `T°`**, for the extended `ε`-leaves, under (H) of the module docstring. No hypothesis on the degrees of the photons. -/
theorem IsIsolatedEnd.ends (h : IsIsolatedEnd A T b z) (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : ∀ p ∈ deBTZ A T, ExtEndsAt A b ε p z := by
  haveI := hA.1.t2Space
  by_cases hzT : z ∈ T
  · exact extEndsAt_btz hA hε hT hc hx hs hzT ((h.mem_iff hT).1 hzT)
  have hnear := h.near hA hT
  have hE := h.isEnd hT
  obtain ⟨L, _, C, hC, ht⟩ := h.link
  have hty : C.HasType (.extremeBTZ b) := ht.resolve_left fun ht => hzT ((h.mem_iff hT).2 ⟨L, inferInstance, C, hC, ht⟩)
  have hzP := (PhotonSides.extremeBTZ_germ hC hty).1
  have hz2 : z ∉ sTwo A := IsEnd.notMem_sTwo hA hT hE
  have hcomp : connectedComponentIn A.photonPart z = {z} := by
    refine RegionFrontier.component_eq_singleton_of_isolated (mem_connectedComponentIn hzP) ⟨_, hnear, ?_⟩
    refine subset_antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨fun h => absurd rfl h, hzP⟩)
    by_contra hqz
    exact PhotonSides.notMem_dsPart_of_photon hq.2 (PhotonSides.dsRegions_subset hT (hq.1 hqz).1)
  have hcl : z ∈ closure (deBTZ A T) := mem_closure_of_near hA.1 hnear
  have O := ordered_deBTZ hA hε hT hc hx hs
  obtain ⟨hU, hUc⟩ := deBTZ_topology hA hT
  have hfin : ∀ᶠ q in 𝓝 z, q ∉ sTwo A := (finite_sTwo hA).isClosed.isOpen_compl.mem_nhds hz2
  have hreg : ∀ q ∈ deBTZ A T, q ∉ sTwo A → q ∈ A.regDeSitter := fun q hq hq2 => (O.dom hq).resolve_right hq2
  cases b
  · obtain ⟨q, ⟨hq1, hq2⟩, hqU⟩ := (((pastEnd_near_isolated hC ht hε univ_mem).and hfin).and_frequently
      (mem_closure_iff_frequently.1 hcl)).exists
    have hqd := hreg q hqU hq2
    have hq : ExtEndsAt A false ε q z := ⟨hz2, q, hqd, .of_leaf (isoFutLeafRel_refl hqd), (hq1 hqd).1⟩
    rw [extEndsAt_false hε] at hq
    have := end_component O.antipodal hU hUc (endData_past hA hε hT hc hx hs) hqU hq
      (by show z ∈ A.neg.photonPart; rwa [photonPart_neg])
    intro p hp
    obtain ⟨z', hz', h'⟩ := this p hp
    rw [show (antipodal A).photonPart = A.photonPart from photonPart_neg, hcomp] at hz'
    rw [extEndsAt_false hε]; exact hz' ▸ h'
  · obtain ⟨q, ⟨hq1, hq2⟩, hqU⟩ := (((futureEnd_near_isolated hC ht hε univ_mem).and hfin).and_frequently
      (mem_closure_iff_frequently.1 hcl)).exists
    have hqd := hreg q hqU hq2
    have hq : ExtFutureEndOn A (sTwo A) ε q z := ⟨hz2, q, hqd, .of_leaf (isoFutLeafRel_refl hqd), (hq1 hqd).1⟩
    intro p hp
    obtain ⟨z', hz', h'⟩ := end_component O hU hUc (endData_future hA hε hT hc hx hs) hqU hq hzP p hp
    rw [hcomp] at hz'
    exact hz' ▸ h'

omit [CompactSpace M] in
/-- The end of the other sign, seen as a past end of the antipodal structure. -/
theorem extPastEndOn_antipodal (hε : ε ^ 2 = 1) {S : Set M} (h : ExtFutureEndOn A S ε p z) :
    ExtPastEndOn (antipodal A) S (-ε) p z := by
  obtain ⟨h1, w, hw, hpw, h2⟩ := h
  refine ⟨h1, w, by rwa [regDeSitter_antipodal], (extRelOn_antipodal_iff hε).2 hpw, ?_⟩
  unfold PastEnd
  rw [isoFutLeafRel_antipodal hε]
  exact h2

/-- **The product around an isolated end.** `Σ` a compact singular HS-surface; `ε = ±1`; `T` a de Sitter region that contains neither a closed causal
curve nor a closed extended `ε`-leaf, every singular point of `T` BTZ-like or in `S₂`; one end of `T`, of either sign, is isolated. Then
`T° ≃ₜ Circle × ℝ`, the extended `ε`-leaves being the lines `{θ} × ℝ`. The degrees of the photons and the cited classification of
`1`-manifolds are not used. -/
theorem product_of_isolated (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (h : IsIsolatedEnd A T b z) :
    ∃ Ψ : deBTZ A T ≃ₜ Circle × ℝ, ∀ p p' : deBTZ A T, ExtRel A ε p p' ↔
      (p ≠ p' ∨ (p : M) ∉ sTwo A) ∧ (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  have O := ordered_deBTZ hA hε hT hc hx hs
  obtain ⟨hU, -⟩ := deBTZ_topology hA hT
  have hE := h.isEnd hT
  have hzU := isEnd_notMem hA hT hE
  have hz2 : z ∉ sTwo A := IsEnd.notMem_sTwo hA hT hE
  have hzr := hE.notMem_regDeSitter
  have hends := h.ends hA hε hT hc hx hs
  obtain ⟨L, _, C, hC, ht⟩ := h.link
  obtain ⟨D, K, hDK, tr⟩ := exists_trap hC ht hε (h.near hA hT)
  have hle : ∀ p ∈ deBTZ A T, p ∈ T ∧ p ∈ A.regDeSitter ∪ sTwo A := fun p hp => by rwa [deBTZ_eq hA hT hs] at hp
  suffices key : ∃ Ψ : deBTZ A T ≃ₜ Circle × ℝ, ∀ p p' : deBTZ A T, Le A (sTwo A) ε p p' ↔
      (Ψ p).1 = (Ψ p').1 ∧ (Ψ p).2 ≤ (Ψ p').2 by
    obtain ⟨Ψ, hΨ⟩ := key
    refine ⟨Ψ, fun p p' => ?_⟩
    have := O.rel_iff (p := (p : M)) (q := p') p.2
    rw [hΨ] at this
    rw [Ne, Subtype.ext_iff]
    exact this
  cases b
  · replace tr : Trap (antipodal A) (-ε) z D K := tr
    have hDU : D ∪ K ⊆ deBTZ A T := fun u hu => hDK hu fun hz => hzr (by
      have := tr.reg hu; rw [regDeSitter_antipodal, hz] at this; exact this)
    obtain ⟨Ψ, hΨ⟩ := tr.product O.antipodal hU (fun p hp => (endData_past hA hε hT hc hx hs p hp).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      hzU hz2 (by rwa [regDeSitter_antipodal]) hDU (fun p hp => (extEndsAt_false hε).1 (hends p hp)) fun p hp => by
        obtain ⟨⟨x, h1, h2, -⟩, -⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs (hle p hp).1 (hle p hp).2
        exact ⟨x, isEnd_ne hA hT hE h1, isEnd_notMem hA hT h1, extPastEndOn_antipodal hε h2⟩
    refine ⟨Ψ.trans ((Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)), fun p p' => ?_⟩
    rw [← le_antipodal hε]
    refine (hΨ p' p).trans ?_
    show _ ↔ (Ψ p).1 = (Ψ p').1 ∧ -(Ψ p).2 ≤ -(Ψ p').2
    rw [neg_le_neg_iff, eq_comm]
  · replace tr : Trap A ε z D K := tr
    have hDU : D ∪ K ⊆ deBTZ A T := fun u hu => hDK hu fun hz => hzr (hz ▸ tr.reg hu)
    refine tr.product O hU (fun p hp => (endData_future hA hε hT hc hx hs p hp).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
      hzU hz2 hzr hDU hends fun p hp => ?_
    obtain ⟨-, x, h1, h2, -⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs (hle p hp).1 (hle p hp).2
    exact ⟨x, isEnd_ne hA hT hE h1, isEnd_notMem hA hT h1, h2⟩

/-- `product_of_isolated`, the shape only: under the same hypotheses `T°` is an open annulus. -/
theorem annulus_of_isolated (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (h : IsIsolatedEnd A T b z) : IsOpenAnnulus (deBTZ A T) := by
  obtain ⟨Ψ, -⟩ := product_of_isolated hA hε hT hc hx hs h
  exact ⟨(deBTZ_topology hA hT).1, ⟨Ψ⟩⟩

/-- **An end of `T°` is isolated, or on a component of the non-isolated photons** (that this component is a circle is not said), under (H) of the module docstring: for each sign `b`, either
there is an isolated end of sign `b`, which is the end of sign `b` of all of `T°`, or `T` is fibred over a component `Z ⊆ frontier T`. No photon of degree
`≥ 4`. -/
theorem end_cases (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ¬ HasClosedExtLeafIn A ε T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (b : Bool) :
    (∃ z, IsIsolatedEnd A T b z ∧ ∀ p ∈ deBTZ A T, ExtEndsAt A b ε p z) ∨
      ∃ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧ ExtRegionOver A T Z b ε := by
  obtain ⟨p, hpT, hp⟩ := LeafEndsGeneral.exists_regular hA hT hs
  have hz : ∃ z, IsEnd A T b z := by
    obtain ⟨⟨z, h1, -⟩, x, h2, -⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs hpT (Or.inl hp)
    cases b
    · exact ⟨x, h2⟩
    · exact ⟨z, h1⟩
  obtain ⟨z, hz⟩ := hz
  suffices h : IsIsolatedEnd A T b z ∨ ∃ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
      ExtRegionOver A T Z b ε from h.imp_left fun h => ⟨z, h, h.ends hA hε hT hc hx hs⟩
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (isIsolatedEnd_of_btz h1 h2)
  · obtain ⟨h3, h4, h5⟩ := LeafEndsNoTachyon.boundary_component hA hhd hT h1 h2
    rcases h5 with ⟨-, L, _, C, hC, ht⟩ | ⟨h5, -⟩
    · refine Or.inl ⟨h1.1, ?_⟩
      cases b
      · exact ⟨L, inferInstance, C, hC, Or.inr ht⟩
      · exact ⟨L, inferInstance, C, hC, Or.inr ht⟩
    · exact Or.inr ⟨_, h5, h4, extRegionOver hA hhd hε hT hc hx hs h5 ⟨z, ⟨h3, h1.1⟩, h2⟩⟩

end Isolated

/-! ## 6. The filling of the ends, and the shapes -/

section Fill

open EndsFrontier AnnulusFill HSAnnulusFill

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] {U T : Set M} {x y : M}

/-- **One point put back**: `T` open and connected in a compact surface, `T ∖ {x}` an open annulus, `x ∈ T`, `frontier T ≠ ∅`; then `T` is an open disc. -/
theorem isOpenDisk_of_diff_singleton (hM : IsTopologicalSurface M) (hTo : IsOpen T) (hx : x ∈ T) (hU : IsOpenAnnulus (T \ {x}))
    (hf : (frontier T).Nonempty) : IsOpenDisk T := by
  haveI := hM.t2Space
  have hins : insert x (T \ {x}) = T := by rw [insert_sdiff_singleton, insert_eq_of_mem hx]
  have ho : IsOpen (insert x (T \ {x})) := by rw [hins]; exact hTo
  have hxcl : x ∈ closure (T \ {x}) := mem_closure_of_near hM (by
    filter_upwards [hTo.mem_nhds hx] with q hq hqx using ⟨hq, hqx⟩)
  have hp : IsPuncture (T \ {x}) x := ⟨fun h => h.2 rfl, hxcl, ho, fun e ⟨h1, h2⟩ => by
    have hcK : IsCompact (closure (T \ {x})) := isClosed_closure.isCompact
    have hW : insert x (T \ {x}) ∩ frontier (T \ {x}) ⊆ {x} := by
      rw [hU.1.frontier_eq]
      rintro z ⟨hz | hz, hz'⟩
      · exact hz
      · exact (hz'.2 hz).elim
    obtain ⟨z, hz⟩ := hf
    rw [hTo.frontier_eq] at hz
    have hzx : z ≠ x := fun h => hz.2 (h ▸ hx)
    have hzc : z ∈ closure (T \ {x}) := by
      have : closure T = closure (T \ {x}) := by
        conv_lhs => rw [← hins, insert_eq, closure_union, isClosed_singleton.closure_eq]
        exact union_eq_self_of_subset_left (singleton_subset_iff.2 hxcl)
      exact this ▸ hz.1
    have hzf : z ∈ frontier (T \ {x}) := by rw [hU.1.frontier_eq]; exact ⟨hzc, fun h => hz.2 h.1⟩
    rw [frontier_eq_union_annulusEnd hU.1 e, annulusEnd_eq_singleton hU.1 hcK e h1 ho (mem_insert _ _) hW,
      annulusEnd_eq_singleton hU.1 hcK e h2 ho (mem_insert _ _) hW] at hzf
    exact hzx (by simpa using hzf)⟩
  have := hp.isOpenDisk isClosed_closure.isCompact hU
  rwa [hins] at this

/-- **Two points put back**: `U` an open annulus in a compact surface, containing a punctured neighbourhood of `x` and of `y`, `x ≠ y`, both outside
`U`. Then `closure U = U ∪ {x, y}` is open, and homeomorphic to the sphere. -/
theorem sphere_of_two_near (hM : IsTopologicalSurface M) (hU : IsOpenAnnulus U) (hxy : x ≠ y) (hxU : x ∉ U) (hyU : y ∉ U)
    (hx : ∀ᶠ q in 𝓝 x, q ≠ x → q ∈ U) (hy : ∀ᶠ q in 𝓝 y, q ≠ y → q ∈ U) :
    closure U = insert y (insert x U) ∧ IsOpen (closure U) ∧ Nonempty (closure U ≃ₜ Sph2) := by
  haveI := hM.t2Space
  have hcK : IsCompact (closure U) := isClosed_closure.isCompact
  have hmem : ∀ {z}, z ∉ U → (∀ᶠ q in 𝓝 z, q ≠ z → q ∈ U) → z ∈ frontier U := fun hz h => by
    rw [hU.1.frontier_eq]; exact ⟨mem_closure_of_near hM h, hz⟩
  have key : ∀ {z w}, z ≠ w → z ∉ U → w ∉ U → (∀ᶠ q in 𝓝 z, q ≠ z → q ∈ U) → (∀ᶠ q in 𝓝 w, q ≠ w → q ∈ U) → IsPuncture U z := by
    intro z w hzw hz hw h h'
    have ho := isOpen_insert_of_near hU.1 h
    refine ⟨hz, mem_closure_of_near hM h, ho, fun e ⟨h1, h2⟩ => ?_⟩
    have hW : insert z U ∩ frontier U ⊆ {z} := by
      rw [hU.1.frontier_eq]
      rintro q ⟨hq | hq, hq'⟩
      · exact hq
      · exact (hq'.2 hq).elim
    have hwf := hmem hw h'
    rw [frontier_eq_union_annulusEnd hU.1 e, annulusEnd_eq_singleton hU.1 hcK e h1 ho (mem_insert _ _) hW,
      annulusEnd_eq_singleton hU.1 hcK e h2 ho (mem_insert _ _) hW] at hwf
    exact hzw.symm (by simpa using hwf)
  obtain ⟨h1, h2, ⟨g⟩⟩ := (key hxy hxU hyU hx hy).sphere (key hxy.symm hyU hxU hy hx) hxy hcK hU
  exact ⟨h1, h2, ⟨g.trans sph2Homeomorph.symm⟩⟩

end Fill

section Shapes

open RegionAnnulus LeafEndsNoTachyon

universe u

variable {M : Type u} [TopologicalSpace M] [CompactSpace M] {A : SingularHSStructure M} {T : Set M} {ε : ℝ} {b : Bool} {x y z : M}

/-- **The regions with two isolated ends.** Under the hypotheses of `product_of_isolated`, if `x` is an isolated end of `T` of sign `−` and `y` one of sign
`+`: `T°` is an open annulus, `closure T° = T° ∪ {x, y}` is open and is a sphere. If `M` is connected, it is a sphere and `T° = M ∖ {x, y}`. -/
theorem two_isolated (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (h : IsIsolatedEnd A T false x) (h' : IsIsolatedEnd A T true y) :
    x ≠ y ∧ IsOpenAnnulus (deBTZ A T) ∧ closure (deBTZ A T) = insert y (insert x (deBTZ A T)) ∧ IsOpen (closure (deBTZ A T)) ∧
      Nonempty (closure (deBTZ A T) ≃ₜ Sph2) ∧ (ConnectedSpace M → deBTZ A T = {x, y}ᶜ ∧ Nonempty (M ≃ₜ Sph2)) := by
  have hE := h.isEnd hT
  have hE' := h'.isEnd hT
  have hxy : x ≠ y := isEnd_ne hA hT hE' hE
  have hU := annulus_of_isolated hA hε hT hc hx hs h
  have h1 := isEnd_notMem hA hT hE
  have h2 := isEnd_notMem hA hT hE'
  obtain ⟨h3, h4, ⟨g⟩⟩ := sphere_of_two_near hA.1 hU hxy h1 h2 (h.near hA hT) (h'.near hA hT)
  refine ⟨hxy, hU, h3, h4, ⟨g⟩, fun _ => ?_⟩
  have hu : closure (deBTZ A T) = univ := IsClopen.eq_univ ⟨isClosed_closure, h4⟩ ⟨x, by rw [h3]; simp⟩
  refine ⟨?_, ⟨(Homeomorph.Set.univ M).symm.trans ((Homeomorph.setCongr hu.symm).trans g)⟩⟩
  ext w
  have hw : w ∈ insert y (insert x (deBTZ A T)) := h3 ▸ hu ▸ mem_univ w
  constructor
  · rintro hw' (rfl | rfl)
    · exact h1 hw'
    · exact h2 hw'
  · intro hw'
    rcases hw with rfl | rfl | hw
    · exact absurd (Or.inr rfl) hw'
    · exact absurd (Or.inl rfl) hw'
    · exact hw

/-- **The shape of a region with a BTZ-like point**, under (H) of the module docstring: an open disc with exactly one, or a closed and open sphere with exactly two, one past `x` and one
future `y`. Neither the degrees of the photons nor the cited classification of `1`-manifolds is used. -/
theorem shape_of_btz (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (h : ∃ x ∈ T, A.IsBTZLikeAt x) :
    (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∨
      (IsClosed T ∧ Nonempty (T ≃ₜ Sph2) ∧ ∃ x y, x ≠ y ∧ IsBTZOfSign A false x ∧ IsBTZOfSign A true y ∧
        {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y}) := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hsub := fun b => ExtLeafProduct.subsingleton_btz hA hε hT hc hx hs b
  obtain ⟨x, hxT, hxB⟩ := h
  obtain ⟨b, hb⟩ := isBTZLikeAt_iff.1 hxB
  have hend := isIsolatedEnd_of_btz hxT hb
  have hU := annulus_of_isolated hA hε hT hc hx hs hend
  by_cases h2 : ∃ y ∈ T, IsBTZOfSign A (!b) y
  · right
    obtain ⟨y, hyT, hy⟩ := h2
    have hend' := isIsolatedEnd_of_btz hyT hy
    have hset : ∀ x y, x ∈ T → y ∈ T → IsBTZOfSign A false x → IsBTZOfSign A true y → {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y} := by
      intro x y hxT hyT h1 h2
      ext w
      constructor
      · rintro ⟨hw, hw'⟩
        obtain ⟨c, hc'⟩ := isBTZLikeAt_iff.1 hw'
        cases c
        · exact Or.inl (hsub false ⟨hw, hc'⟩ ⟨hxT, h1⟩)
        · exact Or.inr (hsub true ⟨hw, hc'⟩ ⟨hyT, h2⟩)
      · rintro (rfl | rfl)
        · exact ⟨hxT, isBTZLikeAt_iff.2 ⟨_, h1⟩⟩
        · exact ⟨hyT, isBTZLikeAt_iff.2 ⟨_, h2⟩⟩
    have key : ∀ x y, x ∈ T → y ∈ T → IsBTZOfSign A false x → IsBTZOfSign A true y →
        IsClosed T ∧ Nonempty (T ≃ₜ Sph2) ∧ ∃ x y, x ≠ y ∧ IsBTZOfSign A false x ∧ IsBTZOfSign A true y ∧
          {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y} := by
      intro x y hxT hyT h1 h2
      obtain ⟨h3, -, h4, -, ⟨g⟩, -⟩ := two_isolated hA hε hT hc hx hs (isIsolatedEnd_of_btz hxT h1) (isIsolatedEnd_of_btz hyT h2)
      have hS := hset x y hxT hyT h1 h2
      have : closure (deBTZ A T) = T := by
        rw [h4]
        ext w
        constructor
        · rintro (rfl | rfl | hw)
          exacts [hyT, hxT, hw.1]
        · intro hw
          by_cases hwB : A.IsBTZLikeAt w
          · have : w ∈ ({x, y} : Set M) := hS ▸ ⟨hw, hwB⟩
            rcases this with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hw, hwB⟩)
      exact ⟨this ▸ isClosed_closure, ⟨(Homeomorph.setCongr this.symm).trans g⟩, x, y, h3, h1, h2, hS⟩
    cases b
    · exact key x y hxT hyT hb hy
    · exact key y x hyT hxT hy hb
  · left
    push Not at h2
    have huniq : ∀ y, y ∈ T ∧ A.IsBTZLikeAt y → y = x := fun y ⟨hy, hyB⟩ => by
      obtain ⟨c, hc'⟩ := isBTZLikeAt_iff.1 hyB
      rcases eq_or_ne c b with rfl | hne
      · exact hsub c ⟨hy, hc'⟩ ⟨hxT, hb⟩
      · exact absurd hc' (by rw [Bool.eq_not_of_ne hne]; exact h2 y hy)
    refine ⟨isOpenDisk_of_diff_singleton hA.1 hTo hxT ?_ ?_, x, ⟨hxT, hxB⟩, huniq⟩
    · have : deBTZ A T = T \ {x} := by
        ext y
        exact ⟨fun hy => ⟨hy.1, fun e => hy.2 (e ▸ hxB)⟩, fun hy => ⟨hy.1, fun e => hy.2 (huniq y ⟨hy.1, e⟩)⟩⟩
      rwa [this] at hU
    · obtain ⟨p, hpT, hp⟩ := LeafEndsGeneral.exists_regular hA hT hs
      obtain ⟨⟨z, h3, -⟩, w, h4, -⟩ := LeafEndsGeneral.leaf_ends hA hε hT hc hx hs hpT (Or.inl hp)
      have : ∃ z, IsEnd A T (!b) z := by
        cases b
        · exact ⟨z, h3⟩
        · exact ⟨w, h4⟩
      obtain ⟨z, ⟨h5, h6⟩ | ⟨h5, -⟩⟩ := this
      · exact absurd h6 (h2 z h5)
      · exact ⟨z, h5⟩

/-- **The regions with two isolated ends, one by one**, `M` connected, `x` the past end and `y` the future one: `M` is a sphere and `T ∪ {x, y} = M`. If `x` and `y` are
both extreme (not in `T`), `T` is an open annulus; if one is in `T` and the other is not, `T` is an open disc; if both are in `T`, `T = M`. -/
theorem shapes_two_isolated [ConnectedSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (h : IsIsolatedEnd A T false x) (h' : IsIsolatedEnd A T true y) :
    Nonempty (M ≃ₜ Sph2) ∧ x ≠ y ∧ T ∪ {x, y} = univ ∧ (x ∉ T → y ∉ T → IsOpenAnnulus T) ∧ (x ∈ T → y ∉ T → IsOpenDisk T) ∧
      (x ∉ T → y ∈ T → IsOpenDisk T) ∧ (x ∈ T → y ∈ T → T = univ) := by
  obtain ⟨hxy, hU, -, -, -, h1⟩ := two_isolated hA hε hT hc hx hs h h'
  obtain ⟨h2, h3⟩ := h1 inferInstance
  have h4 : T ∪ {x, y} = univ := eq_univ_of_forall fun w => by
    by_cases hw : w ∈ ({x, y} : Set M)
    · exact Or.inr hw
    · exact Or.inl (show w ∈ deBTZ A T from h2 ▸ hw).1
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hnB : ∀ {b z}, IsIsolatedEnd A T b z → z ∈ T → A.IsBTZLikeAt z := fun h hz => isBTZLikeAt_iff.2 ⟨_, (h.mem_iff hT).1 hz⟩
  have hB : ∀ w ∈ T, A.IsBTZLikeAt w → w = x ∨ w = y := fun w _ hw => by
    by_contra hn
    exact (show w ∈ deBTZ A T from h2 ▸ hn).2 hw
  have disk : ∀ {w w' : M}, w ∈ T → w' ∉ T → w' ∈ closure T → A.IsBTZLikeAt w → (∀ v ∈ T, A.IsBTZLikeAt v → v = w ∨ v = w') → IsOpenDisk T := by
    intro w w' h5 h6 h7 h8 h9
    have : deBTZ A T = T \ {w} := by
      ext v
      refine ⟨fun hv => ⟨hv.1, fun e => hv.2 (e ▸ h8)⟩, fun hv => ⟨hv.1, fun e => ?_⟩⟩
      exact (h9 v hv.1 e).elim hv.2 fun e' => h6 (e' ▸ hv.1)
    rw [this] at hU
    exact isOpenDisk_of_diff_singleton hA.1 hTo h5 hU ⟨w', by rw [hTo.frontier_eq]; exact ⟨h7, h6⟩⟩
  refine ⟨h3, hxy, h4, fun h5 h6 => ?_, fun h5 h6 => disk h5 h6 h'.1 (hnB h h5) hB,
    fun h5 h6 => disk h6 h5 h.1 (hnB h' h6) fun v hv hv' => (hB v hv hv').symm, fun h5 h6 => ?_⟩
  · have : deBTZ A T = T := sdiff_eq_left.2 (Set.disjoint_left.2 fun w hw hw' => (hB w hw hw').elim (fun e => h5 (e ▸ hw)) fun e => h6 (e ▸ hw))
    rwa [this] at hU
  · rw [← h4]; exact (union_eq_self_of_subset_right (by rintro w (rfl | rfl); exacts [h5, h6])).symm

/-- **The BTZ-like point put back in a region beside a circle of photons** (`GX.ExtLeafProduct.ExtRegionOver`): `T` is an open disc if it has a BTZ-like point, `Z` is a
circle and `frontier T` is not empty. The source is `probe_disc` of AUDIT-1 of `T-bbs-ext-leaf-product`. -/
theorem isOpenDisk_of_over {Z : Set M} (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : ExtRegionOver A T Z b ε)
    (hc : Nonempty (Z ≃ₜ Circle)) (hxT : x ∈ T) (hx : A.IsBTZLikeAt x) (hf : (frontier T).Nonempty) : IsOpenDisk T := by
  have hU := h.annulus hc
  have he : deBTZ A T = T \ {x} := by
    ext y
    exact ⟨fun hy => ⟨hy.1, fun e => hy.2 (e ▸ hx)⟩, fun hy => ⟨hy.1, fun e => hy.2 (h.btz.1 ⟨hy.1, e⟩ ⟨hxT, hx⟩)⟩⟩
  rw [he] at hU
  exact isOpenDisk_of_diff_singleton hA.1 (hA.isOpen_of_mem_dsRegions hT) hxT hU hf

/-- **The shape beside one circle.** Under (H) of the module docstring, no photon having degree `≥ 4`: if the closure of `T` meets a component `Z` of the non-isolated photons which is a circle, `T` is an open annulus without BTZ-like point or an
open disc with exactly one. Only this `Z` is asked to be a circle: no cited input when `Z` is given, as in `bbsprop:hyphyp`. -/
theorem shape_of_adjacent {Z : Set M} (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hx : ¬ HasClosedExtLeafIn A ε T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hm : (Z ∩ closure T).Nonempty) (hcirc : Nonempty (Z ≃ₜ Circle)) :
    (IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∨ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) := by
  haveI := hA.1.t2Space
  obtain ⟨b, hb⟩ := exists_sign hA hhd hT hZ hm
  have hR := extRegionOver hA hhd hε hT hc hx hs hZ hb
  by_cases h : ∃ x ∈ T, A.IsBTZLikeAt x
  · obtain ⟨x, hxT, hxB⟩ := h
    refine Or.inr ⟨isOpenDisk_of_over hA hT hR hcirc hxT hxB ?_, x, ⟨hxT, hxB⟩, fun y hy => hR.btz.1 hy ⟨hxT, hxB⟩⟩
    obtain ⟨z, hz, hzT⟩ := hm
    obtain ⟨w, hw, hw'⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
    rw [(hA.isOpen_of_mem_dsRegions hT).frontier_eq]
    refine ⟨z, hzT, fun h' => ?_⟩
    exact PhotonSides.notMem_dsPart_of_photon (connectedComponentIn_subset _ _ (hw' ▸ hz)) (PhotonSides.dsRegions_subset hT h')
  · push Not at h
    refine Or.inl ⟨?_, h⟩
    have := hR.annulus hcirc
    rwa [show deBTZ A T = T from sdiff_eq_left.2 (Set.disjoint_left.2 h)] at this

/-- **The three shapes**: an open annulus without BTZ-like point; an open disc with exactly one; closed (and open, as every region) and homeomorphic to the sphere, with
exactly two BTZ-like points, one past and one future. -/
def HasShape (A : SingularHSStructure M) (T : Set M) : Prop :=
  (IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∨ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∨
    (IsClosed T ∧ Nonempty (T ≃ₜ Sph2) ∧ ∃ x y, x ≠ y ∧ IsBTZOfSign A false x ∧ IsBTZOfSign A true y ∧
      {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y})

/-- **The shape of a de Sitter region with tachyons.** `Σ` a compact singular HS-surface; `ε = ±1`; `T` a de Sitter region that contains neither a closed causal curve
nor a closed extended `ε`-leaf, for this one `ε`; every singular point of `T` is BTZ-like or in `S₂`; if no end of `T` is isolated: no photon has degree `≥ 4`, and the components of the non-isolated photons in `frontier T` are
circles. Then `T` is an open annulus without BTZ-like point, or an open disc with exactly one, or closed and open, homeomorphic to the
sphere, with exactly two, one past and one future. -/
theorem dsShape (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hC : (∀ b z, ¬ IsIsolatedEnd A T b z) → (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧
      ∀ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T → Nonempty (Z ≃ₜ Circle)) :
    HasShape A T := by
  by_cases h : ∃ x ∈ T, A.IsBTZLikeAt x
  · exact Or.inr (shape_of_btz hA hε hT hc hx hs h)
  left
  push Not at h
  refine ⟨?_, h⟩
  have hTT : deBTZ A T = T := sdiff_eq_left.2 (Set.disjoint_left.2 h)
  rw [← hTT]
  by_cases hi : ∀ b z, ¬ IsIsolatedEnd A T b z
  · obtain ⟨hhd, hcirc⟩ := hC hi
    obtain ⟨Z, hZ, h1, h2⟩ := (end_cases hA hhd hε hT hc hx hs true).resolve_left fun ⟨z, hz, _⟩ => hi _ _ hz
    exact h2.annulus (hcirc Z hZ fun z hz => (h1 hz).1)
  · push Not at hi
    obtain ⟨b, z, hz⟩ := hi
    exact annulus_of_isolated hA hε hT hc hx hs hz

/-- **(I1), with tachyons**, the components of the non-isolated photons being circles. `Σ` compact and connected, no photon of degree `≥ 4`; every de Sitter region
contains no closed causal curve, no closed extended `ε`-leaf for one of the two `ε` (which may depend on the region), and only BTZ-like points and points of
`S₂` as singular points. -/
theorem dsShapes_of_circles [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧ ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) :
    ThierryAssembly.DSShapes A ∧ ThierryAssembly.DSShapesPrinted A := by
  have key : ∀ T ∈ A.dsRegions, HasShape A T := fun T hT => by
    obtain ⟨hc, ⟨ε, hε, hx⟩, hs⟩ := h T hT
    exact dsShape hA hε hT hc hx hs fun _ => ⟨hhd, fun Z hZ _ => hC Z hZ⟩
  constructor
  · intro T hT
    refine (key T hT).imp_right (Or.imp_right ?_)
    rintro ⟨h1, -, x, y, h2, -, -, h3⟩
    exact ⟨IsClopen.eq_univ ⟨h1, hA.isOpen_of_mem_dsRegions hT⟩ (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty,
      by rw [h3, encard_pair h2]⟩
  · intro T hT
    rcases key T hT with ⟨h1, h2⟩ | ⟨h1, x, h2, h3⟩ | ⟨-, h1, x, y, h2, -, -, h3⟩
    · have : {x | x ∈ T ∧ A.IsBTZLikeAt x} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => h2 x hx.1 hx.2
      rw [this, encard_empty]
      exact ⟨Or.inl h1, by simp, fun h => by simp at h, fun h => by simp at h⟩
    · have : {x | x ∈ T ∧ A.IsBTZLikeAt x} = {x} := subset_antisymm (fun y hy => h3 y hy) (singleton_subset_iff.2 h2)
      rw [this, encard_singleton]
      exact ⟨Or.inr (Or.inl h1), one_le_two, fun h => absurd h (by norm_num), fun _ => h1⟩
    · rw [h3, encard_pair h2]
      exact ⟨Or.inr (Or.inr h1), le_rfl, fun _ => h1, fun h => absurd h (by norm_num)⟩

/-- **(I1), with tachyons, from the cited input** `CompactOneManifoldInput` (DEC-295) in place of the circles. -/
theorem dsShapes [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧ ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hI : CompactOneManifoldInput.{u}) : ThierryAssembly.DSShapes A ∧ ThierryAssembly.DSShapesPrinted A := by
  haveI := hA.1.t2Space
  exact dsShapes_of_circles hA hhd h fun Z hZ => ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2

omit [CompactSpace M] in
/-- The hypotheses on every region from those on the surface (`GX.LeafEndsGeneral.Hyps`). -/
theorem region_hyps (h : LeafEndsGeneral.Hyps A) : ∀ T ∈ A.dsRegions,
    (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun T hT => by
  obtain ⟨h1, h2, h3⟩ := h.conclusion.2 T hT
  exact ⟨h1, ⟨1, one_pow 2, (h3 1 (one_pow 2)).1⟩, h2⟩

/-- **(I1) in the convention of record, without the hypothesis on closed extended leaves.** `Σ` closed, connected and causal
(`IsClosedCausalHSSurface`), positive in the convention of record (`IsPositiveGlue`); every singular point in `dS²(Σ)` BTZ-like or in `S₂`, and the points of `S₂` of non-trivial holonomy (DEC-323);
the cited input. Then the shapes, in the form of `bbsthm:thierry` and in that of the corollary. -/
theorem dsShapes_of_positive (hS : HyphypNonPositive.IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x ∨ x ∈ sTwo A) (hh : ∀ x ∈ sTwo A, CycleReturn.HasHolonomyAt A x)
    (hI : CompactOneManifoldInput.{u}) : ThierryAssembly.DSShapes A ∧ ThierryAssembly.DSShapesPrinted A := by
  haveI := hS.connectedSpace
  exact dsShapes hS.isSingularHSSurface (PhotonSides.not_highDegree_of_isCausal hS.isCausal)
    (region_hyps (TachyonCycle.hyps_of_positive hS.isSingularHSSurface hS.isCausal.2 hs fun x hx =>
      ⟨hp x (sTwo_subset_sing hx), hh x hx⟩)) hI

/-- **An implication, not a proof** of `bbsthm:thierry`: under `GX.LeafEndsGeneral.Hyps`, on a compact connected singular HS-surface no photon of which has degree
`≥ 4`, (I1) and (I3) are theorems; what is left as hypotheses is (I2), `bbsprop:hyphyp` on `A` (`h2`), and the cited input `hI`. -/
theorem thierry_of_hyphyp [ConnectedSpace M] (h : LeafEndsGeneral.Hyps A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hI : CompactOneManifoldInput.{u})
    (h2 : ThierryAssembly.HyphypHolds A) : A.AtMostOneHypRegion ∧ ∃! i, ThierryAssembly.situation A i :=
  ThierryAssembly.thierry_of_inputs h.surface hhd hI (dsShapes h.surface hhd (region_hyps h) hI).1 h2 h.conclusion.1

end Shapes

/-! ## 7. Instances -/

section Instances

open RegionAnnulus LeafEndsNoTachyon

/-- **The hypotheses of `dsShape`** on a compact surface, for both `ε`, with those of its last clause without its antecedent. -/
structure Hypotheses {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (T : Set M) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  no_closed : ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn A ε T
  sing : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  circles : ∀ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T → Nonempty (Z ≃ₜ Circle)

theorem Hypotheses.shape {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T : Set M} (h : Hypotheses A T) :
    HasShape A T := by
  haveI := h.compact
  exact dsShape h.surface (one_pow 2) h.region h.no_ccc (h.no_closed 1 (one_pow 2)) h.sing fun _ => ⟨h.degrees, h.circles⟩

/-- **Instance, the annulus with a tachyon**: `HS²` with the point `[(0, 1, 0)]` of `dS²` declared singular, `T = dS²`. The circles are proved: the cited input is
not used. The hypotheses of `dsShapes_of_circles` hold too. -/
theorem instance_hsPt : Hypotheses hsPt (HS.piece 2 .deSitter) ∧ isoBasePt ∈ HS.piece 2 .deSitter ∩ sTwo hsPt ∧
    IsOpenAnnulus (HS.piece 2 .deSitter : Set (HS 2)) ∧ hsPt.dsRegions = {HS.piece 2 .deSitter} ∧
    ThierryAssembly.DSShapes hsPt ∧ ThierryAssembly.DSShapesPrinted hsPt := by
  obtain ⟨h, -, h1, h2, h3⟩ := ExtLeafProduct.instance_hsPt true
  obtain ⟨-, p2, p3⟩ := HyphypRegular.parts_declareAt (A := SingularHSStructure.ofHSSurface (HS 2)) rfl isoBasePt
  have hds : hsPt.dsRegions = {HS.piece 2 .deSitter} := by
    rw [← SingularHSStructure.dsRegions_ofHSSurface_hs2]
    show {U | ∃ x ∈ hsPt.dsPart, U = connectedComponentIn hsPt.dsPart x} = _
    rw [show hsPt.dsPart = _ from p2]; rfl
  have hcirc : ∀ Z ∈ nonisolatedComponents hsPt.photonPart, Nonempty (Z ≃ₜ Circle) := by
    rw [show hsPt.photonPart = _ from p3]; exact photonPart_global_hs2.2.2.2.2.2.2
  have hann := (h3 1 (one_pow 2)).annulus (hcirc _ h.component)
  rw [h2] at hann
  haveI := h.compact
  haveI : ConnectedSpace (HS 2) := hyps_hs2.1.connected
  refine ⟨⟨h.compact, h.surface, h.region, h.no_ccc, h.no_closed, h.sing, h.degrees, fun Z hZ _ => hcirc Z hZ⟩, h1, hann, hds,
    dsShapes_of_circles h.surface h.degrees (fun T hT => ?_) hcirc⟩
  rw [hds, mem_singleton_iff] at hT
  subst hT
  exact ⟨h.no_ccc, ⟨1, one_pow 2, h.no_closed 1 (one_pow 2)⟩, h.sing⟩

/-- **Instance, the sphere with two BTZ-like points and a tachyon**: the double of every de Sitter triangle with time-like sides, `GX.dsKite` included. `T` is the
whole surface, with a past end `x` and a future end `y`, both in `T`; the third shape holds; there is no photon, so neither the degrees nor the circles ask anything. All
the hypotheses of `dsShapes_of_positive` but the cited input hold. -/
theorem instance_dsDouble (t : DSTriangle) : let A := t.dsDoubleStructure
    Hypotheses A univ ∧ A.dsRegions = {univ} ∧ (sTwo A).Nonempty ∧ A.photonPart = ∅ ∧
      (∃ x y, IsIsolatedEnd A univ false x ∧ IsIsolatedEnd A univ true y ∧ IsBTZOfSign A false x ∧ IsBTZOfSign A true y ∧
        {w | A.IsBTZLikeAt w} = {x, y} ∧ deBTZ A univ = {x, y}ᶜ) ∧ Nonempty (t.DSDouble ≃ₜ Sph2) ∧
      ThierryAssembly.DSShapes A ∧ ThierryAssembly.DSShapesPrinted A ∧
      HyphypNonPositive.IsClosedCausalHSSurface A ∧ A.IsPositiveGlue ∧ (∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x ∨ x ∈ sTwo A) ∧
      ∀ x ∈ sTwo A, CycleReturn.HasHolonomyAt A x := by
  intro A
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := TachyonCycle.dsDouble_instance t
  obtain ⟨-, ⟨g⟩, hcaus, hpg, -, -, -, -, -, -, -, -, -, -, hds⟩ := t.double_thierryWhiteBlack
  haveI : ConnectedSpace t.DSDouble := g.symm.surjective.connectedSpace g.symm.continuous
  have hT : univ ∈ A.dsRegions := by rw [show A.dsRegions = {univ} from h4]; exact mem_singleton _
  have hP : A.photonPart = ∅ := eq_empty_iff_forall_notMem.2 fun x hx =>
    PhotonSides.notMem_dsPart_of_photon hx (by rw [show A.dsPart = univ from hds]; exact mem_univ x)
  have hno : nonisolatedComponents A.photonPart = ∅ := eq_empty_iff_forall_notMem.2 fun Z ⟨x, hx, _⟩ => by
    have h1 : x ∈ A.photonPart := hx.1
    rw [hP] at h1; exact h1
  have hH : Hypotheses A univ := ⟨h1, h2, hT, fun ⟨γ, h, _⟩ => h3 ⟨γ, h⟩, h8, fun x hx => h5 x hx.2,
    fun x _ hx => by rw [hP] at hx; exact hx.elim, fun Z hZ => by rw [hno] at hZ; exact hZ.elim⟩
  have hs : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → t.DSDouble, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∃ ε : ℝ, ε ^ 2 = 1 ∧ ¬ HasClosedExtLeafIn A ε T) ∧ ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun T hT => by
    rw [show A.dsRegions = {univ} from h4, mem_singleton_iff] at hT
    subst hT
    exact ⟨hH.no_ccc, ⟨1, one_pow 2, h8 1 (one_pow 2)⟩, hH.sing⟩
  obtain ⟨k1, k2⟩ := dsShapes_of_circles h2 hH.degrees hs (fun Z hZ => by rw [hno] at hZ; exact hZ.elim)
  refine ⟨hH, h4, h6, hP, ?_, ⟨g⟩, k1, k2, ⟨h2, h1, inferInstance, hcaus⟩, hpg, fun x hx _ => h5 x hx, fun x hx => (h7 x hx).2⟩
  obtain ⟨p, hpT, hp⟩ := LeafEndsGeneral.exists_regular h2 hT hH.sing
  obtain ⟨⟨y, h9, -⟩, x, h10, -⟩ := LeafEndsGeneral.leaf_ends h2 (one_pow 2) hT hH.no_ccc (h8 1 (one_pow 2)) hH.sing hpT (Or.inl hp)
  have hnf : ∀ {z : t.DSDouble}, z ∉ frontier (univ : Set t.DSDouble) := fun {z} h => by rw [frontier_univ] at h; exact h
  replace h9 : IsBTZOfSign A true y := (h9.resolve_right fun h => hnf h.1).2
  replace h10 : IsBTZOfSign A false x := (h10.resolve_right fun h => hnf h.1).2
  have e1 := isIsolatedEnd_of_btz (mem_univ x) h10
  have e2 := isIsolatedEnd_of_btz (mem_univ y) h9
  obtain ⟨-, -, -, -, -, h11⟩ := two_isolated h2 (one_pow 2) hT hH.no_ccc (h8 1 (one_pow 2)) hH.sing e1 e2
  have h12 := (h11 inferInstance).1
  refine ⟨x, y, e1, e2, h10, h9, ?_, h12⟩
  have : {w | A.IsBTZLikeAt w} = (deBTZ A univ)ᶜ := by rw [deBTZ, ← compl_eq_univ_sdiff, compl_compl]
  rw [this, h12, compl_compl]

/-- Without point of `S₂` in `T` there is no closed extended leaf in `T`. -/
theorem no_closed_of_btz {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T : Set M} {ε : ℝ} (hA : IsSingularHSSurface M A)
    (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : ¬ HasClosedExtLeafIn A ε T := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  rintro ⟨y, hy, -, x, hx, h, -⟩
  have hxT := (mem_region_iff hε hT h).1 hy
  obtain ⟨b, hb⟩ := isBTZLikeAt_iff.1 (hs x ⟨hxT, sTwo_subset_sing hx⟩)
  exact IsEnd.notMem_sTwo hA hT (b := b) (Or.inl ⟨hxT, hb⟩) hx

/-- **Instance, the disc**: the suspension of every BTZ-like circle, with the region `T` of its apex `p̄`. `T` contains no point of `S₂`. -/
theorem instance_btz {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool}
    (hC : C.HasType (cond b .btzPast .btzFuture)) :
    haveI := C.nonempty
    ∃ T, Hypotheses Δ.suspStructure T ∧ BiSusp.north L ∈ T ∧ Δ.suspStructure.IsBTZLikeAt (BiSusp.north L) ∧ IsOpenDisk T := by
  haveI := C.nonempty
  obtain ⟨T, h, h1, h2, h3⟩ := RegionShapes.instance_btz Δ hC
  exact ⟨T, ⟨h.compact, h.surface, h.region, h.no_ccc, fun ε hε => no_closed_of_btz h.surface hε h.region h.btz,
    fun x hx => Or.inl (h.btz x hx), h.degrees, h.circles⟩, h1, h2, h3⟩

/-- **Instance, an extreme end**: the suspension of every extreme BTZ-like circle has a region `T` with `p̄` as isolated end, not in `T`, and all the hypotheses of
`product_of_isolated` for both `ε`; so `T° = T` is an open annulus. `T` contains no singular point. -/
theorem instance_extreme {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    haveI := C.nonempty
    ∃ T ∈ Δ.suspStructure.dsRegions, IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ CompactSpace (BiSusp L) ∧
      (¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      (∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn Δ.suspStructure ε T) ∧ T ∩ Δ.suspStructure.sing = ∅ ∧
      IsIsolatedEnd Δ.suspStructure T b (BiSusp.north L) ∧ BiSusp.north L ∉ T ∧ IsOpenAnnulus T := by
  haveI := C.nonempty
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  have h := LeafEndsNoTachyon.hyps_susp Δ (Or.inl hp.le)
  haveI := h.compact
  obtain ⟨T, hT, hE, -⟩ := exists_end_north Δ (Or.inr (Or.inl hC)) (one_pow 2)
  obtain ⟨hc, hs, -⟩ := h.conclusion.2 T hT
  have hx := fun ε (hε : ε ^ 2 = 1) => no_closed_of_btz h.surface hε hT hs
  have hty : cond b (Δ.suspStructure.IsFutureBTZLikeAt (BiSusp.north L)) (Δ.suspStructure.IsPastBTZLikeAt (BiSusp.north L)) := by
    cases b
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, Or.inr hC⟩
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, Or.inr hC⟩
  have hNP := (PhotonSides.extremeBTZ_germ Δ.isApexLink_north hC).1
  have hN : BiSusp.north L ∉ T := fun h' => PhotonSides.notMem_dsPart_of_photon hNP (PhotonSides.dsRegions_subset hT h')
  have hI : IsIsolatedEnd Δ.suspStructure T b (BiSusp.north L) := ⟨hE.elim (fun h' => absurd h'.1 hN) fun h' => h'.1.1, hty⟩
  have hsing : T ∩ Δ.suspStructure.sing = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx' => ?_
    obtain ⟨L', _, C', hC', ht'⟩ := hs x hx'
    have hxd := PhotonSides.dsRegions_subset hT hx'.1
    have h1 := hx'.2
    rw [(susp_basic Δ).2.2.2] at h1
    rcases h1 with rfl | rfl
    · exact hN hx'.1
    · refine PhotonSides.notMem_dsPart_of_photon (Δ.isApexLink_south.mem_photonPart_iff_minkQ.2 ?_) hxd
      rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_eq_minkB]
      have h2 := hp
      rw [Causal.Flat.minkQ_eq_minkB] at h2
      rw [← h2]
      simp only [minkB_coords, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply]; ring
  have ha := annulus_of_isolated h.surface (one_pow 2) hT hc (hx 1 (one_pow 2)) (fun x hx => Or.inl (hs x hx)) hI
  have hTT : deBTZ Δ.suspStructure T = T := sdiff_eq_left.2 (Set.disjoint_left.2 fun x h1 ⟨_, _, _, hC', _⟩ => by
    have : x ∈ T ∩ Δ.suspStructure.sing := ⟨h1, hC'.mem_sing⟩
    rw [hsing] at this; exact this)
  exact ⟨T, hT, h.surface, h.compact, hc, hx, hsing, hI, hN, hTT ▸ ha⟩

end Instances

end GX.RegionShapesTachyon
