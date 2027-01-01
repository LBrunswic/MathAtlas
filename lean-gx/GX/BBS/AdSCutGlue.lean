import GX.BBS.AdSTachyonSpacelikeWedge
import GX.BBS.AnnulusCollar
import GX.BBS.CauchyPrinted

/-!
# The third construction of a tachyon (BBS § 3.7): `ũAdS₃` cut along the light-like half-plane `L₁⁺` in the future of `c` and glued back by a boost `γ` is a singular AdS spacetime with one singular line, `c`, space-like of degree 2; the printed criterion for its sign, in both conventions

Target `T-bbs-ads-tachyon-cut` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1283–1293. No label is marked. 0 `sorry`, standard axioms only.

> Last but not least, there is another way to construct space-like singularities of degree $2$. Given the space-like geodesic $c$, let $L_1^+$ be the
> future component of $L_1 \setminus c$. Cut along $L_1^+$, and glue back by a hyperbolic isometry $\gamma$ fixing every point in $c$. More precisely, we
> consider the singular spacetime such that for every future oriented time-like curve in $\uAdS_3 \setminus L_1^+$ terminating at $L_1^+$ at a point $x$ can
> be continued in the singular spacetime by a future oriented time-like curve starting from $\gamma x$. Once more, we obtain a singular
> AdS-spacetime containing a space-like singular line of degree $2$. We leave to the reader the proof of the following fact: the singular line is
> positive mass if and only if for every $x$ in $L_1^+$ the light-like segment $[x, \gamma x]$ is past-oriented, i.e. $\gamma$ sends every point in
> $L_1^+$ in its own causal past. (l.1283–1293)

## Main declarations (namespace `GX.CutGlueAdS`)

* **General gluing.** `IsConeGlue Δ S Λ Φ s₀ s₁`: `Λ` a line of a chart `Φ` of `ũAdS₃`, `S` a set of half-planes with boundary `Λ`, `S ∪ Λ` closed, `L` a circle whose
  developing map takes on `]s₀, s₁[`, once, the directions off `S`. `IsConeGlue.Space`: the complement of `S ∪ Λ` glued to `e(𝔢(L))`. **`IsConeGlue.coneGlue_singular`**:
  Hausdorff, a singular AdS spacetime, one singular line, no interaction. `IsConeGlue.tendsto_cls_line_iff`, for `s₁ = s₀ + 1`: `[w]` tends to a point of the line iff `w` tends
  to that point of `Λ` in `ũAdS₃`.
* **`L₁⁺`**: `nullPlane = {t = y₂, |θ| < π/2}`, `nullHalf` its half `y₂ > 0`, in the causal future of `c̃` (`nullPlane_causal`); `L₁⁺ ∪ c̃` is closed. `nullHeight` increases along
  the chronological order (`nullHeight_mono`): the past side is `< 0`, the future side `> 0`. `exists_eq_adsBoost`: `γ` is a boost, of rapidity `ζ`; on `L₁⁺` it
  multiplies `t` and `y₂` by `e^ζ` (`adsBoost_nullHalf`). **`push_iff`**: `⟨x, γ x⟩ = 1`; `γ x ≤ x` iff `ζ ≤ 0`; `x ≤ γ x` iff `0 ≤ ζ`.
* **The circle** `IsCutLine Δ ζ s₀`, `exists_isCutLine`.
* **The rule** `IsCutLine.maps_spec`: the class map `w ↦ [w]`, and `K = crossMap`, an isomorphism from an open set that contains `L₁⁺` and both sides of `L₁`, with `K w = [w]` on the
  past side and `K w = [γ w]` on the future side. **`IsCutLine.continuation`**: the printed sentence on curves; a time-like curve that ends at `x` is continued by one that
  starts at a point of `L₁⁺` iff this point is `γ x`. **`IsCutLine.unique`**: a space with two maps that satisfy the rule contains the glued space less its line, by
  exactly one map. `IsCutLine.str_unique`: on the glued space, the rule determines the structure, line included.
* **The spacetime** `IsCutLine.cut_singular`. **The criterion** `IsCutLine.criterion`, `IsCutLine.link_signs`. **Instances** `cut_instance`, `ζ = 1` and `ζ = −1`.

## The sign, derived from the rule on curves

A time-like curve crosses `L₁⁺` from the past side (`t < y₂`) to the future side, so the gluing sends the past copy into the future copy, `x ∼ γ x`. At the direction `p` of `c̃` the positive
sense crosses `L₁⁺` in the same way (`IsCutLine.side`). After one turn a developed point `w` of the future side is met as `γ⁻¹ w`: the lifted holonomy is `γ⁻¹`, the boost of
rapidity `−ζ` (`IsCutLine.hol`). It sends `(1; 0, 0)` to `(cosh ζ; 0, −sinh ζ)`, further in the positive sense iff `ζ > 0`. So `IsPositive` (this holonomy; l.739, l.915) iff `ζ > 0`, iff `γ`
sends `L₁⁺` to its causal **future**; and `IsPositiveGlue` (the gluing map, `γ`) iff `ζ < 0`, iff `γ` sends every point of `L₁⁺` in its causal **past**, as printed. Second derivation, in `dS²`:
`IsCutLine.criterion_ray`. No orientation of `c` enters.

## Hypothesis checklist: l.1283–1293

| BBS | here |
|---|---|
| « the space-like geodesic `c` », `L₁` | ⚠ the geodesic of record `c̃`; `L₁ = {t = y₂}`: SCOPE (a) |
| « the future component of `L₁ ∖ c` » | ✓ `nullHalf` |
| « a hyperbolic isometry `γ` fixing every point in `c` » | ✓ `exists_eq_adsBoost`; `γ ≠ 1`, that is `ζ ≠ 0` |
| « the singular spacetime such that … » | ✓ `maps_spec`, `continuation`, `unique`; ⚠ the space, with the line: SCOPE (b) |
| « a singular AdS-spacetime containing a space-like singular line of degree `2` » | ✓ exactly one, every link |
| « positive mass if and only if … past-oriented » | ⚠ true for `IsPositiveGlue`, false for `IsPositive`: SCOPE (c) |

## SCOPE (disclosed)

* **(a) Normalisation.** `c̃ = GX.adsInstLift` and the half-plane `t = y₂ > 0`. A general `c`, and `L₂` in the place of `L₁`, follow by isometries, not stated; the criterion is the same, by hand
  (`y₂ ↦ −y₂` replaces `ζ` by `−ζ` and reverses the positive sense). An isometry `γ` that reverses the orientation is not treated.
* **(b) The rule and the space.** `unique` takes the rule as the two maps `[·]` and `K`; that the rule on curves gives `K` near a regular point is by hand. The rule
  says nothing of the neighbourhoods of the points of `c`. Here they are those of `e(𝔢(L))`, which are those of `ũAdS₃` (`tendsto_cls_line_iff`). By hand,
  the space is the quotient of `ũAdS₃` cut open along `L₁⁺` by `x ∼ γ x`. This space is that of record by DEC-373 (a).
* **(c) « Positive ».** The author means the convention of record (OQ-179, DEC-388), so l.1290–1293 is right as printed. For `γ = 1` the line is regular in fact, both words hold of its link, and so does the criterion.
* **(d) Not here**: the light-like line (l.1443–1447), `GX.BBS.AdSPhotonCut`, and the insertion of `V` (l.1276–1278), `GX.BBS.AdSWedgeInsert`, two instances of `IsConeGlue`; a time orientation or a causality on the space, second countability.
  The boosts fix `c̃₊` too; its points are regular here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `OpenPartialHomeomorph.ofContinuousOpenRestrict`, `isProperMap_of_comp_of_t2`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover SpacelikeWedge ShiftQuotient

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The boost `B_c = HS.boost 1 c` as a linear map of `ℝ^{1,2}`. -/
local notation "𝐁" c => ((HS.boost (d := 2) 1 c : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- The direction `p = (0; 1, 0)` of `c̃` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

namespace CutGlueAdS

/-! ## 1. Maps that are isomorphisms near every point -/

section Local

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}

/-- A map that is injective on an open set `U`, and near every point of `U` an isomorphism of structures, is an isomorphism from
`U` onto an open set. -/
theorem exists_isIso_of_local [Nonempty M] {U : Set M} (hU : IsOpen U) {f : M → N} (hinj : InjOn f U)
    (h : ∀ w ∈ U, ∃ ψ : OpenPartialHomeomorph M N, w ∈ ψ.source ∧ A.IsIso B ψ ∧ ∀ᶠ w' in 𝓝 w, f w' = ψ w') :
    ∃ F : OpenPartialHomeomorph M N, F.source = U ∧ (F : M → N) = f ∧ A.IsIso B F := by
  have hc : ContinuousOn f U := fun w hw => by
    obtain ⟨ψ, h1, -, h3⟩ := h w hw
    exact ((ψ.continuousAt h1).congr (h3.mono fun _ e => e.symm)).continuousWithinAt
  have ho : IsOpenMap (U.restrict f) := by
    rw [isOpenMap_iff_nhds_le]
    rintro ⟨w, hw⟩
    obtain ⟨ψ, h1, -, h3⟩ := h w hw
    show 𝓝 (f w) ≤ map (f ∘ Subtype.val) (𝓝 (⟨w, hw⟩ : U))
    rw [← Filter.map_map, map_nhds_subtype_coe_eq_nhds hw (hU.mem_nhds hw), Filter.map_congr h3, h3.self_of_nhds, ψ.map_nhds_eq h1]
  let F := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f U) hc ho hU
  refine ⟨F, rfl, rfl, SingularChartStructure.isIso_of_eventually_eq fun w hw => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h w hw
  exact ⟨ψ, h1, h3, h2⟩

/-- Restricted to its source, an isomorphism is an embedding of structures. -/
theorem isIsoEmbedding_of_isIso (U : Opens M) [hn : Nonempty U] {F : OpenPartialHomeomorph M N} (hF : A.IsIso B F) (hs : F.source = U) :
    (A.restrictOpens U).IsIsoEmbedding B fun w : U => F w := by
  obtain ⟨χ, h1, h2, h3⟩ := A.isIsoEmbedding_restrictOpens_val U
  refine ⟨χ.trans F, ?_, by rw [OpenPartialHomeomorph.coe_trans, h2]; rfl, h3.trans hF⟩
  rw [OpenPartialHomeomorph.trans_source, h1, hs, h2, univ_inter]
  exact eq_univ_of_forall fun w => w.2

/-- An embedding of an open part of `M` is an isomorphism from this open set. -/
theorem exists_isIso_of_isIsoEmbedding {U : Opens M} [hn : Nonempty U] {k : U → N} (hk : (A.restrictOpens U).IsIsoEmbedding B k) :
    ∃ F : OpenPartialHomeomorph M N, F.source = U ∧ (∀ w : U, F w = k w) ∧ A.IsIso B F := by
  obtain ⟨χ, h1, h2, h3⟩ := A.isIsoEmbedding_restrictOpens_val U
  obtain ⟨ψ, k1, rfl, k3⟩ := hk
  have hw : ∀ w : U, w ∈ χ.source := fun w => h1 ▸ mem_univ w
  have e : ∀ w : U, χ.symm (w : M) = w := fun w => by
    have := χ.left_inv (hw w)
    rwa [h2] at this
  refine ⟨χ.symm.trans ψ, ?_, fun w => ?_, h3.symm.trans k3⟩
  · rw [OpenPartialHomeomorph.trans_source, k1, preimage_univ, inter_univ, OpenPartialHomeomorph.symm_source,
      ← χ.image_source_eq_target, h1, h2, image_univ]
    exact Subtype.range_coe
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e]

end Local

/-! ## 2. The coordinates of `e(𝔢(L))` read in `ũAdS₃` -/

section Cone

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {Φ : 𝕄 → AdSCover 2}

theorem sin_pos_cases {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (h : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    0 < q.2 ∧ 0 < (q.1.2 : ℝ) ∧ (q.1.2 : ℝ) < π := by
  have h1 : 0 < q.2 := by
    rcases eq_or_ne q.2 0 with h0 | h0
    · rw [h0] at h; simp at h
    · exact pos_iff_ne_zero.2 h0
  have h2 : 0 < Real.sin q.1.2 := (mul_pos_iff_of_pos_left (NNReal.coe_pos.2 h1)).1 h
  refine ⟨h1, lt_of_le_of_ne q.1.2.2.1 fun e => ?_, lt_of_le_of_ne q.1.2.2.2 fun e => ?_⟩
  · rw [← e, Real.sin_zero] at h2; exact lt_irrefl _ h2
  · rw [e, Real.sin_pi] at h2; exact lt_irrefl _ h2

theorem continuous_radius : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => (q.2 : ℝ) * Real.sin q.1.2 :=
  (NNReal.continuous_coe.comp continuous_snd).mul (Real.continuous_sin.comp (continuous_subtype_val.comp continuous_fst.snd))

/-- **Near a regular point the coordinates of `e(𝔢(L))` and the developed points of `ũAdS₃` differ by an isomorphism**: for
`Φ : ℝ^{1,2} → ũAdS₃` over the cone map followed by an element of `G₋₁`, there is an isomorphism `ψ` from an open part of `ũAdS₃` with
`ψ (Φ (r (cos t p + sin t w(s)))) = [[E s, t], r]` for `((s, t), r)` near `q₀`; and the points near the developed one are developed. -/
theorem exists_isIso_susp (hΦ : Continuous Φ)
    (hc : ∃ k : kGroup (-1) 2, ∀ u, (adsCover (Φ u) : KAmb 2) = (k : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u))
    {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) :
    ∃ ψ : OpenPartialHomeomorph (AdSCover 2) (Susp (BiSusp L)), Φ (Δ.suspDev q₀) ∈ ψ.source ∧
      adsCoverStructure.IsIso (Δ.liftedSusp.kSuspStructure (-1)) ψ ∧
      (∀ᶠ q in 𝓝 q₀, ψ (Φ (Δ.suspDev q)) = Δ.suspPt q) ∧
      ∀ N ∈ 𝓝 q₀, ∀ᶠ w in 𝓝 (Φ (Δ.suspDev q₀)), ∃ q ∈ N, Φ (Δ.suspDev q) = w ∧ ψ w = Δ.suspPt q := by
  obtain ⟨k, hk⟩ := hc
  obtain ⟨h1, h2, h3⟩ := sin_pos_cases hq₀
  have hreg : Δ.suspPt q₀ ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    haveI : Nonempty L := C.nonempty
    rw [Δ.kSuspStructure_sing_eq]
    rintro ⟨b, hb⟩
    obtain ⟨t, r, e1, e2, -⟩ := Δ.exists_suspPt_eq_singLine b
    rcases (Δ.suspPt_eq_iff _ _).1 (e1.trans hb) with ⟨-, e⟩ | ⟨e, ⟨-, e'⟩ | ⟨-, e'⟩ | ⟨-, e'⟩⟩
    · exact h1.ne' e
    · simp only at e e'; rw [e, e'] at e2; exact hq₀.ne' e2
    · exact h2.ne' e'
    · exact h3.ne e'
  obtain ⟨e, he, hqe⟩ := (Δ.liftedSusp.kSuspStructure (-1)).exists_chart hreg
  obtain ⟨b, hb, hwb⟩ := adsCoverStructure.exists_chart (show Φ (Δ.suspDev q₀) ∉ adsCoverStructure.sing from notMem_empty _)
  have hb' : b ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hb
  obtain ⟨g₁, hg₁⟩ := hb' _ hwb
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁
  obtain ⟨B, hB⟩ := GammaLinkCircle.DevData.eventually_kChart_lift (Δ := Δ) he (X := (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (ŝ := fun q => q.1.1)
    (τ := fun q => q.1.2) (ρ := fun q => q.2) (x₀ := q₀) continuous_fst.fst hqe
  set g : kGroup (-1) 2 := kLinGroup (-1) 2 (B : Causal.Flat.lorentz 2) * k⁻¹ * g₁ with hg
  have hcd : Continuous fun q => Φ (Δ.suspDev q) := hΦ.comp Δ.continuous_suspDev
  -- the reading
  have key : ∀ᶠ q in 𝓝 q₀, Φ (Δ.suspDev q) ∈ b.source ∧ Δ.suspPt q ∈ e.source ∧ g • b (Φ (Δ.suspDev q)) = e (Δ.suspPt q) := by
    filter_upwards [hB, hcd.continuousAt.eventually hg₁, hcd.continuousAt.eventually (b.open_source.mem_nhds hwb),
      Δ.continuous_suspPt.continuousAt.eventually (e.open_source.mem_nhds hqe)] with q k1 k2 k3 k4
    refine ⟨k3, k4, Subtype.ext ?_⟩
    rw [hg, mul_smul, ← k2, mul_smul]
    show kLin _ ((k⁻¹ : kGroup (-1) 2) • adsCover (Φ (Δ.suspDev q)) : kModel (-1) 2).1 = _
    refine Eq.trans ?_ k1.symm
    refine congrArg _ ?_
    show ((k : KAmb 2 ≃ₗ[ℝ] KAmb 2)⁻¹) (adsCover (Φ (Δ.suspDev q)) : KAmb 2) = _
    rw [hk]
    exact (k : KAmb 2 ≃ₗ[ℝ] KAmb 2).symm_apply_apply _
  set ψ := (b.trans (Homeomorph.smul g).toOpenPartialHomeomorph).trans e.symm with hψ
  have hψs : ∀ q, Φ (Δ.suspDev q) ∈ b.source ∧ Δ.suspPt q ∈ e.source ∧ g • b (Φ (Δ.suspDev q)) = e (Δ.suspPt q) →
      Φ (Δ.suspDev q) ∈ ψ.source ∧ ψ (Φ (Δ.suspDev q)) = Δ.suspPt q := fun q ⟨k1, k2, k3⟩ => by
    refine ⟨?_, ?_⟩
    · rw [hψ, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
      exact ⟨⟨k1, trivial⟩, by show g • b (Φ (Δ.suspDev q)) ∈ e.target; rw [k3]; exact e.map_source k2⟩
    · show e.symm (g • b (Φ (Δ.suspDev q))) = _
      rw [k3, e.left_inv k2]
  obtain ⟨s1, s2⟩ := hψs q₀ key.self_of_nhds
  refine ⟨ψ, s1, AnnulusCollar.isIso_of_chart hb he g, key.mono fun q hq => (hψs q hq).2, fun N hN => ?_⟩
  have h4 : Δ.suspPt '' (N ∩ {q | Φ (Δ.suspDev q) ∈ b.source ∧ Δ.suspPt q ∈ e.source ∧ g • b (Φ (Δ.suspDev q)) = e (Δ.suspPt q)}) ∈
      𝓝 (ψ (Φ (Δ.suspDev q₀))) := by
    rw [s2, Δ.nhds_suspPt h1 h2 h3]; exact image_mem_map (inter_mem hN key)
  filter_upwards [(ψ.continuousAt s1).eventually h4, ψ.open_source.mem_nhds s1] with w ⟨q, ⟨hq, hq'⟩, e1⟩ hw
  obtain ⟨k1, k2⟩ := hψs q hq'
  exact ⟨q, hq, ψ.injOn k1 hw (k2.trans e1), e1.symm⟩

/-- Two regular points of `ℝ × ]0, π[ × ]0, ∞[` with the same coordinates in `e(𝔢(L))` differ by a period. -/
theorem suspPt_eq_regular {q q' : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) (e : Δ.suspPt q = Δ.suspPt q') :
    ∃ n : ℤ, q' = ((q.1.1 + n, q.1.2), q.2) := by
  obtain ⟨h1, h2, h3⟩ := sin_pos_cases hq
  rcases (Δ.suspPt_eq_iff _ _).1 e with ⟨h, -⟩ | ⟨h, ⟨⟨n, hn⟩, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩⟩
  · exact absurd h h1.ne'
  · exact ⟨n, Prod.ext (Prod.ext hn h'.symm) h.symm⟩
  · exact absurd h' h2.ne'
  · exact absurd h' h3.ne

/-- The points `[[E s, t], r]` with `r sin t = 0` are on the singular line, at the abscissa `r cos t`. -/
theorem singLine_eq_suspPt {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hq : (q.2 : ℝ) * Real.sin q.1.2 = 0) :
    haveI : Nonempty L := C.nonempty
    singLine L ((q.2 : ℝ) * Real.cos q.1.2) = Δ.suspPt q := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨t, r, h1, h2, h3⟩ := Δ.exists_suspPt_eq_singLine ((q.2 : ℝ) * Real.cos q.1.2)
  refine h1.symm.trans ((Δ.suspPt_eq_iff _ _).2 ?_)
  have hr : r = q.2 := by
    refine NNReal.eq ((sq_eq_sq₀ r.coe_nonneg q.2.coe_nonneg).1 ?_)
    have e1 : (r : ℝ) ^ 2 = (r * Real.sin t) ^ 2 + (r * Real.cos t) ^ 2 := by linear_combination -(r : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (t : ℝ)
    have e2 : (q.2 : ℝ) ^ 2 = (q.2 * Real.sin q.1.2) ^ 2 + (q.2 * Real.cos q.1.2) ^ 2 := by
      linear_combination -(q.2 : ℝ) ^ 2 * Real.sin_sq_add_cos_sq (q.1.2 : ℝ)
    rw [e1, e2, h2, h3, hq]
  rcases eq_or_ne q.2 0 with h0 | h0
  · exact Or.inl ⟨hr.trans h0, h0⟩
  · have h0' : (q.2 : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 h0
    rw [hr] at h3
    have e : (t : ℝ) = q.1.2 := Real.injOn_cos t.2 q.1.2.2 (mul_left_cancel₀ h0' h3)
    have hs := (mul_eq_zero.1 hq).resolve_left h0'
    refine Or.inr ⟨hr, Or.inr ?_⟩
    simp only [e, and_self]
    rcases q.1.2.2.1.eq_or_lt with h4 | h4
    · exact Or.inl h4.symm
    · rcases q.1.2.2.2.eq_or_lt with h5 | h5
      · exact Or.inr h5
      · exact absurd hs (Real.sin_pos_of_pos_of_lt_pi h4 h5).ne'

/-- **The singular line is the axis**: `[[E s, t], r]` is the point of abscissa `b` of the singular line iff `r (cos t p + sin t w(s)) = b p`. -/
theorem suspPt_eq_singLine_iff (q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0) (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    Δ.suspPt q = singLine L b ↔ Δ.suspDev q = b • (C.pt : 𝕄) := by
  haveI : Nonempty L := C.nonempty
  have hp0 : (C.pt : 𝕄) ≠ 0 := raySphere_ne_zero _
  constructor
  · intro e
    have h0 : (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
      by_contra h0
      obtain ⟨t, r, e1, e2, -⟩ := Δ.exists_suspPt_eq_singLine b
      obtain ⟨n, hn⟩ := suspPt_eq_regular (lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg q) (Ne.symm h0)) (e.trans e1.symm)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hn
      have h3 := congrArg Prod.snd h1
      simp only at h2 h3
      rw [h2, h3] at e2
      exact h0 e2
    rw [Δ.suspDev_of_eq_zero h0, singLine_injective L ((singLine_eq_suspPt h0).trans e)]
  · intro e
    have h0 : (q.2 : ℝ) * Real.sin q.1.2 = 0 := by
      by_contra h0
      exact (Δ.dirOf_suspDev (lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg q) (Ne.symm h0))).1 ((tpMk_eq_zero_iff C.pt).2 ⟨b, e⟩)
    rw [← singLine_eq_suspPt h0]
    rw [Δ.suspDev_of_eq_zero h0] at e
    rw [smul_left_injective ℝ hp0 e]

end Cone

/-! ## 3. `ũAdS₃` less a closed cone of directions along a line, glued to `e(𝔢(L))` -/

section Glue

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The data of the gluing along a line**: `Φ : ℝ^{1,2} → ũAdS₃` is an open embedding over the cone map `Ξ` at `p₀` followed by an element
of `G₋₁`; `Λ` is the image of the axis `ℝ p`; `S` is a set of half-planes with boundary `Λ`, the image of the directions that the
developing map `d` of the circle `L` does not take on `]s₀, s₁[`, an interval of length at most a period on which `d` is injective;
`S ∪ Λ` is closed in `ũAdS₃`. For `S` a single half-plane this is a cut; `S` may be a wedge between two space-like half-planes. By hand: `p` is not time-like,
and no half-plane of `S` is, since otherwise `Φ (r u)`, `u` time-like, would tend, as `r → ∞`, to a point of the closure of `S ∪ Λ` outside `range Φ`. -/
structure IsConeGlue (Δ : C.DevData) (S Λ : Set (AdSCover 2)) (Φ : 𝕄 → AdSCover 2) (s₀ s₁ : ℝ) : Prop where
  isOpenEmbedding : IsOpenEmbedding Φ
  covers : ∃ k : kGroup (-1) 2, ∀ u, (adsCover (Φ u) : KAmb 2) = (k : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kStraight (-1) u)
  isClosed : IsClosed (S ∪ Λ)
  subset : S ∪ Λ ⊆ range Φ
  axis : ∀ u, Φ u ∈ Λ ↔ tpMk C.pt u = 0
  lt : s₀ < s₁
  le : s₁ ≤ s₀ + 1
  injOn : InjOn Δ.d (Ioo s₀ s₁)
  image : ∀ u, tpMk C.pt u ≠ 0 → (Φ u ∈ S ↔ dirOf C.pt u ∉ Δ.d '' Ioo s₀ s₁)

variable {Δ : C.DevData} {S Λ : Set (AdSCover 2)} {Φ : 𝕄 → AdSCover 2} {s₀ s₁ : ℝ}

namespace IsConeGlue

variable (H : IsConeGlue Δ S Λ Φ s₀ s₁)

/-- The complement of `S ∪ Λ` in `ũAdS₃`. -/
def rest : Opens (AdSCover 2) := ⟨(S ∪ Λ)ᶜ, H.isClosed.isOpen_compl⟩

/-- The part of it covered by the chart `Φ`. -/
def lap : Opens (AdSCover 2) := ⟨range Φ ∩ (S ∪ Λ)ᶜ, H.isOpenEmbedding.isOpen_range.inter H.isClosed.isOpen_compl⟩

theorem lap_le : H.lap ≤ H.rest := fun _ h => h.2

include H in
/-- The points of the lap are the developed ones with parameter in `]s₀, s₁[`. -/
theorem mem_lap_iff (w : AdSCover 2) : w ∈ H.lap ↔
    ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Ioo s₀ s₁ ∧ 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧ Φ (Δ.suspDev q) = w := by
  constructor
  · rintro ⟨⟨u, rfl⟩, h⟩
    have h0 : tpMk C.pt u ≠ 0 := fun h0 => h (Or.inr ((H.axis u).2 h0))
    obtain ⟨s, hs, e⟩ := not_not.1 (fun h1 => h (Or.inl ((H.image u h0).2 h1)))
    obtain ⟨t, r, e'⟩ := Δ.exists_suspDev_eq_of_dirOf (u := u) (s := s) fun _ => e.symm
    refine ⟨((s, t), r), hs, lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s, t), r)) fun h1 => h0 ?_, by rw [e']⟩
    rw [← e', Δ.suspDev_of_eq_zero h1.symm]
    exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩
  · rintro ⟨q, hs, hq, rfl⟩
    obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev hq
    refine ⟨mem_range_self _, ?_⟩
    rintro (h | h)
    · exact (H.image _ h1).1 h (h2 ▸ mem_image_of_mem _ hs)
    · exact h1 ((H.axis _).1 h)

theorem nonempty_lap : Nonempty H.lap := by
  refine ⟨⟨_, (H.mem_lap_iff _).2 ⟨((((s₀ + s₁) / 2), ⟨π / 2, by positivity, by linarith [Real.pi_pos]⟩), 1), ?_, ?_, rfl⟩⟩⟩
  · have := H.lt; constructor <;> simp only <;> linarith
  · simp

instance : Nonempty H.lap := H.nonempty_lap
theorem nonempty_rest : Nonempty H.rest := ⟨⟨_, H.lap_le H.nonempty_lap.some.2⟩⟩

/-- **The coordinates in `e(𝔢(L))` of a point of the lap.** -/
def toSusp (w : AdSCover 2) : Susp (BiSusp L) :=
  haveI : Nonempty L := C.nonempty
  open Classical in if h : w ∈ H.lap then Δ.suspPt ((H.mem_lap_iff w).1 h).choose else singLine L 0

/-- `Φ (r (cos t p + sin t w(s))) ↦ [[E s, t], r]`, for `s ∈ ]s₀, s₁[`. -/
theorem toSusp_eq {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hs : q.1.1 ∈ Ioo s₀ s₁) (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) :
    H.toSusp (Φ (Δ.suspDev q)) = Δ.suspPt q := by
  have h : Φ (Δ.suspDev q) ∈ H.lap := (H.mem_lap_iff _).2 ⟨q, hs, hq, rfl⟩
  obtain ⟨h1, -, h3⟩ := ((H.mem_lap_iff _).1 h).choose_spec
  rw [toSusp, dif_pos h]
  exact Δ.suspPt_eq_of_suspDev_eq_of_injOn H.injOn h1 hs (H.isOpenEmbedding.injective h3)

/-- **It is an isomorphism of structures from the lap onto an open part of `e(𝔢(L))`.** -/
theorem exists_isIso_toSusp : ∃ F : OpenPartialHomeomorph (AdSCover 2) (Susp (BiSusp L)), F.source = H.lap ∧
    (F : AdSCover 2 → Susp (BiSusp L)) = H.toSusp ∧ adsCoverStructure.IsIso (Δ.liftedSusp.kSuspStructure (-1)) F := by
  refine exists_isIso_of_local H.lap.isOpen ?_ ?_
  · intro w hw w' hw' e
    obtain ⟨q, hs, hq, rfl⟩ := (H.mem_lap_iff w).1 hw
    obtain ⟨q', hs', hq', rfl⟩ := (H.mem_lap_iff w').1 hw'
    rw [H.toSusp_eq hs hq, H.toSusp_eq hs' hq'] at e
    obtain ⟨h1, h2, h3⟩ := sin_pos_cases hq
    rcases (Δ.suspPt_eq_iff _ _).1 e with ⟨h, -⟩ | ⟨h, ⟨⟨n, hn⟩, h'⟩ | ⟨h', -⟩ | ⟨h', -⟩⟩
    · exact absurd h h1.ne'
    · have e1 : (-1 : ℝ) < n := by linarith [hs.2, hs'.1, H.le]
      have e2 : (n : ℝ) < 1 := by linarith [hs.1, hs'.2, H.le]
      have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (1 : ℤ) := by exact_mod_cast e2
      obtain rfl : n = 0 := by omega
      rw [Int.cast_zero, add_zero] at hn
      rw [show q = q' from Prod.ext (Prod.ext hn.symm h') h]
    · exact absurd h' h2.ne'
    · exact absurd h' h3.ne
  · intro w hw
    obtain ⟨q, hs, hq, rfl⟩ := (H.mem_lap_iff w).1 hw
    obtain ⟨ψ, h1, h2, -, h3⟩ := exists_isIso_susp (Δ := Δ) H.isOpenEmbedding.continuous H.covers hq
    refine ⟨ψ, h1, h2, ?_⟩
    have hN : {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 | q.1.1 ∈ Ioo s₀ s₁ ∧ 0 < (q.2 : ℝ) * Real.sin q.1.2} ∈ 𝓝 q :=
      ((isOpen_Ioo.preimage continuous_fst.fst).inter (isOpen_lt continuous_const continuous_radius)).mem_nhds ⟨hs, hq⟩
    filter_upwards [h3 _ hN] with w' ⟨q', ⟨k1, k2⟩, k3, k4⟩
    rw [k4, ← k3, H.toSusp_eq k1 k2]

theorem isIsoEmbedding_toSusp :
    (adsCoverStructure.restrictOpens H.lap).IsIsoEmbedding (Δ.liftedSusp.kSuspStructure (-1)) fun w : H.lap => H.toSusp w := by
  obtain ⟨F, h1, h2, h3⟩ := H.exists_isIso_toSusp
  have := isIsoEmbedding_of_isIso H.lap h3 h1
  rwa [h2] at this

theorem isIsoEmbedding_lap :
    (adsCoverStructure.restrictOpens H.lap).IsIsoEmbedding (adsCoverStructure.restrictOpens H.rest) (opensIncl H.lap_le) :=
  adsCoverStructure.isIsoEmbedding_opensIncl H.lap_le

/-- **The glued space**: the complement of `S ∪ Λ` in `ũAdS₃` and `e(𝔢(L))`, glued along the lap by the coordinates. -/
abbrev Space : Type := Causal.Gluing (opensIncl H.lap_le) fun w : H.lap => H.toSusp w

/-- **Its singular AdS structure**: that of `ũAdS₃` and that of `e(𝔢(L))`. -/
def str : SingularKStructure (-1) H.Space := SingularChartStructure.glue H.isIsoEmbedding_lap H.isIsoEmbedding_toSusp

/-- The class of a point of the complement of `S ∪ Λ`. -/
abbrev cls : H.rest → H.Space := Causal.Gluing.ι₁ _ _

/-- The inclusion of `e(𝔢(L))`. -/
abbrev cone : Susp (BiSusp L) → H.Space := Causal.Gluing.ι₂ _ _

/-- **The line** of the glued space: the singular line of `e(𝔢(L))`. -/
def line : Set H.Space :=
  haveI : Nonempty L := C.nonempty
  H.cone '' range (singLine L)

include C in
theorem nonempty_susp : Nonempty (Susp (BiSusp L)) := haveI : Nonempty L := C.nonempty; ⟨singLine L 0⟩

theorem isIsoEmbedding_cls : (adsCoverStructure.restrictOpens H.rest).IsIsoEmbedding H.str H.cls :=
  haveI := H.nonempty_rest
  SingularChartStructure.isIsoEmbedding_glue_ι₁ _ _

theorem isIsoEmbedding_cone : (Δ.liftedSusp.kSuspStructure (-1)).IsIsoEmbedding H.str H.cone :=
  haveI := nonempty_susp (C := C)
  SingularChartStructure.isIsoEmbedding_glue_ι₂ _ _

theorem cls_eq_cone_iff (w : H.rest) (z : Susp (BiSusp L)) : H.cls w = H.cone z ↔ (w : AdSCover 2) ∈ H.lap ∧ H.toSusp w = z := by
  rw [Causal.Gluing.ι₁_eq_ι₂_iff H.isIsoEmbedding_lap.isOpenEmbedding.injective H.isIsoEmbedding_toSusp.isOpenEmbedding.injective]
  constructor
  · rintro ⟨v, rfl, rfl⟩; exact ⟨v.2, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨w, h⟩, rfl, rfl⟩

/-- **The gluing rule**: for `s ∈ ]s₀, s₁[`, off the axis, the class of `Φ (r (cos t p + sin t w(s)))` is `[[E s, t], r]`. -/
theorem cls_eq {q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hs : q.1.1 ∈ Ioo s₀ s₁) (hq : 0 < (q.2 : ℝ) * Real.sin q.1.2) (h : Φ (Δ.suspDev q) ∈ H.rest) :
    H.cls ⟨_, h⟩ = H.cone (Δ.suspPt q) :=
  (H.cls_eq_cone_iff _ _).2 ⟨(H.mem_lap_iff _).2 ⟨q, hs, hq, rfl⟩, H.toSusp_eq hs hq⟩

/-- **The singular set is the line.** -/
theorem str_sing : H.str.sing = H.line := by
  haveI : Nonempty L := C.nonempty
  rw [str, SingularChartStructure.glue_sing, SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing, preimage_empty, image_empty,
    empty_union, Δ.kSuspStructure_sing_eq]
  rfl

theorem cls_notMem_line (w : H.rest) : H.cls w ∉ H.line := by
  rw [← H.str_sing, H.isIsoEmbedding_cls.mem_sing_iff]
  simp [SingularChartStructure.restrictOpens_sing, adsCoverStructure_sing]

/-- **The glued space is Hausdorff**: a sequence of the lap that converges in `e(𝔢(L))` is developed in a compact part of the chart, so
that its limit in the complement of `S ∪ Λ`, if there is one, is in the lap. -/
theorem t2Space : T2Space H.Space := by
  haveI := C.t2Space_susp
  refine (t2Space_gluing_iff H.isIsoEmbedding_lap.isOpenEmbedding H.isIsoEmbedding_toSusp.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
  rintro x y ⟨hx, -, hn⟩
  rw [H.isIsoEmbedding_lap.isOpenEmbedding.isOpen_range.frontier_eq] at hx
  refine hx.2 ⟨⟨x, ⟨?_, x.2⟩⟩, rfl⟩
  -- the compact set
  set R : ℝ≥0 := Susp.r y + 1
  let K : Set ((ℝ × Icc (0 : ℝ) π) × ℝ≥0) := (Icc s₀ s₁ ×ˢ univ) ×ˢ Iic R
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_univ).prod (by
    rw [show (Iic R : Set ℝ≥0) = Icc 0 R from by ext z; simp]; exact isCompact_Icc)
  have hK' : IsCompact ((fun q => Φ (Δ.suspDev q)) '' K) := hK.image (H.isOpenEmbedding.continuous.comp Δ.continuous_suspDev)
  have hO : IsOpen {z : Susp (BiSusp L) | Susp.r z < R} := isOpen_lt Susp.continuous_r continuous_const
  have h1 : (x : AdSCover 2) ∈ closure ((fun q => Φ (Δ.suspDev q)) '' K) := by
    rw [mem_closure_iff_nhds]
    intro V hV
    obtain ⟨v, h1, h2⟩ := hn _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hV) _ (hO.mem_nhds (show Susp.r y < R from lt_add_one _))
    obtain ⟨q, hs, hq, e⟩ := (H.mem_lap_iff _).1 v.2
    refine ⟨v, h1, q, ⟨⟨Ioo_subset_Icc_self hs, trivial⟩, ?_⟩, e⟩
    change Susp.r (H.toSusp v) < R at h2
    rw [← e, H.toSusp_eq hs hq] at h2
    exact h2.le
  rw [hK'.isClosed.closure_eq] at h1
  obtain ⟨q, -, e⟩ := h1
  exact ⟨_, e⟩

/-- **The cone chart**: `e(𝔢(L))` is isomorphic to an open neighbourhood of the line, by an isomorphism defined everywhere. -/
theorem exists_isIso_cone : ∃ χ : OpenPartialHomeomorph (Susp (BiSusp L)) H.Space, χ.source = univ ∧
    (χ : Susp (BiSusp L) → H.Space) = H.cone ∧ (Δ.liftedSusp.kSuspStructure (-1)).IsIso H.str χ ∧ H.line ⊆ χ.target := by
  obtain ⟨χ, h1, h2, h3⟩ := H.isIsoEmbedding_cone
  refine ⟨χ, h1, h2, h3, ?_⟩
  rintro _ ⟨z, -, rfl⟩
  rw [← h2]; exact χ.map_source (h1 ▸ mem_univ z)

/-- **Every point of the line is a singular-line point with link `𝔢(L)`.** -/
theorem isSingLinePointVia {x : H.Space} (hx : x ∈ H.line) : H.str.IsSingLinePointVia x Δ := by
  obtain ⟨χ, -, -, h3, h4⟩ := H.exists_isIso_cone
  exact h3.symm.isSingLinePointVia (h4 hx) (H.str_sing.symm ▸ hx)

/-- **The glued space is a 3-manifold**, at the points of the line too. -/
theorem isTopologicalManifold : IsTopologicalManifold 3 H.Space := by
  refine ⟨H.t2Space, fun x => ?_⟩
  rcases Causal.Gluing.exists_ι x with ⟨w, rfl⟩ | ⟨z, rfl⟩
  · exact exists_chart_of_isIsoEmbedding H.isIsoEmbedding_cls w
  · obtain ⟨χ, h1, h2, -, -⟩ := H.exists_isIso_cone
    refine ⟨χ.symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2 (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    refine ⟨?_, trivial⟩
    have := χ.map_source (h1 ▸ mem_univ z)
    rwa [h2] at this

theorem isSingLinePoint {x : H.Space} (hx : x ∈ H.line) : H.str.IsSingLinePoint x :=
  ⟨H.str_sing.symm ▸ hx, L, inferInstance, C, Δ, H.isSingLinePointVia hx⟩

/-- **The line is a closed embedded line.** -/
theorem isClosedEmbedding_line : haveI : Nonempty L := C.nonempty
    IsClosedEmbedding (fun b : ℝ => H.cone (singLine L b)) ∧ range (fun b : ℝ => H.cone (singLine L b)) = H.line := by
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_susp
  have h1 : range (fun b : ℝ => H.cone (singLine L b)) = H.line := by rw [line, ← range_comp]; rfl
  have hr : (fun b : ℝ => Susp.r (singLine L b)) = fun b : ℝ => ‖b‖₊ := funext fun b => by
    refine NNReal.eq ?_
    unfold singLine
    split_ifs with hb
    · show ((Real.toNNReal (-b) : ℝ≥0) : ℝ) = ‖b‖
      rw [Real.coe_toNNReal _ (by linarith), Real.norm_eq_abs, abs_of_nonpos hb]
    · show ((Real.toNNReal b : ℝ≥0) : ℝ) = ‖b‖
      rw [Real.coe_toNNReal _ (by linarith), Real.norm_eq_abs, abs_of_pos (not_le.1 hb)]
  have hp : IsProperMap fun b : ℝ => ‖b‖₊ :=
    isProperMap_of_comp_of_inj continuous_nnnorm NNReal.continuous_coe (by
      show IsProperMap fun b : ℝ => ‖b‖
      exact isProperMap_iff_tendsto_cocompact.2 ⟨continuous_norm, tendsto_norm_cocompact_atTop.mono_right atTop_le_cocompact⟩) NNReal.coe_injective
  have h2 : IsClosedEmbedding (singLine L) := by
    have h3 : IsProperMap (singLine L) := isProperMap_of_comp_of_t2 (continuous_singLine L) Susp.continuous_r (by
      show IsProperMap (fun b : ℝ => Susp.r (singLine L b)); rw [hr]; exact hp)
    exact .of_continuous_injective_isClosedMap h3.continuous (singLine_injective L) h3.isClosedMap
  refine ⟨⟨H.isIsoEmbedding_cone.isOpenEmbedding.isEmbedding.comp h2.isEmbedding, ?_⟩, h1⟩
  rw [h1]
  exact H.str_sing ▸ H.str.isClosed_sing

/-- **« Every singular line lies in the line »**, and the line is one. -/
theorem isSingularLine : H.str.IsSingularLine H.line ∧ ∀ l, H.str.IsSingularLine l → l ⊆ H.line := by
  haveI : Nonempty L := C.nonempty
  obtain ⟨h1, h2⟩ := H.isClosedEmbedding_line
  exact ⟨⟨h2 ▸ isConnected_range h1.continuous, H.str_sing.symm.subset, fun x hx => H.isSingLinePoint hx⟩,
    fun l hl => H.str_sing ▸ hl.2.1⟩

/-- **No point is an interaction.** -/
theorem no_interaction (x : H.Space) : ¬ H.str.IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (H.isSingLinePoint (H.str_sing ▸ hx))

/-- **A singular AdS spacetime, in the printed words of l.959–960**: every point of the line has a neighbourhood isomorphic to the whole
of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeLiteral : IsSingularKSpacetimeLiteral (-1) H.Space H.str := by
  refine ⟨H.isTopologicalManifold, fun x hx => ?_⟩
  obtain ⟨χ, h1, -, h3, h4⟩ := H.exists_isIso_cone
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, χ.symm, h4 (H.str_sing ▸ hx), h1, h3.symm⟩

/-- The centred form: every singular point goes to the vertex of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeCentred : IsSingularKSpacetimeCentred (-1) H.Space H.str := by
  refine ⟨H.isTopologicalManifold, fun x hx => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := H.isSingLinePointVia (H.str_sing ▸ hx)
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

/-- **No point of the line is regular in fact**, as soon as the holonomy of the circle is not `1`. -/
theorem no_regular_extension (h : Δ.hol ≠ 1) {x : H.Space} (hx : x ∈ H.line) : ¬ H.str.IsRegularInFact x :=
  (H.isSingLinePointVia hx).no_regular_extension h

/-- **The neighbourhoods of the points of the line, when `s₁ = s₀ + 1`**: along any filter on the complement of `S ∪ Λ`, the classes `[w]` tend to the
point of abscissa `b` of the line iff `w` tends to `Φ (b p)` in `ũAdS₃`. So the topology at the line is that of `ũAdS₃` at `Λ`, and is not a further
choice. -/
theorem tendsto_cls_line_iff (H : IsConeGlue Δ S Λ Φ s₀ (s₀ + 1)) {l : Filter H.rest} (b : ℝ) :
    haveI : Nonempty L := C.nonempty
    Tendsto H.cls l (𝓝 (H.cone (singLine L b))) ↔ Tendsto (fun w : H.rest => (w : AdSCover 2)) l (𝓝 (Φ (b • (C.pt : 𝕄)))) := by
  haveI : Nonempty L := C.nonempty
  haveI := C.t2Space_susp
  let T := Δ.suspPt ∘ GammaLinkCircle.DevData.periodIncl s₀
  let D := Δ.suspDev ∘ GammaLinkCircle.DevData.periodIncl s₀
  have hD : IsProperMap D := Δ.isProperMap_suspDev_period s₀
  have hTc : Continuous T := Δ.continuous_suspPt.comp (GammaLinkCircle.DevData.continuous_periodIncl s₀)
  have hT : IsProperMap T := isProperMap_of_comp_of_t2 hTc Susp.continuous_r
    (isProperMap_snd_of_compactSpace (X := Icc s₀ (s₀ + 1) × Icc (0 : ℝ) π) (Y := ℝ≥0))
  have hTD : ∀ x, T x = singLine L b ↔ D x = b • (C.pt : 𝕄) := fun x => suspPt_eq_singLine_iff _ b
  have hlap : ∀ w : AdSCover 2, w ∈ H.lap → ∃ x, Φ (D x) = w ∧ T x = H.toSusp w := fun w hw => by
    obtain ⟨q, hs, hq, e⟩ := (H.mem_lap_iff w).1 hw
    exact ⟨((⟨q.1.1, Ioo_subset_Icc_self hs⟩, q.1.2), q.2), e, by rw [← e, H.toSusp_eq hs hq]; rfl⟩
  have hco := H.isIsoEmbedding_cone.isOpenEmbedding
  constructor
  · intro h
    rw [tendsto_nhds]
    intro V hV hb
    have hB : IsClosed (T '' (D ⁻¹' (Φ ⁻¹' V)ᶜ)) := hT.isClosedMap _ ((hV.preimage H.isOpenEmbedding.continuous).isClosed_compl.preimage hD.continuous)
    have h1 : H.cone (singLine L b) ∈ H.cone '' (T '' (D ⁻¹' (Φ ⁻¹' V)ᶜ))ᶜ := ⟨_, fun ⟨x, hx, e⟩ => hx (by
      rw [mem_preimage, (hTD x).1 e]; exact hb), rfl⟩
    filter_upwards [h ((hco.isOpenMap _ hB.isOpen_compl).mem_nhds h1)] with w hw
    obtain ⟨y, hy, e⟩ := hw
    obtain ⟨e1, e2⟩ := (H.cls_eq_cone_iff w y).1 e.symm
    obtain ⟨x, k1, k2⟩ := hlap w e1
    by_contra hw
    exact hy ⟨x, fun h3 => hw (by rw [mem_preimage, k1] at h3; exact h3), k2.trans e2⟩
  · intro h
    rw [tendsto_nhds]
    intro U hU hb
    have hA : IsClosed (D '' (T ⁻¹' (H.cone ⁻¹' U)ᶜ)) := hD.isClosedMap _ ((hU.preimage hco.continuous).isClosed_compl.preimage hTc)
    have h1 : Φ (b • (C.pt : 𝕄)) ∈ Φ '' (D '' (T ⁻¹' (H.cone ⁻¹' U)ᶜ))ᶜ := ⟨_, fun ⟨x, hx, e⟩ => hx (by
      rw [mem_preimage, (hTD x).2 e]; exact hb), rfl⟩
    filter_upwards [h ((H.isOpenEmbedding.isOpenMap _ hA.isOpen_compl).mem_nhds h1)] with w hw
    obtain ⟨u, hu, e⟩ := hw
    have hl : (w : AdSCover 2) ∈ H.lap := ⟨⟨u, e⟩, w.2⟩
    obtain ⟨x, k1, k2⟩ := hlap w hl
    by_contra hw
    refine hu ⟨x, fun h3 => hw ?_, H.isOpenEmbedding.injective (k1.trans e.symm)⟩
    have h4 : H.cls w = H.cone (T x) := (H.cls_eq_cone_iff w _).2 ⟨hl, k2.symm⟩
    rw [mem_preimage, h4]; exact h3

/-- **The gluing of a closed cone's complement with `e(𝔢(L))`, in one statement**: for every circle `L` and all data `GX.CutGlueAdS.IsConeGlue`
(by hand, there are none at a time-like direction),

* the glued space is Hausdorff, a 3-manifold, a singular AdS spacetime, in the centred and in the literal form too;
* the complement of `S ∪ Λ` and `e(𝔢(L))` embed as structures; off the axis and for `s ∈ ]s₀, s₁[`, the class of
  `Φ (r (cos t p + sin t w(s)))` is `[[E s, t], r]`;
* the singular set is the line, the image of the singular line of `e(𝔢(L))`, a closed embedded line; it is a singular line that contains
  every other, all its points have the link `𝔢(L)`, and no point is an interaction;
* if the holonomy of `L` is not `1`, no point of the line is regular in fact. -/
theorem coneGlue_singular :
    haveI : Nonempty L := C.nonempty
    (T2Space H.Space ∧ IsSingularAdSSpacetime H.Space H.str ∧ IsSingularKSpacetimeCentred (-1) H.Space H.str ∧
      IsSingularKSpacetimeLiteral (-1) H.Space H.str) ∧
    ((adsCoverStructure.restrictOpens H.rest).IsIsoEmbedding H.str H.cls ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsIsoEmbedding H.str H.cone ∧
      ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 ∈ Ioo s₀ s₁ → 0 < (q.2 : ℝ) * Real.sin q.1.2 →
        ∃ h : Φ (Δ.suspDev q) ∈ H.rest, H.cls ⟨_, h⟩ = H.cone (Δ.suspPt q)) ∧
    (H.str.sing = H.line ∧ IsClosedEmbedding (fun b : ℝ => H.cone (singLine L b)) ∧ range (fun b : ℝ => H.cone (singLine L b)) = H.line) ∧
    (H.str.IsSingularLine H.line ∧ (∀ l, H.str.IsSingularLine l → l ⊆ H.line) ∧ (∀ x ∈ H.line, H.str.IsSingLinePointVia x Δ) ∧
      ∀ x, ¬ H.str.IsInteraction x) ∧
    (Δ.hol ≠ 1 → ∀ x ∈ H.line, ¬ H.str.IsRegularInFact x) :=
  ⟨⟨H.t2Space, H.isSingularKSpacetimeCentred.isSingularKSpacetime, H.isSingularKSpacetimeCentred, H.isSingularKSpacetimeLiteral⟩,
    ⟨H.isIsoEmbedding_cls, H.isIsoEmbedding_cone, fun q hs hq =>
      ⟨H.lap_le ((H.mem_lap_iff _).2 ⟨q, hs, hq, rfl⟩), H.cls_eq hs hq _⟩⟩,
    ⟨H.str_sing, H.isClosedEmbedding_line⟩, ⟨H.isSingularLine.1, H.isSingularLine.2, fun _ hx => H.isSingLinePointVia hx, H.no_interaction⟩,
    fun h _ hx => H.no_regular_extension h hx⟩

end IsConeGlue

end Glue

/-! ## 4. The light-like half-plane `L₁⁺` -/

section HalfPlane

/-- The **height** `θ − arcsin (y₂/√(1 + |y|²))` of a point `(θ, y)` above the light-like plane `L₁` through `c̃`. -/
def nullHeight (w : AdSCover 2) : ℝ := w.angle - Real.arcsin (w.space 1 / adsRad w.space)

/-- **`L₁`**, the light-like totally geodesic plane `{t = y₂, |θ| < π/2}` through `c̃` (`GX.CutGlueAdS.mem_nullPlane_iff`). -/
def nullPlane : Set (AdSCover 2) := {w | nullHeight w = 0}

/-- **`L₁⁺`**, the half of `L₁ ∖ c̃` in the causal future of `c̃`: `t = y₂ > 0`. -/
def nullHalf : Set (AdSCover 2) := {w | nullHeight w = 0 ∧ 0 < w.space 1}

theorem ratio_mem (w : AdSCover 2) : w.space 1 / adsRad w.space ∈ Ioo (-1 : ℝ) 1 := by
  have hr := adsRad_pos w.space
  have h := adsRad_sq_two w.space
  have h1 : |w.space 1| < adsRad w.space := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (w.space 0)]) hr.le
  rw [mem_Ioo, lt_div_iff₀ hr, div_lt_iff₀ hr]
  constructor <;> linarith [(abs_lt.1 h1).1, (abs_lt.1 h1).2]

theorem arcsin_ratio_mem (w : AdSCover 2) : Real.arcsin (w.space 1 / adsRad w.space) ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨Real.neg_pi_div_two_lt_arcsin.2 (ratio_mem w).1, Real.arcsin_lt_pi_div_two.2 (ratio_mem w).2⟩

theorem sin_arcsin_ratio (w : AdSCover 2) : Real.sin (Real.arcsin (w.space 1 / adsRad w.space)) = w.space 1 / adsRad w.space :=
  Real.sin_arcsin (ratio_mem w).1.le (ratio_mem w).2.le

theorem continuous_nullHeight : Continuous nullHeight :=
  continuous_angle.sub (Real.continuous_arcsin.comp ((continuous_space_apply 1).div (continuous_adsRad.comp continuous_space)
    fun w => (adsRad_pos w.space).ne'))

/-- **The sign of the height, for `|θ| < π/2`, is that of `t − y₂`.** -/
theorem nullHeight_sign {w : AdSCover 2} (h1 : -(π / 2) < w.angle) (h2 : w.angle < π / 2) :
    (nullHeight w < 0 ↔ (adsCoverMap w).2.1 < w.space 1) ∧ (0 < nullHeight w ↔ w.space 1 < (adsCoverMap w).2.1) := by
  have hr := adsRad_pos w.space
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  have h3 := arcsin_ratio_mem w
  have h4 := sin_arcsin_ratio w
  have hm := Real.strictMonoOn_sin.lt_iff_lt (a := w.angle) (b := Real.arcsin (w.space 1 / adsRad w.space)) ⟨h1.le, h2.le⟩
    (Ioo_subset_Icc_self h3)
  have hm' := Real.strictMonoOn_sin.lt_iff_lt (b := w.angle) (a := Real.arcsin (w.space 1 / adsRad w.space))
    (Ioo_subset_Icc_self h3) ⟨h1.le, h2.le⟩
  rw [h4] at hm hm'
  rw [nullHeight, sub_neg, sub_pos, ← hm, ← hm', ht, lt_div_iff₀ hr, div_lt_iff₀ hr, mul_comm]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem nullHeight_eq_zero_iff (w : AdSCover 2) :
    nullHeight w = 0 ↔ (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 1 := by
  constructor
  · intro h
    have h1 : w.angle = Real.arcsin (w.space 1 / adsRad w.space) := sub_eq_zero.1 h
    have h2 := arcsin_ratio_mem w
    rw [← h1] at h2
    obtain ⟨k1, k2⟩ := nullHeight_sign h2.1 h2.2
    exact ⟨h2, le_antisymm (not_lt.1 (k2.not.1 (by rw [h]; exact lt_irrefl _))) (not_lt.1 (k1.not.1 (by rw [h]; exact lt_irrefl _)))⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨k1, k2⟩ := nullHeight_sign h2.1 h2.2
    exact le_antisymm (not_lt.1 (k2.not.2 (by rw [h3]; exact lt_irrefl _))) (not_lt.1 (k1.not.2 (by rw [h3]; exact lt_irrefl _)))

/-- `L₁` is the part `|θ| < π/2` of the light-like hyperplane `t = y₂`. -/
theorem mem_nullPlane_iff (w : AdSCover 2) :
    w ∈ nullPlane ↔ (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 1 := nullHeight_eq_zero_iff w

theorem mem_nullHalf_iff (w : AdSCover 2) : w ∈ nullHalf ↔
    (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 1 ∧ 0 < w.space 1 := by
  rw [nullHalf, mem_setOf_eq, nullHeight_eq_zero_iff, and_assoc]

/-- **`L₁ ∩ {y₂ = 0} = c̃`.** -/
theorem mem_line_iff_height (w : AdSCover 2) : w ∈ adsInstLift ↔ nullHeight w = 0 ∧ w.space 1 = 0 := by
  rw [mem_line_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨by rw [nullHeight, h1, h2, zero_div, Real.arcsin_zero, sub_zero], h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
  rw [nullHeight, h2, zero_div, Real.arcsin_zero, sub_zero] at h1
  exact h1

theorem nullHalf_union_line : nullHalf ∪ adsInstLift = {w | nullHeight w = 0 ∧ 0 ≤ w.space 1} := by
  ext w
  rw [mem_union, mem_line_iff_height, mem_setOf_eq, nullHalf, mem_setOf_eq, le_iff_eq_or_lt, eq_comm (a := (0 : ℝ))]
  tauto

/-- **`L₁⁺ ∪ c̃` is closed in `ũAdS₃`.** -/
theorem isClosed_nullHalf_union_line : IsClosed (nullHalf ∪ adsInstLift) := by
  rw [nullHalf_union_line]
  exact (isClosed_eq continuous_nullHeight continuous_const).inter (isClosed_le continuous_const (continuous_space_apply 1))

/-- The height above `L₁` is `θ` less `π/2`, plus the spherical distance to `e₂`. -/
theorem nullHeight_eq (w : AdSCover 2) : nullHeight w = w.angle - π / 2 +
    InnerProductGeometry.angle (adsConfVec w) (WithLp.toLp 2 ((0 : ℝ), (eSp 1 : EuclideanSpace ℝ (Fin 2)))) := by
  have h1 : ‖(WithLp.toLp 2 ((0 : ℝ), (eSp 1 : EuclideanSpace ℝ (Fin 2))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [eSp]
  rw [nullHeight, Real.arcsin_eq_pi_div_two_sub_arccos, InnerProductGeometry.angle, h1, norm_adsConfVec, mul_one]
  have h2 : inner ℝ (adsConfVec w) (WithLp.toLp 2 ((0 : ℝ), (eSp 1 : EuclideanSpace ℝ (Fin 2)))) = w.space 1 := by
    simp [adsConfVec, eSp, EuclideanSpace.inner_single_right]
  rw [h2]; ring

/-- The height is `1`-Lipschitz for the spherical distance, up to the angle. -/
theorem nullHeight_add_le (z w : AdSCover 2) :
    nullHeight z + (w.angle - z.angle) - adsSphDist z w ≤ nullHeight w := by
  rw [nullHeight_eq, nullHeight_eq, adsSphDist_eq_angle]
  have := InnerProductGeometry.angle_le_angle_add_angle (adsConfVec z) (adsConfVec w)
    (WithLp.toLp 2 ((0 : ℝ), (eSp 1 : EuclideanSpace ℝ (Fin 2))))
  linarith

/-- **The height increases along the chronological order, and does not decrease along the causal one.** -/
theorem nullHeight_mono {z w : AdSCover 2} : (adsCoverCausality.lt ⊤ z w → nullHeight z < nullHeight w) ∧
    (adsCoverCausality.le ⊤ z w → nullHeight z ≤ nullHeight w) := by
  have h := nullHeight_add_le z w
  exact ⟨fun h1 => by linarith [adsSphDist_lt_of_adsCoverCausality_lt h1], fun h1 => by linarith [adsSphDist_le_of_adsCoverCausality_le h1]⟩

theorem nullHeight_mk (θ : ℝ) (w : AdSCover 2) : nullHeight (AdSCover.mk θ w.space) = nullHeight w + (θ - w.angle) := by
  show θ - _ = w.angle - _ + _
  rw [show (AdSCover.mk θ w.space : AdSCover 2).space = w.space from rfl]; ring

theorem lt_mk {θ : ℝ} {w : AdSCover 2} : (θ < w.angle → adsCoverCausality.lt ⊤ (AdSCover.mk θ w.space) w) ∧
    (w.angle < θ → adsCoverCausality.lt ⊤ w (AdSCover.mk θ w.space)) := by
  have h1 : adsSphDist (AdSCover.mk θ w.space) w = 0 := by rw [adsSphDist_mk_left, adsSphDist_self]
  have h2 : adsSphDist w (AdSCover.mk θ w.space) = 0 := by rw [adsSphDist_mk_right, adsSphDist_self]
  constructor <;> intro h <;> refine (adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).2 ?_
  · rw [h1]; exact sub_pos.2 h
  · rw [h2]; exact sub_pos.2 h

/-- **`{height > 0} = I⁺(L₁)` and `{height < 0} = I⁻(L₁)`.** -/
theorem nullHeight_sign_iff (w : AdSCover 2) : (0 < nullHeight w ↔ ∃ z ∈ nullPlane, adsCoverCausality.lt ⊤ z w) ∧
    (nullHeight w < 0 ↔ ∃ z ∈ nullPlane, adsCoverCausality.lt ⊤ w z) := by
  refine ⟨⟨fun h => ⟨AdSCover.mk (w.angle - nullHeight w) w.space, ?_, lt_mk.1 (by linarith)⟩, ?_⟩,
    ⟨fun h => ⟨AdSCover.mk (w.angle - nullHeight w) w.space, ?_, lt_mk.2 (by linarith)⟩, ?_⟩⟩
  · show nullHeight _ = 0; rw [nullHeight_mk]; ring
  · rintro ⟨z, hz, h⟩; have := nullHeight_mono.1 h; rwa [show nullHeight z = 0 from hz] at this
  · show nullHeight _ = 0; rw [nullHeight_mk]; ring
  · rintro ⟨z, hz, h⟩; have := nullHeight_mono.1 h; rwa [show nullHeight z = 0 from hz] at this

/-! ### The chart and the boosts -/

theorem adsBoost_neg_apply (ζ : ℝ) (w : AdSCover 2) : adsBoost (-ζ) (adsBoost ζ w) = w := by
  rw [← adsBoost_add, neg_add_cancel, adsBoost_zero]; rfl

theorem nullPlane_subset_range : nullPlane ⊆ range (adsConeLift 1) := by
  intro w hw
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_nullPlane_iff w).1 hw
  have hw' : w ∈ adsConeSheet 1 := by
    refine ⟨?_, ?_⟩
    · rw [Real.arccos_one, sub_zero, abs_lt]; constructor <;> linarith [Real.pi_pos]
    · rw [one_mul]
      have : 0 < (adsCoverMap w).1 := mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩)
      linarith
  exact ⟨(adsConeHomeo (Or.inl rfl)).symm ⟨w, hw'⟩, congrArg Subtype.val ((adsConeHomeo (Or.inl rfl)).apply_symm_apply ⟨w, hw'⟩)⟩

/-- `L₁` and `L₁⁺` in the chart: `u_t = u₂`, and `u_t = u₂ > 0`. -/
theorem coneLift_mem_null_iff (u : 𝕄) : (adsConeLift 1 u ∈ nullPlane ↔ u.1 = u.2 1) ∧
    (adsConeLift 1 u ∈ nullHalf ↔ u.1 = u.2 1 ∧ 0 < u.2 1) := by
  obtain ⟨M, hM, h1, h2, -⟩ := coneLift_coords u
  have key : u.1 = u.2 1 → -(π / 2) < (adsConeLift 1 u).angle ∧ (adsConeLift 1 u).angle < π / 2 := fun h => by
    set w := adsConeLift 1 u with hw
    have hm := adsConeLift_mem (Or.inl rfl) u
    have hr := adsRad_pos w.space
    have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
    have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
    have h4 : (adsCoverMap w).1 ^ 2 + (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
      rw [hx, ht, ← adsRad_sq_two]; linear_combination adsRad w.space ^ 2 * Real.sin_sq_add_cos_sq w.angle
    have h6 := hm.2
    rw [one_mul] at h6
    have h7 : 0 < (adsCoverMap w).1 := by
      have : (adsCoverMap w).2.1 = w.space 1 := by rw [h1, h2, h]
      rw [this] at h4
      by_contra hc
      nlinarith [sq_nonneg (w.space 0)]
    have h8 := hm.1
    rw [Real.arccos_one, sub_zero, abs_lt] at h8
    rw [hx] at h7
    have h9 : 0 < Real.cos w.angle := (mul_pos_iff_of_pos_left hr).1 h7
    constructor
    · by_contra hc
      refine absurd h9 (not_lt.2 ?_)
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
    · by_contra hc
      exact absurd h9 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc) (by linarith [Real.pi_pos])))
  have h3 : (adsCoverMap (adsConeLift 1 u)).2.1 = (adsConeLift 1 u).space 1 ↔ u.1 = u.2 1 := by
    rw [h1, h2, mul_right_inj' hM.ne']
  rw [mem_nullPlane_iff, mem_nullHalf_iff, h3, h2, mul_pos_iff_of_pos_left hM]
  exact ⟨⟨fun h => h.2, fun h => ⟨key h, h⟩⟩, ⟨fun h => h.2, fun h => ⟨key h.1, h⟩⟩⟩

/-- The sign of the height in the chart, for `|θ| < π/2`: that of `u_t − u₂`. -/
theorem nullHeight_coneLift {u : 𝕄} (h : -(π / 2) < (adsConeLift 1 u).angle ∧ (adsConeLift 1 u).angle < π / 2) :
    (nullHeight (adsConeLift 1 u) < 0 ↔ u.1 < u.2 1) ∧ (0 < nullHeight (adsConeLift 1 u) ↔ u.2 1 < u.1) := by
  obtain ⟨M, hM, h1, h2, -⟩ := coneLift_coords u
  obtain ⟨k1, k2⟩ := nullHeight_sign h.1 h.2
  rw [k1, k2, h1, h2, mul_lt_mul_iff_right₀ hM, mul_lt_mul_iff_right₀ hM]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem adsBoost_mem_nullPlane (ζ : ℝ) {w : AdSCover 2} (hw : w ∈ nullPlane) : adsBoost ζ w ∈ nullPlane := by
  obtain ⟨u, rfl⟩ := nullPlane_subset_range hw
  have h := (coneLift_mem_null_iff u).1.1 hw
  obtain ⟨b0, -, b2⟩ := adsBTZBoost_coords ζ u
  rw [adsBoost_coneLift, (coneLift_mem_null_iff _).1, b0, b2, h]

/-- **The boosts keep the two sides of `L₁`.** -/
theorem nullHeight_adsBoost (ζ : ℝ) (w : AdSCover 2) :
    (0 < nullHeight (adsBoost ζ w) ↔ 0 < nullHeight w) ∧ (nullHeight (adsBoost ζ w) < 0 ↔ nullHeight w < 0) := by
  have key : ∀ (ζ : ℝ) (w : AdSCover 2), (0 < nullHeight w → 0 < nullHeight (adsBoost ζ w)) ∧
      (nullHeight w < 0 → nullHeight (adsBoost ζ w) < 0) := fun ζ w => by
    rw [(nullHeight_sign_iff w).1, (nullHeight_sign_iff w).2, (nullHeight_sign_iff _).1, (nullHeight_sign_iff _).2]
    exact ⟨fun ⟨z, hz, h⟩ => ⟨_, adsBoost_mem_nullPlane ζ hz, ((isAdsLift_adsBoost ζ).lt_top_iff _ _).2 h⟩,
      fun ⟨z, hz, h⟩ => ⟨_, adsBoost_mem_nullPlane ζ hz, ((isAdsLift_adsBoost ζ).lt_top_iff _ _).2 h⟩⟩
  refine ⟨⟨fun h => ?_, (key ζ w).1⟩, ⟨fun h => ?_, (key ζ w).2⟩⟩
  · have := (key (-ζ) _).1 h; rwa [adsBoost_neg_apply] at this
  · have := (key (-ζ) _).2 h; rwa [adsBoost_neg_apply] at this

/-- **On `L₁⁺` the boost of rapidity `ζ` is `(x₀; t, y₁, y₂) ↦ (x₀; e^ζ t, y₁, e^ζ y₂)`**; so `L₁⁺` goes onto itself. -/
theorem adsBoost_nullHalf (ζ : ℝ) {w : AdSCover 2} (hw : w ∈ nullHalf) : adsBoost ζ w ∈ nullHalf ∧
    (adsCoverMap (adsBoost ζ w)).1 = (adsCoverMap w).1 ∧ (adsCoverMap (adsBoost ζ w)).2.1 = Real.exp ζ * (adsCoverMap w).2.1 ∧
    (adsBoost ζ w).space 0 = w.space 0 ∧ (adsBoost ζ w).space 1 = Real.exp ζ * w.space 1 := by
  obtain ⟨-, h1, h2⟩ := (mem_nullHalf_iff w).1 hw
  obtain ⟨k0, k1, k2, k3⟩ := adsBoost_coords ζ w
  have e : (adsBoost ζ w).space 1 = Real.exp ζ * w.space 1 := by rw [k3, h1, ← Real.cosh_add_sinh]; ring
  refine ⟨⟨adsBoost_mem_nullPlane ζ hw.1, ?_⟩, k0, ?_, k2, e⟩
  · rw [e]; exact mul_pos (Real.exp_pos _) h2
  · rw [k1, h1, ← Real.cosh_add_sinh]; ring

theorem image_adsBoost_nullHalf (ζ : ℝ) : adsBoost ζ '' nullHalf = nullHalf := by
  refine Subset.antisymm (image_subset_iff.2 fun w hw => (adsBoost_nullHalf ζ hw).1) fun w hw => ⟨_, (adsBoost_nullHalf (-ζ) hw).1, ?_⟩
  have := adsBoost_neg_apply (-ζ) w
  rwa [neg_neg] at this

/-- **The causal order along the light-like geodesics of `L₁` orthogonal to `c̃`**: two points `x`, `x'` of `L₁` with the same `y₁` are
light-like related, `⟨x, x'⟩ = 1`, neither is in the chronological past of the other, and `x ≤ x'` iff `y₂ ≤ y₂'`. -/
theorem nullPlane_order {x x' : AdSCover 2} (hx : x ∈ nullPlane) (hx' : x' ∈ nullPlane) (h : x.space 0 = x'.space 0) :
    kPolar (-1) (adsCover x : KAmb 2) (adsCover x' : KAmb 2) = 1 ∧ ¬ adsCoverCausality.lt ⊤ x x' ∧
      (adsCoverCausality.le ⊤ x x' ↔ x.space 1 ≤ x'.space 1) := by
  -- `x₀ = √(1 + y₁²)`, `tan θ = y₂/x₀`
  have co : ∀ w ∈ nullPlane, (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ (adsCoverMap w).2.1 = w.space 1 ∧
      0 < (adsCoverMap w).1 ∧ (adsCoverMap w).1 ^ 2 = 1 + w.space 0 ^ 2 ∧ Real.tan w.angle = w.space 1 / (adsCoverMap w).1 := by
    intro w hw
    obtain ⟨h1, h2⟩ := (mem_nullPlane_iff w).1 hw
    have hr := adsRad_pos w.space
    have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
    have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
    have hc := Real.cos_pos_of_mem_Ioo h1
    refine ⟨h1, h2, hx ▸ mul_pos hr hc, ?_, ?_⟩
    · have h4 : (adsCoverMap w).1 ^ 2 + (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
        rw [hx, ht, ← adsRad_sq_two]; linear_combination adsRad w.space ^ 2 * Real.sin_sq_add_cos_sq w.angle
      rw [h2] at h4; linarith
    · rw [← h2, hx, ht, Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ hr.ne']
  obtain ⟨a1, a2, a3, a4, a5⟩ := co x hx
  obtain ⟨b1, b2, b3, b4, b5⟩ := co x' hx'
  have e : (adsCoverMap x).1 = (adsCoverMap x').1 := (sq_eq_sq₀ a3.le b3.le).1 (by rw [a4, b4, h])
  have hP : kPolar (-1) (adsCover x : KAmb 2) (adsCover x' : KAmb 2) = 1 := by
    rw [kPolar, minkB_two]
    show (adsCoverMap x).1 * (adsCoverMap x').1 + -1 * (-((adsCoverMap x).2.1 * (adsCoverMap x').2.1) + x.space 0 * x'.space 0 +
      x.space 1 * x'.space 1) = 1
    rw [← e, a2, b2, ← h]; linear_combination a4
  have hd : adsSphDist x x' = |x'.angle - x.angle| := by
    have h1 := kPolar_adsCover x x'
    rw [hP] at h1
    have h2 := (mul_eq_zero.1 (by linarith : adsRad x.space * adsRad x'.space * (Real.cos (x'.angle - x.angle) - Real.cos (adsSphDist x x')) = 0)).resolve_left
      (mul_pos (adsRad_pos _) (adsRad_pos _)).ne'
    refine Real.injOn_cos ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩ ⟨abs_nonneg _, ?_⟩ ?_
    · rw [abs_le]; constructor <;> linarith [a1.1, a1.2, b1.1, b1.2]
    · rw [Real.cos_abs]; linarith
  refine ⟨hP, fun h1 => ?_, ?_⟩
  · have := adsSphDist_lt_of_adsCoverCausality_lt h1
    rw [hd] at this
    exact absurd (le_abs_self _) (not_le.2 this)
  · rw [adsCoverCausality_le_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial, hd,
      show |x'.angle - x.angle| ≤ x'.angle - x.angle ↔ 0 ≤ x'.angle - x.angle from
        ⟨fun h => (abs_nonneg _).trans h, fun h => (abs_of_nonneg h).le⟩, sub_nonneg,
      ← Real.strictMonoOn_tan.le_iff_le a1 b1, a5, b5, e, div_le_div_iff_of_pos_right b3]

/-- `L₁⁺` is in the causal future of `c̃`, as l.1284 says; the other half of `L₁ ∖ c̃` is in its causal past. -/
theorem nullPlane_causal {w : AdSCover 2} (hw : w ∈ nullPlane) :
    (0 < w.space 1 → ∃ z ∈ adsInstLift, adsCoverCausality.le ⊤ z w) ∧ (w.space 1 < 0 → ∃ z ∈ adsInstLift, adsCoverCausality.le ⊤ w z) := by
  have hz : adsGeodPt (w.space 0) ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨_, rfl⟩
  have h1 := ((mem_line_iff_height _).1 hz)
  have h0 : (adsGeodPt (w.space 0)).space 0 = w.space 0 := by simp [adsGeodPt, eSp]
  exact ⟨fun h => ⟨_, hz, (nullPlane_order h1.1 hw h0).2.2.2 (by rw [h1.2]; exact h.le)⟩,
    fun h => ⟨_, hz, (nullPlane_order hw h1.1 h0.symm).2.2.2 (by rw [h1.2]; exact h.le)⟩⟩

/-- **The gluing isometries are the boosts**: a lift to `ũAdS₃` of an element of `G₋₁` that fixes every point of `c̃` is the boost of some rapidity `ζ`; `ζ ≠ 0` iff it is
not the identity. -/
theorem exists_eq_adsBoost {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ) (hfix : ∀ w ∈ adsInstLift, φ w = w) :
    ∃ ζ : ℝ, φ = adsBoost ζ ∧ (φ ≠ Homeomorph.refl _ → ζ ≠ 0) := by
  have hc : ∀ b, adsGeodPt b ∈ adsInstLift := fun b => by rw [adsInstLift_eq_range]; exact ⟨b, rfl⟩
  have hg : ∀ b, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap (adsGeodPt b)) = adsCoverMap (adsGeodPt b) := fun b => by
    have := hφ.coe (adsGeodPt b)
    rw [hfix _ (hc b)] at this
    exact this.symm
  have e : ∀ b, adsCoverMap (adsGeodPt b) = √(1 + b ^ 2) • kBase 2 + b • adsBTZE1 := fun b => by
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [adsCoverMap, adsGeodPt, kBase, adsBTZE1, eSp, adsRad, norm_smul]
  have h0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by simpa [e] using hg 0
  have h1 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = adsBTZE1 := by simpa [e, h0] using hg 1
  obtain ⟨ζ, rfl⟩ := exists_adsBTZGamma_of_fix h0 h1
  have h2 : φ = adsBoost ζ := hφ.eq_of_apply_eq (isAdsLift_adsBoost ζ) (z := adsGeodPt 0) (by rw [hfix _ (hc 0), adsBoost_line _ (Or.inl (hc 0))])
  exact ⟨ζ, h2, fun h3 h4 => h3 (by rw [h2, h4, adsBoost_zero])⟩

/-- **When `γ` sends a point of `L₁⁺` in its own causal past**: for the boost `γ` of rapidity `ζ` and `x ∈ L₁⁺`, the points `x` and `γ x` are
light-like related, `⟨x, γ x⟩ = 1`; `γ x ≤ x` iff `ζ ≤ 0`; `x ≤ γ x` iff `0 ≤ ζ`; and `γ x ≠ x` for `ζ ≠ 0`. -/
theorem push_iff (ζ : ℝ) {x : AdSCover 2} (hx : x ∈ nullHalf) :
    kPolar (-1) (adsCover x : KAmb 2) (adsCover (adsBoost ζ x) : KAmb 2) = 1 ∧ ¬ adsCoverCausality.lt ⊤ x (adsBoost ζ x) ∧
      ¬ adsCoverCausality.lt ⊤ (adsBoost ζ x) x ∧ (adsCoverCausality.le ⊤ (adsBoost ζ x) x ↔ ζ ≤ 0) ∧
      (adsCoverCausality.le ⊤ x (adsBoost ζ x) ↔ 0 ≤ ζ) ∧ (ζ ≠ 0 → adsBoost ζ x ≠ x) := by
  obtain ⟨h1, -, -, h2, h3⟩ := adsBoost_nullHalf ζ hx
  obtain ⟨k1, k2, k3⟩ := nullPlane_order hx.1 h1.1 h2.symm
  obtain ⟨-, k5, k6⟩ := nullPlane_order h1.1 hx.1 h2
  rw [h3] at k3 k6
  rw [mul_le_iff_le_one_left hx.2, Real.exp_le_one_iff] at k6
  rw [le_mul_iff_one_le_left hx.2, Real.one_le_exp_iff] at k3
  refine ⟨k1, k2, k5, k6, k3, fun h e => h ?_⟩
  rw [e] at h3
  exact Real.exp_eq_one_iff ζ |>.1 (mul_right_cancel₀ hx.2.ne' (by rw [one_mul]; exact h3.symm))

/-- `L₁⁺` is not empty: the point of the chart at the vector `(1; 0, 1)`. -/
theorem nullHalf_nonempty : nullHalf.Nonempty := by
  have h : adsConeLift 1 (mink3 1 0 1) ∈ nullHalf := (coneLift_mem_null_iff _).2.2 (by simp)
  exact ⟨_, h⟩

end HalfPlane

/-! ## 5. The circle of the cut -/

section Circle

/-- The vector `(1; 0, 1)`, normal to `p`: the light-like direction of `L₁⁺`. -/
def nullVec : 𝕄 := mink3 1 0 1

theorem nullVec_coords : nullVec.1 = 1 ∧ nullVec.2 0 = 0 ∧ nullVec.2 1 = 1 := by simp [nullVec]

theorem tpMk_nullVec_ne : tpMk p₁ nullVec ≠ 0 := tpMk_ne_zero_of_pos (by rw [nullVec_coords.2.2]; exact one_pos)

/-- `u` has the direction of `L₁⁺` at `p` iff `u_t = u₂ > 0`. -/
theorem dirOf_eq_null_iff {u : 𝕄} (hu : tpMk p₁ u ≠ 0) : dirOf p₁ u = dirOf p₁ nullVec ↔ u.1 = u.2 1 ∧ 0 < u.2 1 := by
  obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
  obtain ⟨h0, h1, h2⟩ := nullVec_coords
  constructor
  · intro h
    obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq p₁ hu tpMk_nullVec_ne h
    have e0 : u.1 = k := by rw [e]; show k * nullVec.1 + c * (p₁ : 𝕄).1 = _; rw [h0, p0]; ring
    have e2 : u.2 1 = k := by rw [e]; show k * nullVec.2 1 + c * (p₁ : 𝕄).2 1 = _; rw [h2, p2]; ring
    exact ⟨by rw [e0, e2], by rw [e2]; exact hk⟩
  · rintro ⟨h3, h4⟩
    rw [← dirOf_smul_of_pos p₁ tpMk_nullVec_ne h4]
    refine dirOf_congr p₁ ((tpMk_eq_tpMk_iff p₁).2 ⟨u.2 0, adsBTZ_mink_ext ?_ ?_ ?_⟩)
    · show u.1 = u.2 1 * nullVec.1 + u.2 0 * (p₁ : 𝕄).1
      rw [h0, p0, h3]; ring
    · show u.2 0 = u.2 1 * nullVec.2 0 + u.2 0 * (p₁ : 𝕄).2 0
      rw [h1, p1]; ring
    · show u.2 1 = u.2 1 * nullVec.2 1 + u.2 0 * (p₁ : 𝕄).2 1
      rw [h2, p2]; ring

theorem coneLift_mem_nullHalf_iff (u : 𝕄) : adsConeLift 1 u ∈ nullHalf ↔ tpMk p₁ u ≠ 0 ∧ dirOf p₁ u = dirOf p₁ nullVec := by
  rw [(coneLift_mem_null_iff u).2]
  exact ⟨fun h => ⟨tpMk_ne_zero_of_pos h.2, (dirOf_eq_null_iff (tpMk_ne_zero_of_pos h.2)).2 h⟩, fun h => (dirOf_eq_null_iff h.1).1 h.2⟩

/-- The boosts fix the direction of `L₁⁺`. -/
theorem boost_smul_nullDir (c : ℝ) : boostGammaP c • dirOf p₁ nullVec = dirOf p₁ nullVec := by
  obtain ⟨h0, h1, h2⟩ := nullVec_coords
  obtain ⟨b0, b1, b2⟩ := adsBTZBoost_coords c nullVec
  rw [← dirOf_gammaP p₁ (boostGammaP c) tpMk_nullVec_ne]
  refine (dirOf_eq_null_iff (tpMk_gammaP_ne_zero _ tpMk_nullVec_ne)).2 ?_
  show ((𝐁 c) nullVec).1 = ((𝐁 c) nullVec).2 1 ∧ 0 < ((𝐁 c) nullVec).2 1
  rw [b0, b2, h0, h2]
  exact ⟨by ring, by nlinarith [Real.exp_pos c, Real.cosh_add_sinh c]⟩

/-- **`Δ` is developing data of the circle of the cut along `L₁⁺` glued back by `γ`, the boost of rapidity `ζ`**, read in the chart
`GX.adsConeLift 1`:

* the circle is at the direction `p` of `c̃`; on `]s₀, s₀ + 1[` the developing map takes every direction once but that of `L₁⁺`, which it
  takes at `s₀` and at `s₀ + 1` (`glue`, `face`);
* the period turns from the future side of `L₁⁺` to its past side: just before `s₀ + 1` the directions have `u_t < u₂`, just after
  `u₂ < u_t` (`side`);
* the lifted holonomy, `d (s + 1) = h d(s)`, is `γ⁻¹` (`hol`);
* the circle is the link of the surgery of `GX.BBS.HSLinkRemarks`, `ℓ(p)` cut at the direction of `L₁⁺` and glued back by `γ`, `γ` gluing the
  copy on the past side into the copy on the future side (`src = false`). -/
structure IsCutLine {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (ζ s₀ : ℝ) : Prop where
  pt_eq : C.pt = p₁
  hol : ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 (-ζ)
  glue : IsConeGlue Δ nullHalf adsInstLift (adsConeLift 1) s₀ (s₀ + 1)
  face : ∀ u, adsConeLift 1 u ∈ nullHalf ↔ tpMk C.pt u ≠ 0 ∧ dirOf C.pt u = Δ.d (s₀ + 1)
  side : ∀ᶠ s in 𝓝 (s₀ + 1), ∀ u, tpMk C.pt u ≠ 0 → dirOf C.pt u = Δ.d s →
    (s < s₀ + 1 → u.1 < u.2 1) ∧ (s₀ + 1 < s → u.2 1 < u.1)
  link : ∃ γ : GammaP C.pt, (γ : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧ C.IsCutGlueLink nullVec γ false

/-- At `p`, the copy on the past side of the ray of `(1; 0, 1)` is crossed first in the positive sense. -/
theorem sourceFirst_null {x : HS 2} (hx : x = p₁) : SourceFirst x nullVec false := by
  subst hx
  intro v hv hvol
  obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
  obtain ⟨h0, h1, h2⟩ := nullVec_coords
  have hn : nullVec ≠ 0 := fun h => by rw [h] at h0; exact zero_ne_one h0
  rw [futureSide_iff (by rw [minkQ_two, h0, h1, h2]; norm_num) hn, minkB_two, h0, h1, h2]
  rw [vol3_eq, p0, p1, p2, h0, h1, h2] at hvol
  simp only [Bool.false_eq_true, iff_false, not_lt]
  linarith

/-- **The circle of the cut exists**, for every `ζ`. -/
theorem exists_isCutLine (ζ : ℝ) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (s₀ : ℝ),
    IsCutLine Δ ζ s₀ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  have hp : p₁ ∈ HS.piece 2 .deSitter := SingularHSStructure.isoBasePt_mem
  obtain ⟨g, hg, hfix⟩ := exists_lift_fixed (le_of_lt hp) θ (boostGammaP (-ζ))
  obtain ⟨td, htd⟩ := linkCover_surjective p₁ θ (dirOf p₁ nullVec)
  have hgt : g td = td := by
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 (show linkCover p₁ θ td = linkCover p₁ θ (g td) by
      rw [hg, htd, boost_smul_nullDir])
    obtain ⟨h1, h2⟩ := CutGlue.GTilde.sub_lt_one_of_fixed hfix td
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    rw [hn]; simp
  obtain ⟨L, i, cs, hcs, hL, E, D, hl⟩ := exists_isLiftedDev_delta_sq_mul p₁ θ hg hfix
  have hsurj : range D = univ := hl.range_eq_univ two_ne_zero hfix rfl
  obtain ⟨s₀, hs₀⟩ := hsurj.symm.subset (mem_univ td)
  obtain ⟨hE, hDc, hDm, hdev, hDf⟩ := id hl
  have happ : ∀ s, D (s + 1) = g (D s) + 2 := fun s => by
    rw [hDf, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; norm_num
  have hs₁ : D (s₀ + 1) = td + 2 := by rw [happ, hs₀, hgt]
  have hper : ∀ t, linkCover p₁ θ (t + 2) = linkCover p₁ θ t := fun t => by
    have := linkCover_add_two_mul p₁ θ t 1
    rwa [Int.cast_one, mul_one] at this
  obtain ⟨Δ, -, hΔd, hΔh⟩ := DSApex.exists_devData (GammaLinkCircle.mk p₁ cs hcs hL) hE hdev (ρ := boostGammaP (-ζ)) (fun s => by
    show linkCover p₁ θ (D (s + 1)) = _
    rw [happ, hper, hg]; rfl)
  have hd : ∀ s, Δ.d s = linkCover p₁ θ (D s) := fun s => by rw [hΔd]; rfl
  have hd₁ : Δ.d (s₀ + 1) = dirOf p₁ nullVec := by rw [hd, hs₁, hper, htd]
  have himg : D '' Ioo s₀ (s₀ + 1) = Ioo td (td + 2) := by
    refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨s, hs, rfl⟩; exact ⟨hs₀ ▸ hDm hs.1, hs₁ ▸ hDm hs.2⟩
    · obtain ⟨s, rfl⟩ := hsurj.symm.subset (mem_univ t)
      exact ⟨s, ⟨hDm.lt_iff_lt.1 (hs₀ ▸ ht.1), hDm.lt_iff_lt.1 (hs₁ ▸ ht.2)⟩, rfl⟩
  have hface : ∀ u, adsConeLift 1 u ∈ nullHalf ↔ tpMk p₁ u ≠ 0 ∧ dirOf p₁ u = Δ.d (s₀ + 1) := fun u => by
    rw [hd₁, coneLift_mem_nullHalf_iff]
  refine ⟨L, i, _, Δ, s₀, rfl, by rw [hΔh]; rfl, ⟨?_, ⟨1, fun u => ?_⟩, isClosed_nullHalf_union_line, ?_, coneLift_mem_line_iff, by linarith, le_rfl, ?_, ?_⟩,
    hface, ?_, boostGammaP ζ, rfl, θ, hθ, E, D, g, hl, fun t => ?_, hfix⟩
  · exact (isOpen_adsConeSheet 1).isOpenEmbedding_subtypeVal.comp (adsConeHomeo (Or.inl rfl)).isOpenEmbedding
  · rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl
  · rintro w (hw | hw)
    · exact nullPlane_subset_range hw.1
    · exact line_subset_range hw
  · intro s hs s' hs' e
    rw [hd, hd] at e
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 e
    have h1 := himg ▸ mem_image_of_mem D hs
    have h2 := himg ▸ mem_image_of_mem D hs'
    have e1 : (-1 : ℝ) < n := by linarith [h1.2, h2.1]
    have e2 : (n : ℝ) < 1 := by linarith [h1.1, h2.2]
    have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    exact hDm.injective (by rw [hn]; simp)
  · intro u hu
    rw [hface, and_iff_right hu, hd₁, show Δ.d '' Ioo s₀ (s₀ + 1) = linkCover p₁ θ '' Ioo td (td + 2) by
      rw [← himg, ← image_comp]; exact image_congr fun s _ => hd s]
    constructor
    · rintro e ⟨t, ht, e'⟩
      rw [e, ← htd] at e'
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p₁ θ).1 e'
      have e1 : (-1 : ℝ) < n := by linarith [ht.2]
      have e2 : (n : ℝ) < 0 := by linarith [ht.1]
      have e1 : (-1 : ℤ) < n := by exact_mod_cast e1
      have e2 : n < (0 : ℤ) := by exact_mod_cast e2
      omega
    · intro e
      obtain ⟨t₀, ht₀⟩ := linkCover_surjective p₁ θ (dirOf p₁ u)
      obtain ⟨n, h1, h2, h3⟩ := exists_linkCover_eq_Ico θ td t₀
      rcases h1.eq_or_lt with h5 | h5
      · rw [← ht₀, h3, ← h5, htd]
      · exact absurd ⟨_, ⟨h5, h2⟩, h3.symm.trans ht₀⟩ e
  · have hnear : ∀ᶠ s in 𝓝 (s₀ + 1), D s ∈ Ioo (D (s₀ + 1) - 1) (D (s₀ + 1) + 1) :=
      hDc.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
    filter_upwards [hnear] with s hs u hu e
    have hu' : tpMk p₁ u ≠ 0 := hu
    have e : dirOf p₁ u = Δ.d s := e
    have key : ∀ v : 𝕄, tpMk p₁ v ≠ 0 → ∃ k : ℝ, 0 < k ∧ tpMk p₁ (k • v) = ((dirOf p₁ v : Link p₁) : TpHS p₁) := fun v h0 =>
      ⟨‖tpMk p₁ v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), by rw [coe_dirOf p₁ h0]; exact Submodule.Quotient.mk_smul _ _ _⟩
    obtain ⟨k, hk, e1⟩ := key u hu'
    obtain ⟨k', hk', e2⟩ := key nullVec tpMk_nullVec_ne
    rw [e, hd] at e1
    rw [← hd₁, hd] at e2
    obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
    obtain ⟨h0, h1, h2⟩ := nullVec_coords
    have hkk := mul_pos hk hk'
    constructor <;> intro h
    · have hpos := CutGlue.vol3_linkCover_pos hθ (hDm h) (by linarith [hs.1]) e1 e2
      rw [vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq, p0, p1, p2, h0, h1, h2, ← mul_assoc] at hpos
      have := (mul_pos_iff_of_pos_left hkk).1 hpos
      linarith
    · have hpos := CutGlue.vol3_linkCover_pos hθ (hDm h) (by linarith [hs.2]) e2 e1
      rw [vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq, p0, p1, p2, h0, h1, h2, ← mul_assoc] at hpos
      have := (mul_pos_iff_of_pos_left (mul_pos hk' hk)).1 hpos
      linarith
  · rw [hg]
    show _ = cutGlueHol p₁ nullVec (boostGammaP ζ) false • _
    rw [cutGlueHol, if_pos (sourceFirst_null rfl)]
    congr 1
    refine (inv_eq_of_mul_eq_one_right (Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_)))).symm
    show (𝐁 ζ) ((𝐁 (-ζ)) v) = v
    rw [← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]

namespace IsCutLine

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ζ s₀ : ℝ}

theorem pt_mem (h : IsCutLine Δ ζ s₀) : C.pt ∈ HS.piece 2 .deSitter := h.pt_eq ▸ SingularHSStructure.isoBasePt_mem

theorem hol_ne_one (h : IsCutLine Δ ζ s₀) (hζ : ζ ≠ 0) : Δ.hol ≠ 1 := fun h1 => by
  have h2 := h.hol
  rw [h1] at h2
  have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) nullVec).1) h2
  obtain ⟨b0, -, -⟩ := adsBTZBoost_coords (-ζ) nullVec
  obtain ⟨h0, -, h4⟩ := nullVec_coords
  change nullVec.1 = ((𝐁 (-ζ)) nullVec).1 at h3
  rw [b0, h0, h4] at h3
  have := Real.exp_eq_one_iff (-ζ) |>.1 (by rw [← Real.cosh_add_sinh]; linarith)
  exact hζ (by linarith)

/-- **The sign of the circle of the cut, computed on the developing map.** The lifted holonomy is `δ² g`, `g` a lift with fixed points of `γ⁻¹`, the
boost of rapidity `−ζ`; it sends the time-like direction `(1; 0, 0)` to `(cosh ζ; 0, −sinh ζ)`, and the oriented angle from the first to the second has
the sign of `ζ`. So the time-like directions are moved up iff `ζ > 0`: the type is `.spacelike true 2` for `ζ > 0`, `.spacelike false 2` for `ζ < 0`. -/
theorem hasType (h : IsCutLine Δ ζ s₀) : (0 < ζ → C.HasType (.spacelike true 2)) ∧ (ζ < 0 → C.HasType (.spacelike false 2)) := by
  obtain ⟨γ, hγ, θ, hθ, E, D, g, hl, hg, hfix⟩ := h.link
  have hp := h.pt_mem
  rw [cutGlueHol, if_pos (sourceFirst_null h.pt_eq)] at hg
  obtain ⟨p0, p1, p2⟩ : (C.pt : 𝕄).1 = 0 ∧ (C.pt : 𝕄).2 0 = 1 ∧ (C.pt : 𝕄).2 1 = 0 := h.pt_eq ▸ adsBTZ_isoBasePt_coords
  set e₀ : 𝕄 := mink3 1 0 0
  have he : tpMk C.pt e₀ ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff C.pt).1 h0
    have h1 : e₀.1 = c * (C.pt : 𝕄).1 := by rw [hc]; rfl
    rw [p0, mul_zero] at h1; simp [e₀] at h1
  have hinv : ∀ v : 𝕄, (((γ⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = (𝐁 (-ζ)) v := fun v => by
    refine (((γ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)).injective ?_
    rw [gammaP_coe_apply_inv, hγ, ← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]
  obtain ⟨b0, b1, b2⟩ := adsBTZBoost_coords (-ζ) e₀
  -- the oriented angle
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ (dirOf C.pt e₀)
  have key : ∀ v : 𝕄, tpMk C.pt v ≠ 0 → ∃ k : ℝ, 0 < k ∧ tpMk C.pt (k • v) = ((dirOf C.pt v : Link C.pt) : TpHS C.pt) := fun v h0 =>
    ⟨‖tpMk C.pt v‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), by rw [coe_dirOf C.pt h0]; exact Submodule.Quotient.mk_smul _ _ _⟩
  obtain ⟨k, hk, e1⟩ := key _ he
  obtain ⟨k', hk', e2⟩ := key _ (tpMk_gammaP_ne_zero (γ⁻¹) he)
  rw [dirOf_gammaP C.pt _ he, ← ht₀] at e2
  rw [← ht₀] at e1
  obtain ⟨s1, s2⟩ := CutGlue.sign_of_lift hθ hg hfix e1 e2
  have hv : vol3 C.pt (k • e₀) (k' • (((γ⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) e₀) = k * k' * Real.sinh ζ := by
    rw [hinv, vol3_smul_mid, CutGlue.vol3_smul_right, vol3_eq, p0, p1, p2, b0, b1, b2]
    simp [e₀, Real.sinh_neg]; ring
  rw [hv] at s1 s2
  have hkk := mul_pos hk hk'
  have hf : linkCover C.pt θ t₀ ∈ dsFutureDirs C.pt := by
    rw [ht₀]
    have hh : ∀ p : HS 2, p = p₁ → tpMk p e₀ ≠ 0 → dirOf p e₀ ∈ dsFutureDirs p := by
      rintro p rfl h0
      have := (isFutureTimelike_dsProj_isoBasePt_iff (Or.inl rfl) h0).2 (by simp [e₀])
      rwa [one_smul] at this
    exact hh _ h.pt_eq he
  have hne : ζ ≠ 0 → γ⁻¹ ≠ 1 := fun hζ h1 => by
    have h3 := hinv nullVec
    rw [h1] at h3
    change nullVec = _ at h3
    have h4 := congrArg Prod.fst h3
    obtain ⟨c0, -, -⟩ := adsBTZBoost_coords (-ζ) nullVec
    obtain ⟨h0, -, h5⟩ := nullVec_coords
    rw [c0, h0, h5] at h4
    have := Real.exp_eq_one_iff (-ζ) |>.1 (by rw [← Real.cosh_add_sinh]; linarith)
    exact hζ (by linarith)
  have hreg : HS.region C.pt = .deSitter := HS.region_eq_of_mem hp
  constructor
  · intro hζ
    have hpos : 0 < k * k' * Real.sinh ζ := mul_pos hkk (Real.sinh_pos_iff.2 hζ)
    have hg1 : g ≠ 1 := fun h1 => by
      rcases timelike_spacelike_dir hp (hne hζ.ne') hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩ <;> have := hT t₀ (Or.inl hf) <;>
        rw [h1, GTilde.one_apply] at this <;> exact lt_irrefl _ this
    rcases timelike_spacelike_dir hp (hne hζ.ne') hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩
    · refine ⟨θ, hθ, E, D, _, hl, hreg, by norm_num, g, hfix, (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1, rfl, fun s hs => ?_⟩
      rw [iPlus_of_deSitter hp] at hs
      exact (hT (D s) (Or.inl hs)).le
    · exact absurd (s2 (hT t₀ (Or.inl hf))) (not_lt.2 hpos.le)
  · intro hζ
    have hneg : k * k' * Real.sinh ζ < 0 := mul_neg_of_pos_of_neg hkk (Real.sinh_neg_iff.2 hζ)
    have hg1 : g ≠ 1 := fun h1 => by
      rcases timelike_spacelike_dir hp (hne hζ.ne) hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩ <;> have := hT t₀ (Or.inl hf) <;>
        rw [h1, GTilde.one_apply] at this <;> exact lt_irrefl _ this
    rcases timelike_spacelike_dir hp (hne hζ.ne) hg hfix with ⟨hT, -⟩ | ⟨hT, -⟩
    · exact absurd (s1 (hT t₀ (Or.inl hf))) (not_lt.2 hneg.le)
    · refine ⟨θ, hθ, E, D, _, hl, hreg, by norm_num, g, hfix, (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1, rfl, fun s hs => ?_⟩
      rw [iPlus_of_deSitter hp] at hs
      exact (hT (D s) (Or.inl hs)).le

end IsCutLine

end Circle

/-! ## 6. The cut along `L₁⁺`: the gluing rule -/

section Cut

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ζ s₀ : ℝ}

/-- `ũAdS₃` less the part `y₂ ≤ 0` of `L₁`: an open set that contains `L₁⁺` and both sides of `L₁`. -/
def crossing : Opens (AdSCover 2) := ⟨{w | nullHeight w ≠ 0 ∨ 0 < w.space 1},
  (isOpen_ne_fun continuous_nullHeight continuous_const).union (isOpen_lt continuous_const (continuous_space_apply 1))⟩

theorem mem_crossing_iff (w : AdSCover 2) : w ∈ crossing ↔ nullHeight w < 0 ∨ 0 < nullHeight w ∨ w ∈ nullHalf := by
  show nullHeight w ≠ 0 ∨ 0 < w.space 1 ↔ _
  rw [← lt_or_lt_iff_ne, nullHalf, mem_setOf_eq]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases lt_trichotomy (nullHeight w) 0 with h1 | h1 | h1
      exacts [Or.inl h1, Or.inr (Or.inr ⟨h1, h⟩), Or.inr (Or.inl h1)]
  · tauto

theorem nullHalf_subset_crossing : nullHalf ⊆ crossing := fun w hw => (mem_crossing_iff w).2 (Or.inr (Or.inr hw))

namespace IsCutLine

variable (h : IsCutLine Δ ζ s₀)

/-- **The space of the cut**, of record by DEC-373 (a): `ũAdS₃ ∖ (L₁⁺ ∪ c̃)` glued to `e(𝔢(L))`. -/
abbrev Space : Type := h.glue.Space

/-- Its singular AdS structure, of record by DEC-373 (b). -/
abbrev str : SingularKStructure (-1) h.Space := h.glue.str

include h in
theorem mem_rest_of_ne {w : AdSCover 2} (hw : nullHeight w ≠ 0) : w ∈ h.glue.rest := by
  show w ∉ nullHalf ∪ adsInstLift
  rw [nullHalf_union_line]; exact fun h1 => hw h1.1

theorem mem_rest_iff (w : AdSCover 2) : w ∈ h.glue.rest ↔ nullHeight w ≠ 0 ∨ w.space 1 < 0 := by
  show w ∉ nullHalf ∪ adsInstLift ↔ _
  rw [nullHalf_union_line, mem_setOf_eq, not_and_or, not_le]

include h in
/-- The points of `L₁⁺` are the developed ones of parameter `s₀ + 1`. -/
theorem exists_param {w : AdSCover 2} (hw : w ∈ nullHalf) : ∃ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 ∧ 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
    adsConeLift 1 (Δ.suspDev q) = w := by
  obtain ⟨u, rfl⟩ := nullPlane_subset_range hw.1
  obtain ⟨h1, h2⟩ := (h.face u).1 hw
  obtain ⟨t, r, e⟩ := Δ.exists_suspDev_eq_of_dirOf (u := u) (s := s₀ + 1) fun _ => h2
  refine ⟨((s₀ + 1, t), r), rfl, lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s₀ + 1, t), r)) fun h0 => h1 ?_, by rw [e]⟩
  rw [← e, Δ.suspDev_of_eq_zero h0.symm]
  exact (tpMk_eq_zero_iff C.pt).2 ⟨_, rfl⟩

/-- **Across `L₁⁺`**: near a regular parameter `q₀` with `s = s₀ + 1`, the points `Φ (r (cos t p + sin t w(s)))` with `s < s₀ + 1` are on the past side
of `L₁`, those with `s > s₀ + 1` on the future side; the class of the first is `[[E s, t], r]`, and so is the class of the **image by `γ`** of the
second. -/
theorem eventually_across {q₀ : (ℝ × Icc (0 : ℝ) π) × ℝ≥0} (hs : q₀.1.1 = s₀ + 1) (hq₀ : 0 < (q₀.2 : ℝ) * Real.sin q₀.1.2) :
    ∀ᶠ q in 𝓝 q₀, 0 < (q.2 : ℝ) * Real.sin q.1.2 ∧
      (q.1.1 < s₀ + 1 → nullHeight (adsConeLift 1 (Δ.suspDev q)) < 0 ∧
        ∃ hw, h.glue.cls ⟨adsConeLift 1 (Δ.suspDev q), hw⟩ = h.glue.cone (Δ.suspPt q)) ∧
      (s₀ + 1 < q.1.1 → 0 < nullHeight (adsConeLift 1 (Δ.suspDev q)) ∧
        ∃ hw, h.glue.cls ⟨adsBoost ζ (adsConeLift 1 (Δ.suspDev q)), hw⟩ = h.glue.cone (Δ.suspPt q)) ∧
      (q.1.1 = s₀ + 1 → adsConeLift 1 (Δ.suspDev q) ∈ nullHalf) := by
  have hcd : Continuous fun q => adsConeLift 1 (Δ.suspDev q) := (continuous_adsConeLift 1).comp Δ.continuous_suspDev
  have hsc : Continuous fun q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0 => q.1.1 := continuous_fst.fst
  have hw₀ : adsConeLift 1 (Δ.suspDev q₀) ∈ nullHalf := by
    obtain ⟨h1, h2⟩ := Δ.dirOf_suspDev hq₀
    exact (h.face _).2 ⟨h1, by rw [h2, hs]⟩
  have ha := ((mem_nullHalf_iff _).1 hw₀).1
  have hside := h.side
  rw [← hs] at hside
  filter_upwards [(isOpen_lt continuous_const continuous_radius).mem_nhds hq₀, hsc.continuousAt.eventually hside,
    hcd.continuousAt.eventually (((isOpen_lt continuous_const continuous_angle).inter (isOpen_lt continuous_angle continuous_const)).mem_nhds ha),
    hsc.continuousAt.eventually (isOpen_Ioo.mem_nhds (show q₀.1.1 ∈ Ioo s₀ (s₀ + 2) by rw [hs]; constructor <;> linarith))]
    with q hq k1 k2 k3
  have hq : 0 < (q.2 : ℝ) * Real.sin q.1.2 := hq
  obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
  obtain ⟨n1, n2⟩ := nullHeight_coneLift k2
  obtain ⟨m1, m2⟩ := k1 _ d1 d2
  rw [hs] at m1 m2
  refine ⟨hq, fun h1 => ?_, fun h1 => ?_, fun h1 => (h.face _).2 ⟨d1, by rw [d2, h1]⟩⟩
  · have h2 := n1.2 (m1 h1)
    exact ⟨h2, h.mem_rest_of_ne h2.ne, h.glue.cls_eq ⟨k3.1, h1⟩ hq _⟩
  · have h2 := n2.2 (m2 h1)
    refine ⟨h2, h.mem_rest_of_ne ((nullHeight_adsBoost ζ _).1.2 h2).ne', ?_⟩
    obtain ⟨⟨s, t⟩, r⟩ := q
    simp only at h1 k3 hq
    -- the parameter one period before
    have e1 : Δ.suspDev ((s, t), r) = (𝐁 (-ζ)) (Δ.suspDev ((s - 1, t), r)) := by
      have := Δ.suspDev_add_one (s - 1) t r
      rwa [sub_add_cancel, h.hol] at this
    have e2 : adsBoost ζ (adsConeLift 1 (Δ.suspDev ((s, t), r))) = adsConeLift 1 (Δ.suspDev ((s - 1, t), r)) := by
      rw [adsBoost_coneLift, e1, ← adsBTZBoost_add, add_neg_cancel, adsBTZBoost_zero]
    have e3 : Δ.suspPt ((s, t), r) = Δ.suspPt ((s - 1, t), r) := by
      have := Δ.suspPt_add_int 1 (s - 1) t r
      rwa [Int.cast_one, sub_add_cancel] at this
    rw [h.glue.cls_eq_cone_iff, e3]
    have e4 : s - 1 ∈ Ioo s₀ (s₀ + 1) := ⟨by linarith, by linarith [k3.2]⟩
    show adsBoost ζ _ ∈ h.glue.lap ∧ h.glue.toSusp (adsBoost ζ _) = _
    rw [e2]
    exact ⟨(h.glue.mem_lap_iff _).2 ⟨((s - 1, t), r), e4, hq, rfl⟩, h.glue.toSusp_eq e4 hq⟩

/-- **The printed rule.** There are an isomorphism `K₁` from `ũAdS₃ ∖ (L₁⁺ ∪ c̃)`, the class map, and an isomorphism `K` from the open set
`GX.CutGlueAdS.crossing`, which contains `L₁⁺`, into the glued space, with `K w = K₁ w = [w]` on the past side of `L₁` and `K w = K₁ (γ w) = [γ w]` on the
future side. So a curve that ends at `x ∈ L₁⁺` from the past side is continued by the class of a curve that starts at `γ x`
(`GX.CutGlueAdS.IsCutLine.continuation`). -/
theorem exists_rule : ∃ K₁ K : OpenPartialHomeomorph (AdSCover 2) h.Space,
    (K₁.source = h.glue.rest ∧ (∀ w : h.glue.rest, K₁ w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str K₁) ∧
    (K.source = crossing ∧ adsCoverStructure.IsIso h.str K) ∧
    (∀ w, nullHeight w < 0 → K w = K₁ w) ∧ (∀ w, 0 < nullHeight w → K w = K₁ (adsBoost ζ w)) ∧
    (∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q)) ∧
    ∀ w ∈ h.glue.rest, ∀ x ∈ nullHalf, K₁ w ≠ K x := by
  haveI := h.glue.nonempty_rest
  obtain ⟨K₁, a1, a2, a3⟩ := exists_isIso_of_isIsoEmbedding h.glue.isIsoEmbedding_cls
  obtain ⟨χ, b1, b2, b3, -⟩ := h.glue.exists_isIso_cone
  have hmem : ∀ {w}, w ∈ h.glue.rest → w ∈ K₁.source := fun hw => by rw [a1]; exact hw
  -- the map
  classical
  let f : AdSCover 2 → h.Space := fun w => if nullHeight w < 0 then K₁ w else if 0 < nullHeight w then K₁ (adsBoost ζ w) else
    if hw : w ∈ nullHalf then h.glue.cone (Δ.suspPt (h.exists_param hw).choose) else K₁ w
  have f1 : ∀ w, nullHeight w < 0 → f w = K₁ w := fun w hw => if_pos hw
  have f2 : ∀ w, 0 < nullHeight w → f w = K₁ (adsBoost ζ w) := fun w hw => by simp only [f]; rw [if_neg (not_lt.2 hw.le), if_pos hw]
  have f3 : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → f (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q) := by
    intro q hs hq
    obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev hq
    have hw : adsConeLift 1 (Δ.suspDev q) ∈ nullHalf := (h.face _).2 ⟨d1, by rw [d2, hs]⟩
    simp only [f]
    have h0 : nullHeight (adsConeLift 1 (Δ.suspDev q)) = 0 := hw.1
    rw [if_neg (by rw [h0]; exact lt_irrefl _), if_neg (by rw [h0]; exact lt_irrefl _), dif_pos hw]
    obtain ⟨c1, -, c3⟩ := (h.exists_param hw).choose_spec
    exact congrArg _ (Δ.suspPt_eq_of_suspDev_eq_of_injOn (S := {s₀ + 1}) (injOn_singleton _ _) c1 hs (h.glue.isOpenEmbedding.injective c3))
  -- a class off `L₁⁺` is not a point of the seam
  have hseam : ∀ w ∈ h.glue.rest, ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K₁ w ≠ h.glue.cone (Δ.suspPt q) := by
    intro w hw q hs hq e
    rw [a2 ⟨w, hw⟩, h.glue.cls_eq_cone_iff] at e
    obtain ⟨q', hs', hq', e'⟩ := (h.glue.mem_lap_iff w).1 e.1
    have e2 := e.2
    change h.glue.toSusp w = _ at e2
    rw [← e', h.glue.toSusp_eq hs' hq'] at e2
    obtain ⟨n, hn⟩ := suspPt_eq_regular hq' e2
    have hn : s₀ + 1 = q'.1.1 + n := by rw [← hs, hn]
    have e1 : (0 : ℝ) < n := by linarith [hs'.2]
    have e2 : (n : ℝ) < 1 := by linarith [hs'.1]
    have e1 : (0 : ℤ) < n := by exact_mod_cast e1
    have e2 : n < (1 : ℤ) := by exact_mod_cast e2
    omega
  have hinj : InjOn f crossing := by
    have hr : ∀ {w}, 0 < nullHeight w → adsBoost ζ w ∈ h.glue.rest := fun h1 => h.mem_rest_of_ne ((nullHeight_adsBoost ζ _).1.2 h1).ne'
    have key : ∀ w ∈ crossing, ∀ w' ∈ crossing, f w = f w' → (nullHeight w < 0 → w = w') ∧ (0 < nullHeight w → w = w') := by
      intro w _ w' hw' e
      constructor <;> intro h1 <;> [rw [f1 w h1] at e; rw [f2 w h1] at e] <;> rcases (mem_crossing_iff w').1 hw' with h2 | h2 | h2
      · rw [f1 w' h2] at e
        exact K₁.injOn (hmem (h.mem_rest_of_ne h1.ne)) (hmem (h.mem_rest_of_ne h2.ne)) e
      · rw [f2 w' h2] at e
        have := K₁.injOn (hmem (h.mem_rest_of_ne h1.ne)) (hmem (hr h2)) e
        rw [this] at h1
        exact absurd h1 (not_lt.2 ((nullHeight_adsBoost ζ _).1.2 h2).le)
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h2
        rw [f3 q hs hq] at e
        exact absurd e (hseam w (h.mem_rest_of_ne h1.ne) q hs hq)
      · rw [f1 w' h2] at e
        have := K₁.injOn (hmem (hr h1)) (hmem (h.mem_rest_of_ne h2.ne)) e
        rw [← this] at h2
        exact absurd h2 (not_lt.2 ((nullHeight_adsBoost ζ _).1.2 h1).le)
      · rw [f2 w' h2] at e
        exact (adsBoost ζ).injective (K₁.injOn (hmem (hr h1)) (hmem (hr h2)) e)
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h2
        rw [f3 q hs hq] at e
        exact absurd e (hseam _ (hr h1) q hs hq)
    intro w hw w' hw' e
    rcases (mem_crossing_iff w).1 hw with h1 | h1 | h1
    · exact (key w hw w' hw' e).1 h1
    · exact (key w hw w' hw' e).2 h1
    · rcases (mem_crossing_iff w').1 hw' with h2 | h2 | h2
      · exact ((key w' hw' w hw e.symm).1 h2).symm
      · exact ((key w' hw' w hw e.symm).2 h2).symm
      · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h1
        obtain ⟨q', hs', hq', rfl⟩ := h.exists_param h2
        rw [f3 q hs hq, f3 q' hs' hq'] at e
        obtain ⟨n, hn⟩ := suspPt_eq_regular hq (h.glue.isIsoEmbedding_cone.isOpenEmbedding.injective e)
        have e1 : q'.1.1 = q.1.1 + n := by rw [hn]
        rw [hs, hs', left_eq_add] at e1
        rw [hn, e1]; simp
  obtain ⟨K, k1, k2, k3⟩ := exists_isIso_of_local (A := adsCoverStructure) (B := h.str) crossing.isOpen hinj (by
    intro w hw
    rcases (mem_crossing_iff w).1 hw with h1 | h1 | h1
    · exact ⟨K₁, hmem (h.mem_rest_of_ne h1.ne), a3,
        eventually_of_mem ((isOpen_lt continuous_nullHeight continuous_const).mem_nhds h1) fun w' hw' => f1 w' hw'⟩
    · refine ⟨(adsBoost ζ).toOpenPartialHomeomorph.trans K₁, ?_, (isAdsLift_adsBoost ζ).isIso.trans a3,
        eventually_of_mem ((isOpen_lt continuous_const continuous_nullHeight).mem_nhds h1) fun w' hw' => f2 w' hw'⟩
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨trivial, hmem (h.mem_rest_of_ne ((nullHeight_adsBoost ζ _).1.2 h1).ne')⟩
    · obtain ⟨q, hs, hq, rfl⟩ := h.exists_param h1
      obtain ⟨ψ, c1, c2, -, c4⟩ := exists_isIso_susp (Δ := Δ) h.glue.isOpenEmbedding.continuous h.glue.covers hq
      refine ⟨ψ.trans χ, ?_, c2.trans b3, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, b1]; exact ⟨c1, trivial⟩
      · filter_upwards [c4 _ (h.eventually_across hs hq)] with w' ⟨q', ⟨d0, d1, d2, d3⟩, e1, e2⟩
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, e2, b2, ← e1]
        rcases lt_trichotomy q'.1.1 (s₀ + 1) with h2 | h2 | h2
        · obtain ⟨k1, k2, k3⟩ := d1 h2
          rw [f1 _ k1, ← k3]; exact a2 ⟨_, k2⟩
        · exact f3 q' h2 d0
        · obtain ⟨k1, k2, k3⟩ := d2 h2
          rw [f2 _ k1, ← k3]; exact a2 ⟨_, k2⟩)
  refine ⟨K₁, K, ⟨a1, a2, a3⟩, ⟨k1, k3⟩, k2 ▸ f1, k2 ▸ f2, k2 ▸ f3, fun w hw x hx e => ?_⟩
  obtain ⟨q, hs, hq, rfl⟩ := h.exists_param hx
  rw [k2, f3 q hs hq] at e
  exact hseam w hw q hs hq e

/-- Every point off the line is a class of a point of `ũAdS₃ ∖ (L₁⁺ ∪ c̃)` or a point of the seam, `K x`, `x ∈ L₁⁺`. -/
theorem cover {K₁ K : AdSCover 2 → h.Space} (h1 : ∀ w : h.glue.rest, K₁ w = h.glue.cls w)
    (h2 : ∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 → K (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q))
    {z : h.Space} (hz : z ∉ h.glue.line) : (∃ w ∈ h.glue.rest, K₁ w = z) ∨ ∃ x ∈ nullHalf, K x = z := by
  haveI : Nonempty L := C.nonempty
  rcases Causal.Gluing.exists_ι z with ⟨w, rfl⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨w, w.2, h1 w⟩
  · obtain ⟨q, hq, rfl⟩ := Δ.exists_suspPt_Ico y
    -- a parameter in `]s₀, s₀ + 1]`
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc one_pos q.1.1 s₀
    rw [zsmul_eq_mul, mul_one] at hm
    obtain ⟨⟨s, t⟩, r⟩ := q
    have e := Δ.suspPt_add_int m s t r
    have hr : 0 < (r : ℝ) * Real.sin t := by
      refine lt_of_le_of_ne (GammaLinkCircle.DevData.suspDev_nonneg ((s, t), r)) fun h0 => hz ?_
      exact ⟨_, ⟨_, rfl⟩, congrArg _ (singLine_eq_suspPt (Δ := Δ) (q := ((s, t), r)) h0.symm)⟩
    rcases hm.2.lt_or_eq with h3 | h3
    · have h4 := h.glue.lap_le ((h.glue.mem_lap_iff _).2 ⟨((s + m, t), r), ⟨hm.1, h3⟩, hr, rfl⟩)
      refine Or.inl ⟨adsConeLift 1 (Δ.suspDev ((s + m, t), r)), h4, ?_⟩
      rw [← e]
      exact (h1 ⟨_, h4⟩).trans (h.glue.cls_eq (q := ((s + m, t), r)) ⟨hm.1, h3⟩ hr _)
    · obtain ⟨d1, d2⟩ := Δ.dirOf_suspDev (q := ((s + m, t), r)) hr
      exact Or.inr ⟨adsConeLift 1 (Δ.suspDev ((s + m, t), r)), (h.face _).2 ⟨d1, by rw [d2]; exact congrArg _ h3⟩, by rw [h2 _ h3 hr, e]⟩

/-- **The class map** `w ↦ [w]` of `ũAdS₃ ∖ (L₁⁺ ∪ c̃)`, an isomorphism onto an open part of the glued space. -/
def classMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose

/-- **The map across `L₁⁺`**: `[w]` on the past side of `L₁`, `[γ w]` on its future side; an isomorphism from `GX.CutGlueAdS.crossing` onto an open part
of the glued space. -/
def crossMap : OpenPartialHomeomorph (AdSCover 2) h.Space := h.exists_rule.choose_spec.choose

theorem maps_spec : (h.classMap.source = h.glue.rest ∧ (∀ w : h.glue.rest, h.classMap w = h.glue.cls w) ∧ adsCoverStructure.IsIso h.str h.classMap) ∧
    (h.crossMap.source = crossing ∧ adsCoverStructure.IsIso h.str h.crossMap) ∧
    (∀ w, nullHeight w < 0 → h.crossMap w = h.classMap w) ∧ (∀ w, 0 < nullHeight w → h.crossMap w = h.classMap (adsBoost ζ w)) ∧
    (∀ q : (ℝ × Icc (0 : ℝ) π) × ℝ≥0, q.1.1 = s₀ + 1 → 0 < (q.2 : ℝ) * Real.sin q.1.2 →
      h.crossMap (adsConeLift 1 (Δ.suspDev q)) = h.glue.cone (Δ.suspPt q)) ∧
    ∀ w ∈ h.glue.rest, ∀ x ∈ nullHalf, h.classMap w ≠ h.crossMap x := h.exists_rule.choose_spec.choose_spec

theorem cover_maps {z : h.Space} (hz : z ∉ h.glue.line) : (∃ w ∈ h.glue.rest, h.classMap w = z) ∨ ∃ x ∈ nullHalf, h.crossMap x = z :=
  h.cover h.maps_spec.1.2.1 h.maps_spec.2.2.2.2.1 hz

theorem maps_notMem_line : (∀ w ∈ h.glue.rest, h.classMap w ∉ h.glue.line) ∧ ∀ w ∈ crossing, h.crossMap w ∉ h.glue.line := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -⟩ := h.maps_spec
  rw [← h.glue.str_sing]
  exact ⟨fun w hw h1 => absurd ((a3.1 w (a1 ▸ hw)).1 h1) (notMem_empty _), fun w hw h1 => absurd ((b2.1 w (b1 ▸ hw)).1 h1) (notMem_empty _)⟩

/-- A point of `L₁⁺` is a limit of points of the past side of `L₁`. -/
theorem frequently_past {x : AdSCover 2} (hx : x ∈ nullHalf) : ∃ᶠ w in 𝓝 x, nullHeight w < 0 := by
  have hc : Tendsto (fun θ : ℝ => (AdSCover.mk θ x.space : AdSCover 2)) (𝓝 x.angle) (𝓝 x) :=
    (continuous_mk.comp (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
  refine hc.frequently ?_
  have h1 : ∃ᶠ θ in 𝓝 x.angle, θ < x.angle := (eventually_mem_nhdsWithin (a := x.angle) (s := Iio x.angle)).frequently.filter_mono nhdsWithin_le_nhds
  refine h1.mono fun θ hθ => ?_
  rw [nullHeight_mk, hx.1]; linarith

/-- **The printed rule, in the form of the two maps of `maps_spec`, determines the space off the line.** Let `Y` be a space with a singular AdS structure `S`, `f` an isomorphism from
`ũAdS₃ ∖ (L₁⁺ ∪ c̃)` onto an open part of `Y`, and `k` an isomorphism from an open `N`, `L₁⁺ ⊆ N ⊆ crossing`, onto an open part of `Y`, with `k w = f w` on the
past side of `L₁` and `k w = f (γ w)` on its future side. Then there is an isomorphism `F` from the complement of the line in the glued space onto the
union of the two images, with `F [w] = f w` and `F (K w) = k w`; and every map that has these two properties is equal to `F` off the line. -/
theorem unique {Y : Type*} [TopologicalSpace Y] {S : SingularKStructure (-1) Y} {f k : OpenPartialHomeomorph (AdSCover 2) Y}
    (hfs : f.source = h.glue.rest) (hf : adsCoverStructure.IsIso S f) (hN : nullHalf ⊆ k.source) (hN' : k.source ⊆ crossing)
    (hk : adsCoverStructure.IsIso S k) (r₁ : ∀ w ∈ k.source, nullHeight w < 0 → k w = f w)
    (r₂ : ∀ w ∈ k.source, 0 < nullHeight w → k w = f (adsBoost ζ w)) :
    ∃ F : OpenPartialHomeomorph h.Space Y, F.source = h.glue.lineᶜ ∧ F.target = f.target ∪ k.target ∧ h.str.IsIso S F ∧
      ((∀ w ∈ h.glue.rest, F (h.classMap w) = f w) ∧ ∀ w ∈ k.source, F (h.crossMap w) = k w) ∧
      ∀ F' : h.Space → Y, (∀ w ∈ h.glue.rest, F' (h.classMap w) = f w) → (∀ w ∈ k.source, F' (h.crossMap w) = k w) → EqOn F' F h.glue.lineᶜ := by
  classical
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, c1, c2, -, c4⟩ := h.maps_spec
  obtain ⟨l1, l2⟩ := h.maps_notMem_line
  haveI := h.glue.nonempty_rest
  haveI : Nonempty h.Space := ⟨h.glue.cls (Classical.arbitrary _)⟩
  have hr : ∀ {w}, 0 < nullHeight w → adsBoost ζ w ∈ h.glue.rest := fun h1 => h.mem_rest_of_ne ((nullHeight_adsBoost ζ _).1.2 h1).ne'
  let φ : h.Space → Y := fun z => if z ∈ h.classMap.target then f (h.classMap.symm z) else k (h.crossMap.symm z)
  have p1 : ∀ w ∈ h.glue.rest, φ (h.classMap w) = f w := fun w hw => by
    have hw' : w ∈ h.classMap.source := a1 ▸ hw
    simp only [φ]; rw [if_pos (h.classMap.map_source hw'), h.classMap.left_inv hw']
  have p2 : ∀ w ∈ k.source, φ (h.crossMap w) = k w := fun w hw => by
    rcases (mem_crossing_iff w).1 (hN' hw) with h1 | h1 | h1
    · rw [c1 w h1, p1 w (h.mem_rest_of_ne h1.ne), r₁ w hw h1]
    · rw [c2 w h1, p1 _ (hr h1), r₂ w hw h1]
    · simp only [φ]
      rw [if_neg, h.crossMap.left_inv (b1 ▸ hN' hw)]
      intro h2
      refine c4 _ ?_ w h1 (h.classMap.right_inv h2)
      have := h.classMap.map_target h2
      rwa [a1] at this
  -- a point of the seam does not go to the image of `f`
  have p3 : ∀ w ∈ h.glue.rest, ∀ x ∈ nullHalf, f w ≠ k x := by
    intro w hw x hx e
    have hw' : w ∈ f.source := hfs ▸ hw
    have h1 : Tendsto (fun v => f.symm (k v)) (𝓝 x) (𝓝 w) := by
      have h2 := (f.symm.continuousAt (f.map_source hw')).tendsto
      rw [f.left_inv hw', e] at h2
      exact h2.comp (k.continuousAt (hN hx))
    have h3 : ∀ᶠ v in 𝓝 x, v ∈ k.source := k.open_source.mem_nhds (hN hx)
    have h4 : ∃ᶠ v in 𝓝 x, f.symm (k v) = v := ((frequently_past hx).and_eventually h3).mono fun v ⟨k1, k2⟩ => by
      rw [r₁ v k2 k1, f.left_inv (hfs ▸ h.mem_rest_of_ne k1.ne)]
    have h5 : x = w := by
      by_contra hne
      obtain ⟨V, V', hV, hV', hxV, hwV', hd⟩ := t2_separation hne
      obtain ⟨v, k1, k2, k3⟩ := (h4.and_eventually ((h1.eventually (hV'.mem_nhds hwV')).and (hV.eventually_mem hxV))).exists
      rw [k1] at k2
      exact Set.disjoint_left.1 hd k3 k2
    exact ((h.mem_rest_iff w).1 hw).elim (fun h6 => h6 (h5 ▸ hx.1)) fun h6 => absurd hx.2 (not_lt.2 (h5 ▸ h6.le))
  have hinj : InjOn φ h.glue.lineᶜ := by
    intro z hz z' hz' e
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases h.cover_maps hz' with ⟨w', hw', rfl⟩ | ⟨x', hx', rfl⟩
    · rw [p1 w hw, p1 w' hw'] at e
      rw [f.injOn (hfs ▸ hw) (hfs ▸ hw') e]
    · rw [p1 w hw, p2 x' (hN hx')] at e; exact absurd e (p3 w hw x' hx')
    · rw [p2 x (hN hx), p1 w' hw'] at e; exact absurd e.symm (p3 w' hw' x hx)
    · rw [p2 x (hN hx), p2 x' (hN hx')] at e
      rw [k.injOn (hN hx) (hN hx') e]
  have hop : IsOpen h.glue.lineᶜ := by rw [← h.glue.str_sing]; exact h.str.isClosed_sing.isOpen_compl
  obtain ⟨F, g1, g2, g3⟩ := exists_isIso_of_local (A := h.str) (B := S) hop hinj (by
    intro z hz
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans f, ?_, a3.symm.trans hf, ?_⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw', hfs]; exact hw⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with z hz
        exact if_pos hz
    · have hx' : x ∈ h.crossMap.source := b1 ▸ nullHalf_subset_crossing hx
      have hsrc : h.crossMap x ∈ (h.crossMap.symm.trans k).source := by
        rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.crossMap.map_source hx', by rw [mem_preimage, h.crossMap.left_inv hx']; exact hN hx⟩
      refine ⟨h.crossMap.symm.trans k, hsrc, b2.symm.trans hk, ?_⟩
      filter_upwards [(h.crossMap.symm.trans k).open_source.mem_nhds hsrc] with z hz
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      have := p2 _ hz.2
      rw [h.crossMap.right_inv hz.1] at this
      exact this)
  refine ⟨F, g1, ?_, g3, ⟨fun w hw => by rw [g2]; exact p1 w hw, fun w hw => by rw [g2]; exact p2 w hw⟩, fun F' q1 q2 z hz => ?_⟩
  · rw [← F.image_source_eq_target, g1, g2]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
      · rw [p1 w hw]; exact Or.inl (f.map_source (hfs ▸ hw))
      · rw [p2 x (hN hx)]; exact Or.inr (k.map_source (hN hx))
    · rintro (hy | hy)
      · have h1 := f.map_target hy
        rw [hfs] at h1
        exact ⟨_, l1 _ h1, by rw [p1 _ h1, f.right_inv hy]⟩
      · have h1 := k.map_target hy
        exact ⟨_, l2 _ (hN' h1), by rw [p2 _ h1, k.right_inv hy]⟩
  · rw [g2]
    rcases h.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [q1 w hw, p1 w hw]
    · rw [q2 x (hN hx), p2 x (hN hx)]

/-- **The choice of the circle `L` and of its developing data does not matter**: for one `ζ`, the glued spaces of two of them are isomorphic off their lines, by the isomorphism
`[w] ↦ [w]`, `K w ↦ K w`. -/
theorem unique_circle {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData} {s₀' : ℝ} (h' : IsCutLine Δ' ζ s₀') :
    ∃ F : OpenPartialHomeomorph h.Space h'.Space, F.source = h.glue.lineᶜ ∧ F.target = h'.glue.lineᶜ ∧ h.str.IsIso h'.str F ∧
      (∀ w ∈ h.glue.rest, F (h.classMap w) = h'.classMap w) ∧ ∀ w ∈ crossing, F (h.crossMap w) = h'.crossMap w := by
  obtain ⟨⟨a1, -, a3⟩, ⟨b1, b2⟩, c1, c2, -⟩ := h'.maps_spec
  obtain ⟨F, g1, g2, g3, ⟨g4, g5⟩, -⟩ := h.unique (f := h'.classMap) (k := h'.crossMap) a1 a3 (b1 ▸ nullHalf_subset_crossing) b1.subset b2
    (fun w _ hw => c1 w hw) fun w _ hw => c2 w hw
  refine ⟨F, g1, g2.trans (Subset.antisymm ?_ fun z hz => ?_), g3, g4, fun w hw => g5 w (b1 ▸ hw)⟩
  · rintro z (hz | hz)
    · have := h'.maps_notMem_line.1 _ (a1 ▸ h'.classMap.map_target hz)
      rwa [h'.classMap.right_inv hz] at this
    · have := h'.maps_notMem_line.2 _ (b1 ▸ h'.crossMap.map_target hz)
      rwa [h'.crossMap.right_inv hz] at this
  · rcases h'.cover_maps hz with ⟨w, hw, rfl⟩ | ⟨x, hx, rfl⟩
    · exact Or.inl (h'.classMap.map_source (a1 ▸ hw))
    · exact Or.inr (h'.crossMap.map_source (b1 ▸ nullHalf_subset_crossing hx))

/-- **On the glued space the structure is determined by the rule**, line included, for `ζ ≠ 0`: a structure `S` for which the class map, and the map across `L₁⁺` on
one open `N` with `L₁⁺ ⊆ N`, are isomorphisms has singular set the line, and is the structure of the space up to the identity. -/
theorem str_unique (hζ : ζ ≠ 0) {S : SingularKStructure (-1) h.Space} (h₁ : adsCoverStructure.IsIso S h.classMap) {N : Opens (AdSCover 2)}
    (hN : nullHalf ⊆ N) (h₂ : adsCoverStructure.IsIso S (h.crossMap.restrOpen N N.isOpen)) :
    S.sing = h.glue.line ∧ h.str.IsIso S (OpenPartialHomeomorph.refl _) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2⟩, -⟩ := h.maps_spec
  have hloc : ∀ x ∉ h.str.sing, ∃ ψ : OpenPartialHomeomorph h.Space h.Space, x ∈ ψ.source ∧ (∀ᶠ y in 𝓝 x, y = ψ y) ∧ h.str.IsIso S ψ := by
    intro x hx
    rw [h.glue.str_sing] at hx
    rcases h.cover_maps hx with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · have hw' : w ∈ h.classMap.source := a1 ▸ hw
      refine ⟨h.classMap.symm.trans h.classMap, ?_, ?_, a3.symm.trans h₁⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
        exact ⟨h.classMap.map_source hw', by rw [mem_preimage, h.classMap.left_inv hw']; exact hw'⟩
      · filter_upwards [h.classMap.open_target.mem_nhds (h.classMap.map_source hw')] with y hy
        exact (h.classMap.right_inv hy).symm
    · have hw' : w ∈ h.crossMap.source := b1 ▸ nullHalf_subset_crossing hw
      refine ⟨h.crossMap.symm.trans (h.crossMap.restrOpen N N.isOpen), ?_, ?_, b2.symm.trans h₂⟩
      · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.restrOpen_source]
        exact ⟨h.crossMap.map_source hw', by rw [mem_preimage, h.crossMap.left_inv hw']; exact ⟨hw', hN hw⟩⟩
      · filter_upwards [h.crossMap.open_target.mem_nhds (h.crossMap.map_source hw')] with y hy
        exact (h.crossMap.right_inv hy).symm
  have hs : S.sing = h.glue.line := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_contra hx'
      obtain ⟨ψ, k1, k2, k3⟩ := hloc x (by rwa [h.glue.str_sing])
      have k4 := k2.self_of_nhds
      rw [← h.glue.str_sing] at hx'
      exact hx' ((k3.1 x k1).1 (k4 ▸ hx))
    · by_contra hx'
      obtain ⟨e, he, hxe⟩ := S.exists_chart hx'
      refine h.glue.no_regular_extension (h.hol_ne_one hζ) hx ⟨e.source, e.open_source.mem_nhds hxe, e, fun y hy hys e' he' hye' => ?_⟩
      obtain ⟨ψ, k1, k2, k3⟩ := hloc y hys
      have k4 := k2.self_of_nhds
      obtain ⟨g, hg⟩ := k3.2 y k1 hys e' he' hye' e he (k4 ▸ hy)
      exact ⟨g, (k2.and hg).mono fun z hz => by rw [← hz.2, ← hz.1]⟩
  refine ⟨hs, SingularChartStructure.isIso_of_eventually_eq_reg (fun x _ => ?_) fun x _ hx => hloc x hx⟩
  rw [hs, h.glue.str_sing]; rfl

end IsCutLine

/-! ## 7. The rule on curves -/

/-- Along a future time-like curve of `ũAdS₃`, `γ s ∈ I⁻(γ t)` for `s < t`. -/
theorem curve_lt {γ : ℝ → AdSCover 2} (hγ : AdSCover.IsCausalCurve (KLt (-1)) γ) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
    adsCoverCausality.lt ⊤ (γ s) (γ t) := by
  rw [adsCoverCausality_lt_iff]
  have h1 := (adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1
    (((adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).2 hγ).comp_affine hs hst ht)
  exact Relation.TransGen.single ⟨_, h1, fun _ _ => trivial, by simp, by simp⟩

namespace IsCutLine

variable (h : IsCutLine Δ ζ s₀)

/-- **The rule of l.1286–1288 on curves.** Let `α` be a future time-like curve of `ũAdS₃` that ends at a point `x = α 1` of `L₁⁺`.

* `α` stays, before `x`, in `ũAdS₃ ∖ (L₁⁺ ∪ c̃)`, on the past side of `L₁`.
* Let `β` be a future time-like curve that starts at `γ x`. After `γ x` it stays in `ũAdS₃ ∖ (L₁⁺ ∪ c̃)`, on the future side of `L₁`, and there is a
  future time-like curve `Γ` of the glued space that is `[α]`, then passes through the point `K x` of the seam, then is `[β]`.
* `γ x` is the only point of `L₁⁺` with this property: for a future time-like `β` that starts at a point of `L₁⁺`, `[β]` starts where `[α]` ends iff `β 0 = γ x`. -/
theorem continuation {α : ℝ → AdSCover 2} (hα : AdSCover.IsCausalCurve (KLt (-1)) α) (hx : α 1 ∈ nullHalf) :
    (∀ s ∈ Ico (0 : ℝ) 1, α s ∈ h.glue.rest ∧ nullHeight (α s) < 0) ∧
    Tendsto (fun s => h.classMap (α s)) (𝓝[<] 1) (𝓝 (h.crossMap (α 1))) ∧
    ∀ β : ℝ → AdSCover 2, AdSCover.IsCausalCurve (KLt (-1)) β → β 0 ∈ nullHalf →
      (∀ s ∈ Ioc (0 : ℝ) 1, β s ∈ h.glue.rest ∧ 0 < nullHeight (β s)) ∧
      (Tendsto (fun s => h.classMap (β s)) (𝓝[>] 0) (𝓝 (h.crossMap (α 1))) ↔ β 0 = adsBoost ζ (α 1)) ∧
      (β 0 = adsBoost ζ (α 1) → ∃ Γ : ℝ → h.Space, h.str.IsCurve (KLt (-1)) Γ ∧ (∀ s ∈ Ico (0 : ℝ) 1, Γ (s / 2) = h.classMap (α s)) ∧
        Γ (1 / 2) = h.crossMap (α 1) ∧ ∀ s ∈ Ioc (0 : ℝ) 1, Γ ((1 + s) / 2) = h.classMap (β s)) := by
  obtain ⟨-, ⟨b1, b2⟩, c1, c2, -⟩ := h.maps_spec
  haveI := h.glue.t2Space
  have hR := isKInvariant_klt (-1)
  have a1 : ∀ s ∈ Ico (0 : ℝ) 1, nullHeight (α s) < 0 := fun s hs => by
    have := nullHeight_mono.1 (curve_lt hα hs.1 hs.2 le_rfl); rwa [hx.1] at this
  have a2 : ∀ s ∈ Icc (0 : ℝ) 1, α s ∈ h.crossMap.source := fun s hs => by
    rw [b1]
    rcases hs.2.eq_or_lt with h1 | h1
    · rw [h1]; exact nullHalf_subset_crossing hx
    · exact (mem_crossing_iff _).2 (Or.inl (a1 s ⟨hs.1, h1⟩))
  have a3 : h.str.IsCurve (KLt (-1)) (h.crossMap ∘ α) := b2.isCurve hR ((adsCoverStructure_isCurve_iff hR).2 hα) a2
  refine ⟨fun s hs => ⟨h.mem_rest_of_ne (a1 s hs).ne, a1 s hs⟩, ?_, fun β hβ hβ0 => ?_⟩
  · have h1 : Tendsto (h.crossMap ∘ α) (𝓝[<] 1) (𝓝 (h.crossMap (α 1))) := by
      rw [← nhdsWithin_Ico_eq_nhdsLT (zero_lt_one (α := ℝ))]
      exact (a3.1 1 ⟨zero_le_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Ico_subset_Icc_self)
    refine h1.congr' ?_
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
    exact c1 _ (a1 s hs)
  have d1 : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < nullHeight (β s) := fun s hs => by
    have := nullHeight_mono.1 (curve_lt hβ le_rfl hs.1 hs.2); rwa [hβ0.1] at this
  -- the curve `γ⁻¹ β`
  have e0 : ∀ w, adsBoost ζ (adsBoost (-ζ) w) = w := fun w => by have := adsBoost_neg_apply (-ζ) w; rwa [neg_neg] at this
  have hβ' : AdSCover.IsCausalCurve (KLt (-1)) (fun s => adsBoost (-ζ) (β s)) := (isAdsLift_adsBoost (-ζ)).isCausalCurve hR hβ
  have hβ0' : adsBoost (-ζ) (β 0) ∈ nullHalf := (adsBoost_nullHalf (-ζ) hβ0).1
  have d2 : ∀ s ∈ Ioc (0 : ℝ) 1, 0 < nullHeight (adsBoost (-ζ) (β s)) := fun s hs => (nullHeight_adsBoost _ _).1.2 (d1 s hs)
  have d3 : ∀ s ∈ Icc (0 : ℝ) 1, adsBoost (-ζ) (β s) ∈ h.crossMap.source := fun s hs => by
    rw [b1]
    rcases hs.1.eq_or_lt with h1 | h1
    · rw [← h1]; exact nullHalf_subset_crossing hβ0'
    · exact (mem_crossing_iff _).2 (Or.inr (Or.inl (d2 s ⟨h1, hs.2⟩)))
  have d4 : h.str.IsCurve (KLt (-1)) (h.crossMap ∘ fun s => adsBoost (-ζ) (β s)) := b2.isCurve hR ((adsCoverStructure_isCurve_iff hR).2 hβ') d3
  have d5 : ∀ s ∈ Ioc (0 : ℝ) 1, h.crossMap (adsBoost (-ζ) (β s)) = h.classMap (β s) := fun s hs => by rw [c2 _ (d2 s hs), e0]
  have d6 : Tendsto (fun s => h.classMap (β s)) (𝓝[>] 0) (𝓝 (h.crossMap (adsBoost (-ζ) (β 0)))) := by
    have h1 : Tendsto (h.crossMap ∘ fun s => adsBoost (-ζ) (β s)) (𝓝[>] 0) (𝓝 (h.crossMap (adsBoost (-ζ) (β 0)))) := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one (α := ℝ))]
      exact (d4.1 0 ⟨le_rfl, zero_le_one⟩).mono_left (nhdsWithin_mono _ Ioc_subset_Icc_self)
    refine h1.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs
    exact d5 s hs
  refine ⟨fun s hs => ⟨h.mem_rest_of_ne (d1 s hs).ne', d1 s hs⟩, ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩
  · have h2 := h.crossMap.injOn (d3 0 ⟨le_rfl, zero_le_one⟩) (a2 1 ⟨zero_le_one, le_rfl⟩) (tendsto_nhds_unique d6 h1)
    rw [← h2, e0]
  · rw [h1, adsBoost_neg_apply] at d6; exact d6
  · have hj : (h.crossMap ∘ α) 1 = (h.crossMap ∘ fun s => adsBoost (-ζ) (β s)) 0 := by
      show _ = h.crossMap (adsBoost (-ζ) (β 0)); rw [h1, adsBoost_neg_apply]; rfl
    refine ⟨_, CauchyPrinted.isCurve_concat hR (isLocTrans_klt_neg (by norm_num)) a3 d4 hj, fun s hs => ?_, concatPath_half, fun s hs => ?_⟩
    · rw [concatPath_of_le (by linarith [hs.2]), show 2 * (s / 2) = s by ring]
      exact c1 _ (a1 s hs)
    · rw [concatPath_of_lt (by linarith [hs.1]), show 2 * ((1 + s) / 2) - 1 = s by ring]
      exact d5 s hs

end IsCutLine

/-! ## 8. The singular AdS spacetime and the criterion -/

namespace IsCutLine

variable (h : IsCutLine Δ ζ s₀) {L' : Type} [TopologicalSpace L'] {C' : GammaLinkCircle L'} {Δ' : C'.DevData}

/-- **The type of every link** of a point of the line, whatever the circle and the local model: `.spacelike true 2` for `ζ > 0`, `.spacelike false 2` for `ζ < 0`. -/
theorem link_hasType {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (0 < ζ → C'.HasType (.spacelike true 2)) ∧ (ζ < 0 → C'.HasType (.spacelike false 2)) := by
  have key : ∀ b : Bool, C.HasType (.spacelike b 2) → C'.HasType (.spacelike b 2) := fun b hb => by
    have h0 : h.str.HasLineClass x (LinkType.spacelike b 2).antiClass :=
      ⟨L, inferInstance, C, Δ, h.glue.isSingLinePointVia hx, by rw [GammaLinkCircle.hasType_iff.1 hb]⟩
    have h1 := h0.unique ⟨L', inferInstance, C', Δ', h', rfl⟩
    have h2 := C'.linkType.mem_antiClass_self
    rw [← h1, antiClass_spacelike] at h2
    exact GammaLinkCircle.hasType_iff.2 h2
  exact ⟨fun hζ => key _ (h.hasType.1 hζ), fun hζ => key _ (h.hasType.2 hζ)⟩

/-- **The two signs of every link** of a point of the line, for `ζ ≠ 0`: `IsPositive` (the factor of the lifted holonomy of the developing map, the letter of l.739 and
l.915) iff `0 < ζ`; `IsPositiveGlue` (the gluing map, the convention of record, DEC-232) iff `ζ < 0`; space-like of degree `2`; not regular. -/
theorem link_signs (hζ : ζ ≠ 0) {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (∃ b, C'.HasType (.spacelike b 2)) ∧ C'.linkType.degree = 2 ∧ ¬ C'.IsRegular ∧ (C'.IsPositive ↔ 0 < ζ) ∧ (C'.IsPositiveGlue ↔ ζ < 0) := by
  obtain ⟨h1, h2⟩ := h.link_hasType hx h'
  rcases lt_or_gt_of_ne hζ with h0 | h0
  · have h3 := h2 h0
    have h4 := h3.isSpacelikeNegative
    have h5 : ¬ C'.IsPositive := h4.not_isPositive
    exact ⟨⟨_, h3⟩, by rw [GammaLinkCircle.hasType_iff.1 h3]; rfl, fun hr => h5 hr.isPositive, iff_of_false h5 (not_lt.2 h0.le),
      iff_of_true h4.isPositiveGlue h0⟩
  · have h3 := h1 h0
    obtain ⟨h4, h5, h6⟩ := h3.spacelike_true_signs
    exact ⟨⟨_, h3⟩, by rw [GammaLinkCircle.hasType_iff.1 h3]; rfl, h6, iff_of_true h4 h0, iff_of_false h5 (not_lt.2 h0.le)⟩

/-- **« The singular line is positive mass if and only if […] `γ` sends every point in `L₁⁺` in its own causal past »** (l.1290–1293), for `γ ≠ 1`, in the two
conventions. For every link of every point of the line:

* `IsPositiveGlue` (the convention of record, DEC-232: the gluing map) iff `γ x ≤ x` for every `x ∈ L₁⁺`: the printed criterion;
* `IsPositive` (the letter: the factor of the lifted holonomy of the developing map) iff `x ≤ γ x` for every `x ∈ L₁⁺`: the opposite one, and the printed criterion is
  false in this convention, for every `γ ≠ 1`. -/
theorem criterion (hζ : ζ ≠ 0) {x : h.Space} (hx : x ∈ h.glue.line) (h' : h.str.IsSingLinePointVia x Δ') :
    (C'.IsPositiveGlue ↔ ∀ y ∈ nullHalf, adsCoverCausality.le ⊤ (adsBoost ζ y) y) ∧
    (C'.IsPositive ↔ ∀ y ∈ nullHalf, adsCoverCausality.le ⊤ y (adsBoost ζ y)) ∧
    ¬ (C'.IsPositive ↔ ∀ y ∈ nullHalf, adsCoverCausality.le ⊤ (adsBoost ζ y) y) := by
  obtain ⟨-, -, -, h1, h2⟩ := h.link_signs hζ hx h'
  obtain ⟨y₀, hy₀⟩ := nullHalf_nonempty
  have h3 : (∀ y ∈ nullHalf, adsCoverCausality.le ⊤ (adsBoost ζ y) y) ↔ ζ < 0 :=
    ⟨fun h3 => lt_of_le_of_ne ((push_iff ζ hy₀).2.2.2.1.1 (h3 y₀ hy₀)) hζ, fun h3 y hy => (push_iff ζ hy).2.2.2.1.2 h3.le⟩
  have h4 : (∀ y ∈ nullHalf, adsCoverCausality.le ⊤ y (adsBoost ζ y)) ↔ 0 < ζ :=
    ⟨fun h3 => lt_of_le_of_ne ((push_iff ζ hy₀).2.2.2.2.1.1 (h3 y₀ hy₀)) (Ne.symm hζ), fun h3 y hy => (push_iff ζ hy).2.2.2.2.1.2 h3.le⟩
  rw [h1, h2, h3, h4]
  refine ⟨Iff.rfl, Iff.rfl, fun h5 => ?_⟩
  rcases lt_or_gt_of_ne hζ with h0 | h0
  · exact lt_asymm h0 (h5.2 h0)
  · exact lt_asymm h0 (h5.1 h0)

include h in
/-- **A second derivation of the sign**, by the surgery of `GX.BBS.HSLinkRemarks` on the ray `[p + s (1; 0, 1)]`, `s > 0`, of `dS²`: with the rule that glues the past copy
into the future copy, the circle is `IsPositive` iff `γ` sends every point of the ray in its own causal future in `dS²`, and `IsPositiveGlue` iff in its own
causal past. It agrees with `GX.CutGlueAdS.IsCutLine.criterion`. -/
theorem criterion_ray (hζ : ζ ≠ 0) : ∃ γ : GammaP C.pt, (γ : Causal.Flat.lorentz 2) = HS.boost 1 ζ ∧
    (C.IsPositive ↔ ∀ s ∈ Ioo (0 : ℝ) 1, CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt C.pt nullVec s) (rayPt C.pt nullVec s)) ∧
    (C.IsPositiveGlue ↔ ∀ s ∈ Ioo (0 : ℝ) 1, CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • rayPt C.pt nullVec s) (rayPt C.pt nullVec s)) := by
  obtain ⟨γ, hγ, hl⟩ := h.link
  obtain ⟨p0, p1, p2⟩ : (C.pt : 𝕄).1 = 0 ∧ (C.pt : 𝕄).2 0 = 1 ∧ (C.pt : 𝕄).2 1 = 0 := h.pt_eq ▸ adsBTZ_isoBasePt_coords
  obtain ⟨n0, n1, n2⟩ := nullVec_coords
  have hw : IsNullTangent C.pt nullVec := ⟨by rw [minkB_two, p0, p1, p2, n0, n1, n2]; norm_num, by rw [minkQ_two, n0, n1, n2]; norm_num,
    fun h1 => by rw [h1] at n0; exact zero_ne_one n0⟩
  have hγ1 : γ ≠ 1 := fun h1 => by
    rw [h1] at hγ
    have h3 := congrArg (fun A : Causal.Flat.lorentz 2 => ((A : 𝕄 ≃ₗ[ℝ] 𝕄) nullVec).1) hγ
    obtain ⟨b0, -, -⟩ := adsBTZBoost_coords ζ nullVec
    change nullVec.1 = ((𝐁 ζ) nullVec).1 at h3
    rw [b0, n0, n2] at h3
    exact hζ (Real.exp_eq_one_iff ζ |>.1 (by rw [← Real.cosh_add_sinh]; linarith))
  have h1 := (hl.isPositive_iff_future h.pt_mem hw hγ1 one_pos).1
  refine ⟨γ, hγ, h1, ?_⟩
  obtain ⟨z, hz⟩ : (h.glue.line).Nonempty := by haveI : Nonempty L := C.nonempty; exact ⟨_, _, ⟨0, rfl⟩, rfl⟩
  obtain ⟨-, -, -, q1, q2⟩ := h.link_signs hζ hz (h.glue.isSingLinePointVia hz)
  obtain ⟨ζ', rfl⟩ := GammaP.exists_eq_dsBoost h.pt_mem γ
  have hζ' : ζ' ≠ 0 := fun h0 => hγ1 (by rw [h0, GammaP.dsBoost_zero])
  have key : ∀ s ∈ Ioo (0 : ℝ) 1, _ := fun s hs => CutGlue.push_iff h.pt_mem hw hζ' hs.1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [q2]
  rw [q1] at h1
  have hs : 0 < ζ ↔ 0 < Causal.Flat.minkB nullVec (jVec C.pt) * ζ' :=
    h1.trans ⟨fun h2 => (key _ hhalf).2.1 (h2 _ hhalf), fun h2 s hs => (key s hs).2.2 h2⟩
  have hs' : (∀ s ∈ Ioo (0 : ℝ) 1, CutGlue.IsCausalPast (((GammaP.dsBoost h.pt_mem ζ' : GammaP C.pt) : Causal.Flat.lorentz 2) • rayPt C.pt nullVec s)
      (rayPt C.pt nullVec s)) ↔ Causal.Flat.minkB nullVec (jVec C.pt) * ζ' < 0 :=
    ⟨fun h2 => (key _ hhalf).1.1 (h2 _ hhalf), fun h2 s hs => (key s hs).1.2 h2⟩
  rw [hs']
  have hne : Causal.Flat.minkB nullVec (jVec C.pt) * ζ' ≠ 0 := mul_ne_zero (fun h0 => by
    obtain ⟨a, b, e, hab, ha⟩ := CutGlue.IsNullTangent.decomp h.pt_mem hw
    obtain ⟨-, h11, h01, -, -, -, -⟩ := CutGlue.frame h.pt_mem
    rw [e] at h0
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, h11, h01] at h0
    rw [mul_zero, zero_add, mul_one] at h0
    rw [h0] at hab; exact ha (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hab]; ring))) hζ'
  exact ⟨fun h2 => lt_of_le_of_ne (not_lt.1 fun h3 => lt_asymm h2 (hs.2 h3)) hne, fun h2 => lt_of_le_of_ne (not_lt.1 fun h3 => lt_asymm h2 (hs.1 h3)) hζ⟩

/-- **BBS § 3.7, l.1283–1293: the third construction of a tachyon**, at the space-like geodesic of record `c̃`, for `γ` the boost of any rapidity `ζ ≠ 0`. The space `ũAdS₃`
cut along `L₁⁺` and glued back by `γ`, with its structure:

* it is Hausdorff, a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form;
* its singular set is the line `c`, a closed embedded line; the classes `[w]` tend to the point of abscissa `b` of `c` iff `w` tends to `c̃(b)` in `ũAdS₃`;
* `c` is a singular line, every singular line lies in it, and no point is an interaction;
* every point of `c` has a link, and every link of it, in any local model, is space-like of degree `2` and not regular; it is `IsPositiveGlue` iff `γ` sends every
  point of `L₁⁺` in its own causal past, and `IsPositive` iff `γ` sends every point of `L₁⁺` in its own causal future;
* no point of `c` is regular in fact. -/
theorem cut_singular (hζ : ζ ≠ 0) :
    haveI : Nonempty L := C.nonempty
    (T2Space h.Space ∧ IsSingularAdSSpacetime h.Space h.str ∧ IsSingularKSpacetimeCentred (-1) h.Space h.str ∧
      IsSingularKSpacetimeLiteral (-1) h.Space h.str) ∧
    (h.str.sing = h.glue.line ∧ IsClosedEmbedding (fun b : ℝ => h.glue.cone (singLine L b)) ∧
      range (fun b : ℝ => h.glue.cone (singLine L b)) = h.glue.line ∧
      ∀ (l : Filter h.glue.rest) (b : ℝ), Tendsto h.glue.cls l (𝓝 (h.glue.cone (singLine L b))) ↔
        Tendsto (fun w : h.glue.rest => (w : AdSCover 2)) l (𝓝 (adsGeodPt b))) ∧
    (h.str.IsSingularLine h.glue.line ∧ (∀ l, h.str.IsSingularLine l → l ⊆ h.glue.line) ∧ ∀ x, ¬ h.str.IsInteraction x) ∧
    (∀ x ∈ h.glue.line, h.str.IsSingLinePointVia x Δ ∧ ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ' : C'.DevData),
      h.str.IsSingLinePointVia x Δ' → (∃ b, C'.HasType (.spacelike b 2)) ∧ C'.linkType.degree = 2 ∧ ¬ C'.IsRegular ∧
        (C'.IsPositiveGlue ↔ ∀ y ∈ nullHalf, adsCoverCausality.le ⊤ (adsBoost ζ y) y) ∧
        (C'.IsPositive ↔ ∀ y ∈ nullHalf, adsCoverCausality.le ⊤ y (adsBoost ζ y))) ∧
    ∀ x ∈ h.glue.line, ¬ h.str.IsRegularInFact x := by
  obtain ⟨h1, -, ⟨h3, h4, h5⟩, ⟨h6, h7, h8, h9⟩, h10⟩ := h.glue.coneGlue_singular
  refine ⟨h1, ⟨h3, h4, h5, fun l b => ?_⟩, ⟨h6, h7, h9⟩, fun x hx => ⟨h8 x hx, fun L' _ C' Δ' h' => ?_⟩, h10 (h.hol_ne_one hζ)⟩
  · rw [h.glue.tendsto_cls_line_iff b, h.pt_eq, adsConeLift_smul_pt (Or.inl rfl), Real.arccos_one, one_mul]; rfl
  · obtain ⟨k1, k2, k3, -⟩ := h.link_signs hζ hx h'
    exact ⟨k1, k2, k3, (h.criterion hζ hx h').1, (h.criterion hζ hx h').2.1⟩

end IsCutLine

end Cut

/-! ## 9. Instance -/

/-- **Instance: `ζ = 1` and `ζ = −1`.** The point `x = (π/4, e₂)`, over `(x₀; t, y₁, y₂) = (1; 1, 0, 1)`, is on `L₁⁺`, and `γ x` is over `(1; e^ζ, 0, e^ζ)`.

* `ζ = 1`: `x ≤ γ x` and not `γ x ≤ x`; every link of every point of the line is `IsPositive` and not `IsPositiveGlue`.
* `ζ = −1`: `γ x ≤ x` and not `x ≤ γ x`; every link is `IsPositiveGlue` and not `IsPositive`.

In both cases the line has a point, at the abscissa `2`, with a link; and there is a future time-like curve `Γ` of the glued space from the class of `(π/4 − 1, e₂)`,
in the past of `x`, through the point `K x` of the seam, to the class of the point one unit of `θ` above `γ x`. -/
theorem cut_instance :
    let x : AdSCover 2 := AdSCover.mk (π / 4) (eSp 1)
    (x ∈ nullHalf ∧ adsCoverMap x = (1, mink3 1 0 1)) ∧
    ∀ ζ : ℝ, ζ = 1 ∨ ζ = -1 →
      adsCoverMap (adsBoost ζ x) = (1, mink3 (Real.exp ζ) 0 (Real.exp ζ)) ∧
      (ζ = 1 → adsCoverCausality.le ⊤ x (adsBoost ζ x) ∧ ¬ adsCoverCausality.le ⊤ (adsBoost ζ x) x) ∧
      (ζ = -1 → adsCoverCausality.le ⊤ (adsBoost ζ x) x ∧ ¬ adsCoverCausality.le ⊤ x (adsBoost ζ x)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (_ : Nonempty L) (C : GammaLinkCircle L) (Δ : C.DevData) (s₀ : ℝ) (h : IsCutLine Δ ζ s₀),
        IsSingularAdSSpacetime h.Space h.str ∧
        (h.glue.cone (singLine L 2) ∈ h.str.sing ∧ h.str.IsSingLinePointVia (h.glue.cone (singLine L 2)) Δ) ∧
        (∀ z ∈ h.glue.line, ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L') (Δ' : C'.DevData), h.str.IsSingLinePointVia z Δ' →
          (ζ = 1 → C'.HasType (.spacelike true 2) ∧ C'.IsPositive ∧ ¬ C'.IsPositiveGlue) ∧
          (ζ = -1 → C'.HasType (.spacelike false 2) ∧ ¬ C'.IsPositive ∧ C'.IsPositiveGlue)) ∧
        ∃ Γ : ℝ → h.Space, h.str.IsCurve (KLt (-1)) Γ ∧ Γ 0 = h.classMap (AdSCover.mk (π / 4 - 1) (eSp 1)) ∧ Γ (1 / 2) = h.crossMap x ∧
          Γ 1 = h.classMap (AdSCover.mk ((adsBoost ζ x).angle + 1) (adsBoost ζ x).space) := by
  intro x
  have hr : adsRad (eSp 1 : EuclideanSpace ℝ (Fin 2)) = √2 := by
    rw [adsRad, eSp, EuclideanSpace.single, PiLp.norm_single, norm_one]; norm_num
  have h2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hm : adsCoverMap x = (1, mink3 1 0 1) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show adsRad (eSp 1) * Real.cos (π / 4) = 1
      rw [hr, Real.cos_pi_div_four]; linarith
    · show adsRad (eSp 1) * Real.sin (π / 4) = 1
      rw [hr, Real.sin_pi_div_four]; linarith
    · show (eSp 1 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 1]
      ext i; fin_cases i <;> simp [eSp]
  have hx1 : x.space 1 = 1 := by show (eSp 1 : EuclideanSpace ℝ (Fin 2)) 1 = 1; simp [eSp]
  have hx0 : x.space 0 = 0 := by show (eSp 1 : EuclideanSpace ℝ (Fin 2)) 0 = 0; simp [eSp]
  have hx : x ∈ nullHalf := by
    have hpi := Real.pi_pos
    refine (mem_nullHalf_iff x).2 ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · show -(π / 2) < π / 4; linarith
    · show π / 4 < π / 2; linarith
    · rw [hm, hx1]; simp
    · rw [hx1]; exact one_pos
  refine ⟨⟨hx, hm⟩, fun ζ hζ => ?_⟩
  have hζ0 : ζ ≠ 0 := by rcases hζ with rfl | rfl <;> norm_num
  obtain ⟨k1, k2, k3, k4, k5⟩ := adsBoost_nullHalf ζ hx
  obtain ⟨-, -, -, p1, p2, -⟩ := push_iff ζ hx
  refine ⟨?_, fun h1 => ?_, fun h1 => ?_, ?_⟩
  · refine Prod.ext (by rw [k2, hm]) (Prod.ext (by rw [k3, hm]; simp) ?_)
    show (adsBoost ζ x).space = !₂[0, Real.exp ζ]
    ext i; fin_cases i
    · show (adsBoost ζ x).space 0 = _; rw [k4, hx0]; simp
    · show (adsBoost ζ x).space 1 = _; rw [k5, hx1]; simp
  · rw [p1, p2, h1]; norm_num
  · rw [p1, p2, h1]; norm_num
  obtain ⟨L, i, C, Δ, s₀, h⟩ := exists_isCutLine ζ
  haveI : Nonempty L := C.nonempty
  have hl : h.glue.cone (singLine L 2) ∈ h.glue.line := ⟨_, ⟨2, rfl⟩, rfl⟩
  refine ⟨L, i, inferInstance, C, Δ, s₀, h, h.glue.isSingularKSpacetimeCentred.isSingularKSpacetime, ⟨h.glue.str_sing.symm ▸ hl, h.glue.isSingLinePointVia hl⟩,
    fun z hz L' _ C' Δ' h' => ⟨fun h1 => ?_, fun h1 => ?_⟩, ?_⟩
  · have h0 : 0 < ζ := by rw [h1]; exact one_pos
    obtain ⟨-, -, -, q1, q2⟩ := h.link_signs hζ0 hz h'
    exact ⟨(h.link_hasType hz h').1 h0, q1.2 h0, fun h3 => lt_asymm h0 (q2.1 h3)⟩
  · have h0 : ζ < 0 := by rw [h1]; norm_num
    obtain ⟨-, -, -, q1, q2⟩ := h.link_signs hζ0 hz h'
    exact ⟨(h.link_hasType hz h').2 h0, fun h3 => lt_asymm h0 (q1.1 h3), q2.2 h0⟩
  · -- the vertical curves
    have hα : adsSphDist (AdSCover.mk (π / 4 - 1) (eSp 1)) x < x.angle - (AdSCover.mk (π / 4 - 1) (eSp 1) : AdSCover 2).angle := by
      have : adsSphDist (AdSCover.mk (π / 4 - 1) x.space) x = 0 := by rw [adsSphDist_mk_left, adsSphDist_self]
      refine this.trans_lt ?_
      show (0 : ℝ) < π / 4 - (π / 4 - 1); linarith
    have hβ : adsSphDist (adsBoost ζ x) (AdSCover.mk ((adsBoost ζ x).angle + 1) (adsBoost ζ x).space) <
        (AdSCover.mk ((adsBoost ζ x).angle + 1) (adsBoost ζ x).space : AdSCover 2).angle - (adsBoost ζ x).angle := by
      rw [adsSphDist_mk_right, adsSphDist_self]
      show (0 : ℝ) < (adsBoost ζ x).angle + 1 - (adsBoost ζ x).angle; linarith
    obtain ⟨-, -, hc⟩ := h.continuation (isCausalCurve_adsFutCurve_klt hα) (by rw [adsFutCurve_one]; exact hx)
    obtain ⟨-, -, hc⟩ := hc _ (isCausalCurve_adsFutCurve_klt hβ) (by rw [adsFutCurve_zero]; exact k1)
    obtain ⟨Γ, g1, g2, g3, g4⟩ := hc (by rw [adsFutCurve_zero, adsFutCurve_one])
    refine ⟨Γ, g1, ?_, by rw [g3, adsFutCurve_one], ?_⟩
    · have := g2 0 ⟨le_rfl, one_pos⟩
      rwa [zero_div, adsFutCurve_zero] at this
    · have := g4 1 ⟨one_pos, le_rfl⟩
      rwa [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, adsFutCurve_one] at this

end CutGlueAdS

end GX
