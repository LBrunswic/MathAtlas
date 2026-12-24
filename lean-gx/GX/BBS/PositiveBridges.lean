import GX.BBS.PositiveDeflection
import GX.BBS.AdSGeodesics

/-!
# BBS § 3.7–3.8: a positive tachyon or photon attracts the geodesics of `AdS₃` that meet its surgery, and the family of cheminsing for every arc and from every point

Target `T-bbs-oq179-bridges` (`roadmap/roadmap.toml`), for the rows `bbsrem:positive_negative`,
`bbsrem:positive_negative2`, `bbsrem:cheminsing`. No label is marked: the marks are those of
`GX.BBS.PositiveDeflection` and `GX.BBS.HolonomyBridge`; this file proves two steps that they leave
to the reader. 0 `sorry`, standard axioms.

« Positive » is `GX.GammaLinkCircle.IsPositiveGlue` everywhere (DEC-250 (b)): the holonomy of
l.906–921 is taken to be the gluing map. The theorems are about that predicate, so they hold whatever
the answer to OQ-179; the answer decides only whether it is the paper's word.

> Consider a time-like geodesic $\ell$ in $\uAdS_3$, hitting the boundary of the future of $c$ at a
> point in $P_1$. This geodesic corresponds to a time-like geodesic $\ell'$ in the singular spacetime
> [...] which coincides with $\ell$ before crossing $P_1$, and, after the crossing, with the image
> $\ell'$ of $\ell$ by the holonomy. The direction of $\ell'$ is closer to $L_2$ than was $\ell$.
> [...] the situation is as if the singular line $c$ were attracting the lightrays (l.1242–1248)
>
> positive photons attract lightrays, whereas negative photons have a repelling behavior (l.1476–1477)
>
> Let $[p_1, p_2]$ be an oriented arc in $\partial\HH^2_+$, and for every $x$ in $\HH^2_+$ consider the
> elliptic singularity (with positive mass) obtained by removing the wedge [...] Move $x$ until it
> reaches a point $x_\infty$ in $\partial\HH^2 \setminus [p_1, p_2]$. It provides a continuous
> deformation of an elliptic singularity to a light-like singularity, which can be continued further
> into $\dS^2$ by a continuous sequence of space-like singularities. (l.1495–1499)

## 1. The geodesic

`c` is directed by `p` from `(1, 0)` on the quadric `X₋₁ ⊂ ℝ × ℝ^{1,2}`.

* `GX.adsAxis p`, the line `c` and its antipode: a geodesic, space-like iff `p ∈ dS²`, light-like iff
  `Q(p) = 0` (`GX.isKGeodesic_adsAxis`). `GX.adsHalfPlane p σ`, the half-plane of direction `σ`: with
  that of `−σ` and `c` it is a totally geodesic plane (`GX.isKTotGeodPlane_adsHalfPlanes`).
  `GX.adsFix ρ`, `(a, v) ↦ (a, ρ v)`, `ρ ∈ Γ_p`: an element of `G₋₁` that fixes `c`
  (`GX.adsFix_adsAxis`) and permutes the half-planes (`GX.adsFix_image_adsHalfPlane`).
* `GX.IsTimelikeGeod`, `GX.IsLightRay`: parametrised geodesics; one of each through every point.
* The surgery. `GX.GammaLinkCircle.IsWedgeLink.attracting` (tachyon), `….attracting_of_null` (photon):
  the link is positive, and `GX.IsAttracting`: with `x₀ < a < b < x₁` the lifts of `L₁, Q₁, Q₂, L₂`
  (photon: `x₀`, `x₁ = x₀ + 1` are the two directions that `h` fixes),
  the gluing sends `P₁` onto `P₂`, and moves every point of direction `t ∈ ]x₀, x₁[`, so every point
  of `ℓ` there, into `]t, x₁[`: closer to `L₂`. A geodesic that crosses `P₂` the other way is moved by
  the inverse, into `]x₀, t[`: closer to `L₁`. The two sides are drawn together: attraction.
* The equivalences, every degree `≥ 1`, non-trivial holonomy:
  `GX.GammaLinkCircle.IsLiftedDev.positive_iff_deflect_geodesics`, `…_geodesics_of_null`, on
  time-like geodesics and, separately, on light rays; not positive iff every one is moved the other
  way. Point by point: `…positive_iff_deflect_points`, `…_points_of_null`.

## 2. The family

* `GX.seesArc`: the points `x` with `B(x, q) < 0` on the whole arc. `GX.IsArcMember s₁ s₂ x`: the
  surgery at `x` that removes exactly the directions of the arc and glues by `γ_x⁻¹`, with its signs.
* `GX.cheminsing_every_path`: that set is open and contains `ℍ²₊` and `∂ℍ²₊ ∖ [p₁, p₂]`; every point of
  it carries a member; along every path in it the gluing map is continuous.
* `GX.cheminsing_every_arc`: from every `x₁ ∈ ℍ²₊` to every `x_∞` off the arc, and on into `dS²`.
* `GX.exists_arcOf`: every arc with distinct ends is an `arcOf s₁ s₂`, `s₁ < s₂ < s₁ + 2π`.
* `GX.wedge_of_arc`: the wedge is an interval `[a, b]`, `a` at `p₁`, `b` at `p₂`, for every such `x`: the
  gluing map does not change into its inverse along the family.

Instances: `GX.exists_tachyon_geodesics` (every `p ∈ dS²`), `GX.exists_photon_geodesics`,
`GX.bridges_instances`; negative circles: `GX.exists_negative_tachyon_link`, `GX.exists_photon_links`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « a time-like geodesic `ℓ` » (l.1242) | ✓ every one; light rays too |
| « hitting … at a point in `P₁` » | ✓ a point of `ℓ` in the half-plane of direction `a`; see (c) |
| « after the crossing, with the image `ℓ′` of `ℓ` by the holonomy » | ✓ `adsFix h⁻¹ ∘ ℓ`, a geodesic of the same kind |
| « closer to `L₂` » | ✓ strictly, between `t` and `x₁`, at every point of `ℓ` whose direction is between `L₁` and `L₂` |
| the counterclockwise order `L₁, Q₁, Q₂, L₂` (l.1203–1205) | ✓ `θ` oriented, `x₀ < a < b < x₁` |
| `W` in the future of `c` (l.1217–1218) | ✓ `hfut`, tachyon only |
| photons: « positive », « negative » | ⚠ `IsPositiveGlue` and its negation, for `g ≠ 1`; directions that `g` moves |
| « an oriented arc `[p₁, p₂]` » | ✓ every arc, not a point, not the circle; the counterclockwise one from `p₁` |
| « for every `x` in `ℍ²₊` » | ✓ |
| « Move `x` until it reaches a point `x_∞` » | ✓ from every `x₁`, to every `x_∞` off the arc; any path in `seesArc` |
| « continuous deformation » | ⚠ the continuity of `x ↦ γ_x` (DEC-233) |
| « have positive mass » (space-like members) | ⚠ `IsPositiveGlue` (DEC-233) |

## SCOPE (disclosed)

* **(a) The quadric.** Part 1 is on `X₋₁`, not on its universal cover `ũAdS₃`. There `−c` is at once `c₊`
  and `c₋`, and a half-plane of time-like
  direction is the strip between `c` and `−c`, that is `P_i`; one of any other direction has two pieces,
  one at `c` and one at `−c`.
* **(b) The glued spacetime is not built here** (for the printed tachyon it is in
  `GX.BBS.AdSTachyonSpace`). `ℓ′` is the image of the whole of `ℓ`; that the geodesic of the quotient is
  `ℓ` before `P₁` and `ℓ′` after is the definition of the gluing, not a theorem here.
* **(c) A slip.** `P₁` is in the future of `c`, not on its boundary (l.1242): read « the boundary of `W` ».
* **(d) Trivial holonomy** is left out of the equivalences: `g = 1` is positive and moves nothing.
* **(e) The family** is a family of links with a continuous gluing map. No topology on the set of
  singularities is used, and the continuity of the cone angle is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2
local notation "𝐐" => Causal.Flat.minkQ
local notation "𝐁" => Causal.Flat.minkB

open PositiveDeflection HolonomyBridge HSCheminsing Cheminsing
open Causal.Flat (minkB_comm minkQ_eq_minkB minkB_sub_left minkB_add_left minkB_smul_left)

/-! ## 1. The quadric: the line `c`, its half-planes, the gluing isometry, geodesics -/

section Quadric

variable {p : HS 2}

/-- The isometry `(a, v) ↦ (a, ρ v)` of the quadric `X₋₁` (`AdS₃`) defined by `ρ ∈ Γ_p`. -/
def adsFix (ρ : GammaP p) (y : KAmb 2) : KAmb 2 :=
  (y.1, ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y.2)

theorem adsFix_eq_kLin (ρ : GammaP p) (y : KAmb 2) :
    adsFix ρ y = kLin ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y := rfl

/-- `adsFix ρ` belongs to the group `G₋₁` of record. -/
theorem kLin_gammaP_mem (ρ : GammaP p) :
    kLin ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ∈ kGroup (-1) 2 :=
  kLin_mem_kGroup (-1) (ρ : Causal.Flat.lorentz 2).2

theorem adsFix_mem (ρ : GammaP p) {y : KAmb 2} (hy : y ∈ kModel (-1) 2) :
    adsFix ρ y ∈ kModel (-1) 2 :=
  kGroup_mem_kModel (kLin_gammaP_mem ρ) hy

theorem adsFix_inv_adsFix (ρ : GammaP p) (y : KAmb 2) : adsFix ρ (adsFix ρ⁻¹ y) = y := by
  refine Prod.ext rfl ?_
  exact ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄).apply_symm_apply y.2

/-- **The line `c`** (with its antipode `−c`, which is `c₊` on the quadric): the section of `X₋₁`
by `ℝ × ℝp`. -/
def adsAxis (p : HS 2) : Set (KAmb 2) := {y | y ∈ kModel (-1) 2 ∧ tpMk p y.2 = 0}

/-- **The half-plane at `c` of direction `σ ∈ ℓ(p)`**: the points `(a, v)` of `X₋₁`, `v ∉ ℝp`, whose
direction at `p` is `σ`. For `σ` future and time-like, the printed `P_i` (l.1211), one side of `c` in `Q_i`. -/
def adsHalfPlane (p : HS 2) (σ : Link p) : Set (KAmb 2) :=
  {y | y ∈ kModel (-1) 2 ∧ tpMk p y.2 ≠ 0 ∧ dirOf p y.2 = σ}

/-- `adsFix ρ` fixes `c` and `−c` pointwise. -/
theorem adsFix_adsAxis (ρ : GammaP p) {y : KAmb 2} (hy : y ∈ adsAxis p) : adsFix ρ y = y := by
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 hy.2
  have h : ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := ρ.2
  refine Prod.ext rfl ?_
  show ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y.2 = y.2
  rw [hc, map_smul, h]

theorem kBase_mem_adsAxis (p : HS 2) : kBase 2 ∈ adsAxis p :=
  ⟨kBase_mem _, by simp [kBase]⟩

theorem adsFix_mem_adsHalfPlane (ρ : GammaP p) {σ : Link p} {y : KAmb 2} (hy : y ∈ adsHalfPlane p σ) :
    adsFix ρ y ∈ adsHalfPlane p (ρ • σ) := by
  refine ⟨adsFix_mem ρ hy.1, ?_, ?_⟩
  · show tpMk p (((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) y.2) ≠ 0
    rw [tpMk_gammaP]
    exact (LinearEquiv.map_ne_zero_iff _).2 hy.2.1
  · rw [← hy.2.2]; exact dirOf_gammaP p ρ hy.2.1

theorem adsFix_image_adsHalfPlane (ρ : GammaP p) (σ : Link p) :
    adsFix ρ '' adsHalfPlane p σ = adsHalfPlane p (ρ • σ) := by
  refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact adsFix_mem_adsHalfPlane ρ hy) fun y hy => ?_
  refine ⟨adsFix ρ⁻¹ y, ?_, adsFix_inv_adsFix ρ y⟩
  have := adsFix_mem_adsHalfPlane ρ⁻¹ hy
  rwa [inv_smul_smul] at this

/-- Every direction at `p` is that of a point of the quadric. -/
theorem adsHalfPlane_nonempty (σ : Link p) : (adsHalfPlane p σ).Nonempty := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (σ : TpHS p)
  have hw' : tpMk p w = σ := hw
  have hw0 : tpMk p w ≠ 0 := by rw [hw']; exact raySphere_ne_zero σ
  set q := 𝐐 w with hq
  have hA : 0 < 1 + |q| := by positivity
  set c := (1 + |q|)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 hA
  have hc1 : c * (1 + |q|) = 1 := inv_mul_cancel₀ hA.ne'
  have hcq : 0 ≤ 1 + c ^ 2 * q := by
    have h1 : c ≤ 1 := by nlinarith [abs_nonneg q]
    have h2 : c * |q| ≤ 1 := by nlinarith
    have h3 : c ^ 2 * |q| ≤ 1 := by nlinarith [mul_nonneg hc0.le (abs_nonneg q)]
    nlinarith [neg_abs_le q, sq_nonneg c]
  refine ⟨(Real.sqrt (1 + c ^ 2 * q), c • w), ?_, ?_, ?_⟩
  · simp only [kModel, mem_setOf_eq, kForm, Causal.Flat.minkQ_smul, Real.sq_sqrt hcq, ← hq]; ring
  · rw [show tpMk p (c • w) = c • tpMk p w from Submodule.Quotient.mk_smul _ _ _]
    exact smul_ne_zero hc0.ne' hw0
  · show dirOf p (c • w) = σ
    rw [dirOf_smul_of_pos p hw0 hc0]; exact dirOf_eq p hw'

/-- `ℝ × W ⊆ ℝ × ℝ^{1,2}` has dimension `dim W + 1`. -/
theorem finrank_top_prod (W : Submodule ℝ 𝕄) :
    Module.finrank ℝ (Submodule.prod (⊤ : Submodule ℝ ℝ) W) = Module.finrank ℝ W + 1 := by
  have h := LinearMap.finrank_range_of_inj
    (f := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap W.subtype)
    (Function.Injective.prodMap Function.injective_id W.injective_subtype)
  rw [LinearMap.range_prodMap, LinearMap.range_id, Submodule.range_subtype, Module.finrank_prod,
    Module.finrank_self] at h
  omega

/-- **The line `c` is a geodesic** of the quadric, directed by `p` from `(1, 0)`: the section by the 2-plane
`ℝ × ℝp`, space-like iff `p ∈ dS²`, light-like (degenerate) iff `Q(p) = 0`. -/
theorem isKGeodesic_adsAxis (p : HS 2) : IsKGeodesic (-1) (adsAxis p) ∧
    ∃ P : Submodule ℝ (KAmb 2), Module.finrank ℝ P = 2 ∧ adsAxis p = kSection (-1) P ∧
      (IsKSpacelikePlane (-1) P ↔ 0 < 𝐐 (p : 𝕄)) ∧ (IsKDegenerate (-1) P ↔ 𝐐 (p : 𝕄) = 0) := by
  have e : adsAxis p = kSection (-1) (Submodule.prod ⊤ (ℝ ∙ (p : 𝕄))) := by
    ext y
    refine and_congr_right fun _ => ?_
    rw [SetLike.mem_coe, Submodule.mem_prod]
    exact (Submodule.Quotient.mk_eq_zero _).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have hfin : Module.finrank ℝ (Submodule.prod (⊤ : Submodule ℝ ℝ) (ℝ ∙ (p : 𝕄))) = 2 := by
    rw [finrank_top_prod, finrank_span_singleton (raySphere_ne_zero p)]
  have hb : kBase 2 ∈ kSection (-1) (Submodule.prod ⊤ (ℝ ∙ (p : 𝕄))) := by
    rw [← e]; exact kBase_mem_adsAxis p
  have hv : ((0, (p : 𝕄)) : KAmb 2) ∈
      kTangentAt (-1) (kBase 2) (Submodule.prod ⊤ (ℝ ∙ (p : 𝕄))) :=
    mem_kTangentAt.2 ⟨⟨trivial, Submodule.mem_span_singleton_self _⟩, by
      simp [kPolar, kBase, Causal.Flat.minkB]⟩
  have ht := kPlane_type_iff (κ := -1) (by norm_num) hfin hb hv fun h0 =>
    raySphere_ne_zero p (congrArg Prod.snd h0)
  have hm : kMetric (-1) ((0, (p : 𝕄)) : KAmb 2) = 𝐐 (p : 𝕄) := by simp [kMetric]
  rw [hm] at ht
  exact ⟨⟨_, hfin, ⟨_, hb⟩, e⟩, _, hfin, e, ht.1, ht.2.2⟩

/-- **The totally geodesic plane containing `c` of direction `±σ`** is `c ∪ −c` with the two
half-planes of directions `σ` and `−σ`. -/
theorem isKTotGeodPlane_adsHalfPlanes (σ : Link p) :
    IsKTotGeodPlane (-1) (adsAxis p ∪ adsHalfPlane p σ ∪ adsHalfPlane p (-σ)) := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (σ : TpHS p)
  have hw' : tpMk p w = σ := hw
  have hw0 : tpMk p w ≠ 0 := by rw [hw']; exact raySphere_ne_zero σ
  have hneg : dirOf p (-w) = -σ := by
    apply dirOf_eq
    rw [coe_neg_sphere, ← hw']; exact Submodule.Quotient.mk_neg _
  have hli : LinearIndependent ℝ ![(p : 𝕄), w] := by
    rw [LinearIndependent.pair_iff' (raySphere_ne_zero p)]
    exact fun a ha => hw0 ((tpMk_eq_zero_iff p).2 ⟨a, ha.symm⟩)
  have hfin : Module.finrank ℝ (Submodule.span ℝ {(p : 𝕄), w}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      Fintype.card_fin] at this
  have key : ∀ (a b : ℝ), tpMk p (a • (p : 𝕄) + b • w) = b • tpMk p w := fun a b =>
    (tpMk_eq_tpMk_iff p).2 ⟨a, add_comm _ _⟩
  have e : adsAxis p ∪ adsHalfPlane p σ ∪ adsHalfPlane p (-σ) =
      kSection (-1) (Submodule.prod ⊤ (Submodule.span ℝ {(p : 𝕄), w})) := by
    ext y
    constructor
    · rintro ((h | h) | h)
      · obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h.2
        exact ⟨h.1, trivial, Submodule.mem_span_pair.2 ⟨c, 0, by rw [zero_smul, add_zero, hc]⟩⟩
      all_goals
        refine ⟨h.1, trivial, ?_⟩
        have h2 := congrArg (fun τ : Link p => (τ : TpHS p)) h.2.2
        simp only [coe_dirOf p h.2.1, coe_neg_sphere, ← hw'] at h2
        have hn : ‖tpMk p y.2‖ ≠ 0 := norm_ne_zero_iff.2 h.2.1
        rw [inv_smul_eq_iff₀ hn] at h2
      · obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff p).1
          (h2.trans (Submodule.Quotient.mk_smul _ _ _).symm : tpMk p y.2 = tpMk p (‖tpMk p y.2‖ • w))
        exact Submodule.mem_span_pair.2 ⟨c, _, by rw [hc, add_comm]⟩
      · rw [smul_neg, ← neg_smul] at h2
        obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff p).1
          (h2.trans (Submodule.Quotient.mk_smul _ _ _).symm :
            tpMk p y.2 = tpMk p ((-‖tpMk p y.2‖) • w))
        exact Submodule.mem_span_pair.2 ⟨c, _, by rw [hc, add_comm]⟩
    · rintro ⟨hy, -, hy2⟩
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hy2
      have ht : tpMk p y.2 = b • tpMk p w := by rw [← hab]; exact key a b
      rcases lt_trichotomy b 0 with hb | hb | hb
      · refine Or.inr ⟨hy, by rw [ht]; exact smul_ne_zero hb.ne hw0, ?_⟩
        have hw0' : tpMk p (-w) ≠ 0 := by
          rw [show tpMk p (-w) = -tpMk p w from Submodule.Quotient.mk_neg _]
          exact neg_ne_zero.2 hw0
        rw [← hneg, ← dirOf_smul_of_pos p hw0' (neg_pos.2 hb)]
        apply dirOf_congr
        rw [ht, smul_neg, neg_smul, neg_neg]; exact (Submodule.Quotient.mk_smul _ _ _).symm
      · exact Or.inl (Or.inl ⟨hy, by rw [ht, hb, zero_smul]⟩)
      · refine Or.inl (Or.inr ⟨hy, by rw [ht]; exact smul_ne_zero hb.ne' hw0, ?_⟩)
        rw [← dirOf_eq p hw', ← dirOf_smul_of_pos p hw0 hb]
        exact dirOf_congr p (ht.trans (Submodule.Quotient.mk_smul _ _ _).symm)
  rw [e]
  refine ⟨_, by rw [finrank_top_prod, hfin], ?_, rfl⟩
  rw [← e]; exact ⟨_, Or.inl (Or.inl (kBase_mem_adsAxis p))⟩

/-- **A time-like geodesic of `X₋₁`**, by proper time: `s ↦ cos s · y + sin s · v`, `v` a unit
time-like tangent vector at `y`. -/
def IsTimelikeGeod (ℓ : ℝ → KAmb 2) : Prop :=
  ∃ y ∈ kModel (-1) 2, ∃ v, kPolar (-1) y v = 0 ∧ kMetric (-1) v = -1 ∧
    ∀ s, ℓ s = Real.cos s • y + Real.sin s • v

/-- **A light ray of `X₋₁`**: `s ↦ y + s v`, `v ≠ 0` a light-like tangent vector at `y`. -/
def IsLightRay (ℓ : ℝ → KAmb 2) : Prop :=
  ∃ y ∈ kModel (-1) 2, ∃ v, v ≠ 0 ∧ kPolar (-1) y v = 0 ∧ kMetric (-1) v = 0 ∧
    ∀ s, ℓ s = y + s • v

/-- The image of a time-like geodesic is one of record, by a time-like 2-plane. -/
theorem IsTimelikeGeod.isKGeodesic {ℓ : ℝ → KAmb 2} (h : IsTimelikeGeod ℓ) :
    ∃ P : Submodule ℝ (KAmb 2), Module.finrank ℝ P = 2 ∧ IsKTimelikePlane (-1) P ∧
      range ℓ = kSection (-1) P := by
  obtain ⟨y, hy, v, hyv, hv, hℓ⟩ := h
  have hy' : kForm (-1) y = 1 := hy
  have hvF : kForm (-1) v = 1 := by rw [← kappa_mul_kMetric (by norm_num), hv]; norm_num
  have hv0 : v ≠ 0 := ne_zero_of_kForm_eq_one hvF
  have hli : LinearIndependent ℝ ![y, v] := by
    rw [LinearIndependent.pair_iff' (ne_zero_of_kForm_eq_one hy')]
    rintro a rfl
    have h1 := kPolar_lin_right (-1) a 0 y y y
    rw [zero_smul, add_zero, hyv, kPolar_self, hy'] at h1
    have : a = 0 := by linarith
    exact hv0 (by rw [this, zero_smul])
  have hfin : Module.finrank ℝ (Submodule.span ℝ {y, v}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
      Fintype.card_fin] at this
  have hyP : y ∈ Submodule.span ℝ {y, v} := Submodule.subset_span (by simp)
  have hvT : v ∈ kTangentAt (-1) y (Submodule.span ℝ {y, v}) :=
    mem_kTangentAt.2 ⟨Submodule.subset_span (by simp), hyv⟩
  refine ⟨_, hfin, ((kPlane_type_iff (by norm_num) hfin ⟨hy, hyP⟩ hvT hv0).2.1).2
    (by rw [hv]; norm_num), ?_⟩
  rw [kSection_eq_conic hfin ⟨hy, hyP⟩ hvT hv0]
  ext q
  simp only [hvF, mul_one, mem_setOf_eq, mem_range]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨_, _, hℓ s, Real.cos_sq_add_sin_sq s⟩
  · rintro ⟨a, b, rfl, hab⟩
    have hz : ‖(⟨a, b⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    refine ⟨Complex.arg ⟨a, b⟩, ?_⟩
    rw [hℓ, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero)),
      Complex.sin_arg, hz]
    simp

theorem IsTimelikeGeod.mem {ℓ : ℝ → KAmb 2} (h : IsTimelikeGeod ℓ) (s : ℝ) :
    ℓ s ∈ kModel (-1) 2 := by
  obtain ⟨y, hy, v, hyv, hv, hℓ⟩ := h
  have hvF : kForm (-1) v = 1 := by rw [← kappa_mul_kMetric (by norm_num), hv]; norm_num
  show kForm (-1) (ℓ s) = 1
  rw [hℓ, kForm_comb hy hyv, hvF, mul_one, Real.cos_sq_add_sin_sq]

theorem IsLightRay.mem {ℓ : ℝ → KAmb 2} (h : IsLightRay ℓ) (s : ℝ) : ℓ s ∈ kModel (-1) 2 := by
  obtain ⟨y, hy, v, -, hyv, hv, hℓ⟩ := h
  have hvF : kForm (-1) v = 0 := by rw [← kappa_mul_kMetric (by norm_num), hv, mul_zero]
  show kForm (-1) (ℓ s) = 1
  have := kForm_comb hy hyv 1 s
  rw [one_smul, hvF] at this
  rw [hℓ, this]; norm_num

/-- `ℓ′` is a time-like geodesic when `ℓ` is. -/
theorem IsTimelikeGeod.adsFix {ℓ : ℝ → KAmb 2} (h : IsTimelikeGeod ℓ) (ρ : GammaP p) :
    IsTimelikeGeod fun s => GX.adsFix ρ (ℓ s) := by
  obtain ⟨y, hy, v, hyv, hv, hℓ⟩ := h
  have hg := kLin_gammaP_mem ρ
  refine ⟨_, adsFix_mem ρ hy, GX.adsFix ρ v, ?_, ?_, fun s => ?_⟩
  · exact (kPolar_map (g := (kLin ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) :
      KAmb 2 →ₗ[ℝ] KAmb 2)) hg.1 y v).trans hyv
  · exact (hg.2.1 y hy v hyv).trans hv
  · simp only [hℓ, adsFix_eq_kLin, map_add, map_smul]

theorem IsLightRay.adsFix {ℓ : ℝ → KAmb 2} (h : IsLightRay ℓ) (ρ : GammaP p) :
    IsLightRay fun s => GX.adsFix ρ (ℓ s) := by
  obtain ⟨y, hy, v, hv0, hyv, hv, hℓ⟩ := h
  have hg := kLin_gammaP_mem ρ
  refine ⟨_, adsFix_mem ρ hy, GX.adsFix ρ v, ?_, ?_, ?_, fun s => ?_⟩
  · rw [adsFix_eq_kLin]; exact (LinearEquiv.map_ne_zero_iff _).2 hv0
  · exact (kPolar_map (g := (kLin ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) :
      KAmb 2 →ₗ[ℝ] KAmb 2)) hg.1 y v).trans hyv
  · exact (hg.2.1 y hy v hyv).trans hv
  · simp only [hℓ, adsFix_eq_kLin, map_add, map_smul]

/-- A time-like geodesic passes through every point of the quadric. -/
theorem exists_isTimelikeGeod {y : KAmb 2} (hy : y ∈ kModel (-1) 2) :
    ∃ ℓ, IsTimelikeGeod ℓ ∧ ℓ 0 = y := by
  have hy1 : y.1 ^ 2 + y.2.1 ^ 2 = 1 + (y.2.2 0 ^ 2 + y.2.2 1 ^ 2) := by
    have h : kForm (-1) y = 1 := hy
    rw [kForm, minkQ_eq_minkB, minkB_coords] at h; linarith
  set r := y.1 ^ 2 + y.2.1 ^ 2 with hr
  have hr0 : 0 < r := by rw [hy1]; positivity
  have hs : (Real.sqrt r)⁻¹ ^ 2 * r = 1 := by
    rw [inv_pow, Real.sq_sqrt hr0.le, inv_mul_cancel₀ hr0.ne']
  set c := (Real.sqrt r)⁻¹
  refine ⟨_, ⟨y, hy, (-(c * y.2.1), mink3 (c * y.1) 0 0), ?_, ?_, fun s => rfl⟩, by simp⟩
  · rw [kPolar, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; ring
  · rw [kMetric, minkQ_eq_minkB, minkB_coords]
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    linear_combination (-1 : ℝ) * hs + c ^ 2 * hr

/-- A light ray passes through every point of the quadric. -/
theorem exists_isLightRay {y : KAmb 2} (hy : y ∈ kModel (-1) 2) :
    ∃ ℓ, IsLightRay ℓ ∧ ℓ 0 = y := by
  have hy1 : y.1 ^ 2 + y.2.1 ^ 2 = 1 + (y.2.2 0 ^ 2 + y.2.2 1 ^ 2) := by
    have h : kForm (-1) y = 1 := hy
    rw [kForm, minkQ_eq_minkB, minkB_coords] at h; linarith
  have hr0 : 0 < y.1 ^ 2 + y.2.1 ^ 2 := by rw [hy1]; positivity
  obtain ⟨α, β, h1, h2⟩ : ∃ α β : ℝ, y.2.2 0 * α + y.2.2 1 * β = 0 ∧
      α ^ 2 + β ^ 2 = y.1 ^ 2 + y.2.1 ^ 2 := by
    by_cases h0 : y.2.2 0 ^ 2 + y.2.2 1 ^ 2 = 0
    · have e0 : y.2.2 0 = 0 := by nlinarith [sq_nonneg (y.2.2 0), sq_nonneg (y.2.2 1)]
      have e1 : y.2.2 1 = 0 := by nlinarith [sq_nonneg (y.2.2 0), sq_nonneg (y.2.2 1)]
      exact ⟨Real.sqrt (y.1 ^ 2 + y.2.1 ^ 2), 0, by rw [e0, e1]; ring,
        by rw [Real.sq_sqrt hr0.le]; ring⟩
    · have hn : 0 < y.2.2 0 ^ 2 + y.2.2 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      set c := Real.sqrt ((y.1 ^ 2 + y.2.1 ^ 2) / (y.2.2 0 ^ 2 + y.2.2 1 ^ 2)) with hc
      have hc2 : c ^ 2 * (y.2.2 0 ^ 2 + y.2.2 1 ^ 2) = y.1 ^ 2 + y.2.1 ^ 2 := by
        rw [hc, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h0]
      exact ⟨-(c * y.2.2 1), c * y.2.2 0, by ring, by rw [← hc2]; ring⟩
  refine ⟨_, ⟨y, hy, (-y.2.1, mink3 y.1 α β), fun e => ?_, ?_, ?_, fun s => rfl⟩, by simp⟩
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun z : KAmb 2 => z.2.1) e
    simp only [mink3_fst, Prod.fst_zero, Prod.snd_zero] at e1 e2
    rw [e2, neg_eq_zero.1 e1] at hr0; norm_num at hr0
  · rw [kPolar, minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    linear_combination -h1
  · rw [kMetric, minkQ_eq_minkB, minkB_coords]
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
    linear_combination h2

theorem forall_isTimelikeGeod_iff {P : KAmb 2 → Prop} :
    (∀ ℓ, IsTimelikeGeod ℓ → ∀ s, P (ℓ s)) ↔ ∀ y ∈ kModel (-1) 2, P y :=
  ⟨fun H y hy => by obtain ⟨ℓ, hℓ, rfl⟩ := exists_isTimelikeGeod hy; exact H ℓ hℓ 0,
    fun H ℓ hℓ s => H _ (hℓ.mem s)⟩

theorem forall_isLightRay_iff {P : KAmb 2 → Prop} :
    (∀ ℓ, IsLightRay ℓ → ∀ s, P (ℓ s)) ↔ ∀ y ∈ kModel (-1) 2, P y :=
  ⟨fun H y hy => by obtain ⟨ℓ, hℓ, rfl⟩ := exists_isLightRay hy; exact H ℓ hℓ 0,
    fun H ℓ hℓ s => H _ (hℓ.mem s)⟩

end Quadric

/-! ## 2. Deflection of geodesics by a positive line (l.1240–1250, l.1474–1478) -/

section Deflection

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **At the point `y`, `(a, v) ↦ (a, ρ v)` moves the direction to the right in `S`**: if `y` is in
the half-plane of a direction `t ∈ S`, its image is in that of `g⁻¹ t`, and `g⁻¹ t` lies strictly
between `t` and the right end of the component of `t` in `S`. -/
def MovesRight {p : HS 2} (θ : TpHS p ≃ₗ[ℝ] ℂ) (g : GTilde) (ρ : GammaP p) (S : Set ℝ)
    (y : KAmb 2) : Prop :=
  ∀ t ∈ S, y ∈ adsHalfPlane p (linkCover p θ t) →
    adsFix ρ y ∈ adsHalfPlane p (linkCover p θ (g⁻¹ t)) ∧ t < g⁻¹ t ∧
      g⁻¹ t < sSup (connectedComponentIn S t)

/-- The same to the left. -/
def MovesLeft {p : HS 2} (θ : TpHS p ≃ₗ[ℝ] ℂ) (g : GTilde) (ρ : GammaP p) (S : Set ℝ)
    (y : KAmb 2) : Prop :=
  ∀ t ∈ S, y ∈ adsHalfPlane p (linkCover p θ t) →
    adsFix ρ y ∈ adsHalfPlane p (linkCover p θ (g⁻¹ t)) ∧
      sInf (connectedComponentIn S t) < g⁻¹ t ∧ g⁻¹ t < t

theorem forall_movesRight_iff {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {g : GTilde} {ρ : GammaP p}
    (hρ : ∀ t, linkCover p θ (g⁻¹ t) = ρ • linkCover p θ t) (S : Set ℝ) :
    (∀ y ∈ kModel (-1) 2, MovesRight θ g ρ S y) ↔
      ∀ t ∈ S, t < g⁻¹ t ∧ g⁻¹ t < sSup (connectedComponentIn S t) := by
  refine ⟨fun H t ht => ?_, fun H y _ t ht hyt => ⟨?_, H t ht⟩⟩
  · obtain ⟨y, hy⟩ := adsHalfPlane_nonempty (linkCover p θ t)
    exact (H y hy.1 t ht hy).2
  · rw [hρ]; exact adsFix_mem_adsHalfPlane ρ hyt

theorem forall_movesLeft_iff {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {g : GTilde} {ρ : GammaP p}
    (hρ : ∀ t, linkCover p θ (g⁻¹ t) = ρ • linkCover p θ t) (S : Set ℝ) :
    (∀ y ∈ kModel (-1) 2, MovesLeft θ g ρ S y) ↔
      ∀ t ∈ S, sInf (connectedComponentIn S t) < g⁻¹ t ∧ g⁻¹ t < t := by
  refine ⟨fun H t ht => ?_, fun H y _ t ht hyt => ⟨?_, H t ht⟩⟩
  · obtain ⟨y, hy⟩ := adsHalfPlane_nonempty (linkCover p θ t)
    exact (H y hy.1 t ht hy).2
  · rw [hρ]; exact adsFix_mem_adsHalfPlane ρ hyt

/-- **l.1240–1246 at every point of the quadric, `c` space-like.** `ρ ∈ Γ_p` is the gluing map; `I⁺`
is the set of lifts of the directions of the future of `c`. -/
theorem GammaLinkCircle.IsLiftedDev.positive_iff_deflect_points (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, (∀ t, linkCover C.pt θ (g⁻¹ t) = ρ • linkCover C.pt θ t) ∧
      (∀ t, t ∈ C.iPlusTilde E D ↔ linkCover C.pt θ t ∈ dsFutureDirs C.pt) ∧
      (C.IsPositiveGlue ↔ ∀ y ∈ kModel (-1) 2, MovesRight θ g ρ (C.iPlusTilde E D) y) ∧
      (¬ C.IsPositiveGlue ↔ ∀ y ∈ kModel (-1) 2, MovesLeft θ g ρ (C.iPlusTilde E D) y) := by
  obtain ⟨σ, -, hσ⟩ := h.inv_factor_lifts (show (0 : ℝ) < 𝐐 (C.pt : 𝕄) from hp).le hg hfg
  have hD : range D = univ := h.range_eq_univ (by omega) hg hfg
  refine ⟨σ⁻¹, hσ, fun t => ?_, ?_, ?_⟩
  · rw [h.iPlusTilde_eq hD, mem_preimage, iPlus_of_deSitter hp]
  · rw [forall_movesRight_iff hσ]; exact h.isPositiveGlue_iff_deflect hp hθ hk hg hg1 hfg
  · rw [forall_movesLeft_iff hσ]; exact h.not_isPositiveGlue_iff_deflect hp hθ hk hg hfg

/-- **The same, `c` light-like** (l.1476–1477): over the directions that the holonomy moves. -/
theorem GammaLinkCircle.IsLiftedDev.positive_iff_deflect_points_of_null
    (h : C.IsLiftedDev θ E D f) (hp : 𝐐 (C.pt : 𝕄) = 0) (hθ : IsOrientedTangent C.pt θ) {k : ℤ}
    (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1)
    (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, (∀ t, linkCover C.pt θ (g⁻¹ t) = ρ • linkCover C.pt θ t) ∧
      (C.IsPositiveGlue ↔ ∀ y ∈ kModel (-1) 2, MovesRight θ g ρ {z | g z ≠ z} y) ∧
      (¬ C.IsPositiveGlue ↔ ∀ y ∈ kModel (-1) 2, MovesLeft θ g ρ {z | g z ≠ z} y) := by
  obtain ⟨σ, -, hσ⟩ := h.inv_factor_lifts hp.ge hg hfg
  refine ⟨σ⁻¹, hσ, ?_, ?_⟩
  · rw [forall_movesRight_iff hσ]; exact h.isPositiveGlue_iff_deflect_of_null hp hθ hk hg hg1 hfg
  · rw [forall_movesLeft_iff hσ]
    exact h.not_isPositiveGlue_iff_deflect_of_null hp hθ hk hg hg1 hfg

/-- **The remark on time-like geodesics and light rays, `c` space-like** (l.1240–1250): `C` is
positive iff along every time-like geodesic `ℓ`, at each of its points in the future of `c`, the
direction of `ℓ′ = ρ ∘ ℓ` is strictly closer to the right end `L₂` than that of `ℓ`; the same with
the light rays; and not positive iff it is always strictly closer to the left end `L₁`. -/
theorem GammaLinkCircle.IsLiftedDev.positive_iff_deflect_geodesics (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1) (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, (∀ t, linkCover C.pt θ (g⁻¹ t) = ρ • linkCover C.pt θ t) ∧
      (C.IsPositiveGlue ↔
        ∀ ℓ, IsTimelikeGeod ℓ → ∀ s, MovesRight θ g ρ (C.iPlusTilde E D) (ℓ s)) ∧
      (C.IsPositiveGlue ↔ ∀ ℓ, IsLightRay ℓ → ∀ s, MovesRight θ g ρ (C.iPlusTilde E D) (ℓ s)) ∧
      (¬ C.IsPositiveGlue ↔
        ∀ ℓ, IsTimelikeGeod ℓ → ∀ s, MovesLeft θ g ρ (C.iPlusTilde E D) (ℓ s)) ∧
      (¬ C.IsPositiveGlue ↔
        ∀ ℓ, IsLightRay ℓ → ∀ s, MovesLeft θ g ρ (C.iPlusTilde E D) (ℓ s)) := by
  obtain ⟨ρ, hρ, -, h1, h2⟩ := h.positive_iff_deflect_points hp hθ hk hg hg1 hfg
  exact ⟨ρ, hρ, h1.trans forall_isTimelikeGeod_iff.symm, h1.trans forall_isLightRay_iff.symm,
    h2.trans forall_isTimelikeGeod_iff.symm, h2.trans forall_isLightRay_iff.symm⟩

/-- **« positive photons attract lightrays, whereas negative photons have a repelling behavior »**
(l.1476–1477), on light rays and on time-like geodesics. -/
theorem GammaLinkCircle.IsLiftedDev.positive_iff_deflect_geodesics_of_null
    (h : C.IsLiftedDev θ E D f) (hp : 𝐐 (C.pt : 𝕄) = 0) (hθ : IsOrientedTangent C.pt θ) {k : ℤ}
    (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x) (hg1 : g ≠ 1)
    (hfg : f = GTilde.delta ^ k * g) :
    ∃ ρ : GammaP C.pt, (∀ t, linkCover C.pt θ (g⁻¹ t) = ρ • linkCover C.pt θ t) ∧
      (C.IsPositiveGlue ↔ ∀ ℓ, IsLightRay ℓ → ∀ s, MovesRight θ g ρ {z | g z ≠ z} (ℓ s)) ∧
      (C.IsPositiveGlue ↔ ∀ ℓ, IsTimelikeGeod ℓ → ∀ s, MovesRight θ g ρ {z | g z ≠ z} (ℓ s)) ∧
      (¬ C.IsPositiveGlue ↔ ∀ ℓ, IsLightRay ℓ → ∀ s, MovesLeft θ g ρ {z | g z ≠ z} (ℓ s)) ∧
      (¬ C.IsPositiveGlue ↔
        ∀ ℓ, IsTimelikeGeod ℓ → ∀ s, MovesLeft θ g ρ {z | g z ≠ z} (ℓ s)) := by
  obtain ⟨ρ, hρ, h1, h2⟩ := h.positive_iff_deflect_points_of_null hp hθ hk hg hg1 hfg
  exact ⟨ρ, hρ, h1.trans forall_isLightRay_iff.symm, h1.trans forall_isTimelikeGeod_iff.symm,
    h2.trans forall_isLightRay_iff.symm, h2.trans forall_isTimelikeGeod_iff.symm⟩

/-! ### The surgery itself: a geodesic that meets `P₁` or `P₂` -/

/-- **The two sides of the attraction.** `x₀ < a < b < x₁` are lifts of the directions
`L₁, Q₁, Q₂, L₂`; `h⁻¹` sends `P₁` onto `P₂`. A curve point of direction `t ∈ ]x₀, x₁[` is moved by
`h⁻¹` (crossing `P₁`) strictly towards `L₂`, by `h` (crossing `P₂` the other way) strictly
towards `L₁`. -/
def IsAttracting (p : HS 2) (θ : TpHS p ≃ₗ[ℝ] ℂ) (h : GammaP p) (x₀ a b x₁ : ℝ) : Prop :=
  x₀ < a ∧ b < x₁ ∧
    h • linkCover p θ x₀ = linkCover p θ x₀ ∧ h • linkCover p θ x₁ = linkCover p θ x₁ ∧
    adsFix h⁻¹ '' adsHalfPlane p (linkCover p θ a) = adsHalfPlane p (linkCover p θ b) ∧
    ∀ t ∈ Ioo x₀ x₁, ∀ y ∈ adsHalfPlane p (linkCover p θ t),
      (∃ t' ∈ Ioo t x₁, adsFix h⁻¹ y ∈ adsHalfPlane p (linkCover p θ t')) ∧
      ∃ t' ∈ Ioo x₀ t, adsFix h y ∈ adsHalfPlane p (linkCover p θ t')

/-- From a lift `g` of `h` with consecutive fixed points `x₀ < b < x₁` and `g b = a < b`. -/
theorem isAttracting_of_lift {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {h : GammaP p} {g : GTilde}
    (hg : ∀ t, linkCover p θ (g t) = h • linkCover p θ t) {x₀ a b x₁ : ℝ} (hab : a < b)
    (hgb : g b = a) (h0 : x₀ < b) (h1 : b < x₁) (hx₀ : g x₀ = x₀) (hx₁ : g x₁ = x₁)
    (hnf : ∀ t ∈ Ioo x₀ x₁, g t ≠ t) : IsAttracting p θ h x₀ a b x₁ := by
  have hlt : ∀ t ∈ Ioo x₀ x₁, g t < t := by
    intro t ht
    by_contra hc
    have hc' : 0 ≤ g t - t := by linarith
    have hb' : g b - b ≤ 0 := by linarith
    obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value (⟨h0, h1⟩ : b ∈ Ioo x₀ x₁) ht
      ((GTilde.continuous g).sub continuous_id).continuousOn ⟨hb', hc'⟩
    exact hnf z hz (by simpa [sub_eq_zero] using hz0)
  have hm := GTilde.strictMono g
  have hmi := GTilde.strictMono g⁻¹
  have hi : ∀ t, linkCover p θ (g⁻¹ t) = h⁻¹ • linkCover p θ t := fun t => by
    rw [eq_inv_smul_iff, ← hg, GTilde.apply_inv_apply]
  refine ⟨by rw [← hgb, ← hx₀]; exact hm h0, h1, by rw [← hg, hx₀], by rw [← hg, hx₁], ?_,
    fun t ht y hy => ⟨⟨g⁻¹ t, ⟨?_, ?_⟩, ?_⟩, ⟨g t, ⟨?_, hlt t ht⟩, ?_⟩⟩⟩
  · rw [adsFix_image_adsHalfPlane, ← hi, ← hgb, GTilde.inv_apply_apply]
  · have := hmi (hlt t ht); rwa [GTilde.inv_apply_apply] at this
  · have := hmi ht.2; rwa [(inv_apply_eq_self_iff g _).2 hx₁] at this
  · rw [hi]; exact adsFix_mem_adsHalfPlane _ hy
  · have := hm ht.1; rwa [hx₀] at this
  · rw [hg]; exact adsFix_mem_adsHalfPlane _ hy

/-- **The surgery of a tachyon attracts** (l.1219–1250): the wedge `W` of directions `[a, b]`, all in
the future of `c`, removed and its faces glued by `h`. -/
theorem GammaLinkCircle.IsWedgeLink.attracting {a b : ℝ} {h : GammaP C.pt}
    (hC : C.IsWedgeLink θ a b h) (hp : C.pt ∈ HS.piece 2 .deSitter) (hab : a < b)
    (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t)
    (hfut : ∀ t ∈ Icc a b, linkCover C.pt θ t ∈ dsFutureDirs C.pt) :
    C.IsPositiveGlue ∧ ∃ x₀ x₁, x₁ < x₀ + 1 ∧ IsAttracting C.pt θ h x₀ a b x₁ ∧
      𝐐 (dsProj C.pt (linkCover C.pt θ x₀)) = 0 ∧ 𝐐 (dsProj C.pt (linkCover C.pt θ x₁)) = 0 ∧
      ∀ t ∈ Ioo x₀ x₁, linkCover C.pt θ t ∈ dsFutureDirs C.pt := by
  have hbf := hfut b ⟨hab.le, le_rfl⟩
  refine ⟨(hC.spacelike hp hab hnf (Or.inl hbf)).1.isPositiveGlue, ?_⟩
  obtain ⟨-, E, D, f, -, hf, hfb⟩ := hC
  obtain ⟨-, g, -, hfix, hgb, hg, hg1⟩ :=
    wedge_factor (show (0 : ℝ) < 𝐐 (C.pt : 𝕄) from hp).le hf hab hfb hnf
  have hh1 : h ≠ 1 := by
    rintro rfl
    exact hnf b ⟨hab.le, le_rfl⟩ (one_smul _ _)
  have hh : GTilde.IsHyperbolic g := (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  obtain ⟨x₀, x₁, h0, h1, h10, hx₀, hx₁, hfe⟩ :=
    hh.exists_consecutive hfix (t := b) (by rw [hgb]; exact hab.ne)
  obtain ⟨hF, -, -⟩ := arc_structure_of_deSitter hp hh1 hg hfix (h0.trans h1) h10 hx₀ hx₁ hfe
    ⟨b, ⟨h0, h1⟩, hbf⟩
  have hfut' : ∀ t ∈ Ioo x₀ x₁, linkCover C.pt θ t ∈ dsFutureDirs C.pt := fun t ht =>
    (hF t).2 ⟨0, by simpa using ht⟩
  have hn := fixed_iff_null hp hh1 hg hfix
  exact ⟨x₀, x₁, h10, isAttracting_of_lift hg hab hgb h0 h1 hx₀ hx₁ fun t ht e =>
    (minkQ_neg_of_timelike (Or.inl (hfut' t ht))).ne ((hn t).1 e), (hn _).1 hx₀, (hn _).1 hx₁,
    hfut'⟩

/-- **The surgery of a photon attracts** (l.1474–1478): `c` light-like, any wedge with no direction
fixed by `h`. -/
theorem GammaLinkCircle.IsWedgeLink.attracting_of_null {a b : ℝ} {h : GammaP C.pt}
    (hC : C.IsWedgeLink θ a b h) (hp : 𝐐 (C.pt : 𝕄) = 0) (hab : a < b)
    (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t) :
    C.IsPositiveGlue ∧ ∃ x₀, IsAttracting C.pt θ h x₀ a b (x₀ + 1) := by
  refine ⟨(hC.lightlike hp hab hnf).1.isPositiveGlue, ?_⟩
  obtain ⟨-, E, D, f, -, hf, hfb⟩ := hC
  obtain ⟨-, g, -, hfix, hgb, hg, hg1⟩ := wedge_factor hp.ge hf hab hfb hnf
  have hpar : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1
  obtain ⟨z, hz⟩ := hfix
  have hb : g b ≠ b := by rw [hgb]; exact hab.ne
  obtain ⟨hc, hbI, h0, h1⟩ := hpar.connectedComponentIn_moved hz hb
  exact ⟨z + ⌊b - z⌋, isAttracting_of_lift hg hab hgb hbI.1 hbI.2 h0 h1 fun t ht => by
    rw [← hc] at ht; exact connectedComponentIn_subset _ _ ht⟩

end Deflection

/-! ## 3. The deformation of `bbsrem:cheminsing`, for every arc (l.1493–1501) -/

section Arc

/-- The arc `{(1, cos s, sin s) : s₁ ≤ s ≤ s₂}` of `∂ℍ²₊`. -/
def arcOf (s₁ s₂ : ℝ) : Set (HS 2) := qPt '' Icc s₁ s₂

theorem arcOf_subset (s₁ s₂ : ℝ) : arcOf s₁ s₂ ⊆ HS.piece 2 .bdPlus := by
  rintro _ ⟨s, -, rfl⟩; exact qPt_mem s

theorem exists_qPt_eq {q : HS 2} (hq : q ∈ HS.piece 2 .bdPlus) : ∃ s, qPt s = q := by
  obtain ⟨z, hz⟩ := rp1ToBdPlus.surjective ⟨q, hq⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  exact ⟨s, congrArg Subtype.val hz⟩

theorem qPt_add_int_mul (s : ℝ) (n : ℤ) : qPt (s + n * (2 * π)) = qPt s := by
  apply Subtype.ext
  rw [coe_qPt, coe_qPt, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **Every arc `[p₁, p₂]`, `p₁ ≠ p₂`, is an `arcOf`** (counterclockwise from `p₁`; the other arc with
these ends is the one from `p₂`). -/
theorem exists_arcOf {q₁ q₂ : HS 2} (h₁ : q₁ ∈ HS.piece 2 .bdPlus) (h₂ : q₂ ∈ HS.piece 2 .bdPlus)
    (hne : q₁ ≠ q₂) : ∃ s₁ s₂, qPt s₁ = q₁ ∧ qPt s₂ = q₂ ∧ s₁ < s₂ ∧ s₂ < s₁ + 2 * π := by
  obtain ⟨s₁, rfl⟩ := exists_qPt_eq h₁
  obtain ⟨u, rfl⟩ := exists_qPt_eq h₂
  have hpi : (0 : ℝ) < 2 * π := by positivity
  set n := toIcoDiv hpi s₁ u with hn
  have hmem := sub_toIcoDiv_zsmul_mem_Ico hpi s₁ u
  rw [← hn, zsmul_eq_mul] at hmem
  have e : qPt (u - n * (2 * π)) = qPt u := by
    have := qPt_add_int_mul u (-n)
    rwa [show u + ((-n : ℤ) : ℝ) * (2 * π) = u - n * (2 * π) by push_cast; ring] at this
  refine ⟨s₁, u - n * (2 * π), rfl, e, lt_of_le_of_ne hmem.1 fun h => hne ?_, hmem.2⟩
  rw [← e, ← h]

/-- **The points that see the arc**: `B(x, q) < 0` for every `q` of the arc. -/
def seesArc (s₁ s₂ : ℝ) : Set (HS 2) := {x | ∀ s ∈ Icc s₁ s₂, 𝐁 (x : 𝕄) (qPt s) < 0}

theorem continuous_minkB_qPt : Continuous fun z : HS 2 × ℝ => 𝐁 (z.1 : 𝕄) (qPt z.2) := by
  have h1 : Continuous fun z : HS 2 × ℝ => (z.1 : 𝕄) := continuous_coe_hs.comp continuous_fst
  have h2 : Continuous fun z : HS 2 × ℝ => (qPt z.2 : 𝕄) :=
    continuous_coe_hs.comp (continuous_qPt.comp continuous_snd)
  have h3 : ∀ u v : 𝕄, 𝐁 u v = -(u.1 * v.1) + (u.2 0 * v.2 0 + u.2 1 * v.2 1) := fun u v => by
    rw [minkB_coords]; ring
  simp only [h3]
  fun_prop

theorem isOpen_seesArc (s₁ s₂ : ℝ) : IsOpen (seesArc s₁ s₂) := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hU : IsOpen {z : HS 2 × ℝ | 𝐁 (z.1 : 𝕄) (qPt z.2) < 0} :=
    isOpen_lt continuous_minkB_qPt continuous_const
  obtain ⟨V, W, hV, -, hxV, hW, hVW⟩ := generalized_tube_lemma (isCompact_singleton (x := x))
    (isCompact_Icc (a := s₁) (b := s₂)) hU (by rintro ⟨u, r⟩ ⟨rfl, hr⟩; exact hx r hr)
  exact Filter.mem_of_superset (hV.mem_nhds (hxV rfl)) fun y hy s hs =>
    hVW (show ((y, s) : HS 2 × ℝ) ∈ V ×ˢ W from ⟨hy, hW hs⟩)

/-- `ℍ²₊` sees every arc. -/
theorem hypPlus_subset_seesArc (s₁ s₂ : ℝ) : HS.piece 2 .hypPlus ⊆ seesArc s₁ s₂ :=
  fun _ hx _ _ => minkB_neg_of_hypPlus hx (qPt_mem _)

/-- A point of `∂ℍ²₊` off the arc sees it. -/
theorem mem_seesArc_of_not_mem {s₁ s₂ : ℝ} {x : HS 2} (hx : x ∈ HS.piece 2 .bdPlus)
    (hn : x ∉ arcOf s₁ s₂) : x ∈ seesArc s₁ s₂ := fun s hs =>
  minkB_neg_of_bdPlus hx (qPt_mem s) fun e => hn (by rw [e]; exact ⟨s, hs, rfl⟩)

/-- A time-like point that sees an arc is in `ℍ²₊`. -/
theorem hypPlus_or_nonneg {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) {x : HS 2} (hx : x ∈ seesArc s₁ s₂) :
    x ∈ HS.piece 2 .hypPlus ∨ 0 ≤ 𝐐 (x : 𝕄) := by
  rcases lt_or_ge (𝐐 (x : 𝕄)) 0 with hq | hq
  · refine Or.inl ((Causal.Flat.isFutureTimelike_or_neg hq).resolve_right fun h => ?_)
    have h1 := Causal.Flat.minkB_neg_of_future (bdPlus_future (qPt_mem s₁))
      (raySphere_ne_zero (qPt s₁)) h
    have h2 := hx s₁ ⟨le_rfl, h12⟩
    rw [minkB_comm, ← neg_one_smul ℝ (x : 𝕄), minkB_smul_left] at h1
    linarith
  · exact Or.inr hq

theorem seesArc_subset_region {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂) :
    seesArc s₁ s₂ ⊆ region (qPt s₁) (qPt s₂) := fun _ hx =>
  mul_pos_of_neg_of_neg (hx s₁ ⟨le_rfl, h12⟩) (hx s₂ ⟨h12, le_rfl⟩)

/-- **Orientation, read on lifts**: for `θ` oriented and `t, t′` lifts of the directions of `w, w′`,
`det(x, w, w′)` has the sign of `sin π(t′ − t)`. -/
theorem vol3_of_linkCover {x : HS 2} {θ : TpHS x ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent x θ)
    {w w' : 𝕄} (hw : tpMk x w ≠ 0) (hw' : tpMk x w' ≠ 0) {t t' : ℝ}
    (ht : linkCover x θ t = dirOf x w) (ht' : linkCover x θ t' = dirOf x w') :
    ∃ K > 0, vol3 (x : 𝕄) w w' = K * Real.sin (π * (t' - t)) := by
  obtain ⟨w₁, h1⟩ := Submodule.Quotient.mk_surjective _ (θ.symm 1)
  obtain ⟨w₂, h2⟩ := Submodule.Quotient.mk_surjective _ (θ.symm Complex.I)
  have key : ∀ (w : 𝕄) (t : ℝ), tpMk x w ≠ 0 → linkCover x θ t = dirOf x w → ∃ c > 0,
      (Submodule.Quotient.mk w : TpHS x) =
        Submodule.Quotient.mk ((c * Real.cos (π * t)) • w₁ + (c * Real.sin (π * t)) • w₂) := by
    intro w t hw ht
    have e := congrArg (fun τ : Link x => (τ : TpHS x)) ht
    simp only [coe_linkCover, coe_dirOf x hw] at e
    have he : θ.symm (Circle.exp (π * t) : ℂ) ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _)
    have hz : (Circle.exp (π * t) : ℂ) =
        Real.cos (π * t) • (1 : ℂ) + Real.sin (π * t) • Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp
    refine ⟨‖tpMk x w‖ * ‖θ.symm (Circle.exp (π * t) : ℂ)‖⁻¹,
      mul_pos (norm_pos_iff.2 hw) (inv_pos.2 (norm_pos_iff.2 he)), ?_⟩
    have e2 : tpMk x w = (‖tpMk x w‖ * ‖θ.symm (Circle.exp (π * t) : ℂ)‖⁻¹) •
        θ.symm (Circle.exp (π * t) : ℂ) := by
      rw [mul_smul, e, smul_inv_smul₀ (norm_ne_zero_iff.2 hw)]
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, h1, h2]
    refine (show (Submodule.Quotient.mk w : TpHS x) = _ from e2).trans ?_
    generalize ‖tpMk x w‖ * ‖θ.symm (Circle.exp (π * t) : ℂ)‖⁻¹ = k
    rw [hz, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  obtain ⟨c, hc, ec⟩ := key w t hw ht
  obtain ⟨c', hc', ec'⟩ := key w' t' hw' ht'
  refine ⟨c * c' * vol3 (x : 𝕄) w₁ w₂, mul_pos (mul_pos hc hc') (hθ w₁ w₂ h1 h2), ?_⟩
  rw [vol3_eq_of_mk_eq x ec ec', vol3_lin, mul_sub π, Real.sin_sub]
  ring

/-- **The wedge of the arc, seen from every point that sees it.** The lifts of the directions of the
arc form an interval `[a, b]`, `a < b < a + 2`, `a` the direction of `qPt s₁` and `b` that of
`qPt s₂` (never the reverse), so the gluing map is always `γ_x⁻¹`. -/
theorem wedge_of_arc {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 2 * π) {x : HS 2}
    (hBs : x ∈ seesArc s₁ s₂) (θ : TpHS x ≃ₗ[ℝ] ℂ) (hθ : IsOrientedTangent x θ) :
    ∃ a b : ℝ, a < b ∧ b < a + 2 ∧
      (∀ t ∈ Icc a b, ∃ q ∈ arcOf s₁ s₂, linkCover x θ t = dirOf x q) ∧
      (∀ q ∈ arcOf s₁ s₂, ∃ t ∈ Icc a b, linkCover x θ t = dirOf x q) ∧
      linkCover x θ a = dirOf x (qPt s₁) ∧ linkCover x θ b = dirOf x (qPt s₂) := by
  have hle := h12.le
  have hx := seesArc_subset_region hle hBs
  have hne0 : ∀ s ∈ Icc s₁ s₂, tpMk x (qPt s : 𝕄) ≠ 0 := fun s hs =>
    tpMk_ne_zero_of_null (bdPlus_null (qPt_mem _)) (hBs s hs).ne
  have hdinj : ∀ s ∈ Icc s₁ s₂, ∀ s' ∈ Icc s₁ s₂, dirOf x (qPt s) = dirOf x (qPt s') → s = s' := by
    intro s hs s' hs' he
    have e := eq_of_dirOf_eq (qPt_mem _) (qPt_mem _)
      (mul_pos_of_neg_of_neg (hBs s hs) (hBs s' hs')) he
    have h := minkB_qPt s s'
    rw [e, ← minkQ_eq_minkB, bdPlus_null (qPt_mem _)] at h
    have h1 : Real.cos (s - s') = 1 := by linarith
    have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, hs'.2])
      (by linarith [hs.2, hs'.1])).1 h1
    linarith
  set c : ℝ → Link x := fun s => dirOf x (qPt (projIcc s₁ s₂ hle s) : 𝕄) with hcdef
  have hcc : Continuous c := by
    refine (continuousOn_dirOf x).comp_continuous
      (continuous_subtype_val.comp (continuous_qPt.comp
        (continuous_subtype_val.comp continuous_projIcc))) fun s => ?_
    exact hne0 _ (projIcc s₁ s₂ hle s).2
  obtain ⟨e₀, he₀⟩ := linkCover_surjective x θ (c 0)
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    (isCoveringMap_linkCover x θ).existsUnique_continuousMap_lifts ⟨c, hcc⟩ 0 e₀ he₀
  have hFc : ∀ s ∈ Icc s₁ s₂, linkCover x θ (F s) = dirOf x (qPt s) := fun s hs => by
    rw [show linkCover x θ (F s) = c s from congrFun hF s, hcdef]; simp only
    rw [projIcc_of_mem hle hs]
  have hinj : InjOn F (Icc s₁ s₂) := fun s hs s' hs' hss =>
    hdinj s hs s' hs' (by rw [← hFc s hs, ← hFc s' hs', hss])
  have hm : StrictMonoOn F (Icc s₁ s₂) := by
    refine (F.continuous.continuousOn.strictMonoOn_of_injOn_Icc' hle hinj).resolve_right
      fun ha => ?_
    -- near `s₁` the lift would decrease, against `det (x, q(s), q′(s)) = − B(x, q(s)) > 0`
    set φ : ℝ → ℝ := fun s => (x : 𝕄).1 * Real.cos ((s - s₁) / 2) -
      (x : 𝕄).2 0 * Real.cos ((s + s₁) / 2) - (x : 𝕄).2 1 * Real.sin ((s + s₁) / 2) with hφ
    have hφc : Continuous φ := by fun_prop
    have hφ0 : 0 < φ s₁ := by
      have := hBs s₁ ⟨le_rfl, hle⟩
      rw [coe_qPt, minkB_coords] at this
      simp only [mink3_fst, mink3_snd_zero, mink3_snd_one] at this
      simp only [hφ, sub_self, zero_div, Real.cos_zero, add_self_div_two]
      linarith
    have ev1 : ∀ᶠ s in 𝓝[>] s₁, 0 < φ s :=
      nhdsWithin_le_nhds (hφc.continuousAt.eventually (lt_mem_nhds hφ0))
    have ev2 : ∀ᶠ s in 𝓝[>] s₁, F s₁ - 1 < F s :=
      nhdsWithin_le_nhds (F.continuous.continuousAt.eventually (lt_mem_nhds (by linarith)))
    have ev3 : ∀ᶠ s in 𝓝[>] s₁, s ∈ Ioo s₁ s₂ := Ioo_mem_nhdsGT h12
    obtain ⟨s, h1, h2, h3⟩ := (ev1.and (ev2.and ev3)).exists
    have hs : s ∈ Icc s₁ s₂ := Ioo_subset_Icc_self h3
    have hs₁ : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, hle⟩
    obtain ⟨K, hK, hv⟩ := vol3_of_linkCover hθ (hne0 s₁ hs₁) (hne0 s hs) (hFc s₁ hs₁) (hFc s hs)
    have hneg : Real.sin (π * (F s - F s₁)) < 0 := by
      have hd := ha hs₁ hs h3.1
      refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> nlinarith [Real.pi_pos]
    have hpos : vol3 (x : 𝕄) (qPt s₁) (qPt s) = 2 * Real.sin ((s - s₁) / 2) * φ s := by
      set u := (s - s₁) / 2 with hu
      set m := (s + s₁) / 2 with hm
      have e1 : s = m + u := by rw [hu, hm]; ring
      have e2 : s₁ = m - u := by rw [hu, hm]; ring
      rw [vol3_eq, coe_qPt, coe_qPt]
      simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, hφ]
      rw [← hu, ← hm, e1, e2, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
      linear_combination (2 * (x : 𝕄).1 * Real.sin u * Real.cos u) * Real.sin_sq_add_cos_sq m
    have hsin : 0 < Real.sin ((s - s₁) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [h3.1]) (by linarith [h3.2])
    have : 0 < vol3 (x : 𝕄) (qPt s₁) (qPt s) := by rw [hpos]; positivity
    rw [hv] at this
    nlinarith
  have hab : F s₁ < F s₂ := hm ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ h12
  have hF₁ := hFc s₁ ⟨le_rfl, hle⟩
  have hF₂ := hFc s₂ ⟨hle, le_rfl⟩
  have hW : ∀ t ∈ Icc (F s₁) (F s₂), ∃ q ∈ arcOf s₁ s₂, linkCover x θ t = dirOf x q := by
    intro t ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hle F.continuous.continuousOn ht
    exact ⟨qPt s, ⟨s, hs, rfl⟩, by rw [← hst, hFc s hs]⟩
  refine ⟨F s₁, F s₂, hab, ?_, hW, ?_, hF₁, hF₂⟩
  · rcases hypPlus_or_nonneg hle hBs with hxt | hq
    · by_contra hcon
      push Not at hcon
      have hneg : ∀ q ∈ HS.piece 2 .bdPlus, 𝐁 (x : 𝕄) q < 0 := fun q hq =>
        minkB_neg_of_hypPlus hxt hq
      set m := (s₂ + (s₁ + 2 * π)) / 2 with hm
      obtain ⟨t₀, ht₀⟩ := linkCover_surjective x θ (dirOf x (qPt m))
      have h1 : F s₁ ≤ t₀ + 2 * (⌈(F s₁ - t₀) / 2⌉ : ℤ) := by
        have := Int.le_ceil ((F s₁ - t₀) / 2); linarith
      have h2 : t₀ + 2 * (⌈(F s₁ - t₀) / 2⌉ : ℤ) < F s₁ + 2 := by
        have := Int.ceil_lt_add_one ((F s₁ - t₀) / 2); linarith
      obtain ⟨q, ⟨s, hs, rfl⟩, hqt⟩ := hW _ ⟨h1, by linarith⟩
      rw [linkCover_add_two_mul, ht₀] at hqt
      have e := eq_of_dirOf_eq (qPt_mem m) (qPt_mem s)
        (mul_pos_of_neg_of_neg (hneg _ (qPt_mem _)) (hneg _ (qPt_mem _))) hqt
      have h := minkB_qPt m s
      rw [e, ← minkQ_eq_minkB, bdPlus_null (qPt_mem _)] at h
      have h1 : Real.cos (m - s) = 1 := by linarith
      have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hs.2]) (by linarith [hs.1])).1 h1
      linarith [hs.2]
    · have hγ := wedgeIsom_smul_dirOf (qPt_mem s₁) (qPt_mem s₂) hx
      have hh1 : wedgeIsom (qPt_mem s₁) (qPt_mem s₂) hx ≠ 1 := by
        intro h
        rw [h, one_smul] at hγ
        exact h12.ne (hdinj _ ⟨le_rfl, hle⟩ _ ⟨hle, le_rfl⟩ hγ)
      have := wedge_short hq (θ := θ) (h := wedgeIsom (qPt_mem s₁) (qPt_mem s₂) hx)
        fun t ht => by
          obtain ⟨q, ⟨s, hs, rfl⟩, hqt⟩ := hW t ht
          rw [hqt]
          exact smul_dirOf_ne hq (bdPlus_null (qPt_mem s)) (hBs s hs).ne hh1
      linarith
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨F s, ⟨hm.monotoneOn ⟨le_rfl, hle⟩ hs hs.1, hm.monotoneOn hs ⟨hle, le_rfl⟩ hs.2⟩, hFc s hs⟩

/-- **The member at `x` of the family** (l.1495): the link of the surgery at `x` that removes the wedge
of the directions of the points of the arc, and glues its faces by `γ_x⁻¹`, `γ_x ∈ Γ_x` the
isometry that sends the direction of `qPt s₁` to that of `qPt s₂`. It is positive and not regular;
at `x` time-like it has cone angle `< 2π` and positive mass. Its type is that of `x`. -/
def IsArcMember (s₁ s₂ : ℝ) (x : HS 2) : Prop :=
  ∃ (hx : x ∈ region (qPt s₁) (qPt s₂)) (θ : TpHS x ≃ₗ[ℝ] ℂ) (a b : ℝ),
    IsOrientedTangent x θ ∧ a < b ∧ b < a + 2 ∧
    (∀ σ : Link x, (∃ t ∈ Icc a b, linkCover x θ t = σ) ↔ ∃ s ∈ Icc s₁ s₂, σ = dirOf x (qPt s)) ∧
    linkCover x θ a = dirOf x (qPt s₁) ∧ linkCover x θ b = dirOf x (qPt s₂) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
      (GammaLinkCircle.mk x cs hcs hL).IsWedgeLink θ a b
        (wedgeIsom (qPt_mem _) (qPt_mem _) hx)⁻¹ ∧
      (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue ∧
      ¬ (GammaLinkCircle.mk x cs hcs hL).IsRegular ∧
      (𝐐 (x : 𝕄) < 0 → (GammaLinkCircle.mk x cs hcs hL).coneAngle < 2 * π ∧
        0 < (GammaLinkCircle.mk x cs hcs hL).mass)

/-- **Every point that sees the arc carries a member.** -/
theorem isArcMember {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 2 * π) {x : HS 2}
    (hBs : x ∈ seesArc s₁ s₂) : IsArcMember s₁ s₂ x := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent x
  have hx := seesArc_subset_region h12.le hBs
  obtain ⟨a, b, hab, hba, hW, hW', ha, hb⟩ := wedge_of_arc h12 h21 hBs θ hθ
  obtain ⟨⟨L, _, cs, hcs, hL, hC⟩, hall⟩ := bbsrem_cheminsing (qPt_mem s₁) (qPt_mem s₂)
    (arcOf_subset s₁ s₂) hx (by rintro _ ⟨s, hs, rfl⟩; exact (hBs s hs).ne) hθ hab hba hW
    (h := (wedgeIsom (qPt_mem s₁) (qPt_mem s₂) hx)⁻¹) (Or.inl ⟨ha, hb, rfl⟩)
  obtain ⟨ht, hl, hs⟩ := hall cs hcs hL hC
  refine ⟨hx, θ, a, b, hθ, hab, hba, fun σ => ⟨?_, ?_⟩, ha, hb, L, inferInstance, cs, hcs, hL,
    hC, ?_⟩
  · rintro ⟨t, htI, rfl⟩
    obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := hW t htI
    exact ⟨s, hs, e⟩
  · rintro ⟨s, hs, rfl⟩
    exact hW' _ ⟨s, hs, rfl⟩
  · rcases lt_trichotomy (𝐐 (x : 𝕄)) 0 with hq | hq | hq
    · obtain ⟨h1, h2, h3, h4⟩ := ht hq
      exact ⟨h3, h4, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(hl hq).1, (hl hq).2, fun h' => absurd h' hq.not_lt⟩
    · exact ⟨(hs hq).1, (hs hq).2, fun h' => absurd h' hq.le.not_gt⟩

/-- **« Move `x` »: along every path that sees the arc** the members exist and the gluing map varies
continuously. The set of the points that see the arc is open; it contains `ℍ²₊` and
`∂ℍ²₊ ∖ [p₁, p₂]`. -/
theorem cheminsing_every_path {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 2 * π) :
    IsOpen (seesArc s₁ s₂) ∧ HS.piece 2 .hypPlus ⊆ seesArc s₁ s₂ ∧
      HS.piece 2 .bdPlus \ arcOf s₁ s₂ ⊆ seesArc s₁ s₂ ∧
      (∀ x ∈ seesArc s₁ s₂, IsArcMember s₁ s₂ x) ∧
      ∀ (c : ℝ → HS 2) (I : Set ℝ), ContinuousOn c I → (∀ s ∈ I, c s ∈ seesArc s₁ s₂) → ∀ v : 𝕄,
        ContinuousOn (fun s => wedgeLin (c s : 𝕄) (qPt s₁) (qPt s₂) v) I :=
  ⟨isOpen_seesArc s₁ s₂, hypPlus_subset_seesArc s₁ s₂,
    fun _ hx => mem_seesArc_of_not_mem hx.1 hx.2, fun _ hx => isArcMember h12 h21 hx,
    fun _ _ hc hI v => (continuousOn_wedgeLin (qPt s₁) (qPt s₂) v).comp hc fun s hs =>
      seesArc_subset_region h12.le (hI s hs)⟩

/-- The geodesic of `HS²` from `x₁` to `x₀`, prolonged: `s ↦ [(1 − s) x₁ + s x₀]`. -/
def geoPath (x₁ x₀ : HS 2) (s : ℝ) : HS 2 :=
  rayNormalize x₀ ((1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄))

/-- The geodesic from `x₁ ∈ ℍ²₊` to `x₀ ∈ ∂ℍ²₊`: in `ℍ²₊` before `x₀`, in `dS²` just after. -/
theorem geoPath_spec {x₁ x₀ : HS 2} (h₁ : x₁ ∈ HS.piece 2 .hypPlus)
    (h₀ : x₀ ∈ HS.piece 2 .bdPlus) :
    Continuous (geoPath x₁ x₀) ∧ geoPath x₁ x₀ 0 = x₁ ∧ geoPath x₁ x₀ 1 = x₀ ∧
      (∀ s ∈ Ico (0 : ℝ) 1, geoPath x₁ x₀ s ∈ HS.piece 2 .hypPlus) ∧
      ∃ ε > 0, ∀ s ∈ Ioo 1 (1 + ε), geoPath x₁ x₀ s ∈ HS.piece 2 .deSitter := by
  have hf : Causal.Flat.IsFutureTimelike (x₁ : 𝕄) := h₁
  have hB := minkB_neg_of_hypPlus h₁ h₀
  have hQ0 := bdPlus_null h₀
  have hv : ∀ s : ℝ, (1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄) ≠ 0 := by
    intro s h
    have h2 := congrArg (fun z => 𝐁 z (x₀ : 𝕄)) h
    simp only [minkB_add_left, minkB_smul_left, ← minkQ_eq_minkB, hQ0, mul_zero, add_zero] at h2
    have h3 : 𝐁 (0 : 𝕄) (x₀ : 𝕄) = 0 := by simp [Causal.Flat.minkB]
    rw [h3] at h2
    have hs : s = 1 := by
      have := (mul_eq_zero.1 h2).resolve_right hB.ne; linarith
    rw [hs, sub_self, zero_smul, zero_add, one_smul] at h
    exact raySphere_ne_zero x₀ h
  have hQ : ∀ s : ℝ, 𝐐 ((1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄)) =
      (1 - s) * ((1 - s) * 𝐐 (x₁ : 𝕄) + 2 * s * 𝐁 (x₁ : 𝕄) x₀) := fun s => by
    rw [minkQ_eq_minkB] at hQ0 ⊢
    simp only [minkB_add_left, minkB_smul_left, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_right, hQ0, minkB_comm (x₀ : 𝕄) (x₁ : 𝕄), minkQ_eq_minkB]
    ring
  have hcoe : ∀ s, (geoPath x₁ x₀ s : 𝕄) = ‖(1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄)‖⁻¹ •
      ((1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄)) := fun s => coe_rayNormalize x₀ (hv s)
  have hpos : ∀ s : ℝ, 0 < ‖(1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄)‖⁻¹ := fun s =>
    inv_pos.2 (norm_pos_iff.2 (hv s))
  refine ⟨continuous_iff_continuousAt.2 fun s => ContinuousAt.comp
      (f := fun s : ℝ => (1 - s) • (x₁ : 𝕄) + s • (x₀ : 𝕄)) (continuousAt_rayNormalize x₀ (hv s))
      (by fun_prop), ?_, ?_, fun s hs => ?_, 𝐁 (x₁ : 𝕄) x₀ / 𝐐 (x₁ : 𝕄),
      div_pos_of_neg_of_neg hB hf.2, fun s hs => ?_⟩
  · rw [geoPath, sub_zero, one_smul, zero_smul, add_zero, rayNormalize_raySphere]
  · rw [geoPath, sub_self, one_smul, zero_smul, zero_add, rayNormalize_raySphere]
  · show Causal.Flat.IsFutureTimelike (geoPath x₁ x₀ s : 𝕄)
    rw [hcoe, HS.isFutureTimelike_smul_iff (hpos s)]
    have h1s : 0 < 1 - s := by linarith [hs.2]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have := mul_pos h1s hf.1
      have := mul_nonneg hs.1 h₀.2.le
      linarith
    · rw [hQ]
      have := mul_neg_of_pos_of_neg h1s hf.2
      have := mul_nonneg hs.1 (neg_nonneg.2 hB.le)
      exact mul_neg_of_pos_of_neg h1s (by linarith)
  · show 0 < 𝐐 (geoPath x₁ x₀ s : 𝕄)
    rw [hcoe, HS.minkQ_smul_pos_iff (hpos s), hQ]
    have h1 : 0 < s - 1 := by linarith [hs.1]
    have h2 : (s - 1) * -𝐐 (x₁ : 𝕄) < -𝐁 (x₁ : 𝕄) x₀ := by
      have : s - 1 < -𝐁 (x₁ : 𝕄) x₀ / -𝐐 (x₁ : 𝕄) := by
        rw [neg_div_neg_eq]; linarith [hs.2]
      exact (lt_div_iff₀ (neg_pos.2 hf.2)).1 this
    have h3 : 0 < (s - 1) * -𝐁 (x₁ : 𝕄) x₀ := mul_pos h1 (neg_pos.2 hB)
    exact mul_pos_of_neg_of_neg (by linarith) (by nlinarith)

/-- **The remark on the deformation, for every arc** (l.1493–1501). The member exists at every `x ∈ ℍ²₊`; for
every `x₁ ∈ ℍ²₊` and every `x_∞ ∈ ∂ℍ²₊` off the arc there is a path from `x₁`, in `ℍ²₊` until it
reaches `x_∞` at `s = 1`, then in `dS²`, with a member at each point, along which the gluing map
is continuous: elliptic of positive mass for `s < 1`, light-like and positive at `s = 1`,
space-like and positive after. -/
theorem cheminsing_every_arc {s₁ s₂ : ℝ} (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 2 * π) :
    (∀ x ∈ HS.piece 2 .hypPlus, IsArcMember s₁ s₂ x) ∧
    ∀ x₁ ∈ HS.piece 2 .hypPlus, ∀ x₀ ∈ HS.piece 2 .bdPlus, x₀ ∉ arcOf s₁ s₂ →
      ∃ (c : ℝ → HS 2) (ε : ℝ), 0 < ε ∧ Continuous c ∧ c 0 = x₁ ∧ c 1 = x₀ ∧
        (∀ s ∈ Ico (0 : ℝ) 1, c s ∈ HS.piece 2 .hypPlus) ∧
        (∀ s ∈ Ioo 1 (1 + ε), c s ∈ HS.piece 2 .deSitter) ∧
        (∀ s ∈ Ico 0 (1 + ε), IsArcMember s₁ s₂ (c s)) ∧
        ∀ v : 𝕄, ContinuousOn (fun s => wedgeLin (c s : 𝕄) (qPt s₁) (qPt s₂) v)
          (Ico 0 (1 + ε)) := by
  obtain ⟨hU, hH, hB, hM, hP⟩ := cheminsing_every_path h12 h21
  refine ⟨fun x hx => hM x (hH hx), fun x₁ hx₁ x₀ hx₀ hn => ?_⟩
  obtain ⟨hc, h0, h1, hlt, ε, hε, hgt⟩ := geoPath_spec hx₁ hx₀
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hc) 1
    (show geoPath x₁ x₀ 1 ∈ _ by rw [h1]; exact hB ⟨hx₀, hn⟩)
  have hsee : ∀ s ∈ Ico 0 (1 + min ε δ), geoPath x₁ x₀ s ∈ seesArc s₁ s₂ := fun s hs => by
    rcases lt_or_ge s 1 with h | h
    · exact hH (hlt s ⟨hs.1, h⟩)
    · exact hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.2, min_le_right ε δ])
  exact ⟨geoPath x₁ x₀, min ε δ, lt_min hε hδ, hc, h0, h1, hlt,
    fun s hs => hgt s ⟨hs.1, by linarith [hs.2, min_le_left ε δ]⟩, fun s hs => hM _ (hsee s hs),
    hP _ _ hc.continuousOn hsee⟩

end Arc

/-! ## 4. Instances: all the hypotheses at once -/

/-- **A tachyon and a geodesic that meets it**: at every `p ∈ dS²`, a surgery as printed (a wedge of
future directions, its faces glued by `h`), its link positive and attracting, and a time-like
geodesic `ℓ` and a light ray that hit `P₁` at `s = 0`, their images leaving from `P₂`. -/
theorem exists_tachyon_geodesics {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (θ : TpHS p ≃ₗ[ℝ] ℂ) (a b x₀ x₁ : ℝ) (h : GammaP p),
      a < b ∧ (∀ t ∈ Icc a b, linkCover p θ t ∈ dsFutureDirs p) ∧
      (∀ t ∈ Icc a b, h • linkCover p θ t ≠ linkCover p θ t) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link p) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))) (hL : IsCircle L),
        (GammaLinkCircle.mk p cs hcs hL).IsWedgeLink θ a b h ∧
        (GammaLinkCircle.mk p cs hcs hL).IsPositiveGlue) ∧
      IsAttracting p θ h x₀ a b x₁ ∧
      (∃ ℓ, IsTimelikeGeod ℓ ∧ ℓ 0 ∈ adsHalfPlane p (linkCover p θ a) ∧
        adsFix h⁻¹ (ℓ 0) ∈ adsHalfPlane p (linkCover p θ b)) ∧
      ∃ ℓ, IsLightRay ℓ ∧ ℓ 0 ∈ adsHalfPlane p (linkCover p θ a) ∧
        adsFix h⁻¹ (ℓ 0) ∈ adsHalfPlane p (linkCover p θ b) := by
  obtain ⟨θ, a, b, h, hab, hfut, hnf, L, _, cs, hcs, hL, hC, hP, -⟩ := exists_tachyon_link hp
  obtain ⟨-, x₀, x₁, -, hA, -⟩ := GammaLinkCircle.IsWedgeLink.attracting
    (C := GammaLinkCircle.mk p cs hcs hL) hC hp hab hnf hfut
  obtain ⟨y, hy⟩ := adsHalfPlane_nonempty (linkCover p θ a)
  have hy' : adsFix h⁻¹ y ∈ adsHalfPlane p (linkCover p θ b) := hA.2.2.2.2.1 ▸ ⟨y, hy, rfl⟩
  obtain ⟨ℓ, hℓ, e⟩ := exists_isTimelikeGeod hy.1
  obtain ⟨m, hm, e'⟩ := exists_isLightRay hy.1
  exact ⟨θ, a, b, x₀, x₁, h, hab, hfut, hnf, ⟨L, inferInstance, cs, hcs, hL, hC, hP⟩, hA,
    ⟨ℓ, hℓ, by rw [e]; exact hy, by rw [e]; exact hy'⟩,
    ⟨m, hm, by rw [e']; exact hy, by rw [e']; exact hy'⟩⟩

/-- **A photon and a light ray that meets it**: `p = (1, 1, 0) ∈ ∂ℍ²₊`, the wedge of the arc
`[(1, 0, 1), (1, −1, 0)]`. -/
theorem exists_photon_geodesics :
    ∃ (θ : TpHS (qPt 0) ≃ₗ[ℝ] ℂ) (a b x₀ : ℝ) (h : GammaP (qPt 0)), a < b ∧
      (∀ t ∈ Icc a b, h • linkCover (qPt 0) θ t ≠ linkCover (qPt 0) θ t) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (qPt 0)) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (qPt 0)) (Link (qPt 0)))) (hL : IsCircle L),
        (GammaLinkCircle.mk (qPt 0) cs hcs hL).IsWedgeLink θ a b h ∧
        (GammaLinkCircle.mk (qPt 0) cs hcs hL).IsPositiveGlue) ∧
      IsAttracting (qPt 0) θ h x₀ a b (x₀ + 1) ∧
      ∃ ℓ, IsLightRay ℓ ∧ ℓ 0 ∈ adsHalfPlane (qPt 0) (linkCover (qPt 0) θ a) ∧
        adsFix h⁻¹ (ℓ 0) ∈ adsHalfPlane (qPt 0) (linkCover (qPt 0) θ b) := by
  have hpi := Real.pi_pos
  have hsee : qPt 0 ∈ seesArc (π / 2) π := mem_seesArc_of_not_mem (qPt_mem 0) qPt_zero_not_mem_arcP
  have hnull : 𝐐 (qPt 0 : 𝕄) = 0 := bdPlus_null (qPt_mem 0)
  obtain ⟨hx, θ, a, b, -, hab, hba, hdir, ha, hb, L, _, cs, hcs, hL, hC, hP, -⟩ :=
    isArcMember (s₁ := π / 2) (s₂ := π) (by linarith) (by linarith) hsee
  have hγ := wedgeIsom_smul_dirOf (qPt_mem (π / 2)) (qPt_mem π) hx
  have hh1 : (wedgeIsom (qPt_mem (π / 2)) (qPt_mem π) hx)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one.1 h, one_smul, ← ha, ← hb] at hγ
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff _ θ).1 hγ
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have h1' : (0 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have hnf : ∀ t ∈ Icc a b, (wedgeIsom (qPt_mem (π / 2)) (qPt_mem π) hx)⁻¹ •
      linkCover (qPt 0) θ t ≠ linkCover (qPt 0) θ t := fun t ht => by
    obtain ⟨s, hs, e⟩ := (hdir _).1 ⟨t, ht, rfl⟩
    rw [e]
    exact smul_dirOf_ne hnull.ge (bdPlus_null (qPt_mem s)) (hsee s hs).ne hh1
  obtain ⟨-, x₀, hA⟩ := GammaLinkCircle.IsWedgeLink.attracting_of_null
    (C := GammaLinkCircle.mk (qPt 0) cs hcs hL) hC hnull hab hnf
  obtain ⟨y, hy⟩ := adsHalfPlane_nonempty (linkCover (qPt 0) θ a)
  obtain ⟨m, hm, e'⟩ := exists_isLightRay hy.1
  exact ⟨θ, a, b, x₀, _, hab, hnf, ⟨L, inferInstance, cs, hcs, hL, hC, hP⟩, hA, m, hm,
    by rw [e']; exact hy, by rw [e']; exact hA.2.2.2.2.1 ▸ ⟨y, hy, rfl⟩⟩

/-- **The deformation at explicit data**: the arc from `(1, 0, 1)` to `(1, −1, 0)`, from
`x₁ = (1, 0, 0) ∈ ℍ²₊` through `x_∞ = (1, 1, 0)`; and a point of `dS²` with both signs. -/
theorem bridges_instances :
    (∃ x₁ ∈ HS.piece 2 .hypPlus, qPt 0 ∈ HS.piece 2 .bdPlus ∧ qPt 0 ∉ arcOf (π / 2) π ∧
      ∃ (c : ℝ → HS 2) (ε : ℝ), 0 < ε ∧ Continuous c ∧ c 0 = x₁ ∧ c 1 = qPt 0 ∧
        ∀ s ∈ Ico 0 (1 + ε), IsArcMember (π / 2) π (c s)) ∧
    defPath (qPt 0) (1 / 2) ∈ HS.piece 2 .deSitter := by
  have hpi := Real.pi_pos
  have h₁ : HS.pole 2 ∈ HS.piece 2 .hypPlus := HS.pole_mem_hypPlus
  refine ⟨⟨_, h₁, qPt_mem 0, qPt_zero_not_mem_arcP, ?_⟩, cuttachyon2_instance.1⟩
  obtain ⟨c, ε, h1, h2, h3, h4, -, -, h5, -⟩ :=
    (cheminsing_every_arc (s₁ := π / 2) (s₂ := π) (by linarith) (by linarith)).2 _ h₁ _ (qPt_mem 0)
      qPt_zero_not_mem_arcP
  exact ⟨c, ε, h1, h2, h3, h4, h5⟩

end GX
