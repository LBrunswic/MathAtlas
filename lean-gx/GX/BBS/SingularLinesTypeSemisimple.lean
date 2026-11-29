import GX.BBS.VertexGermRigidity
import GX.BBS.LinkTypeMoved

/-!
# Off light-like lines, two links of one singular-line point have the same type up to the antipode

Target `T-bbs-singular-lines-type-semisimple` (`roadmap/roadmap.toml`; research, paper `bbs`, no
ledger label; DEC-213 (widened), DEC-214 (every `κ`), DEC-252 (b), DEC-253 (b), DEC-254 (the
antipodal class of record), DEC-261 (b) (« semisimple » read as `Q(p′) ≠ 0 ∨ ρ′ = 1`)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.983–986 and l.993–994 (prose after `bbsdef:singline`,
no label of its own). Imports the strict `GX.BBS.VertexGermRigidity` and `GX.BBS.LinkTypeMoved`
only. No label is marked (there is none).

> Therefore, we can define the type of the singular line: it is the type of the
> $(\Gamma_p, \ell(p))$-circle describing the singularity type of each of its elements. (l.983–984)
>
> […] the singular set is an union of singular lines, along which the singularity-type is
> constant (however see Remark~\ref{rk:p-p}). (l.993–994)

## Main declarations

* `GX.GammaLinkCircle.DevData.circle_reading_of_vertex` — **the descent to a circle reading**: a
  developed reading `D′ ∘ Ψ = diag(1, B) ∘ D` on `ℝ × ]0, π[ × ]0, δ[` with `B p = p′`, deck
  degree `m` and injective on the points, has its first coordinate a function `ψ_c` of `s` alone
  (`(Ψ x).1 = ψ_c x.1`), and `ψ_c` is a reading of the circles in the sense of
  `GX.GammaLinkCircle.DevData.descent_of_reading`: continuous, `ψ_c (s + 1) = ψ_c s + m`,
  `d′ ∘ ψ_c = [B] ∘ d`, `E s ↦ E′ (ψ_c s)` injective. `t′ = t` and `r′ = r` are not claimed.
* `GX.GammaLinkCircle.DevData.isIsoMoved_or_antipode_of_vertex` — a vertex germ isomorphism
  `e(𝔢(L)) → e(𝔢(L′))` with `Q(p′) ≠ 0 ∨ ρ′ = 1` gives `L ≅ L′` or `L ≅ L′⁻` through a move
  (`IsIsoMoved`), according as `B p = p′` or `B p = −p′`; hence
  `…linkType_eq_or_antipode_of_vertex`.
* `GX.SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode_of_semisimple` — two
  links `𝔢(L)`, `𝔢(L′)` of one singular-line point, `L′` not light-like or of trivial holonomy:
  `type(L′) ∈ {type(L), type(L)⁻}`; `…antiClass_eq_of_semisimple` (the class of record, DEC-254),
  `…linkType_toLine_eq_of_semisimple`.
* `GX.SingularChartStructure.HasSemisimpleLink` — `x` has one link with `Q(p) ≠ 0 ∨ ρ = 1`; the
  hypothesis passes to every link of `x` (`…IsSingLinePointVia.semisimple_of_hasSemisimpleLink`),
  so the class and the line type are unique at such a point (`HasLineClass.unique_of_semisimple`,
  `HasLineType.unique_of_semisimple`) and **constant along a singular line with such a link at
  each point**: `IsSingularLine.hasLineClass_of_semisimple`, `…hasLineType_of_semisimple`.
* Instance `GX.exists_singLine_semisimple_antipode`: the elliptic `L` of
  `GX.exists_singLine_two_linkTypes`, its links `𝔢(L)`, `𝔢(L⁻)` at a point of the singular line of
  `e(𝔢(L))` meet the hypothesis, and the theorem's « or » is decided in its antipode branch.

  Helpers: `GX.GammaLinkCircle.DevData.vec_of_kDev_eq`, `…d_of_kDev_eq` (`d′(s′) = [B] d(s)` from
  `D′ ∘ Ψ = diag(1, B) ∘ D`), `…kDev_antipode_flip`, `…isIsoMoved_of_vertex_reading`,
  `GX.eq_zero_of_smul_add_smul`, `GX.apply_eq_norm_smul`, `GX.tpMk_add_vec`, `GX.tpMk_smul_vec`,
  `GX.tpMk_zero_vec`. **0 `sorry`**, standard axioms only.

## Hypothesis checklist

| target (title, `roadmap/roadmap.toml`) | here |
|---|---|
| two links `𝔢(L)`, `𝔢(L′)` of one singular-line point | ✓ `IsSingLinePointVia x Δ`, `IsSingLinePointVia x Δ′` |
| `L′` not light-like or of trivial holonomy | ✓ `Q(p′) ≠ 0 ∨ ρ′ = 1` on `L′` (DEC-261 (b)); on one link only for the line statements (`HasSemisimpleLink`), passed to every link |
| `type(L′) ∈ {type(L), type(L)⁻}` | ✓ `linkType_eq_or_antipode_of_semisimple` |
| the descent to a circle reading `(B, s ↦ s′, m)` | ✓ `circle_reading_of_vertex`, then `isIsoMoved_of_reading` and `IsIsoMoved.linkType_eq` |
| the antipodal class constant along every such line | ✓ `IsSingularLine.hasLineClass_of_semisimple` (and the line type) |
| the tagged `sorry` of `SingularLinesTypeOpen` closed under that hypothesis | ✓ `GXScaffold.BBS.SingularLinesTypeOpen`'s `linkType_eq_or_antipode` is split on `Q(p′) ≠ 0 ∨ ρ′ = 1`: proved in that case from `…linkType_eq_or_antipode_of_semisimple`; its tagged `sorry` (now `SORRY(T-bbs-vertex-germ-rigidity-all)`) remains for `Q(p′) = 0`, `ρ′ ≠ 1` only |

## SCOPE (disclosed)

* **(a)** Light-like lines with non-trivial (parabolic) holonomy (`Q(p′) = 0`, `ρ′ ≠ 1`) are not
  covered: `GX.GammaLinkCircle.DevData.vertex_germ_rigidity` is not available there
  (T-bbs-vertex-germ-rigidity-all / -lightlike). `GXScaffold.BBS.SingularLinesTypeOpen` imports
  this file and keeps its tagged `sorry` for that case only.
* **(b)** « The type » is read as in `SingularLinesTypeOpen`: the antipodal class (DEC-254) of
  record, `GX.LinkType.toLine` beside it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

section Reading

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

theorem _root_.GX.tpMk_add_vec (p : HS 2) (v w : 𝕄) : tpMk p (v + w) = tpMk p v + tpMk p w :=
  Submodule.Quotient.mk_add _

theorem _root_.GX.tpMk_smul_vec (p : HS 2) (c : ℝ) (w : 𝕄) : tpMk p (c • w) = c • tpMk p w :=
  Submodule.Quotient.mk_smul _ _ _

theorem _root_.GX.tpMk_zero_vec (p : HS 2) : tpMk p (0 : 𝕄) = 0 := Submodule.Quotient.mk_zero _

/-- `a p + b w = 0` with `[w] ≠ 0` in `T_p HS²` forces `a = b = 0`. -/
theorem _root_.GX.eq_zero_of_smul_add_smul (p : HS 2) {w : 𝕄} (hw : tpMk p w ≠ 0) {a b : ℝ}
    (h : a • (p : 𝕄) + b • w = 0) : a = 0 ∧ b = 0 := by
  have h1 := congrArg (tpMk p) h
  rw [tpMk_add_vec, tpMk_smul_vec, tpMk_smul_vec, tpMk_self, smul_zero, zero_add,
    tpMk_zero_vec] at h1
  have hb : b = 0 := (smul_eq_zero.1 h1).resolve_right hw
  rw [hb, zero_smul, add_zero] at h
  exact ⟨(smul_eq_zero.1 h).resolve_right (raySphere_ne_zero p), hb⟩

/-- The vectors of a reading: `D′(y) = diag(1, B) D(x)` is
`r′ (cos t′ p′ + sin t′ w′(s′)) = B (r (cos t p + sin t w(s)))`. -/
theorem vec_of_kDev_eq (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {B : Causal.Flat.lorentz 2}
    {x y : ℝ × ℝ × ℝ} (h : Δ'.kDev κ y = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x)) :
    y.2.2 • arcVec C'.pt (Δ'.vlift y.1) y.2.1 =
      (B : 𝕄 ≃ₗ[ℝ] 𝕄) (x.2.2 • arcVec C.pt (Δ.vlift x.1) x.2.1) := by
  have h' := congrArg kStraightInv h
  simp only [kDev] at h'
  rwa [← kStraight_lorentz κ B.2, kStraightInv_kStraight, kStraightInv_kStraight] at h'

/-- `B p = ‖B p‖ p′` when `B • p = p′`. -/
theorem _root_.GX.apply_eq_norm_smul {B : Causal.Flat.lorentz 2} {p p' : HS 2} (hB : B • p = p') :
    (B : 𝕄 ≃ₗ[ℝ] 𝕄) p = ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) p‖ • (p' : 𝕄) := by
  have hne : (B : 𝕄 ≃ₗ[ℝ] 𝕄) p ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p)
  rw [← hB, coe_hs_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), one_smul]

/-- **The developed directions of a reading**: if `D′(y) = diag(1, B) D(x)` with `B p = p′`
(regular points), then `d′(y.1) = [B] d(x.1)`. -/
theorem d_of_kDev_eq (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {B : Causal.Flat.lorentz 2}
    (hB : B • C.pt = C'.pt) {x y : ℝ × ℝ × ℝ} (hx : 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2)
    (hy : 0 < y.2.1 ∧ y.2.1 < Real.pi ∧ 0 < y.2.2)
    (h : Δ'.kDev κ y = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x)) :
    Δ'.d y.1 = linkMove B hB (Δ.d x.1) := by
  have hv := congrArg (tpMk C'.pt) (vec_of_kDev_eq κ Δ Δ' h)
  rw [tpMk_smul_vec, tpMk_arcVec, map_smul, arcVec, map_add, map_smul, map_smul,
    tpMk_smul_vec, tpMk_add_vec, tpMk_smul_vec, tpMk_smul_vec, tpMk_apply_eq_zero_of_smul_eq hB,
    smul_zero, zero_add, smul_smul, smul_smul] at hv
  have hw := Δ.tpMk_vlift_ne x.1
  have hBw : tpMk C'.pt ((B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift x.1)) ≠ 0 :=
    tpMk_apply_ne_zero (tpMk_apply_eq_zero_of_smul_eq hB) hw
  have hpos : 0 < y.2.2 * Real.sin y.2.1 := mul_pos hy.2.2 (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2.1)
  have hpos' : 0 < x.2.2 * Real.sin x.2.1 :=
    mul_pos hx.2.2 (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2.1)
  have he : tpMk C'.pt (Δ'.vlift y.1) = tpMk C'.pt
      (((y.2.2 * Real.sin y.2.1)⁻¹ * (x.2.2 * Real.sin x.2.1)) • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift x.1)) := by
    rw [tpMk_smul_vec, mul_smul, ← hv, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
  rw [← Δ'.dirOf_vlift, ← Δ.dirOf_vlift, linkMove_dirOf B hB hw, dirOf_congr _ he,
    dirOf_smul_of_pos _ hBw (mul_pos (inv_pos.2 hpos) hpos')]

/-- **The descent of a developed vertex reading to a circle reading.** -/
theorem circle_reading_of_vertex (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {δ : ℝ} (hδ : 0 < δ)
    {B : Causal.Flat.lorentz 2} (hB : B • C.pt = C'.pt) {m : ℤ} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) ∧
      Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2))
    (hinj : ∀ x ∈ vRegion δ, ∀ y ∈ vRegion δ, Δ'.E (Ψ x).1 = Δ'.E (Ψ y).1 →
      (Ψ x).2 = (Ψ y).2 → Δ.E x.1 = Δ.E y.1) :
    ∃ ψc : ℝ → ℝ, Continuous ψc ∧ (∀ s, ψc (s + 1) = ψc s + m) ∧
      (∀ s, Δ'.d (ψc s) = linkMove B hB (Δ.d s)) ∧
      (∀ s₁ s₂, Δ'.E (ψc s₁) = Δ'.E (ψc s₂) → Δ.E s₁ = Δ.E s₂) ∧
      ∀ x ∈ vRegion δ, (Ψ x).1 = ψc x.1 := by
  have hreg : ∀ x ∈ vRegion δ, 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2 := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1⟩
  -- 1. the directions
  have hdir : ∀ x ∈ vRegion δ, Δ'.d (Ψ x).1 = linkMove B hB (Δ.d x.1) := fun x hx =>
    d_of_kDev_eq κ Δ Δ' hB (hreg x hx) (hΨ x hx).1 (hΨ x hx).2.1
  -- 2. `(Ψ x).1` depends on `x.1` only
  set X : Set (ℝ × ℝ) := Ioo 0 Real.pi ×ˢ Ioo 0 δ
  have hmemX : ∀ s, ∀ q : X, ((s, q.1.1, q.1.2) : ℝ × ℝ × ℝ) ∈ vRegion δ := fun s q =>
    ⟨q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2⟩
  have hq₀ : ((Real.pi / 2, δ / 2) : ℝ × ℝ) ∈ X :=
    ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ⟨by positivity, by linarith⟩⟩
  have hconst : ∀ x ∈ vRegion δ, (Ψ x).1 = (Ψ (x.1, Real.pi / 2, δ / 2)).1 := by
    intro x hx
    set s := x.1
    set f : X → ℝ := fun q => (Ψ (s, q.1.1, q.1.2)).1
    have hfc : Continuous f := continuous_fst.comp (hΨc.comp_continuous
      (continuous_const.prodMk continuous_subtype_val) (hmemX s))
    have hfd : ∀ q, Δ'.d (f q) = linkMove B hB (Δ.d s) := fun q => hdir _ (hmemX s q)
    have hlc : IsLocallyConstant f := by
      refine (IsLocallyConstant.iff_eventually_eq f).2 fun q₀ => ?_
      obtain ⟨e, hxe, hde⟩ := Δ'.isLocalHomeomorph_d (f q₀)
      filter_upwards [hfc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with q hq
      apply e.injOn hq hxe
      rw [← hde]
      exact (hfd q).trans (hfd q₀).symm
    haveI : PreconnectedSpace X :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo.prod isPreconnected_Ioo)
    have hx' : ((x.2.1, x.2.2) : ℝ × ℝ) ∈ X := ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
    exact hlc.apply_eq_of_preconnectedSpace ⟨_, hx'⟩ ⟨_, hq₀⟩
  set ψc : ℝ → ℝ := fun s => (Ψ (s, Real.pi / 2, δ / 2)).1 with hψc_def
  have hmem₀ : ∀ s, ((s, Real.pi / 2, δ / 2) : ℝ × ℝ × ℝ) ∈ vRegion δ := fun s =>
    hmemX s ⟨_, hq₀⟩
  -- 3. the polar coordinates over `{s} × ]0, π[ × ]0, δ[` reach `(π/2, ρ)`, `ρ` small
  have hcoord : ∀ s, ∃ t₀, 0 < t₀ ∧ t₀ < Real.pi ∧ ∃ b > 0, ∀ r, 0 < r → r < δ →
      (Ψ (s, t₀, r)).2 = (Real.pi / 2, r * b) := by
    intro s
    set x₀ : ℝ × ℝ × ℝ := (s, Real.pi / 2, δ / 2)
    set w' := Δ'.vlift (ψc s)
    set u := Δ.vlift s
    have hw' : tpMk C'.pt w' ≠ 0 := Δ'.tpMk_vlift_ne _
    obtain ⟨hpos₀, hdev₀, -⟩ := hΨ x₀ (hmem₀ s)
    have hv₀ := congrArg (tpMk C'.pt) (vec_of_kDev_eq κ Δ Δ' hdev₀)
    rw [tpMk_smul_vec, tpMk_arcVec, map_smul, arcVec, map_add, map_smul, map_smul,
      tpMk_smul_vec, tpMk_add_vec, tpMk_smul_vec, tpMk_smul_vec, tpMk_apply_eq_zero_of_smul_eq hB,
      smul_zero, zero_add, smul_smul, smul_smul] at hv₀
    have hA : 0 < (Ψ x₀).2.2 * Real.sin (Ψ x₀).2.1 :=
      mul_pos hpos₀.2.2 (Real.sin_pos_of_pos_of_lt_pi hpos₀.1 hpos₀.2.1)
    have hA' : 0 < x₀.2.2 * Real.sin x₀.2.1 := by
      show 0 < δ / 2 * Real.sin (Real.pi / 2)
      rw [Real.sin_pi_div_two, mul_one]; positivity
    set μ := (x₀.2.2 * Real.sin x₀.2.1)⁻¹ * ((Ψ x₀).2.2 * Real.sin (Ψ x₀).2.1)
    have hμ : 0 < μ := mul_pos (inv_pos.2 hA') hA
    have hBu : tpMk C'.pt ((B : 𝕄 ≃ₗ[ℝ] 𝕄) u) = tpMk C'.pt (μ • w') := by
      rw [tpMk_smul_vec, mul_smul, hv₀, smul_smul, inv_mul_cancel₀ hA'.ne', one_smul]
    obtain ⟨ν, hν⟩ := (tpMk_eq_tpMk_iff C'.pt).1 hBu
    set c := ‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt‖
    have hc : 0 < c := norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero _))
    have hBp := apply_eq_norm_smul hB
    set g : ℝ → ℝ := fun t => c * Real.cos t + ν * Real.sin t
    have hgc : Continuous g := by fun_prop
    obtain ⟨t₀, ht₀, hg₀⟩ := intermediate_value_Icc' Real.pi_pos.le hgc.continuousOn
      (show (0 : ℝ) ∈ Icc (g Real.pi) (g 0) by
        simp only [g, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
        constructor <;> linarith)
    have ht0 : t₀ ≠ 0 := by
      rintro rfl; simp [g] at hg₀; linarith
    have htπ : t₀ ≠ Real.pi := by
      rintro rfl; simp [g] at hg₀; linarith
    have ht₀' : 0 < t₀ ∧ t₀ < Real.pi := ⟨lt_of_le_of_ne ht₀.1 (Ne.symm ht0),
      lt_of_le_of_ne ht₀.2 htπ⟩
    have hsin : 0 < Real.sin t₀ := Real.sin_pos_of_pos_of_lt_pi ht₀'.1 ht₀'.2
    refine ⟨t₀, ht₀'.1, ht₀'.2, μ * Real.sin t₀, mul_pos hμ hsin, fun r hr hrδ => ?_⟩
    set x : ℝ × ℝ × ℝ := (s, t₀, r)
    have hx : x ∈ vRegion δ := ⟨ht₀'.1, ht₀'.2, hr, hrδ⟩
    obtain ⟨hpos, hdev, -⟩ := hΨ x hx
    have hv := vec_of_kDev_eq κ Δ Δ' hdev
    have h1 : (Ψ x).1 = ψc s := hconst x hx
    rw [h1] at hv
    change (Ψ x).2.2 • arcVec C'.pt w' (Ψ x).2.1 =
      (B : 𝕄 ≃ₗ[ℝ] 𝕄) (r • arcVec C.pt u t₀) at hv
    have hkey : ((Ψ x).2.2 * Real.cos (Ψ x).2.1 - r * g t₀) • (C'.pt : 𝕄) +
        ((Ψ x).2.2 * Real.sin (Ψ x).2.1 - r * (μ * Real.sin t₀)) • w' = 0 := by
      rw [arcVec, arcVec, map_smul, map_add, map_smul, map_smul, hBp, hν] at hv
      refine Eq.trans ?_ (sub_eq_zero.2 hv)
      simp only [g]
      module
    obtain ⟨e1, e2⟩ := eq_zero_of_smul_add_smul C'.pt hw' hkey
    rw [hg₀, mul_zero, sub_zero] at e1
    have hcos : Real.cos (Ψ x).2.1 = 0 :=
      (mul_eq_zero.1 e1).resolve_left hpos.2.2.ne'
    have ht' : (Ψ x).2.1 = Real.pi / 2 := Real.injOn_cos ⟨hpos.1.le, hpos.2.1.le⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos.trans Real.cos_pi_div_two.symm)
    rw [ht', Real.sin_pi_div_two, mul_one, sub_eq_zero] at e2
    exact Prod.ext ht' e2
  refine ⟨ψc, ?_, fun s => ?_, fun s => hdir _ (hmem₀ s), ?_, fun x hx => hconst x hx⟩
  · exact continuous_fst.comp (hΨc.comp_continuous
      (continuous_id.prodMk continuous_const) hmem₀)
  · exact congrArg Prod.fst (hΨ _ (hmem₀ s)).2.2
  · intro s₁ s₂ he
    obtain ⟨t₁, ht₁, ht₁', b₁, hb₁, hc₁⟩ := hcoord s₁
    obtain ⟨t₂, ht₂, ht₂', b₂, hb₂, hc₂⟩ := hcoord s₂
    set ρ := δ * min b₁ b₂ / 2
    have hρ : 0 < ρ := by positivity
    have hr : ∀ b, 0 < b → min b₁ b₂ ≤ b → 0 < ρ / b ∧ ρ / b < δ := fun b hb hmin =>
      ⟨div_pos hρ hb, by
        rw [div_lt_iff₀ hb]
        have : δ * min b₁ b₂ ≤ δ * b := mul_le_mul_of_nonneg_left hmin hδ.le
        simp only [ρ]; nlinarith⟩
    obtain ⟨hr₁, hr₁'⟩ := hr b₁ hb₁ (min_le_left _ _)
    obtain ⟨hr₂, hr₂'⟩ := hr b₂ hb₂ (min_le_right _ _)
    have hx₁ : ((s₁, t₁, ρ / b₁) : ℝ × ℝ × ℝ) ∈ vRegion δ := ⟨ht₁, ht₁', hr₁, hr₁'⟩
    have hx₂ : ((s₂, t₂, ρ / b₂) : ℝ × ℝ × ℝ) ∈ vRegion δ := ⟨ht₂, ht₂', hr₂, hr₂'⟩
    refine hinj _ hx₁ _ hx₂ ?_ ?_
    · rw [hconst _ hx₁, hconst _ hx₂]; exact he
    · rw [hc₁ _ hr₁ hr₁', hc₂ _ hr₂ hr₂', div_mul_cancel₀ _ hb₁.ne',
        div_mul_cancel₀ _ hb₂.ne']

/-- **A developed vertex reading with `B p = p′` gives `L ≅ L′` through a move.** -/
theorem isIsoMoved_of_vertex_reading (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {δ : ℝ}
    (hδ : 0 < δ) {B : Causal.Flat.lorentz 2} (hB : B • C.pt = C'.pt) {m : ℤ}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) ∧
      Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2))
    (hinj : ∀ x ∈ vRegion δ, ∀ y ∈ vRegion δ, Δ'.E (Ψ x).1 = Δ'.E (Ψ y).1 →
      (Ψ x).2 = (Ψ y).2 → Δ.E x.1 = Δ.E y.1) :
    C.IsIsoMoved C' := by
  obtain ⟨ψc, hc, hm, hd, hi, -⟩ := circle_reading_of_vertex κ Δ Δ' hδ hB hΨc hΨ hinj
  exact Δ.isIsoMoved_of_reading Δ' ⟨B, hB, ψc, m, hc, hm, hd, hi⟩

/-- The development of `L⁻` over the flip `(s, t, r) ↦ (s, π − t, r)` is that of `L`. -/
theorem kDev_antipode_flip (Δ : C.DevData) (κ : ℝ) (x : ℝ × ℝ × ℝ) :
    Δ.antipode.kDev κ (x.1, Real.pi - x.2.1, x.2.2) = Δ.kDev κ x := by
  show kStraight κ (x.2.2 • arcVec (-C.pt) (Δ.vlift x.1) (Real.pi - x.2.1)) =
    kStraight κ (x.2.2 • arcVec C.pt (Δ.vlift x.1) x.2.1)
  rw [arcVec, arcVec, Real.cos_pi_sub, Real.sin_pi_sub, coe_neg_hs, neg_smul, smul_neg, neg_neg]

/-- **A vertex germ isomorphism off light-like lines gives `L ≅ L′` or `L ≅ L′⁻` through a
move.** -/
theorem isIsoMoved_or_antipode_of_vertex (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    C.IsIsoMoved C' ∨ C.IsIsoMoved C'.antipode := by
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, -, -, hax, -⟩ :=
    vertex_germ_rigidity κ Δ Δ' hx₀ hO hO' hψ hp'
  have hreg : ∀ x ∈ vRegion δ, 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2 := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hinj : ∀ x ∈ vRegion δ, ∀ y ∈ vRegion δ, Δ'.E (Ψ x).1 = Δ'.E (Ψ y).1 →
      (Ψ x).2 = (Ψ y).2 → Δ.E x.1 = Δ.E y.1 := by
    intro x hx y hy h1 h2
    have hk : Δ'.kPt (Ψ x) = Δ'.kPt (Ψ y) := by
      simp only [kPt]; rw [h1, h2]
    have hψe : ψ (Δ.kPt x) = ψ (Δ.kPt y) := by
      rw [(hΨ x hx).2.2.1, (hΨ y hy).2.2.1, hk]
    exact (Δ.kPt_inj (hreg x hx) (hreg y hy) (ψ.injOn (hΨ x hx).1 (hΨ y hy).1 hψe)).1
  rcases hax with hB | hB
  · exact Or.inl (isIsoMoved_of_vertex_reading κ Δ Δ' hδ hB hΨc
      (fun x hx => ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.2.1, (hΨ x hx).2.2.2.2⟩) hinj)
  · -- `B p = −p′ = p′⁻`: read `Ψ` through the flip `t′ ↦ π − t′`
    set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ((Ψ x).1, Real.pi - (Ψ x).2.1, (Ψ x).2.2)
    have hΦc : ContinuousOn Φ (vRegion δ) :=
      (continuous_fst.comp_continuousOn hΨc).prodMk
        (((continuous_const.sub continuous_fst).comp_continuousOn
          (continuous_snd.comp_continuousOn hΨc)).prodMk
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hΨc)))
    refine Or.inr (isIsoMoved_of_vertex_reading κ Δ Δ'.antipode hδ (B := B) (m := m) hB hΦc
      (fun x hx => ⟨⟨?_, ?_, (hΨ x hx).2.1.2.2⟩, ?_, ?_⟩) ?_)
    · linarith [(hΨ x hx).2.1.2.1]
    · linarith [(hΨ x hx).2.1.1]
    · show Δ'.antipode.kDev κ ((Ψ x).1, Real.pi - (Ψ x).2.1, (Ψ x).2.2) = _
      rw [kDev_antipode_flip]; exact (hΨ x hx).2.2.2.1
    · show ((Ψ (x.1 + 1, x.2)).1, Real.pi - (Ψ (x.1 + 1, x.2)).2.1, (Ψ (x.1 + 1, x.2)).2.2) = _
      rw [(hΨ x hx).2.2.2.2]
    · intro x hx y hy h1 h2
      refine hinj x hx y hy h1 (Prod.ext ?_ (congrArg (fun q => q.2) h2))
      have := congrArg (fun q => q.1) h2
      simp only [Φ] at this
      linarith

/-- **The type up to the antipode, from a vertex germ isomorphism off light-like lines.** -/
theorem linkType_eq_or_antipode_of_vertex (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode := by
  rcases isIsoMoved_or_antipode_of_vertex κ Δ Δ' hx₀ hO hO' hψ hp' with h | h
  · exact Or.inl h.linkType_eq
  · right
    have e := h.linkType_eq
    rw [C'.linkType_antipode] at e
    rw [← e, LinkType.antipode_antipode]

end GammaLinkCircle.DevData

end Reading

/-! ## Two links of one singular-line point -/

section Links

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **l.983–984 off light-like lines: two links of one singular-line point, `L′` not light-like
or of trivial holonomy, have `type(L′) ∈ {type(L), type(L)⁻}`.** -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode_of_semisimple
    {Δ : C.DevData} {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ)
    (h' : A.IsSingLinePointVia x Δ')
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode := by
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h'
  exact GammaLinkCircle.DevData.linkType_eq_or_antipode_of_vertex κ Δ Δ' hx₀ hO hO' hψ hp'

/-- The class of record (DEC-254) of two such links is the same. -/
theorem SingularChartStructure.IsSingLinePointVia.antiClass_eq_of_semisimple
    {Δ : C.DevData} {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ)
    (h' : A.IsSingLinePointVia x Δ')
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    C'.linkType.antiClass = C.linkType.antiClass :=
  LinkType.antiClass_eq_iff.2 (h.linkType_eq_or_antipode_of_semisimple h' hp')

/-- The line type of two such links is the same. -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_toLine_eq_of_semisimple
    {Δ : C.DevData} {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ)
    (h' : A.IsSingLinePointVia x Δ')
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    C'.linkType.toLine = C.linkType.toLine :=
  LinkType.toLine_eq_of_antiClass_eq (h.antiClass_eq_of_semisimple h' hp')

/-- **`x` has a semisimple link**: some link `𝔢(L)` of `x` has `Q(p) ≠ 0` or trivial holonomy
(DEC-261 (b)). -/
def SingularChartStructure.HasSemisimpleLink (A : SingularKStructure κ M) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ (Causal.Flat.minkQ (C.pt : 𝕄) ≠ 0 ∨ Δ.hol = 1)

/-- **The hypothesis passes to every link of the point.** -/
theorem SingularChartStructure.IsSingLinePointVia.semisimple_of_hasSemisimpleLink
    {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) (hs : A.HasSemisimpleLink x) :
    Causal.Flat.minkQ (C.pt : 𝕄) ≠ 0 ∨ Δ.hol = 1 := by
  obtain ⟨L₀, _, C₀, Δ₀, h₀, hp₀⟩ := hs
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h₀
  obtain ⟨-, -, B, -, -, -, -, -, -, hiff, hax, -⟩ :=
    GammaLinkCircle.DevData.vertex_germ_rigidity κ Δ Δ₀ hx₀ hO hO' hψ hp₀
  rcases hp₀ with hQ | h1
  · left
    intro hQ0
    apply hQ
    have e : Causal.Flat.minkQ ((B • C.pt : HS 2) : 𝕄) = 0 := by
      rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2, hQ0, mul_zero]
    rcases hax with hB | hB <;> rw [hB] at e
    · exact e
    · rwa [coe_neg_hs, Causal.Flat.minkQ_neg] at e
  · exact Or.inr (hiff.2 h1)

theorem SingularChartStructure.HasLineClass.unique_of_semisimple {c c' : Set LinkType}
    (hs : A.HasSemisimpleLink x) (h : A.HasLineClass x c) (h' : A.HasLineClass x c') : c = c' := by
  obtain ⟨L, _, C, Δ, hv, rfl⟩ := h
  obtain ⟨L', _, C', Δ', hv', rfl⟩ := h'
  exact (hv.antiClass_eq_of_semisimple hv' (hv'.semisimple_of_hasSemisimpleLink hs)).symm

theorem SingularChartStructure.HasLineType.unique_of_semisimple {t t' : LineType}
    (hs : A.HasSemisimpleLink x) (h : A.HasLineType x t) (h' : A.HasLineType x t') : t = t' := by
  obtain ⟨L, _, C, Δ, hv, rfl⟩ := h
  obtain ⟨L', _, C', Δ', hv', rfl⟩ := h'
  exact (hv.linkType_toLine_eq_of_semisimple hv' (hv'.semisimple_of_hasSemisimpleLink hs)).symm

/-- **l.983–986, l.993–994 off light-like lines, for the class of record (DEC-254)**: along a
singular line with a semisimple link at each point, the class is constant. -/
theorem SingularChartStructure.IsSingularLine.hasLineClass_of_semisimple {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ) (hs : ∀ z ∈ ℓ, A.HasSemisimpleLink z) {y : M} (hx : x ∈ ℓ)
    (hy : y ∈ ℓ) {c : Set LinkType} (hc : A.HasLineClass x c) : A.HasLineClass y c :=
  hℓ.hasLineClass_of_unique (fun z hz _ _ h h' => h.unique_of_semisimple (hs z hz) h') hx hy hc

/-- **The line type is constant along a singular line with a semisimple link at each point.** -/
theorem SingularChartStructure.IsSingularLine.hasLineType_of_semisimple {ℓ : Set M}
    (hℓ : A.IsSingularLine ℓ) (hs : ∀ z ∈ ℓ, A.HasSemisimpleLink z) {y : M} (hx : x ∈ ℓ)
    (hy : y ∈ ℓ) {t : LineType} (ht : A.HasLineType x t) : A.HasLineType y t :=
  hℓ.hasLineType_of_unique (fun z hz _ _ h h' => h.unique_of_semisimple (hs z hz) h') hx hy ht

end Links

/-! ## Instance -/

/-- **Instance**: the elliptic `L` of `exists_singLine_two_linkTypes` (`Q(p) < 0`); at every point
of the singular line of `e(𝔢(L))` the links `𝔢(L)`, `𝔢(L⁻)` meet the hypothesis
(`HasSemisimpleLink`, and `Q(−p) ≠ 0` for `L⁻`), and the theorem's « or » is decided in its
antipode branch: `type(L⁻) = type(L)⁻ ≠ type(L)`. -/
theorem exists_singLine_semisimple_antipode (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (_ : Nonempty L), Causal.Flat.minkQ (C.antipode.pt : 𝕄) ≠ 0 ∧
      ∀ s, (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ ∧
        (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ.antipode ∧
        (Δ.liftedSusp.kSuspStructure κ).HasSemisimpleLink (singLine L s) ∧
        C.antipode.linkType = C.linkType.antipode ∧ C.antipode.linkType ≠ C.linkType := by
  obtain ⟨L, _, C, Δ, hne, hp, -, hall⟩ := exists_singLine_two_linkTypes κ
  have hQ : Causal.Flat.minkQ (C.antipode.pt : 𝕄) ≠ 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_hs, Causal.Flat.minkQ_neg]; exact hp.ne
  refine ⟨L, inferInstance, C, Δ, hne, hQ, fun s => ?_⟩
  obtain ⟨hv, hva, hne', -⟩ := hall s
  exact ⟨hv, hva, ⟨L, inferInstance, C, Δ, hv, Or.inl hp.ne⟩,
    (hv.linkType_eq_or_antipode_of_semisimple hva (Or.inl hQ)).resolve_left hne', hne'⟩

end GX
