import GX.BBS.HolonomyBridge
import GX.BBS.HSApexDegree

/-!
# BBS § 3.8: positivity of a singular point does not depend on its link (DEC-226 (c)): « some positive apex link » and « every apex link positive » agree, and the cone angle and the sign of a link are invariants of the apex

Target `T-bbs-positive-every` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`; standard axioms only. Imports the strict
`GX.BBS.HolonomyBridge` (positivity of record, DEC-250 (b)) and `GX.BBS.HSApexDegree` (the apex
reading), nothing else.

* **`bbsdef:hs_surface_interaction_singular_line`** (marked under DEC-226 (b), (c), DEC-232,
  DEC-250 (b); already marked by `GX.BBS.HolonomyBridge`, whose « some link » reading this file
  shows to be no reading) — `colI_v1.tex:1508` — the two readings of « positive » agree:
  `GX.SingularHSStructure.isPositiveGlue_iff` (`IsPositiveGlue ↔ IsPositiveGlueEvery ∧
  HasApexLinks`), `GX.SingularHSStructure.IsPositiveGlue.isPositiveGlueEvery`, pointwise
  `GX.SingularHSStructure.isPositiveGlueAt_iff`; the core, **two links at `p̄` of one point are
  positive together**, `GX.SingularHSStructure.IsApexLink.isPositiveGlue`. Through `𝔢(L)` (a
  singular line read through its suspension, as l.1117 reads causality): every link of an apex of
  `𝔢(L)` is positive iff `L` is, `GX.GammaLinkCircle.DevData.isPositiveGlue_iff_of_isApexLink`
  (the moves of `GX.GammaLinkCircle.DevData.degree_eq_of_isApexLink`), hence `𝔢(L)` positive in
  either reading iff `L` is, `…DevData.isPositiveGlue_iff`, `…DevData.isPositiveGlueEvery_iff`
  (HSPositive SCOPE (f) closed). The library forms beside them (`IsPositive`, `IsPositiveEvery`):
  `GX.SingularHSStructure.isPositive_iff`, `…IsApexLink.isPositive`,
  `GX.GammaLinkCircle.DevData.isPositive_iff_of_isApexLink`, `…isPositiveEvery_iff`.

> A HS-surface, an interaction or a singular line is *positive* if all space-like and light-like
> singularities of degree $\geq 2$ therein are positive, and if all time-like singularities have a
> cone angle less that $2\pi$. (l.1509–1511)
>
> We invite the reader to convince himself that the $\R\PP^1$-structure and the additional data
> of $i^\pm(L)$ determine the $(\Gamma_p, \ell(p))$-structure on the link, hence the HS-singular
> point up to HS-isomorphism. (l.850–853)

## Main declarations (all proved, 0 `sorry`)

* **The transfer** `GX.GammaLinkCircle.DevData.exists_transfer`: an HS-isomorphism of apex germs
  `𝔢(L) ⊇ U ∋ p̄ ↦ p̄′`, the lifted holonomies of `L′` fixed-point free (degree `≠ 0`, or `p′`
  time-like), gives a move `B`, `B p′ = p`, an oriented pair `(θ′, E′, D′, f′)` of `L′` with `D′`
  onto, and a pair `(E₁, D′ ∘ χ, f′ʲ)` of `L` through `θ′` moved by `B` (from
  `GX.GammaLinkCircle.DevData.apex_reading`). The exponent is positive
  (`GX.GammaLinkCircle.IsLiftedDev.one_le_of_zpow`); `gʲ x ≤ x ⇔ g x ≤ x` for `j ≥ 1`.
* **The sign is an invariant of the apex**: `GX.GammaLinkCircle.DevData.isPositiveGlue_of_isIso_north`
  (and `…isPositive_of_isIso_north`): space-like and light-like clauses through the transfer and
  `B` keeping `i⁺` (`GX.linkMove_mem_iPlus_iff`); the sign is read on one pair
  (`GX.GammaLinkCircle.IsLiftedDev.apply_le_of_iPlusL`, `…apply_le_of_forall`, any `g`, not only
  hyperbolic or parabolic).
* **The cone angle is an invariant of the apex** (time-like): `…DevData.coneAngle_eq_of_isIso_north`,
  `GX.SingularHSStructure.IsApexLink.coneAngle_eq`, `…IsApexLink.minkQ_lt_zero` (a time-like apex
  is time-like for every link), `…IsApexLink.isRegular_iff`, and through the flip
  `…DevData.coneAngle_eq_of_isApexLink`. Its ingredient: **at a time-like point, regular iff cone
  angle `2π`** (`GX.GammaLinkCircle.isRegular_iff_coneAngle_of_timelike`), from
  `GX.GammaLinkCircle.IsLiftedDev.isRegular_of_eq_delta_sq` (lifted holonomy `δ²` is regular, at
  every `p`: the `1`-fold cover of `ℓ(p)`).
* **The antipode keeps positivity**, both ways and both conventions:
  `GX.GammaLinkCircle.isPositiveGlue_antipode_iff`, `…isPositive_antipode_iff`,
  `GX.GammaLinkCircle.coneAngle_antipode`; the link at `−p̄` is a link at `p̄` of `L⁻`
  (`GX.GammaLinkCircle.DevData.isApexLink_south`, `GX.SingularHSStructure.isApexLink_antipode_of_south`).
* **Instances**: `GX.exists_isPositiveGlue_isPositiveGlueEvery` (`𝔢(L) ∖ {−p̄}`, both readings, a
  non-regular space-like link), `GX.exists_susp_isPositiveGlue_and_not` (the whole `𝔢(L)`, both
  readings, and one positive in neither), `GX.exists_coneAngle_eq_of_isApexLink_timelike`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « positive » (l.1509–1511) | ✓ of record `IsPositiveGlue` (DEC-232, DEC-250 (b)); library `IsPositive` beside it |
| « singularities therein », read at a link at `p̄` | ✓ some link ⇔ every link (DEC-226 (c) is no longer a choice); either apex (DEC-226 (b)) through `isApexLink_antipode_of_south` |
| « a singular line » | ✓ through `L`, equivalently through `𝔢(L)`, both apices |
| « cone angle less than `2π` » | ✓ an invariant of the apex (time-like), as is regularity |
| l.850–853, « up to HS-isomorphism » | ⚠ only what positivity needs: sign, cone angle, regularity (time-like) cross an HS-isomorphism of apex germs; the links themselves are not shown isomorphic (`GXScaffold.BBS.LinkDeterminesOpen`) |

## SCOPE (disclosed)

* **(a)** No hypothesis is added. The transfer needs the developing map onto `ℝP̃¹`; every clause
  of positivity that is not vacuous provides it (degree `k ≥ 2`, or `p′` time-like), and a regular
  `L′` is positive anyway. In degree `0` at a space-like or light-like `p′` every clause is vacuous.
* **(b)** That the apex of a degree-`0` space-like or light-like link stays in its piece of `HS²`
  under the move is not claimed (HSApexDegree SCOPE (a)); positivity does not need it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HolonomyBridge`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Tools: the angle of a power, the quadratic form under a move -/

namespace PositiveEvery

/-- `angle (fʲ) = j · angle f`. -/
theorem angle_zpow (f : GTilde) (j : ℤ) : GTilde.angle (f ^ j) = j * GTilde.angle f := by
  rw [GTilde.angle, GTilde.angle, SubgroupClass.coe_zpow, CircleDeg1Lift.translationNumber_zpow]
  ring

/-- A move rescales the quadratic form by a positive factor. -/
theorem minkQ_smul_eq (B : Causal.Flat.lorentz 2) (q : HS 2) :
    Causal.Flat.minkQ ((B • q : HS 2) : 𝕄) =
      (‖(B : 𝕄 ≃ₗ[ℝ] 𝕄) q‖⁻¹) ^ 2 * Causal.Flat.minkQ (q : 𝕄) := by
  rw [coe_hs_smul, Causal.Flat.minkQ_smul, Causal.Flat.lorentz.minkQ_apply B.2]

theorem minkQ_smul_lt_zero_iff (B : Causal.Flat.lorentz 2) (q : HS 2) :
    Causal.Flat.minkQ ((B • q : HS 2) : 𝕄) < 0 ↔ Causal.Flat.minkQ (q : 𝕄) < 0 := by
  rw [minkQ_smul_eq]
  have hc := pow_pos (moveFactor_pos B q) 2
  exact ⟨fun h => neg_of_mul_neg_right h hc.le, fun h => mul_neg_of_pos_of_neg hc h⟩

theorem minkQ_smul_eq_zero_iff (B : Causal.Flat.lorentz 2) (q : HS 2) :
    Causal.Flat.minkQ ((B • q : HS 2) : 𝕄) = 0 ↔ Causal.Flat.minkQ (q : 𝕄) = 0 := by
  rw [minkQ_smul_eq]
  have hc := pow_pos (moveFactor_pos B q) 2
  exact ⟨fun h => (mul_eq_zero.1 h).resolve_left hc.ne', fun h => by rw [h, mul_zero]⟩

/-- A conjugate of `δᵏ g` is `δᵏ (κ g κ⁻¹)`, and `κ g κ⁻¹` has a fixed point when `g` has. -/
theorem conj_decomp {f f' g κ : GTilde} {k : ℤ} (hg : ∃ x, g x = x)
    (hfg : f = GTilde.delta ^ k * g) (hf' : f' = κ * f * κ⁻¹) :
    (∃ x, (κ * g * κ⁻¹) x = x) ∧ f' = GTilde.delta ^ k * (κ * g * κ⁻¹) := by
  have hc : κ * GTilde.delta ^ k = GTilde.delta ^ k * κ :=
    (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center k)) κ
  obtain ⟨x, hx⟩ := hg
  refine ⟨⟨κ x, ?_⟩, ?_⟩
  · rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply, hx]
  · rw [hf', hfg, ← mul_assoc, hc, mul_assoc, mul_assoc, mul_assoc]

/-- `fʲ = δ^{kj} gʲ` for `f = δᵏ g`. -/
theorem zpow_decomp {f g : GTilde} {k : ℤ} (hfg : f = GTilde.delta ^ k * g) (j : ℤ) :
    f ^ j = GTilde.delta ^ (k * j) * g ^ j := by
  have hcomm : Commute (GTilde.delta ^ k) g :=
    ((Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center k)) g).symm
  rw [hfg, hcomm.mul_zpow, ← zpow_mul]

/-- `gʲ x ≤ x`, `j ≥ 1`, gives `g x ≤ x`. -/
theorem apply_le_of_zpow_apply_le {g : GTilde} {j : ℤ} (hj : 1 ≤ j) {x : ℝ}
    (h : (g ^ j) x ≤ x) : g x ≤ x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
  rw [zpow_natCast] at h
  exact (GTilde.apply_le_iff_pow_apply_le g (by omega) x).2 h

/-- `x ≤ gʲ x`, `j ≥ 1`, gives `x ≤ g x`. -/
theorem le_apply_of_le_zpow_apply {g : GTilde} {j : ℤ} (hj : 1 ≤ j) {x : ℝ}
    (h : x ≤ (g ^ j) x) : x ≤ g x := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ j by omega)
  rw [zpow_natCast] at h
  exact (GTilde.le_apply_iff_le_pow_apply g (by omega) x).2 h

end PositiveEvery

open PositiveEvery

/-! ## 2. Circles: regularity at time-like points, and the sign read on one pair -/

section Circle

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ θ₀ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E E₀ : ℝ → L} {D D₀ : ℝ → ℝ} {f f₀ : GTilde}

/-- **Lifted holonomy `δ²` is regular**: a `(Γ_p, ℓ(p))`-circle with a lifted developing pair of
lifted holonomy `δ²` is isomorphic to `ℓ(p)` (the `1`-fold cover of `GX.GammaLinkCircle.regular`,
`GX.GammaLinkCircle.IsLiftedDev.exists_kfold_cover`). -/
theorem GammaLinkCircle.IsLiftedDev.isRegular_of_eq_delta_sq
    (h : C.IsLiftedDev θ E D (GTilde.delta ^ 2)) : C.IsRegular := by
  obtain ⟨p, cs, hcs, hL⟩ := C
  obtain ⟨E₀, D₀, h₀, -⟩ := regular_not_isHyperbolic (p := p) θ
  have hlt : ∀ x, x < (GTilde.delta ^ 2) x := fun x => by
    rw [pow_two, GTilde.coe_mul_apply, GTilde.delta_apply, GTilde.delta_apply]; linarith
  obtain ⟨pr, E', -, -, hcov, hcard, hmor⟩ := GammaLinkCircle.IsLiftedDev.exists_kfold_cover
    (cs₁ := chartedSpaceSelf (Link p)) (hcs₁ := hasGroupoid_model_space _ _)
    (hL₁ := isCircle_link p) h h₀ hlt one_ne_zero (pow_one _).symm
  have hbij : Function.Bijective pr := by
    refine ⟨fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨hs, -⟩ := Nat.card_eq_one_iff_unique.1 (hcard (pr a))
      have := hs.elim (⟨a, rfl⟩ : pr ⁻¹' {pr a}) ⟨b, hab.symm⟩
      exact congrArg Subtype.val this
    · obtain ⟨-, ⟨⟨z, hz⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 (hcard y)
      exact ⟨z, hz⟩
  let φ : L ≃ₜ Link p := (Equiv.ofBijective pr hbij).toHomeomorphOfContinuousOpen
    hcov.continuous hcov.isLocalHomeomorph.isOpenMap
  exact ⟨φ, rfl, hmor⟩

/-- At a time-like point, a lifted holonomy of real angle `4π` is `δ²`. -/
theorem GammaLinkCircle.IsLiftedDev.eq_delta_sq_of_timelike (h : C.IsLiftedDev θ E D f)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hf : GTilde.angle f = 4 * π) :
    f = GTilde.delta ^ 2 := by
  rcases h.isElliptic_of_timelike hp with he | he
  · exfalso
    have hc : GTilde.angle (GTilde.delta ^ (-2 : ℤ) * f) = 0 := by
      rw [GTilde.angle_delta_zpow_mul, hf]; push_cast; ring
    have hτ : CircleDeg1Lift.translationNumber
        (((GTilde.delta ^ (-2 : ℤ) * f : GTilde) : CircleDeg1Liftˣ) : CircleDeg1Lift) =
          ((0 : ℤ) : ℝ) := by
      rw [GTilde.angle] at hc
      have := Real.pi_pos
      push_cast
      rcases mul_eq_zero.1 hc with h1 | h1
      · exact absurd h1 (by positivity)
      · exact h1
    obtain ⟨x, hx⟩ := (CircleDeg1Lift.translationNumber_eq_int_iff _ (GTilde.continuous _)).1 hτ
    have hfx : (GTilde.delta ^ (-2 : ℤ) * f) x = x := by
      have : ((GTilde.delta ^ (-2 : ℤ) * f : GTilde) : CircleDeg1Liftˣ) x = x + ((0 : ℤ) : ℝ) := hx
      rw [Int.cast_zero, add_zero] at this
      exact this
    have he' : GTilde.IsElliptic (GTilde.delta ^ (-2 : ℤ) * f) := by
      unfold GTilde.IsElliptic
      rw [GTilde.toPSL_eq_of_delta_mul (k := 2) (f := f) (g := GTilde.delta ^ (-2 : ℤ) * f)
        (by rw [← mul_assoc, ← zpow_add]; norm_num)]
      exact he
    exact he'.apply_ne x hfx
  · have hk : f ∈ GTilde.toPSL.ker := he
    rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
    obtain ⟨n, rfl⟩ := hk
    rw [GTilde.angle_delta_zpow] at hf
    have hn : (n : ℝ) = 2 := by nlinarith [Real.pi_pos]
    have hn' : n = 2 := by exact_mod_cast hn
    subst hn'
    rfl

/-- **At a time-like point, regular iff cone angle `2π`.** -/
theorem GammaLinkCircle.isRegular_iff_coneAngle_of_timelike
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : C.IsRegular ↔ C.coneAngle = 2 * π := by
  refine ⟨fun h => h.coneAngle_eq, fun hc => ?_⟩
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  rw [GammaLinkCircle.coneAngle_eq hθ h] at hc
  have hf := h.eq_delta_sq_of_timelike hp (by linarith)
  rw [hf] at h
  exact h.isRegular_of_eq_delta_sq

/-- At a time-like point every lifted holonomy is fixed-point free. -/
theorem GammaLinkCircle.IsLiftedDev.apply_ne_of_timelike (h : C.IsLiftedDev θ E D f)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (x : ℝ) : f x ≠ x := by
  rcases h.isElliptic_of_timelike hp with he | he
  · exact he.apply_ne x
  · intro hx
    have hk : f ∈ GTilde.toPSL.ker := he
    rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
    obtain ⟨n, rfl⟩ := hk
    have h0 := h.lt_apply 0
    rw [GTilde.delta_zpow_apply] at hx h0
    have hn : (n : ℝ) = 0 := by linarith
    rw [hn] at h0
    linarith

/-- **The space-like sign is read on one pair** (paper's convention: `g x ≤ x` on `I⁺`, any `g`). -/
theorem GammaLinkCircle.IsLiftedDev.apply_le_of_iPlusL (hθ₀ : IsOrientedTangent C.pt θ₀)
    (h₀ : C.IsLiftedDev θ₀ E₀ D₀ f₀) {k₀ : ℤ} {g₀ : GTilde} (hg₀ : ∃ x, g₀ x = x)
    (hfg₀ : f₀ = GTilde.delta ^ k₀ * g₀) (hle₀ : ∀ s, E₀ s ∈ C.iPlusL → g₀ (D₀ s) ≤ D₀ s)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} {g : GTilde}
    (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) :
    ∀ s, E s ∈ C.iPlusL → g (D s) ≤ D s := by
  obtain ⟨ψ, κ, hE, hD, hf⟩ := h₀.relate hθ₀ hθ h
  have hgg := GTilde.conj_factor hg₀ hg hfg₀ hfg hf
  intro s hs
  rw [hE] at hs
  have := (GTilde.strictMono κ).monotone (hle₀ (ψ s) hs)
  rw [hD, hgg, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply]
  exact this

/-- The space-like sign is read on one pair (library convention: `x ≤ g x` on `I⁺`). -/
theorem GammaLinkCircle.IsLiftedDev.le_apply_of_iPlusL (hθ₀ : IsOrientedTangent C.pt θ₀)
    (h₀ : C.IsLiftedDev θ₀ E₀ D₀ f₀) {k₀ : ℤ} {g₀ : GTilde} (hg₀ : ∃ x, g₀ x = x)
    (hfg₀ : f₀ = GTilde.delta ^ k₀ * g₀) (hle₀ : ∀ s, E₀ s ∈ C.iPlusL → D₀ s ≤ g₀ (D₀ s))
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} {g : GTilde}
    (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) :
    ∀ s, E s ∈ C.iPlusL → D s ≤ g (D s) := by
  obtain ⟨ψ, κ, hE, hD, hf⟩ := h₀.relate hθ₀ hθ h
  have hgg := GTilde.conj_factor hg₀ hg hfg₀ hfg hf
  intro s hs
  rw [hE] at hs
  have := (GTilde.strictMono κ).monotone (hle₀ (ψ s) hs)
  rw [hD, hgg, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply]
  exact this

/-- **The light-like sign is read on one pair** (paper's convention: `g x ≤ x`). -/
theorem GammaLinkCircle.IsLiftedDev.apply_le_of_forall (hθ₀ : IsOrientedTangent C.pt θ₀)
    (h₀ : C.IsLiftedDev θ₀ E₀ D₀ f₀) {k₀ : ℤ} {g₀ : GTilde} (hg₀ : ∃ x, g₀ x = x)
    (hfg₀ : f₀ = GTilde.delta ^ k₀ * g₀) (hle₀ : ∀ x, g₀ x ≤ x)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} {g : GTilde}
    (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) : ∀ x, g x ≤ x := by
  obtain ⟨-, κ, -, -, hf⟩ := h₀.relate hθ₀ hθ h
  rw [GTilde.conj_factor hg₀ hg hfg₀ hfg hf]
  exact GTilde.conj_apply_le_self hle₀ κ

/-- The light-like sign is read on one pair (library convention: `x ≤ g x`). -/
theorem GammaLinkCircle.IsLiftedDev.le_apply_of_forall (hθ₀ : IsOrientedTangent C.pt θ₀)
    (h₀ : C.IsLiftedDev θ₀ E₀ D₀ f₀) {k₀ : ℤ} {g₀ : GTilde} (hg₀ : ∃ x, g₀ x = x)
    (hfg₀ : f₀ = GTilde.delta ^ k₀ * g₀) (hle₀ : ∀ x, x ≤ g₀ x)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} {g : GTilde}
    (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) : ∀ x, x ≤ g x := by
  obtain ⟨-, κ, -, -, hf⟩ := h₀.relate hθ₀ hθ h
  rw [GTilde.conj_factor hg₀ hg hfg₀ hfg hf]
  exact GTilde.le_conj_apply hle₀ κ

/-- **The exponent of a transferred holonomy is positive**: a lifted developing pair with lifted
holonomy `fʲ`, `f = δᵏ g`, `k ≥ 1`, `g` with a fixed point, has `j ≥ 1`. -/
theorem GammaLinkCircle.IsLiftedDev.one_le_of_zpow {j : ℤ} (h : C.IsLiftedDev θ E D (f ^ j))
    {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) :
    1 ≤ j := by
  have hfj := zpow_decomp hfg j
  obtain ⟨x₀, hx₀⟩ := hg
  by_contra hlt
  push Not at hlt
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hneg | hzero
  · have hkj : k * j < 0 := mul_neg_of_pos_of_neg (by omega) hneg
    have hr := h.range_eq_univ hkj.ne ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩ hfj
    obtain ⟨s₀, hs₀⟩ : x₀ ∈ range D := hr ▸ trivial
    have h1 := h.lt_apply s₀
    rw [hfj, hs₀, GTilde.coe_mul_apply, GTilde.zpow_apply_of_fixed hx₀,
      GTilde.delta_zpow_apply] at h1
    have : ((k * j : ℤ) : ℝ) < 0 := by exact_mod_cast hkj
    linarith
  · subst hzero
    have h1 := h.lt_apply 0
    rw [zpow_zero, GTilde.one_apply] at h1
    exact lt_irrefl _ h1

end Circle

/-! ## 3. An HS-isomorphism of apex germs carries lifted developing pairs -/

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The transfer**: an HS-isomorphism `φ` of a neighbourhood of `p̄` in `𝔢(L)` with
`φ(p̄) = p̄′`, the lifted holonomies of `L′` being fixed-point free, gives a move `B` with
`B p′ = p`, an oriented lifted developing pair `(θ′, E′, D′, f′)` of `L′` with `D′` onto, and a
lifted developing pair of `L` (through `θ′` moved by `B`) of the form `(E₁, D′ ∘ χ, f′ʲ)`. -/
theorem exists_transfer [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hfree : ∀ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L') (D' : ℝ → ℝ) (f' : GTilde),
      IsOrientedTangent C'.pt θ' → C'.IsLiftedDev θ' E' D' f' → ∀ x, f' x ≠ x) :
    ∃ (B : Causal.Flat.lorentz 2) (hB : B • C'.pt = C.pt) (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ)
      (E' : ℝ → L') (D' : ℝ → ℝ) (f' : GTilde) (E₁ : ℝ → L) (χ : ℝ → ℝ) (j : ℤ),
      IsOrientedTangent C'.pt θ' ∧ C'.IsLiftedDev θ' E' D' f' ∧ range D' = univ ∧
        C.IsLiftedDev (tangentAlong B hB θ') E₁ (D' ∘ χ) (f' ^ j) := by
  obtain ⟨θ', hθ'⟩ := exists_isOrientedTangent C'.pt
  obtain ⟨D₀, f₀, hD₀c, hD₀, hf₀⟩ := Δ'.exists_lift θ'
  have hrange : ∀ {E' : ℝ → L'} {D' : ℝ → ℝ} {f' : GTilde}, C'.IsLiftedDev θ' E' D' f' →
      range D' = univ := by
    intro E' D' f' h
    letI := C'.rp1ChartedSpace θ'
    haveI := C'.rp1_hasGroupoid θ'
    exact h.isLiftedDevPair.isComp.eq_univ (hfree θ' E' D' f' hθ' h)
  have hpair := Δ'.isLiftedDev_or hD₀c hD₀ hf₀
  have hD₀m : StrictMono D₀ ∨ StrictAnti D₀ := by
    rcases hpair with h | h
    · exact Or.inl h.2.2.1
    · right
      intro a b hab
      have := h.2.2.1 (neg_lt_neg hab)
      simpa only [Function.comp_apply, neg_neg] using this
  have hD₀u : range D₀ = univ := by
    rcases hpair with h | h
    · exact hrange h
    · have hr := hrange h
      refine eq_univ_of_forall fun y => ?_
      obtain ⟨s, hs⟩ : y ∈ range (D₀ ∘ Neg.neg) := hr ▸ trivial
      exact ⟨-s, hs⟩
  obtain ⟨G, hG, ψ, m, hψc, hψm, hψd⟩ := Δ.apex_reading Δ' hN hφ h0 hD₀c hD₀ hD₀m hD₀u
  have hinv : G⁻¹ • C'.pt = C.pt := by rw [← hG, inv_smul_smul]
  have hDc : Continuous (D₀ ∘ ψ) := hD₀c.comp hψc
  have hD : ∀ s, linkCover C.pt (tangentAlong G⁻¹ hinv θ') ((D₀ ∘ ψ) s) = Δ.d s := fun s => by
    rw [← linkMove_linkCover_along G⁻¹ hinv θ' ((D₀ ∘ ψ) s), Function.comp_apply, hD₀, hψd,
      linkMove_inv_linkMove]
  have hf : ∀ s, (D₀ ∘ ψ) (s + 1) = (f₀ ^ m) ((D₀ ∘ ψ) s) := fun s => by
    simp only [Function.comp_apply]; rw [hψm, apply_add_int_of_add_one hf₀]
  have hC := Δ.isLiftedDev_or hDc hD hf
  refine ⟨G⁻¹, hinv, θ', ?_⟩
  rcases hpair with h' | h'
  · rcases hC with h | h
    · exact ⟨Δ'.E, D₀, f₀, Δ.E, ψ, m, hθ', h', hrange h', h⟩
    · refine ⟨Δ'.E, D₀, f₀, Δ.E ∘ Neg.neg, ψ ∘ Neg.neg, -m, hθ', h', hrange h', ?_⟩
      rw [zpow_neg]
      exact h
  · rcases hC with h | h
    · refine ⟨Δ'.E ∘ Neg.neg, D₀ ∘ Neg.neg, f₀⁻¹, Δ.E, Neg.neg ∘ ψ, -m, hθ', h', hrange h', ?_⟩
      have e : (D₀ ∘ Neg.neg) ∘ (Neg.neg ∘ ψ) = D₀ ∘ ψ := funext fun s => by
        simp only [Function.comp_apply, neg_neg]
      rw [e, inv_zpow', neg_neg]
      exact h
    · refine ⟨Δ'.E ∘ Neg.neg, D₀ ∘ Neg.neg, f₀⁻¹, Δ.E ∘ Neg.neg, Neg.neg ∘ ψ ∘ Neg.neg, m, hθ',
        h', hrange h', ?_⟩
      have e : (D₀ ∘ Neg.neg) ∘ (Neg.neg ∘ ψ ∘ Neg.neg) = (D₀ ∘ ψ) ∘ Neg.neg := funext fun s => by
        simp only [Function.comp_apply, neg_neg]
      rw [e, inv_zpow]
      exact h

/-- **Positivity crosses an HS-isomorphism of apex germs** (paper's convention, DEC-232). -/
theorem isPositiveGlue_of_isIso_north [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hC : C.IsPositiveGlue) : C'.IsPositiveGlue := by
  -- the lifted holonomies of `L′` are fixed-point free in degree `k ≠ 0`
  have hfree_of : ∀ {θ'' : TpHS C'.pt ≃ₗ[ℝ] ℂ} {E'' : ℝ → L'} {D'' : ℝ → ℝ} {f'' : GTilde}
      {k : ℤ} {g'' : GTilde}, IsOrientedTangent C'.pt θ'' → C'.IsLiftedDev θ'' E'' D'' f'' →
      (∃ x, g'' x = x) → f'' = GTilde.delta ^ k * g'' → k ≠ 0 →
      ∀ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L') (D' : ℝ → ℝ) (f' : GTilde),
        IsOrientedTangent C'.pt θ' → C'.IsLiftedDev θ' E' D' f' → ∀ x, f' x ≠ x := by
    intro θ'' E'' D'' f'' k g'' hθ'' h'' hg'' hfg'' hk θ' E' D' f' hθ' h'
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    exact GTilde.apply_ne_of_degree_ne_zero hk hg' hfg'
  refine ⟨fun hp hreg' => ?_, fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_,
    fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_⟩
  · -- time-like: `coneAngle L = j · coneAngle L′`, `j ≥ 1`
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (fun θ' E' D' f' _ h' x => h'.apply_ne_of_timelike hp x)
    have hpC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
      rw [← hB]; exact (minkQ_smul_lt_zero_iff B _).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hc' := GammaLinkCircle.coneAngle_eq hθ' h'
    have hc := GammaLinkCircle.coneAngle_eq hθ₁ h₁
    rw [angle_zpow] at hc
    have hpos := C.coneAngle_pos_of_timelike hpC
    have hpos' := C'.coneAngle_pos_of_timelike hp
    have hrel : C.coneAngle = j * C'.coneAngle := by rw [hc, hc']; ring
    have hj : (1 : ℝ) ≤ j := by
      by_contra hj
      push Not at hj
      have hj0 : j ≤ 0 := by
        by_contra hj0
        push Not at hj0
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
        linarith
      have : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
      nlinarith
    by_cases hreg : C.IsRegular
    · have h2 := hreg.coneAngle_eq
      rcases eq_or_lt_of_le hj with hj1 | hj2
      · exfalso
        apply hreg'
        rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp]
        rw [← hj1, one_mul] at hrel
        linarith
      · have hj2' : (2 : ℝ) ≤ j := by
          have : (1 : ℤ) < j := by exact_mod_cast hj2
          exact_mod_cast (show (2 : ℤ) ≤ j by omega)
        nlinarith [Real.pi_pos]
    · have := hC.timelike hpC hreg
      nlinarith
  · -- space-like
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (hfree_of hθ'' h'' hg'' hfg'' (by omega))
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    set g' := κ * g'' * κ⁻¹
    have hj := h₁.one_le_of_zpow (by omega) hg' hfg'
    have hfj := zpow_decomp hfg' j
    obtain ⟨x₀, hx₀⟩ := hg'
    have hgj : ∃ x, (g' ^ j) x = x := ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩
    have hpC : C.pt ∈ HS.piece 2 .deSitter := hB ▸ (smul_mem_deSitter_iff B).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hCs := hC.spacelike hpC _ hθ₁ E₁ (D' ∘ χ) (f' ^ j) h₁ (k * j) (g' ^ j) hgj hfj
      (by nlinarith)
    have hr : range (D' ∘ χ) = univ := h₁.range_eq_univ (by positivity) hgj hfj
    have hneg' : ∀ t, E' t ∈ C'.iPlusL → g' (D' t) ≤ D' t := by
      intro t ht
      obtain ⟨s, hs⟩ : D' t ∈ range (D' ∘ χ) := hr ▸ trivial
      have hχ : χ s = t := h'.2.2.1.injective hs
      have hmem : E₁ s ∈ C.iPlusL := by
        rw [h₁.mem_iPlusL_iff s, Function.comp_apply, ← linkMove_linkCover_along B hB θ',
          linkMove_mem_iPlus_iff B hp hB, ← h'.mem_iPlusL_iff, hχ]
        exact ht
      have := (HolonomyBridge.le_inv_apply_iff _ _).1 (hCs s hmem)
      rw [Function.comp_apply, hχ] at this
      exact apply_le_of_zpow_apply_le hj this
    intro s hs
    exact (HolonomyBridge.le_inv_apply_iff _ _).2 (GammaLinkCircle.IsLiftedDev.apply_le_of_iPlusL hθ' h'
      ⟨x₀, hx₀⟩ hfg' hneg' hθ'' h'' hg'' hfg'' s hs)
  · -- light-like
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (hfree_of hθ'' h'' hg'' hfg'' (by omega))
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    set g' := κ * g'' * κ⁻¹
    have hj := h₁.one_le_of_zpow (by omega) hg' hfg'
    have hfj := zpow_decomp hfg' j
    obtain ⟨x₀, hx₀⟩ := hg'
    have hgj : ∃ x, (g' ^ j) x = x := ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩
    have hpC : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
      rw [← hB]; exact (minkQ_smul_eq_zero_iff B _).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hCl := hC.lightlike hpC _ hθ₁ E₁ (D' ∘ χ) (f' ^ j) h₁ (k * j) (g' ^ j) hgj hfj
      (by nlinarith)
    have hneg' : ∀ x, g' x ≤ x := fun x =>
      apply_le_of_zpow_apply_le hj ((HolonomyBridge.le_inv_apply_iff _ _).1 (hCl x))
    intro x
    exact (HolonomyBridge.le_inv_apply_iff _ _).2 (GammaLinkCircle.IsLiftedDev.apply_le_of_forall hθ' h'
      ⟨x₀, hx₀⟩ hfg' hneg' hθ'' h'' hg'' hfg'' x)

/-- **Positivity crosses an HS-isomorphism of apex germs** (library convention). -/
theorem isPositive_of_isIso_north [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hC : C.IsPositive) : C'.IsPositive := by
  -- the lifted holonomies of `L′` are fixed-point free in degree `k ≠ 0`
  have hfree_of : ∀ {θ'' : TpHS C'.pt ≃ₗ[ℝ] ℂ} {E'' : ℝ → L'} {D'' : ℝ → ℝ} {f'' : GTilde}
      {k : ℤ} {g'' : GTilde}, IsOrientedTangent C'.pt θ'' → C'.IsLiftedDev θ'' E'' D'' f'' →
      (∃ x, g'' x = x) → f'' = GTilde.delta ^ k * g'' → k ≠ 0 →
      ∀ (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L') (D' : ℝ → ℝ) (f' : GTilde),
        IsOrientedTangent C'.pt θ' → C'.IsLiftedDev θ' E' D' f' → ∀ x, f' x ≠ x := by
    intro θ'' E'' D'' f'' k g'' hθ'' h'' hg'' hfg'' hk θ' E' D' f' hθ' h'
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    exact GTilde.apply_ne_of_degree_ne_zero hk hg' hfg'
  refine ⟨fun hp hreg' => ?_, fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_,
    fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_⟩
  · -- time-like: `coneAngle L = j · coneAngle L′`, `j ≥ 1`
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (fun θ' E' D' f' _ h' x => h'.apply_ne_of_timelike hp x)
    have hpC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
      rw [← hB]; exact (minkQ_smul_lt_zero_iff B _).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hc' := GammaLinkCircle.coneAngle_eq hθ' h'
    have hc := GammaLinkCircle.coneAngle_eq hθ₁ h₁
    rw [angle_zpow] at hc
    have hpos := C.coneAngle_pos_of_timelike hpC
    have hpos' := C'.coneAngle_pos_of_timelike hp
    have hrel : C.coneAngle = j * C'.coneAngle := by rw [hc, hc']; ring
    have hj : (1 : ℝ) ≤ j := by
      by_contra hj
      push Not at hj
      have hj0 : j ≤ 0 := by
        by_contra hj0
        push Not at hj0
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
        linarith
      have : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
      nlinarith
    by_cases hreg : C.IsRegular
    · have h2 := hreg.coneAngle_eq
      rcases eq_or_lt_of_le hj with hj1 | hj2
      · exfalso
        apply hreg'
        rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp]
        rw [← hj1, one_mul] at hrel
        linarith
      · have hj2' : (2 : ℝ) ≤ j := by
          have : (1 : ℤ) < j := by exact_mod_cast hj2
          exact_mod_cast (show (2 : ℤ) ≤ j by omega)
        nlinarith [Real.pi_pos]
    · have := hC.timelike hpC hreg
      nlinarith
  · -- space-like
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (hfree_of hθ'' h'' hg'' hfg'' (by omega))
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    set g' := κ * g'' * κ⁻¹
    have hj := h₁.one_le_of_zpow (by omega) hg' hfg'
    have hfj := zpow_decomp hfg' j
    obtain ⟨x₀, hx₀⟩ := hg'
    have hgj : ∃ x, (g' ^ j) x = x := ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩
    have hpC : C.pt ∈ HS.piece 2 .deSitter := hB ▸ (smul_mem_deSitter_iff B).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hCs := hC.spacelike hpC _ hθ₁ E₁ (D' ∘ χ) (f' ^ j) h₁ (k * j) (g' ^ j) hgj hfj
      (by nlinarith)
    have hr : range (D' ∘ χ) = univ := h₁.range_eq_univ (by positivity) hgj hfj
    have hneg' : ∀ t, E' t ∈ C'.iPlusL → D' t ≤ g' (D' t) := by
      intro t ht
      obtain ⟨s, hs⟩ : D' t ∈ range (D' ∘ χ) := hr ▸ trivial
      have hχ : χ s = t := h'.2.2.1.injective hs
      have hmem : E₁ s ∈ C.iPlusL := by
        rw [h₁.mem_iPlusL_iff s, Function.comp_apply, ← linkMove_linkCover_along B hB θ',
          linkMove_mem_iPlus_iff B hp hB, ← h'.mem_iPlusL_iff, hχ]
        exact ht
      have := hCs s hmem
      rw [Function.comp_apply, hχ] at this
      exact le_apply_of_le_zpow_apply hj this
    intro s hs
    exact GammaLinkCircle.IsLiftedDev.le_apply_of_iPlusL hθ' h'
      ⟨x₀, hx₀⟩ hfg' hneg' hθ'' h'' hg'' hfg'' s hs
  · -- light-like
    obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
      (hfree_of hθ'' h'' hg'' hfg'' (by omega))
    obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' hθ' h'
    obtain ⟨hg', hfg'⟩ := conj_decomp hg'' hfg'' hf
    set g' := κ * g'' * κ⁻¹
    have hj := h₁.one_le_of_zpow (by omega) hg' hfg'
    have hfj := zpow_decomp hfg' j
    obtain ⟨x₀, hx₀⟩ := hg'
    have hgj : ∃ x, (g' ^ j) x = x := ⟨x₀, GTilde.zpow_apply_of_fixed hx₀ j⟩
    have hpC : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
      rw [← hB]; exact (minkQ_smul_eq_zero_iff B _).2 hp
    have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
    have hCl := hC.lightlike hpC _ hθ₁ E₁ (D' ∘ χ) (f' ^ j) h₁ (k * j) (g' ^ j) hgj hfj
      (by nlinarith)
    have hneg' : ∀ x, x ≤ g' x := fun x => le_apply_of_le_zpow_apply hj (hCl x)
    intro x
    exact GammaLinkCircle.IsLiftedDev.le_apply_of_forall hθ' h'
      ⟨x₀, hx₀⟩ hfg' hneg' hθ'' h'' hg'' hfg'' x

/-- The cone angle of the link at `p̄′` is at most that of `L`, and `p` is time-like with `p′`. -/
theorem coneAngle_le_of_isIso_north [Nonempty L] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : Causal.Flat.minkQ (C'.pt : 𝕄) < 0) :
    C'.coneAngle ≤ C.coneAngle ∧ Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
  obtain ⟨B, hB, θ', E', D', f', E₁, χ, j, hθ', h', -, h₁⟩ := Δ.exists_transfer Δ' hN hφ h0
    (fun θ' E' D' f' _ h' x => h'.apply_ne_of_timelike hp x)
  have hpC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
    rw [← hB]; exact (minkQ_smul_lt_zero_iff B _).2 hp
  have hθ₁ := isOrientedTangent_tangentAlong B hB hθ'
  have hc' := GammaLinkCircle.coneAngle_eq hθ' h'
  have hc := GammaLinkCircle.coneAngle_eq hθ₁ h₁
  rw [angle_zpow] at hc
  have hpos := C.coneAngle_pos_of_timelike hpC
  have hpos' := C'.coneAngle_pos_of_timelike hp
  have hrel : C.coneAngle = j * C'.coneAngle := by rw [hc, hc']; ring
  have hj : (1 : ℝ) ≤ j := by
    by_contra hj
    push Not at hj
    have hj0 : j ≤ 0 := by
      by_contra hj0
      push Not at hj0
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      linarith
    have : (j : ℝ) ≤ 0 := by exact_mod_cast hj0
    nlinarith
  exact ⟨by nlinarith, hpC⟩

/-- **A time-like apex stays time-like**: if `p` is time-like, so is `p′` (the transfer applied to
`φ⁻¹`, whose target `L` has fixed-point free holonomies). -/
theorem minkQ_lt_zero_of_isIso_north [Nonempty L] [Nonempty L'] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : Causal.Flat.minkQ (C'.pt : 𝕄) < 0 := by
  have hφN : φ (BiSusp.north L) = BiSusp.north L' := BiSusp.eq_north_of_ht h0
  have hN' : BiSusp.north L' ∈ φ.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, ← hφN]; exact φ.map_source hN
  have hsN : φ.symm (BiSusp.north L') = BiSusp.north L := by rw [← hφN]; exact φ.left_inv hN
  obtain ⟨B, hB, -⟩ := Δ'.exists_transfer Δ hN' hφ.symm (by rw [hsN]; rfl)
    (fun θ E D f _ h x => h.apply_ne_of_timelike hp x)
  rw [← hB]
  exact (minkQ_smul_lt_zero_iff B _).2 hp

/-- **The cone angle crosses an HS-isomorphism of apex germs** (time-like apices). -/
theorem coneAngle_eq_of_isIso_north [Nonempty L] [Nonempty L'] (Δ : C.DevData) (Δ' : C'.DevData)
    {φ : OpenPartialHomeomorph (BiSusp L) (BiSusp L')} (hN : BiSusp.north L ∈ φ.source)
    (hφ : Δ.suspStructure.IsIso Δ'.suspStructure φ) (h0 : BiSusp.ht (φ (BiSusp.north L)) = 0)
    (hp : Causal.Flat.minkQ (C'.pt : 𝕄) < 0) : C.coneAngle = C'.coneAngle := by
  obtain ⟨h1, hpC⟩ := Δ.coneAngle_le_of_isIso_north Δ' hN hφ h0 hp
  have hφN : φ (BiSusp.north L) = BiSusp.north L' := BiSusp.eq_north_of_ht h0
  have hN' : BiSusp.north L' ∈ φ.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, ← hφN]; exact φ.map_source hN
  have hsN : φ.symm (BiSusp.north L') = BiSusp.north L := by rw [← hφN]; exact φ.left_inv hN
  obtain ⟨h2, -⟩ := Δ'.coneAngle_le_of_isIso_north Δ hN' hφ.symm (by rw [hsN]; rfl) hpC
  linarith

end GammaLinkCircle.DevData

/-! ## 4. Two links at `p̄` of one point -/

section Surface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}
  {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂] {C₁ : GammaLinkCircle L₁}
  {C₂ : GammaLinkCircle L₂}

/-- **Two links at `p̄` of one point give an HS-isomorphism of apex germs** `φ₂ ∘ φ₁⁻¹` of a
neighbourhood of `p̄₁` in `𝔢(L₁)` onto a neighbourhood of `p̄₂` in `𝔢(L₂)` (the move of
`GX.SingularHSStructure.IsApexLink.degree_eq`). -/
theorem SingularHSStructure.IsApexLink.exists_isIso_north (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) :
    haveI := C₁.nonempty
    ∃ (Δ₁ : C₁.DevData) (Δ₂ : C₂.DevData) (φ : OpenPartialHomeomorph (BiSusp L₁) (BiSusp L₂)),
      BiSusp.north L₁ ∈ φ.source ∧ Δ₁.suspStructure.IsIso Δ₂.suspStructure φ ∧
        BiSusp.ht (φ (BiSusp.north L₁)) = 0 := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, φ₁, hx₁, hφ₁, h0₁⟩ := h₁
  obtain ⟨Δ₂, φ₂, hx₂, hφ₂, h0₂⟩ := h₂
  have hN₁ : φ₁ x = BiSusp.north L₁ := BiSusp.eq_north_of_ht h0₁
  have hs : φ₁.symm (BiSusp.north L₁) = x := by rw [← hN₁]; exact φ₁.left_inv hx₁
  have hN : BiSusp.north L₁ ∈ (φ₁.symm.trans φ₂).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, ← hN₁]; exact φ₁.map_source hx₁
    · rw [mem_preimage, hs]; exact hx₂
  have h0 : BiSusp.ht ((φ₁.symm.trans φ₂) (BiSusp.north L₁)) = 0 := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hs]; exact h0₂
  exact ⟨Δ₁, Δ₂, _, hN, hφ₁.symm.trans hφ₂, h0⟩

/-- **Two links at `p̄` of one point: one positive, the other positive** (paper's convention). -/
theorem SingularHSStructure.IsApexLink.isPositiveGlue (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hC : C₁.IsPositiveGlue) : C₂.IsPositiveGlue := by
  haveI := C₁.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  exact Δ₁.isPositiveGlue_of_isIso_north Δ₂ hN hφ h0 hC

/-- Two links at `p̄` of one point: one positive, the other positive (library convention). -/
theorem SingularHSStructure.IsApexLink.isPositive (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hC : C₁.IsPositive) : C₂.IsPositive := by
  haveI := C₁.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  exact Δ₁.isPositive_of_isIso_north Δ₂ hN hφ h0 hC

/-- **Two links at `p̄` of one point: one at a time-like point, the other too.** -/
theorem SingularHSStructure.IsApexLink.minkQ_lt_zero (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hp : Causal.Flat.minkQ (C₁.pt : 𝕄) < 0) :
    Causal.Flat.minkQ (C₂.pt : 𝕄) < 0 := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  exact Δ₁.minkQ_lt_zero_of_isIso_north Δ₂ hN hφ h0 hp

/-- **Two links at `p̄` of one time-like point have the same cone angle.** -/
theorem SingularHSStructure.IsApexLink.coneAngle_eq (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hp : Causal.Flat.minkQ (C₂.pt : 𝕄) < 0) :
    C₁.coneAngle = C₂.coneAngle := by
  haveI := C₁.nonempty
  haveI := C₂.nonempty
  obtain ⟨Δ₁, Δ₂, φ, hN, hφ, h0⟩ := h₁.exists_isIso_north h₂
  exact Δ₁.coneAngle_eq_of_isIso_north Δ₂ hN hφ h0 hp

/-- **Two links at `p̄` of one time-like point: one regular iff the other** (both have cone angle
`2π` or neither, `GX.GammaLinkCircle.isRegular_iff_coneAngle_of_timelike`). -/
theorem SingularHSStructure.IsApexLink.isRegular_iff (h₁ : A.IsApexLink x C₁)
    (h₂ : A.IsApexLink x C₂) (hp : Causal.Flat.minkQ (C₁.pt : 𝕄) < 0) :
    C₁.IsRegular ↔ C₂.IsRegular := by
  have hp₂ := h₁.minkQ_lt_zero h₂ hp
  rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp,
    GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp₂, h₁.coneAngle_eq h₂ hp₂]

/-- **DEC-226 (c), the readings agree** (paper's convention): positive at `x` through some link
iff through every link, when `x` has a link. -/
theorem SingularHSStructure.isPositiveGlueAt_iff (hL : ∃ (L : Type) (_ : TopologicalSpace L)
    (C : GammaLinkCircle L), A.IsApexLink x C) :
    A.IsPositiveGlueAt x ↔ ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C → C.IsPositiveGlue := by
  refine ⟨fun ⟨L₁, _, C₁, h₁, hC⟩ L _ C h => h₁.isPositiveGlue h hC, fun h => ?_⟩
  obtain ⟨L, _, C, hC⟩ := hL
  exact ⟨L, inferInstance, C, hC, h L inferInstance C hC⟩

/-- **« Some link » gives « every link »** (paper's convention). -/
theorem SingularHSStructure.IsPositiveGlue.isPositiveGlueEvery (hA : A.IsPositiveGlue) :
    A.IsPositiveGlueEvery := by
  intro x hx L _ C hC
  obtain ⟨L₁, _, C₁, h₁, hC₁⟩ := hA x hx
  exact h₁.isPositiveGlue hC hC₁

/-- **DEC-226 (c): `IsPositiveGlue ↔ IsPositiveGlueEvery ∧ HasApexLinks`.** -/
theorem SingularHSStructure.isPositiveGlue_iff :
    A.IsPositiveGlue ↔ A.IsPositiveGlueEvery ∧ A.HasApexLinks := by
  exact ⟨fun hA => ⟨hA.isPositiveGlueEvery, hA.hasApexLinks⟩,
    fun ⟨hA, hL⟩ => hA.isPositiveGlue hL⟩

/-- « Some link » gives « every link » (library convention). -/
theorem SingularHSStructure.IsPositive.isPositiveEvery (hA : A.IsPositive) :
    A.IsPositiveEvery := by
  intro x hx L _ C hC
  obtain ⟨L₁, _, C₁, h₁, hC₁⟩ := hA x hx
  exact h₁.isPositive hC hC₁

/-- `IsPositive ↔ IsPositiveEvery ∧ HasApexLinks` (library convention). -/
theorem SingularHSStructure.isPositive_iff :
    A.IsPositive ↔ A.IsPositiveEvery ∧ A.HasApexLinks := by
  exact ⟨fun hA => ⟨hA.isPositiveEvery, hA.hasApexLinks⟩,
    fun ⟨hA, hL⟩ => hA.isPositive hL⟩

end Surface

/-! ## 5. The two apices of `𝔢(L)`: the antipodal circle, and every link of an apex -/

section Antipode

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The cone angle is the same at `p̄` and `−p̄`** (`angle (mirror f⁻¹) = angle f`). -/
theorem GammaLinkCircle.coneAngle_antipode (C : GammaLinkCircle L) :
    C.antipode.coneAngle = C.coneAngle := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  have e1 := GammaLinkCircle.coneAngle_eq (C := C.antipode) (isOrientedTangent_tangentNeg C.pt hθ)
    h.antipode
  rw [e1, GammaLinkCircle.coneAngle_eq hθ h, GTilde.angle_mirror_inv]

theorem GammaLinkCircle.minkQ_antipode_pt (C : GammaLinkCircle L) :
    Causal.Flat.minkQ (C.antipode.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) := by
  show Causal.Flat.minkQ ((-C.pt : HS 2) : 𝕄) = _
  rw [coe_neg_hs, Causal.Flat.minkQ_neg]

/-- The decomposition read through the antipode: if a lifted holonomy of `L⁻` (any oriented pair)
is `δᵏ g''`, the lifted holonomy `f` of a pair of `L` is `δᵏ g₀` with
`mirror g₀⁻¹ = κ g'' κ⁻¹` the factor of the antipodal pair. -/
theorem GammaLinkCircle.IsLiftedDev.antipode_decomp {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L}
    {D : ℝ → ℝ} {f : GTilde} (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f)
    {θ'' : TpHS C.antipode.pt ≃ₗ[ℝ] ℂ} {E'' : ℝ → L} {D'' : ℝ → ℝ} {f'' : GTilde}
    (hθ'' : IsOrientedTangent C.antipode.pt θ'') (h'' : C.antipode.IsLiftedDev θ'' E'' D'' f'')
    {k : ℤ} {g'' : GTilde} (hg'' : ∃ x, g'' x = x) (hfg'' : f'' = GTilde.delta ^ k * g'') :
    ∃ g₀ : GTilde, (∃ x, g₀ x = x) ∧ f = GTilde.delta ^ k * g₀ ∧
      (∃ x, GTilde.mirror g₀⁻¹ x = x) ∧ GTilde.mirror f⁻¹ = GTilde.delta ^ k * GTilde.mirror g₀⁻¹ := by
  have ha := h.antipode
  obtain ⟨-, κ, -, -, hf⟩ := h''.relate hθ'' (isOrientedTangent_tangentNeg C.pt hθ) ha
  obtain ⟨hgm, hfm⟩ := conj_decomp hg'' hfg'' hf
  obtain ⟨hf₀, hg₀⟩ := GTilde.mirror_inv_degree hfm hgm
  have e : GTilde.mirror (GTilde.mirror f⁻¹)⁻¹ = f := by
    rw [← map_inv, inv_inv, GTilde.mirror_mirror]
  rw [e] at hf₀
  obtain ⟨hf₁, hg₁⟩ := GTilde.mirror_inv_degree hf₀ hg₀
  exact ⟨_, hg₀, hf₀, hg₁, hf₁⟩

/-- **Positivity is kept by the antipode** (paper's convention): `L` positive gives `L⁻`
positive (`bbsrem:p_p`'s antipodal circle; signs kept, as `GX.GammaLinkCircle.IsSpacelikePositive.antipode`). -/
theorem GammaLinkCircle.IsPositiveGlue.antipode (hC : C.IsPositiveGlue) :
    C.antipode.IsPositiveGlue := by
  refine ⟨fun hp hreg => ?_, fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_,
    fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_⟩
  · have hpC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by rwa [← C.minkQ_antipode_pt]
    rw [C.coneAngle_antipode]
    by_cases hreg0 : C.IsRegular
    · exfalso
      apply hreg
      rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, C.coneAngle_antipode]
      exact hreg0.coneAngle_eq
    · exact hC.timelike hpC hreg0
  · have hpC : C.pt ∈ HS.piece 2 .deSitter := neg_mem_deSitter_iff'.1 hp
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    obtain ⟨g₀, hg₀, hf₀, hgm, hfm⟩ := h.antipode_decomp hθ hθ'' h'' hg'' hfg''
    have hCs := hC.spacelike hpC θ hθ E D f h k g₀ hg₀ hf₀ hk
    have hneg : ∀ s, (E ∘ Neg.neg) s ∈ C.antipode.iPlusL →
        GTilde.mirror g₀⁻¹ (-D (-s)) ≤ -D (-s) := by
      intro s hs
      rw [GammaLinkCircle.antipode_iPlusL hpC] at hs
      rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff]
      exact hCs (-s) hs
    intro s hs
    exact (HolonomyBridge.le_inv_apply_iff _ _).2
      (GammaLinkCircle.IsLiftedDev.apply_le_of_iPlusL (C := C.antipode) (isOrientedTangent_tangentNeg C.pt hθ)
        h.antipode hgm hfm hneg hθ'' h'' hg'' hfg'' s hs)
  · have hpC : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by rwa [← C.minkQ_antipode_pt]
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    obtain ⟨g₀, hg₀, hf₀, hgm, hfm⟩ := h.antipode_decomp hθ hθ'' h'' hg'' hfg''
    have hCl := hC.lightlike hpC θ hθ E D f h k g₀ hg₀ hf₀ hk
    have hneg : ∀ x, GTilde.mirror g₀⁻¹ x ≤ x := GTilde.mirror_inv_apply_le
      (fun x => (HolonomyBridge.le_inv_apply_iff _ _).1 (hCl x))
    intro x
    exact (HolonomyBridge.le_inv_apply_iff _ _).2
      (GammaLinkCircle.IsLiftedDev.apply_le_of_forall (C := C.antipode) (isOrientedTangent_tangentNeg C.pt hθ)
        h.antipode hgm hfm hneg hθ'' h'' hg'' hfg'' x)

/-- Positivity is kept by the antipode (library convention). -/
theorem GammaLinkCircle.IsPositive.antipode (hC : C.IsPositive) : C.antipode.IsPositive := by
  refine ⟨fun hp hreg => ?_, fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_,
    fun hp θ'' hθ'' E'' D'' f'' h'' k g'' hg'' hfg'' hk => ?_⟩
  · have hpC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by rwa [← C.minkQ_antipode_pt]
    rw [C.coneAngle_antipode]
    by_cases hreg0 : C.IsRegular
    · exfalso
      apply hreg
      rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, C.coneAngle_antipode]
      exact hreg0.coneAngle_eq
    · exact hC.timelike hpC hreg0
  · have hpC : C.pt ∈ HS.piece 2 .deSitter := neg_mem_deSitter_iff'.1 hp
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    obtain ⟨g₀, hg₀, hf₀, hgm, hfm⟩ := h.antipode_decomp hθ hθ'' h'' hg'' hfg''
    have hCs := hC.spacelike hpC θ hθ E D f h k g₀ hg₀ hf₀ hk
    have hpos : ∀ s, (E ∘ Neg.neg) s ∈ C.antipode.iPlusL →
        -D (-s) ≤ GTilde.mirror g₀⁻¹ (-D (-s)) := by
      intro s hs
      rw [GammaLinkCircle.antipode_iPlusL hpC] at hs
      rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff]
      exact (HolonomyBridge.inv_apply_le_iff _ _).2 (hCs (-s) hs)
    exact GammaLinkCircle.IsLiftedDev.le_apply_of_iPlusL (C := C.antipode) (isOrientedTangent_tangentNeg C.pt hθ)
      h.antipode hgm hfm hpos hθ'' h'' hg'' hfg''
  · have hpC : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by rwa [← C.minkQ_antipode_pt]
    obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
    obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
    obtain ⟨g₀, hg₀, hf₀, hgm, hfm⟩ := h.antipode_decomp hθ hθ'' h'' hg'' hfg''
    have hCl := hC.lightlike hpC θ hθ E D f h k g₀ hg₀ hf₀ hk
    exact GammaLinkCircle.IsLiftedDev.le_apply_of_forall (C := C.antipode) (isOrientedTangent_tangentNeg C.pt hθ)
      h.antipode hgm hfm (GTilde.le_mirror_inv_apply hCl) hθ'' h'' hg'' hfg''

/-- `(mirror g⁻¹)⁻¹ = mirror g`. -/
theorem GTilde.mirror_inv_inv' (g : GTilde) : (GTilde.mirror g⁻¹)⁻¹ = GTilde.mirror g := by
  rw [← map_inv, inv_inv]

/-- **The converse: `L⁻` positive gives `L` positive** (paper's convention), read on the antipodal
pair of each pair of `L`. -/
theorem GammaLinkCircle.IsPositiveGlue.of_antipode (hC : C.antipode.IsPositiveGlue) :
    C.IsPositiveGlue := by
  refine ⟨fun hp hreg => ?_, fun hp θ hθ E D f h k g hg hfg hk => ?_,
    fun hp θ hθ E D f h k g hg hfg hk => ?_⟩
  · have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 := by rwa [C.minkQ_antipode_pt]
    rw [← C.coneAngle_antipode]
    by_cases hreg0 : C.antipode.IsRegular
    · exfalso
      apply hreg
      rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, ← C.coneAngle_antipode]
      exact hreg0.coneAngle_eq
    · exact hC.timelike hpa hreg0
  · obtain ⟨hfm, hgm⟩ := GTilde.mirror_inv_degree hfg hg
    intro s hs
    have hm : (E ∘ Neg.neg) (-s) ∈ C.antipode.iPlusL := by
      rw [GammaLinkCircle.antipode_iPlusL hp]
      show E (- -s) ∈ C.iPlusL
      rw [neg_neg]; exact hs
    have := hC.spacelike (neg_mem_deSitter_iff'.2 hp) (tangentNeg C.pt θ)
      (isOrientedTangent_tangentNeg C.pt hθ) (E ∘ Neg.neg) (fun s => -D (-s))
      (GTilde.mirror f⁻¹) h.antipode k (GTilde.mirror g⁻¹) hgm hfm hk (-s) hm
    simp only [neg_neg] at this
    rw [GTilde.mirror_inv_inv', GTilde.mirror_apply, neg_neg, neg_le_neg_iff] at this
    exact (HolonomyBridge.le_inv_apply_iff _ _).2 this
  · obtain ⟨hfm, hgm⟩ := GTilde.mirror_inv_degree hfg hg
    have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) = 0 := by rwa [C.minkQ_antipode_pt]
    intro x
    have := hC.lightlike hpa (tangentNeg C.pt θ)
      (isOrientedTangent_tangentNeg C.pt hθ) (E ∘ Neg.neg) (fun s => -D (-s))
      (GTilde.mirror f⁻¹) h.antipode k (GTilde.mirror g⁻¹) hgm hfm hk (-x)
    rw [GTilde.mirror_inv_inv', GTilde.mirror_apply, neg_neg, neg_le_neg_iff] at this
    exact (HolonomyBridge.le_inv_apply_iff _ _).2 this

/-- `L⁻` positive gives `L` positive (library convention). -/
theorem GammaLinkCircle.IsPositive.of_antipode (hC : C.antipode.IsPositive) : C.IsPositive := by
  refine ⟨fun hp hreg => ?_, fun hp θ hθ E D f h k g hg hfg hk => ?_,
    fun hp θ hθ E D f h k g hg hfg hk => ?_⟩
  · have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 := by rwa [C.minkQ_antipode_pt]
    rw [← C.coneAngle_antipode]
    by_cases hreg0 : C.antipode.IsRegular
    · exfalso
      apply hreg
      rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hp, ← C.coneAngle_antipode]
      exact hreg0.coneAngle_eq
    · exact hC.timelike hpa hreg0
  · obtain ⟨hfm, hgm⟩ := GTilde.mirror_inv_degree hfg hg
    intro s hs
    have hm : (E ∘ Neg.neg) (-s) ∈ C.antipode.iPlusL := by
      rw [GammaLinkCircle.antipode_iPlusL hp]
      show E (- -s) ∈ C.iPlusL
      rw [neg_neg]; exact hs
    have := hC.spacelike (neg_mem_deSitter_iff'.2 hp) (tangentNeg C.pt θ)
      (isOrientedTangent_tangentNeg C.pt hθ) (E ∘ Neg.neg) (fun s => -D (-s))
      (GTilde.mirror f⁻¹) h.antipode k (GTilde.mirror g⁻¹) hgm hfm hk (-s) hm
    simp only [neg_neg] at this
    rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff] at this
    exact (HolonomyBridge.inv_apply_le_iff _ _).1 this
  · obtain ⟨hfm, hgm⟩ := GTilde.mirror_inv_degree hfg hg
    have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) = 0 := by rwa [C.minkQ_antipode_pt]
    intro x
    have := hC.lightlike hpa (tangentNeg C.pt θ)
      (isOrientedTangent_tangentNeg C.pt hθ) (E ∘ Neg.neg) (fun s => -D (-s))
      (GTilde.mirror f⁻¹) h.antipode k (GTilde.mirror g⁻¹) hgm hfm hk (-x)
    rw [GTilde.mirror_apply, neg_neg, neg_le_neg_iff] at this
    exact (HolonomyBridge.inv_apply_le_iff _ _).1 this

theorem GammaLinkCircle.isPositiveGlue_antipode_iff :
    C.antipode.IsPositiveGlue ↔ C.IsPositiveGlue :=
  ⟨fun h => h.of_antipode, fun h => h.antipode⟩

theorem GammaLinkCircle.isPositive_antipode_iff : C.antipode.IsPositive ↔ C.IsPositive :=
  ⟨fun h => h.of_antipode, fun h => h.antipode⟩

end Antipode

namespace GammaLinkCircle.DevData

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- `L⁻` is a link of `−p̄` in `𝔢(L)`, through the flip (`GX.GammaLinkCircle.DevData.isIso_flip`). -/
theorem isApexLink_south (Δ : C.DevData) :
    haveI := C.nonempty
    Δ.suspStructure.IsApexLink (BiSusp.south L) C.antipode := by
  haveI := C.nonempty
  exact ⟨Δ.antipode, (BiSusp.flip (S := L)).toOpenPartialHomeomorph, trivial, Δ.isIso_flip,
    by show BiSusp.ht (BiSusp.flip (BiSusp.south L)) = 0; rw [BiSusp.flip_south]; rfl⟩

/-- **A link at `−p̄` is a link at `p̄`** (DEC-226 (b), either apex): an HS-isomorphism of a
neighbourhood of `x` onto a neighbourhood of `−p̄` in `𝔢(L)` gives `L⁻` as a link of `x` at `p̄`
(followed by the flip), and `L⁻` is positive iff `L` is (`isPositiveGlue_antipode_iff`). -/
theorem _root_.GX.SingularHSStructure.isApexLink_antipode_of_south {M : Type*}
    [TopologicalSpace M] {A : SingularHSStructure M} {x : M} (Δ : C.DevData)
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hx : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (hs : haveI := C.nonempty; φ x = BiSusp.south L) :
    A.IsApexLink x C.antipode := by
  haveI := C.nonempty
  refine ⟨Δ.antipode, φ.trans (BiSusp.flip (S := L)).toOpenPartialHomeomorph,
    by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, trivial⟩, hφ.trans Δ.isIso_flip, ?_⟩
  show BiSusp.ht (BiSusp.flip (φ x)) = 0
  rw [hs, BiSusp.flip_south]
  rfl

/-- **Every link of an apex of `𝔢(L)` is positive iff `L` is** (paper's convention; the moves of
`GX.GammaLinkCircle.DevData.degree_eq_of_isApexLink`: `p̄` directly, `−p̄` through the flip). -/
theorem isPositiveGlue_iff_of_isApexLink (Δ : C.DevData) {x : BiSusp L}
    (hx : x ∈ Δ.suspStructure.sing) (hC' : Δ.suspStructure.IsApexLink x C') :
    C'.IsPositiveGlue ↔ C.IsPositiveGlue := by
  haveI := C.nonempty
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact ⟨fun h => hC'.isPositiveGlue Δ.isApexLink_north h,
      fun h => Δ.isApexLink_north.isPositiveGlue hC' h⟩
  · obtain rfl := BiSusp.eq_south_of_ht hx
    rw [← GammaLinkCircle.isPositiveGlue_antipode_iff (C := C)]
    exact ⟨fun h => hC'.isPositiveGlue Δ.isApexLink_south h,
      fun h => Δ.isApexLink_south.isPositiveGlue hC' h⟩

/-- Every link of an apex of `𝔢(L)` is positive iff `L` is (library convention). -/
theorem isPositive_iff_of_isApexLink (Δ : C.DevData) {x : BiSusp L}
    (hx : x ∈ Δ.suspStructure.sing) (hC' : Δ.suspStructure.IsApexLink x C') :
    C'.IsPositive ↔ C.IsPositive := by
  haveI := C.nonempty
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact ⟨fun h => hC'.isPositive Δ.isApexLink_north h,
      fun h => Δ.isApexLink_north.isPositive hC' h⟩
  · obtain rfl := BiSusp.eq_south_of_ht hx
    rw [← GammaLinkCircle.isPositive_antipode_iff (C := C)]
    exact ⟨fun h => hC'.isPositive Δ.isApexLink_south h,
      fun h => Δ.isApexLink_south.isPositive hC' h⟩

/-- **Every link of an apex of `𝔢(L)` at a time-like point has the cone angle of `L`.** -/
theorem coneAngle_eq_of_isApexLink (Δ : C.DevData) {x : BiSusp L}
    (hx : x ∈ Δ.suspStructure.sing) (hC' : Δ.suspStructure.IsApexLink x C')
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : C'.coneAngle = C.coneAngle := by
  haveI := C.nonempty
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact (Δ.isApexLink_north.coneAngle_eq hC'
      (Δ.isApexLink_north.minkQ_lt_zero hC' hp)).symm
  · obtain rfl := BiSusp.eq_south_of_ht hx
    have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 := by rwa [C.minkQ_antipode_pt]
    rw [← C.coneAngle_antipode]
    exact (Δ.isApexLink_south.coneAngle_eq hC'
      (Δ.isApexLink_south.minkQ_lt_zero hC' hpa)).symm

/-- **`𝔢(L)` is positive iff `L` is**, in both readings (paper's convention; HSPositive SCOPE (f)
closed: the link at `−p̄` is `L⁻`, positive with `L`). -/
theorem isPositiveGlueEvery_iff (Δ : C.DevData) :
    Δ.suspStructure.IsPositiveGlueEvery ↔ C.IsPositiveGlue := by
  haveI := C.nonempty
  refine ⟨fun h => Δ.isPositiveGlue_of_isPositiveGlueEvery h, fun h x hx L' _ C' hC' => ?_⟩
  exact (Δ.isPositiveGlue_iff_of_isApexLink hx hC').2 h

theorem isPositiveGlue_iff (Δ : C.DevData) :
    Δ.suspStructure.IsPositiveGlue ↔ C.IsPositiveGlue := by
  haveI := C.nonempty
  rw [SingularHSStructure.isPositiveGlue_iff, Δ.isPositiveGlueEvery_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact ⟨L, inferInstance, C, Δ.isApexLink_north⟩
  · obtain rfl := BiSusp.eq_south_of_ht hx
    exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south⟩

/-- `𝔢(L)` is positive iff `L` is, both readings (library convention). -/
theorem isPositiveEvery_iff (Δ : C.DevData) :
    Δ.suspStructure.IsPositiveEvery ↔ C.IsPositive := by
  haveI := C.nonempty
  refine ⟨fun h => Δ.isPositive_of_isPositiveEvery h, fun h x hx L' _ C' hC' => ?_⟩
  exact (Δ.isPositive_iff_of_isApexLink hx hC').2 h

theorem isPositive_iff (Δ : C.DevData) : Δ.suspStructure.IsPositive ↔ C.IsPositive := by
  haveI := C.nonempty
  rw [SingularHSStructure.isPositive_iff, Δ.isPositiveEvery_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact ⟨L, inferInstance, C, Δ.isApexLink_north⟩
  · obtain rfl := BiSusp.eq_south_of_ht hx
    exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south⟩

end GammaLinkCircle.DevData

/-! ## 6. The instance -/

/-- **Non-vacuity**: at every `p ∈ dS²`, on `𝔢(L) ∖ {−p̄}` (`GX.exists_isPositiveGlue_isSingularHSSurface`)
both readings hold, with a non-regular space-like link at `p`. -/
theorem exists_isPositiveGlue_isPositiveGlueEvery {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsSingularHSSurface M A ∧
      A.IsPositiveGlue ∧ A.IsPositiveGlueEvery ∧ A.HasApexLinks ∧ ∃ x ∈ A.sing,
        ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
          A.IsApexLink x C ∧ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  obtain ⟨M, _, A, hM, hA, x, hx, L, _, C, hCp, hl, hC, hreg⟩ :=
    exists_isPositiveGlue_isSingularHSSurface hp
  exact ⟨M, inferInstance, A, hM, hA, hA.isPositiveGlueEvery, hA.hasApexLinks, x, hx, L,
    inferInstance, C, hCp, hl, hC, hreg⟩

/-- **Non-vacuity, both apices**: at every `p ∈ dS²`, a non-regular circle `L` at `p` positive in
the paper's convention whose whole suspension `𝔢(L)` (both apices, the link at `−p̄` being `L⁻`
through the flip) is positive in both readings; and a circle at `p` whose suspension is positive
in neither (the library-positive tachyon, `GX.exists_not_isPositiveGlueEvery`). -/
theorem exists_susp_isPositiveGlue_and_not {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt = p ∧
      ¬ C.IsRegular ∧ C.antipode.IsPositiveGlue ∧ Δ.suspStructure.IsPositiveGlue ∧
        Δ.suspStructure.IsPositiveGlueEvery) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.pt = p ∧
      ¬ Δ.suspStructure.IsPositiveGlue ∧ ¬ Δ.suspStructure.IsPositiveGlueEvery) := by
  obtain ⟨L', L, _, _, C', C, hC', hC, hpos, hneg, -⟩ := exists_positive_negative hp
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ'⟩ := C'.nonempty_devData
  have hCp : C.IsPositiveGlue := hneg.isPositiveGlue
  have hC'n : ¬ C'.IsPositiveGlue := hpos.not_isPositiveGlue
  refine ⟨⟨L, inferInstance, C, Δ, hC, fun hr => hneg.not_isPositive hr.isPositive,
    hCp.antipode, Δ.isPositiveGlue_iff.2 hCp, Δ.isPositiveGlueEvery_iff.2 hCp⟩,
    ⟨L', inferInstance, C', Δ', hC', fun h => hC'n (Δ'.isPositiveGlue_iff.1 h),
      fun h => hC'n (Δ'.isPositiveGlueEvery_iff.1 h)⟩⟩

/-- **Non-vacuity of the time-like cone-angle statement**: at a time-like `p`, the link `ℓ(p)` of
the apex of `𝔢(ℓ(p))` satisfies the hypotheses of
`GX.GammaLinkCircle.DevData.coneAngle_eq_of_isApexLink`; every link at `p̄` there has cone angle
`2π`. -/
theorem exists_coneAngle_eq_of_isApexLink_timelike :
    ∃ (p : HS 2) (Δ : (GammaLinkCircle.regular p).DevData),
      Causal.Flat.minkQ (p : 𝕄) < 0 ∧
      Δ.suspStructure.IsApexLink (BiSusp.north (Link p)) (GammaLinkCircle.regular p) ∧
      ∀ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
        Δ.suspStructure.IsApexLink (BiSusp.north (Link p)) C' → C'.coneAngle = 2 * π := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .hypPlus
  have hq : Causal.Flat.minkQ (p : 𝕄) < 0 := hp.2
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular p).nonempty_devData
  haveI := (GammaLinkCircle.regular p).nonempty
  refine ⟨p, Δ, hq, Δ.isApexLink_north, fun L' _ C' hC' => ?_⟩
  have hreg := GammaLinkCircle.coneAngle_regular p
  rw [Δ.coneAngle_eq_of_isApexLink (Or.inl rfl) hC' hq, hreg]

/-- **Non-vacuity, a singular time-like apex**: at a time-like `p`, the non-regular circle
`ℝ/⟨δ³⟩` of `GX.HSCheminsing.exists_mass_neg` (holonomy the half-turn of `Γ_p`, cone angle
`3π ≠ 2π`); every link of either apex of `𝔢(L)` has cone angle `3π` and is not regular
(`GX.GammaLinkCircle.DevData.coneAngle_eq_of_isApexLink`, `…IsApexLink.isRegular_iff`). -/
theorem exists_coneAngle_eq_of_isApexLink_singular_timelike :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ¬ C.IsRegular ∧ C.coneAngle = 3 * π ∧
        C.coneAngle ≠ 2 * π ∧ ∀ x ∈ Δ.suspStructure.sing, ∀ (L' : Type) (_ : TopologicalSpace L')
          (C' : GammaLinkCircle L'), Δ.suspStructure.IsApexLink x C' →
            C'.coneAngle = 3 * π ∧ ¬ C'.IsRegular := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .hypPlus
  have hq : Causal.Flat.minkQ (p : 𝕄) < 0 := hp.2
  obtain ⟨L, _, C, hCp, hca, -, hreg, -⟩ := HSCheminsing.exists_mass_neg hq
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI := C.nonempty
  have hqC : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hCp ▸ hq
  refine ⟨L, inferInstance, C, Δ, hqC, hreg, hca, by rw [hca]; nlinarith [Real.pi_pos],
    fun x hx L' _ C' hC' => ⟨by rw [Δ.coneAngle_eq_of_isApexLink hx hC' hqC, hca], ?_⟩⟩
  rcases hx with hx | hx
  · obtain rfl := BiSusp.eq_north_of_ht hx
    exact fun h => hreg ((Δ.isApexLink_north.isRegular_iff hC' hqC).2 h)
  · obtain rfl := BiSusp.eq_south_of_ht hx
    have hpa : Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 := by rwa [C.minkQ_antipode_pt]
    intro h
    have hra := (Δ.isApexLink_south.isRegular_iff hC' hpa).2 h
    apply hreg
    rw [GammaLinkCircle.isRegular_iff_coneAngle_of_timelike hqC, ← C.coneAngle_antipode]
    exact hra.coneAngle_eq

end GX
