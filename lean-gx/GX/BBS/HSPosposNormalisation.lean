import GX.BBS.HSPosposClosedLeaves
import GX.BBS.HSPosposRegions
import GX.BBS.HSTorusSwap
import GX.BBS.PSL2NormalForms

/-!
# The pospos surgery at an arbitrary photon and an arbitrary parabolic is the one at `baseU` and `parab λ`, for one `λ ≠ 0`

Research target `T-bbs-pospos-normalisation` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N63
§ 2), on DEC-296's surgered surface `GX.PosposGlue.surgered hζ hu hP` of `` `bbsrem:pospos` ``
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2160–2172). **No label is marked**: `bbsrem:pospos` makes
other claims, and which sign of `λ` is the printed « positive way » (l.2168) or « negative way »
(l.2169) is not decided here. 0 `sorry`, standard axioms only.

> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. Cut along $L$, and glue back by a parabolic isometry
> fixing $x$ and $y$. (l.2165–2167)

The strict files prove the thresholds, the count of the compact leaves, the causality and « every
leaf » at the photon `baseU` and the parabolics `parab λ`. Here they are proved for every photon of
the past boundary of the component `D_I` and every parabolic fixing it.

## Main declarations (namespace `PosposNormalisation`)

`Bo a = B_a = HS.boost 1 a`; `u` a photon of `∂ℍ²₊` with `X(u) > 0`; `a = F(u)/2`
(`F = GX.hsTorusF`); `x = −u`, `y = u`; `D = GX.PosposLeafCover.dsBand hζ hu hP`.

* **(1) The normal form.** `eq_Bo_baseU`: `u = B_a baseU`. `lam u P`: the `l` with
  `P = B_a (parab l) B_a⁻¹` (`0` if there is none). `lam_spec`: for `P` a parabolic fixing `u`, this
  equation holds for `l = lam u P`, `lam u P ≠ 0`, and for no other `l`. `parabolic_fixing_iff`: `P` is
  a parabolic fixing `u` iff `P = B_a (parab l) B_a⁻¹` for some `l ≠ 0`.
  `lam_Bo`: `(B_b u, B_b P B_b⁻¹)` has the same `λ`, for every `b`. `lam_of_xTor_eq`: if `[−u] = [−u']`
  in the torus, one deck transformation `B_{nζ}` takes `u` to `u'`, and it conjugates each `P` to a
  parabolic with the same `λ`. `eq_of_parabolic_fixes`: `P` fixes no other photon of `∂ℍ²₊`.
  `deck_iso`: the surgered surfaces of two lifts are isomorphic by the identity of the torus off the cut.
* **Why « parabolic » is a hypothesis.** `hyperbolic_fixes_baseU`: the image of `diag (2, 1/2)` fixes
  `baseU`, is hyperbolic, and is no `B_a (parab l) B_a⁻¹`.
* **(2) `Θ`.** `Theta : Sp hζ (lam u P) ≃ₜ Space hζ hu hP`; `Theta_spec`: an HS-isomorphism, `[σ] ↦
  [B_a σ]` on the torus piece and `σ ↦ B_a σ` on the strip; it carries the cut leaf onto the cut leaf,
  `ℓpt v` to `ℓpt (B_a v)`, `IsoFutLeafRel 1` to itself (iff), `isoFolLeaf 1 p` onto
  `isoFolLeaf 1 (Θ p)`, and `region` onto `D`.
* **(3) The surgery**, with `λ = lam u P`. `dsBand_mem_dsRegions`: `D` is the member of `dsRegions`
  containing the cut leaf. `ι₁_mem_dsBand_iff`: off the cut, `D` is `D_I`. `ccc_meets_dsBand_iff`:
  some CCC meets `D` iff `λ ≥ −tanh(ζ/4)`. `encard_compactLeavesAt`: `D` has `2`, `1`, `0` compact
  `1`-leaves as `λ` is `>`, `=`, `<` `−tanh(ζ/4)`; `mem_compactLeavesAt_iff`: they are the CCC leaves
  contained in `D`. For `λ < −tanh(ζ/4)`: `isCausal_dsBand`, and `dsBand_leaf_every_completed`
  (`JoinsOnCompletion`, the statement of `GX.PosposLeafEvery.region_leaf_every_completed`);
  `photonAt_iff_not_exceptionalAt`. All together: **`surgery_spec`** (`SurgeryConclusion`).
* **(4) Every photon.** `past_boundary_DI`: the photons of `regPiece .bdMinus` of
  `GX.hsTorusQuotient hζ` in the closure of `D_I` are exactly the classes `xTor ζ hu = [−u]`;
  `past_boundary_DI_frontier`: the same with the frontier. `yTor_mem`: `[u]` is a photon of
  `regPiece .bdPlus` in the closure of `D_I`. Assembly: **`surgery_at_every_photon`**.
* **Instances** (`ζ = 1`, `u = B_{1/2} baseU ≠ baseU`). `half_instance`:
  `P = B_{1/2} (parab (−1)) B_{1/2}⁻¹`, `λ = −1 < −tanh(1/4)`. `half_instance_other_regimes`: `λ = 1`,
  two compact leaves; `λ = −tanh(1/4)`, one. `half_instance_deck`: the lift `B_1 u ≠ u` of the same
  photon, same `λ`.

## Hypothesis checklist

| roadmap (T-bbs-pospos-normalisation) / l.2165–2167 | here |
|---|---|
| `ζ > 0` | ✓ carried |
| « a photon `x` in the past boundary of one of these de Sitter components `T` » | ✓ every such `x` for `T = D_I` (`surgery_at_every_photon`); for `D_J` see SCOPE (b) |
| « glue back by a parabolic isometry fixing `x` and `y` » | ✓ `P • u = u` (it gives `P • (−u) = −u`, `GX.PosposGlue.smul_neg_u₀`) and `PSL2.IsParabolic (pslEquivLorentz.symm P)` |
| (1) exactly one `λ`, not `0`; the same for `(B_ζ u, B_ζ P B_ζ⁻¹)` | ✓ `lam_spec`, `lam_Bo` at `b = ζ`, `lam_of_xTor_eq` |
| (2) `Θ`, induced by `B_a` on both charts, carries the cut leaf, `IsoFutLeafRel 1`, `isoFolLeaf 1` | ✓ `Theta_spec` |
| (3) for `D = Θ '' region`, with the `λ` of (1) | ✓ `Theta_image_region`; `D` is stated as `dsBand hζ hu hP`, which does not mention `Θ` |
| (4) every photon of `regPiece .bdMinus` in the closure of `D_I` is `[−u]` | ✓ `past_boundary_DI`, an equivalence |
| `λ < −tanh(ζ/4)` | ✓ carried by the causality and « every leaf » only |
| instance `ζ = 1`, `u₀ = B_{1/2} baseU`, `P = B_{1/2} parab (−1) B_{1/2}⁻¹` | ✓ `half_instance` |

## SCOPE (disclosed)

* **(a) Readings**, those of the strict files: the surgery is DEC-296's gluing; `𝓕₂` is the
  `1`-isotropic foliation, its leaves `isoFolLeaf 1`; « closed leaf » (l.2170) is « compact leaf »;
  « every leaf […] joins the two boundary components » (l.2170–2171) is DEC-316's reading, with `x̄`
  and `ȳ` counted in them. « The past boundary of `T` » is the set of photons of `regPiece .bdMinus` in the
  closure (equivalently the frontier) of `T`.
* **(b) The other component.** The photons over `X < 0` are not treated: `PosposGlue.Space` is
  defined for `X(u) > 0` only. `GX.TorusSwap.swap_spec` gives the involution of the torus exchanging
  `D_I` and `D_J` and carrying the closed leaf over `u` to the one over `R_π u`; that a surgery in
  `D_J` is the image of one in `D_I` is not stated here, but in
  `GX.BBS.HSModelGamma` (`GX.PosposRule.IsSurgery.swap`, `.iso_of_record`). As `R_π` negates `F`, the image has its
  parabolic on the side `F < F(R_π u)`.
* **(c) The completed surface** of `JoinsOnCompletion` is the one the strict files build at `baseU` and
  `parab λ`; it is a completion of the surgered surface at `(u, P)` through the composite of `Θ⁻¹` with
  the strict isomorphism. A completed surface built from a cut chart at `u` is not constructed, and
  that a point of the surface tending to `[−u]` in the torus tends to `x̄` is not stated.
  The holonomy of the link is not related to `P` in the statement.
* **(d) `λ` is relative to the parametrisation** `parab` and to `baseU`. By `lam_Bo` it is unchanged
  by every boost `B_b`, not only by the deck group. As `P` acts on `HS²` and not on the torus, « the photon
  of the torus and `P` » means the pair `(u, P)` up to the deck group.
* **(e) Not here.** « Positive tachyons » (l.2168): the type of the
  link at `x̄`, the link at `ȳ` as its antipode, and both signs of positivity are in
  `GX.PosposSingleAssembly.Single`, at `baseU` and `parab λ`; the accumulation of the leaf of the torus at `[−u]` and `[u]` only (l.2166) is
  `GX.TorusAdjacent.closure_leafT`; `D` as an annulus; the continuous rays and the closure of the leaves (`GX.PosposLeafClosure.dsBand_leaf_closure`); the necessity of positivity (l.2162).
  On a completed surface at `(u, P)`: the threshold, the causality and the two closed leaves (strict at
  `baseU`: `completed_ccc_meets_iff`, `completed_ccc_avoids`, `completed_exists_two_closed_leaves`). The
  closed causal curve of the other component (`hasCCC_otherComponent`, at `baseU`).
* **(f) Nothing printed is refuted**, and the sign of l.2168–2169 is not decided.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`Homeomorph.image_connectedComponentIn`, `Topology.IsEmbedding.closure_eq_preimage_closure_image`,
`Function.Injective.encard_image`; builds on the strict `GX.BBS.HSPosposClosedLeaves` (and through it
`GX.BBS.HSPosposLeafEvery`, `GX.BBS.HSPosposLeafCover`, `GX.BBS.HSPosposSurvival`,
`GX.BBS.HSPosposCausal`, `GX.BBS.HSPosposGlue`), `GX.BBS.HSPosposRegions`, `GX.BBS.HSTorusSwap`,
`GX.BBS.PSL2NormalForms`; lean-causal's `Causal.Gluing` only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups


namespace GX.PosposNormalisation

open GX.PosposGlue GX.PosposLeaf GX.PosposCausal GX.PosposLeafCover GX.PosposLeafEvery
  GX.PosposClosedLeaves

/-! ## 1. The boost `B_a` on the torus -/

/-- `B_a = HS.boost 1 a`. -/
abbrev Bo (a : ℝ) : Causal.Flat.lorentz 2 := HS.boost (1 : Fin 2) a

theorem Bo_smul_smul (a b : ℝ) (σ : HS 2) : Bo a • Bo b • σ = Bo (a + b) • σ := by
  rw [← mul_smul, ← boost_one_add]

theorem Bo_smul_smul' (a b : ℝ) (u : HS.piece 2 .bdPlus) : Bo a • Bo b • u = Bo (a + b) • u := by
  rw [← mul_smul, ← boost_one_add]

theorem Bo_zero_smul (σ : HS 2) : Bo 0 • σ = σ := by rw [Bo, boost_one_zero, one_smul]

theorem Bo_inv (a : ℝ) : (Bo a)⁻¹ = Bo (-a) := boost_inv a

theorem mem_omega {u : HS.piece 2 .bdPlus} (hu : 0 < hsTorusX (u : HS 2)) :
    (u : HS 2) ∈ hsTorusOmega :=
  (mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS u)).2 hu.ne'

theorem X_Bo_pos_iff (a : ℝ) {σ : HS 2} (h : σ ∈ HS.closedDS) :
    0 < hsTorusX (Bo a • σ) ↔ 0 < hsTorusX σ := by
  obtain ⟨c, hc, he⟩ := hsTorusX_boost a h
  rw [he]
  exact mul_pos_iff_of_pos_left hc

/-- **`B_a` moves the strip `{c < F < d}` over `I` onto `{c + 2a < F < d + 2a}`.** -/
theorem Bo_smul_mem_strip_iff (a c d : ℝ) (σ : HS 2) :
    Bo a • σ ∈ strip (c + 2 * a) (d + 2 * a) ↔ σ ∈ strip c d := by
  unfold strip
  simp only [mem_setOf_eq, HS.smul_mem_piece_iff]
  refine and_congr_right fun hd => ?_
  have hc := mem_closedDS_of_mem_deSitter hd
  rw [X_Bo_pos_iff a hc]
  refine and_congr_right fun hX => ?_
  rw [hsTorusF_boost a ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne')]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **`(u', P') = (B_a u, B_a P B_a⁻¹)`.** -/
structure IsConj (a : ℝ) (u : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2)
    (u' : HS.piece 2 .bdPlus) (P' : Causal.Flat.lorentz 2) : Prop where
  u_eq : u' = Bo a • u
  P_eq : P' = Bo a * P * (Bo a)⁻¹

variable {ζ a : ℝ} {u u' : HS.piece 2 .bdPlus} {P P' : Causal.Flat.lorentz 2}

theorem IsConj.symm (C : IsConj a u P u' P') : IsConj (-a) u' P' u P := by
  refine ⟨?_, ?_⟩
  · rw [C.u_eq, Bo_smul_smul', neg_add_cancel, Bo, boost_one_zero, one_smul]
  · rw [C.P_eq, Bo_inv, Bo_inv, neg_neg]
    have h : Bo (-a) * Bo a = 1 := by rw [← boost_one_add, neg_add_cancel, boost_one_zero]
    calc P = (Bo (-a) * Bo a) * P * (Bo (-a) * Bo a) := by rw [h, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]

theorem IsConj.F_eq (C : IsConj a u P u' P') (hu : 0 < hsTorusX (u : HS 2)) :
    hsTorusF (u' : HS 2) = hsTorusF (u : HS 2) + 2 * a := by
  rw [C.u_eq, coe_smul_piece, hsTorusF_boost a (mem_omega hu)]

theorem IsConj.smul_smul (C : IsConj a u P u' P') (σ : HS 2) : P' • Bo a • σ = Bo a • P • σ := by
  rw [C.P_eq, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem IsConj.smul_smul' (C : IsConj a u P u' P') (v : HS.piece 2 .bdPlus) :
    P' • Bo a • v = Bo a • P • v := by
  rw [C.P_eq, ← mul_smul, ← mul_smul, inv_mul_cancel_right]

theorem IsConj.mem_VMinus_iff (C : IsConj a u P u' P') (hu : 0 < hsTorusX (u : HS 2)) {σ : HS 2} :
    Bo a • σ ∈ VMinus ζ u' ↔ σ ∈ VMinus ζ u := by
  unfold VMinus
  rw [C.F_eq hu, show hsTorusF (u : HS 2) + 2 * a - ζ = hsTorusF (u : HS 2) - ζ + 2 * a by ring]
  exact Bo_smul_mem_strip_iff _ _ _ _

theorem IsConj.mem_VPlus_iff (C : IsConj a u P u' P') (hu : 0 < hsTorusX (u : HS 2)) {σ : HS 2} :
    Bo a • σ ∈ VPlus ζ u' P' ↔ σ ∈ VPlus ζ u P := by
  unfold VPlus
  simp only [mem_inter_iff, mem_preimage]
  rw [C.smul_smul, C.F_eq hu,
    show hsTorusF (u : HS 2) + 2 * a + ζ = hsTorusF (u : HS 2) + ζ + 2 * a by ring]
  exact and_congr (Bo_smul_mem_strip_iff _ _ _ _) (Bo_smul_mem_strip_iff _ _ _ _)

theorem IsConj.mem_leaf_iff (C : IsConj a u P u' P') (hu : 0 < hsTorusX (u : HS 2))
    (hu' : 0 < hsTorusX (u' : HS 2)) {σ : HS 2} : Bo a • σ ∈ leaf u' ↔ σ ∈ leaf u := by
  rw [PosposGlue.mem_leaf_iff hu', PosposGlue.mem_leaf_iff hu, HS.smul_mem_piece_iff, C.F_eq hu]
  refine and_congr_right fun hd => ?_
  have hc := mem_closedDS_of_mem_deSitter hd
  rw [X_Bo_pos_iff a hc]
  refine and_congr_right fun hX => ?_
  rw [hsTorusF_boost a ((mem_hsTorusOmega_iff_of_mem_closedDS hc).2 hX.ne')]
  exact add_left_inj _

/-- **`B̃_a : Ω → Ω`.** -/
def boT (a : ℝ) (σ : HSTorus ζ) : HSTorus ζ :=
  HSTorus.mk ζ (Bo a • σ.val) (boost_one_smul_mem_hsTorusOmega a σ.val_mem)

@[simp] theorem boT_val (a : ℝ) (σ : HSTorus ζ) : (boT a σ).val = Bo a • σ.val := rfl

/-- **`B̃_a` commutes with the deck group `⟨B_ζ⟩`.** -/
theorem boT_smul (a : ℝ) (n : Multiplicative ℤ) (σ : HSTorus ζ) :
    boT a (n • σ) = n • boT a σ :=
  HSTorus.ext (by
    rw [boT_val, HSTorus.val_smul, HSTorus.val_smul, boT_val, Bo_smul_smul, Bo_smul_smul,
      add_comm])

theorem boT_boT (a b : ℝ) (σ : HSTorus ζ) : boT a (boT b σ) = boT (a + b) σ :=
  HSTorus.ext (by rw [boT_val, boT_val, boT_val, Bo_smul_smul])

theorem boT_zero (σ : HSTorus ζ) : boT 0 σ = σ := HSTorus.ext (by rw [boT_val, Bo_zero_smul])

theorem continuous_boT (a : ℝ) : Continuous (boT a : HSTorus ζ → HSTorus ζ) :=
  Continuous.subtype_mk ((continuous_const_smul (Bo a)).comp HSTorus.continuous_val) _

/-- **`β_a`**, the map of the torus `Ω/⟨B_ζ⟩` induced by `B_a`. -/
def boTor (a : ℝ) : Tor ζ → Tor ζ :=
  Quotient.lift (fun σ => orbitMk (Multiplicative ℤ) (boT a σ)) fun x y h => by
    obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) (Quotient.sound h)
    show orbitMk _ (boT a x) = orbitMk _ (boT a (γ • x))
    rw [boT_smul, orbitMk_smul]

@[simp] theorem boTor_orbitMk (a : ℝ) (σ : HSTorus ζ) :
    boTor a (orbitMk (Multiplicative ℤ) σ) = orbitMk (Multiplicative ℤ) (boT a σ) := rfl

theorem boTor_neg_boTor (a : ℝ) (x : Tor ζ) : boTor (-a) (boTor a x) = x := by
  induction x using Quotient.inductionOn with
  | h σ =>
    refine congrArg (orbitMk (Multiplicative ℤ)) ?_
    rw [boT_boT, neg_add_cancel, boT_zero]

theorem boTor_boTor_neg (a : ℝ) (x : Tor ζ) : boTor a (boTor (-a) x) = x := by
  have := boTor_neg_boTor (-a) x
  rwa [neg_neg] at this

theorem continuous_boTor (a : ℝ) : Continuous (boTor a : Tor ζ → Tor ζ) :=
  (continuous_quot_mk.comp (continuous_boT a)).quotient_lift _

/-- `β_a` as a homeomorphism of the torus, with inverse `β_{−a}`. -/
def boTorHomeo (ζ a : ℝ) : Tor ζ ≃ₜ Tor ζ where
  toFun := boTor a
  invFun := boTor (-a)
  left_inv := boTor_neg_boTor a
  right_inv := boTor_boTor_neg a
  continuous_toFun := continuous_boTor a
  continuous_invFun := continuous_boTor (-a)

/-- **`β_a` is an HS-automorphism of the torus.** -/
theorem isIso_boTor (hζ : 0 < ζ) (a : ℝ) :
    (hsTorusQuotient hζ).IsIso (hsTorusQuotient hζ) (boTorHomeo ζ a).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => by simp, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  induction x using Quotient.inductionOn with
  | h σ =>
  obtain ⟨ψ₁, hσ₁, hψ₁, hiso₁⟩ := exists_isIso_hsTorusQuotient hζ σ
  obtain ⟨ψ₂, hσ₂, hψ₂, hiso₂⟩ := exists_isIso_hsTorusQuotient hζ (boT a σ)
  obtain ⟨g, hg⟩ := hiso₁.2 σ hσ₁ (by simp) (hsTorusChart ζ σ) (hsTorusChart_mem ζ σ)
    (by rw [hsTorusChart_source]; trivial) e he (by rw [hψ₁]; exact hxe)
  obtain ⟨g', hg'⟩ := hiso₂.2 (boT a σ) hσ₂ (by simp) (hsTorusChart ζ (boT a σ))
    (hsTorusChart_mem ζ _) (by rw [hsTorusChart_source]; trivial) e' he'
    (by rw [hψ₂]; exact hxe')
  have hg'' : ∀ᶠ y in 𝓝 σ, e' (orbitMk (Multiplicative ℤ) (boT a y)) = g' • Bo a • y.val :=
    ((continuous_boT a).continuousAt.eventually hg').mono fun y hy => by
      rw [hψ₂, hsTorusChart_apply, boT_val] at hy; exact hy
  refine ⟨g' * Bo a * g⁻¹, ?_⟩
  have hev : ∀ᶠ y in 𝓝 σ, e' (boTor a (orbitMk (Multiplicative ℤ) y)) =
      (g' * Bo a * g⁻¹) • e (orbitMk (Multiplicative ℤ) y) := by
    filter_upwards [hg, hg''] with y h1 h2
    rw [hψ₁, hsTorusChart_apply] at h1
    rw [boTor_orbitMk, h2, h1, mul_smul, mul_smul, inv_smul_smul]
  exact (isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ)).nhds_le σ
    (eventually_map.2 hev)

/-! ## 2. The isomorphism `Θ` induced on the two pieces of the gluing -/

theorem IsConj.boTor_mem_K (C : IsConj a u P u' P') {x : Tor ζ} (hx : x ∈ K ζ u) :
    boTor a x ∈ K ζ u' := by
  obtain ⟨σ, hσ, rfl⟩ := hx
  refine ⟨boT a σ, ?_, rfl⟩
  rw [mem_setOf_eq, boT_val, C.u_eq]
  exact (TorusSwap.smul_mem_closure_leafOver_iff (Bo a) u).2 hσ

theorem IsConj.boTor_mem_K_iff (C : IsConj a u P u' P') {x : Tor ζ} :
    boTor a x ∈ K ζ u' ↔ x ∈ K ζ u := by
  refine ⟨fun h => ?_, C.boTor_mem_K⟩
  have := C.symm.boTor_mem_K h
  rwa [boTor_neg_boTor] at this

section Theta

variable (C : IsConj a u P u' P') (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2))
  (hu' : 0 < hsTorusX (u' : HS 2)) (hP : P • (u : HS 2) = u) (hP' : P' • (u' : HS 2) = u')

include C in
/-- `β_a : M₁(u) → M₁(u')`. -/
def mMap (m : M₁ (ζ := ζ) hζ hu) : M₁ (ζ := ζ) hζ hu' :=
  ⟨boTor a (m : Tor ζ), fun h => m.2 (C.boTor_mem_K_iff.1 h)⟩

include C in
/-- `B_a : V(u, P) → V(u', P')`. -/
def vMap (v : V hζ hu hP) : V hζ hu' hP' :=
  ⟨Bo a • (v : HS 2), by
    rcases v.2 with (h | h) | h
    · exact Or.inl (Or.inl ((C.mem_VMinus_iff hu).2 h))
    · exact Or.inl (Or.inr ((C.mem_leaf_iff hu hu').2 h))
    · exact Or.inr ((C.mem_VPlus_iff hu).2 h)⟩

include C hu in
theorem Bo_mem_W {σ : HS 2} (h : σ ∈ W ζ u P) : Bo a • σ ∈ W ζ u' P' := by
  rcases h with h | h
  · exact Or.inl ((C.mem_VMinus_iff hu).2 h)
  · exact Or.inr ((C.mem_VPlus_iff hu).2 h)

include C hu in
/-- **`B_a` commutes with the gluing rule** « the identity on `V₋`, `P` on `V₊` ». -/
theorem q_Bo (σ : HS 2) : q ζ u' P' (Bo a • σ) = Bo a • q ζ u P σ := by
  by_cases h : σ ∈ VPlus ζ u P
  · rw [q_of_mem_VPlus h, q_of_mem_VPlus ((C.mem_VPlus_iff hu).2 h), C.smul_smul]
  · rw [q_of_notMem_VPlus h, q_of_notMem_VPlus fun h' => h ((C.mem_VPlus_iff hu).1 h')]

theorem mMap_j₁ (w : W ζ u P) :
    mMap C hζ hu hu' (j₁ hζ hu w) = j₁ hζ hu' ⟨Bo a • (w : HS 2), Bo_mem_W C hu w.2⟩ := by
  apply Subtype.ext
  show orbitMk (Multiplicative ℤ) (boT a (Q ζ u P w)) = orbitMk (Multiplicative ℤ) (Q ζ u' P' _)
  refine congrArg _ (HSTorus.ext ?_)
  rw [boT_val, val_Q, val_Q]
  exact (q_Bo C hu _).symm

/-- **`Θ`** on the points: `ι₁ m ↦ ι₁ (β_a m)`, `ι₂ v ↦ ι₂ (B_a v)`. -/
def thetaMap : Space hζ hu hP → Space hζ hu' hP' :=
  Causal.Gluing.desc
    (fun m => Causal.Gluing.ι₁ (j₁ hζ hu') (j₂ hζ hu' hP') (mMap C hζ hu hu' m))
    (fun v => Causal.Gluing.ι₂ (j₁ hζ hu') (j₂ hζ hu' hP') (vMap C hζ hu hu' hP hP' v))
    fun w => by
      rw [mMap_j₁, Causal.Gluing.ι₁_j₁]
      rfl

theorem thetaMap_ι₁ (m : M₁ (ζ := ζ) hζ hu) :
    thetaMap C hζ hu hu' hP hP' (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m) =
      Causal.Gluing.ι₁ (j₁ hζ hu') (j₂ hζ hu' hP') (mMap C hζ hu hu' m) := rfl

theorem thetaMap_ι₂ (v : V hζ hu hP) :
    thetaMap C hζ hu hu' hP hP' (Causal.Gluing.ι₂ (j₁ hζ hu) (j₂ hζ hu hP) v) =
      Causal.Gluing.ι₂ (j₁ hζ hu') (j₂ hζ hu' hP') (vMap C hζ hu hu' hP hP' v) := rfl

theorem continuous_mMap : Continuous (mMap C hζ hu hu') :=
  ((continuous_boTor a).comp continuous_subtype_val).subtype_mk _

theorem continuous_vMap : Continuous (vMap C hζ hu hu' hP hP') :=
  ((continuous_const_smul (Bo a)).comp continuous_subtype_val).subtype_mk _

theorem continuous_thetaMap : Continuous (thetaMap C hζ hu hu' hP hP') :=
  Causal.Gluing.continuous_desc
    (Causal.Gluing.continuous_ι₁.comp (continuous_mMap C hζ hu hu'))
    (Causal.Gluing.continuous_ι₂.comp (continuous_vMap C hζ hu hu' hP hP'))

theorem mMap_symm_mMap (m : M₁ (ζ := ζ) hζ hu) :
    mMap C.symm hζ hu' hu (mMap C hζ hu hu' m) = m :=
  Subtype.ext (boTor_neg_boTor a _)

theorem vMap_symm_vMap (v : V hζ hu hP) :
    vMap C.symm hζ hu' hu hP' hP (vMap C hζ hu hu' hP hP' v) = v :=
  Subtype.ext (by
    show Bo (-a) • Bo a • (v : HS 2) = v
    rw [Bo_smul_smul, neg_add_cancel, Bo_zero_smul])

theorem thetaMap_symm_thetaMap (x : Space hζ hu hP) :
    thetaMap C.symm hζ hu' hu hP' hP (thetaMap C hζ hu hu' hP hP' x) = x := by
  rcases Causal.Gluing.exists_ι x with ⟨m, rfl⟩ | ⟨v, rfl⟩
  · rw [thetaMap_ι₁, thetaMap_ι₁, mMap_symm_mMap]
  · rw [thetaMap_ι₂, thetaMap_ι₂, vMap_symm_vMap]

theorem mMap_mMap_symm (m : M₁ (ζ := ζ) hζ hu') :
    mMap C hζ hu hu' (mMap C.symm hζ hu' hu m) = m :=
  Subtype.ext (boTor_boTor_neg a _)

theorem vMap_vMap_symm (v : V hζ hu' hP') :
    vMap C hζ hu hu' hP hP' (vMap C.symm hζ hu' hu hP' hP v) = v :=
  Subtype.ext (by
    show Bo a • Bo (-a) • (v : HS 2) = v
    rw [Bo_smul_smul, add_neg_cancel, Bo_zero_smul])

theorem thetaMap_thetaMap_symm (x : Space hζ hu' hP') :
    thetaMap C hζ hu hu' hP hP' (thetaMap C.symm hζ hu' hu hP' hP x) = x := by
  rcases Causal.Gluing.exists_ι x with ⟨m, rfl⟩ | ⟨v, rfl⟩
  · rw [thetaMap_ι₁, thetaMap_ι₁, mMap_mMap_symm]
  · rw [thetaMap_ι₂, thetaMap_ι₂, vMap_vMap_symm]

/-- **`Θ`**, a homeomorphism between the surgered surfaces of `(u, P)` and
`(B_a u, B_a P B_a⁻¹)`; its inverse is the `Θ` of `B_{−a}`. -/
def theta : Space hζ hu hP ≃ₜ Space hζ hu' hP' where
  toFun := thetaMap C hζ hu hu' hP hP'
  invFun := thetaMap C.symm hζ hu' hu hP' hP
  left_inv := thetaMap_symm_thetaMap C hζ hu hu' hP hP'
  right_inv := thetaMap_thetaMap_symm C hζ hu hu' hP hP'
  continuous_toFun := continuous_thetaMap C hζ hu hu' hP hP'
  continuous_invFun := continuous_thetaMap C.symm hζ hu' hu hP' hP

/-- `β_a : M₁(u) ≃ₜ M₁(u')`. -/
def mHomeo : M₁ (ζ := ζ) hζ hu ≃ₜ M₁ (ζ := ζ) hζ hu' where
  toFun := mMap C hζ hu hu'
  invFun := mMap C.symm hζ hu' hu
  left_inv := mMap_symm_mMap C hζ hu hu'
  right_inv := mMap_mMap_symm C hζ hu hu'
  continuous_toFun := continuous_mMap C hζ hu hu'
  continuous_invFun := continuous_mMap C.symm hζ hu' hu

/-- `B_a : V(u, P) ≃ₜ V(u', P')`. -/
def vHomeo : V hζ hu hP ≃ₜ V hζ hu' hP' where
  toFun := vMap C hζ hu hu' hP hP'
  invFun := vMap C.symm hζ hu' hu hP' hP
  left_inv := vMap_symm_vMap C hζ hu hu' hP hP'
  right_inv := vMap_vMap_symm C hζ hu hu' hP hP'
  continuous_toFun := continuous_vMap C hζ hu hu' hP hP'
  continuous_invFun := continuous_vMap C.symm hζ hu' hu hP' hP

theorem isIso_mHomeo :
    ((hsTorusQuotient hζ).restrictTo (M₁ hζ hu)).IsIso
      ((hsTorusQuotient hζ).restrictTo (M₁ hζ hu'))
      (mHomeo C hζ hu hu').toOpenPartialHomeomorph := by
  refine ⟨fun x _ => by simp [SingularHSStructure.restrictTo], fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  obtain ⟨e₀', he₀', h', rfl⟩ := he'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe hxe'
  obtain ⟨g, hg⟩ := (isIso_boTor hζ a).2 (x : Tor ζ) trivial (by simp) e₀ he₀ hxe e₀' he₀' hxe'
  exact ⟨g, continuous_subtype_val.continuousAt.eventually hg⟩

theorem isIso_vHomeo :
    ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo (V hζ hu hP)).IsIso
      ((SingularHSStructure.ofHSSurface (HS 2)).restrictTo (V hζ hu' hP'))
      (vHomeo C hζ hu hu' hP hP').toOpenPartialHomeomorph := by
  refine ⟨fun x _ => by simp [SingularHSStructure.restrictTo, SingularHSStructure.ofHSSurface],
    fun x _ _ e he hxe e' he' hxe' => ⟨Bo a, Eventually.of_forall fun y => ?_⟩⟩
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  obtain ⟨e₀', he₀', h', rfl⟩ := he'
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2] at he₀ he₀'
  subst he₀ he₀'
  rfl

/-- **`Θ` is an HS-isomorphism.** -/
theorem isIso_theta :
    (surgered hζ hu hP).IsIso (surgered hζ hu' hP')
      (theta C hζ hu hu' hP hP').toOpenPartialHomeomorph := by
  haveI := nonempty_V hζ hu hP
  haveI := nonempty_V hζ hu' hP'
  refine PosposIso.isIso_of_eventuallyEq fun x _ => ?_
  rcases Causal.Gluing.exists_ι x with ⟨m, rfl⟩ | ⟨v, rfl⟩
  · haveI : Nonempty (M₁ (ζ := ζ) hζ hu) := ⟨m⟩
    haveI : Nonempty (M₁ (ζ := ζ) hζ hu') := ⟨mMap C hζ hu hu' m⟩
    refine ⟨(ι₁Hom hζ hu hP).symm.trans
      ((mHomeo C hζ hu hu').toOpenPartialHomeomorph.trans (ι₁Hom hζ hu' hP')),
      (isIso_ι₁Hom hζ hu hP).symm.trans
        ((isIso_mHomeo C hζ hu hu').trans (isIso_ι₁Hom hζ hu' hP')), ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ]
      exact mem_range_self m
    · rw [← (PosposIso.isOpenEmbedding_ι₁S hζ hu hP).map_nhds_eq m]
      refine eventually_map.2 (Eventually.of_forall fun m' => ?_)
      have hl : (ι₁Hom hζ hu hP).symm (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m') = m' := by
        have := (ι₁Hom hζ hu hP).left_inv (x := m') (by
          rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
        rwa [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hl]
      rfl
  · refine ⟨(ι₂Hom hζ hu hP).symm.trans
      ((vHomeo C hζ hu hu' hP hP').toOpenPartialHomeomorph.trans (ι₂Hom hζ hu' hP')),
      (isIso_ι₂Hom hζ hu hP).symm.trans
        ((isIso_vHomeo C hζ hu hu' hP hP').trans (isIso_ι₂Hom hζ hu' hP')), ?_, ?_⟩
    · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        IsOpenEmbedding.toOpenPartialHomeomorph_target,
        IsOpenEmbedding.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ]
      exact mem_range_self v
    · rw [← (PosposIso.isOpenEmbedding_ι₂S hζ hu hP).map_nhds_eq v]
      refine eventually_map.2 (Eventually.of_forall fun v' => ?_)
      have hl : (ι₂Hom hζ hu hP).symm (Causal.Gluing.ι₂ (j₁ hζ hu) (j₂ hζ hu hP) v') = v' := by
        have := (ι₂Hom hζ hu hP).left_inv (x := v') (by
          rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial)
        rwa [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hl]
      rfl

end Theta

/-! ## 3. What `Θ` carries -/

section Carries

variable (C : IsConj a u P u' P') (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2))
  (hu' : 0 < hsTorusX (u' : HS 2)) (hP : P • (u : HS 2) = u) (hP' : P' • (u' : HS 2) = u')

include C in
theorem IsConj.ne {v : HS.piece 2 .bdPlus} (hv : v ≠ u) : Bo a • v ≠ u' := fun h =>
  hv (smul_left_cancel (Bo a) (h.trans C.u_eq))

/-- **`Θ` carries the point `ℓpt v` of the cut leaf to `ℓpt (B_a v)`.** -/
theorem theta_leafPt {v : HS.piece 2 .bdPlus} (hv : v ≠ u) :
    theta C hζ hu hu' hP hP' (PosposClosedLeaves.leafPt hζ hu hP v hv) =
      PosposClosedLeaves.leafPt hζ hu' hP' (Bo a • v) (C.ne hv) := by
  show Causal.Gluing.ι₂ _ _ (vMap C hζ hu hu' hP hP' (ℓV hζ hu hP v hv)) = _
  refine congrArg _ (Subtype.ext ?_)
  show Bo a • (pairPt u v hv.symm : HS 2) = (pairPt u' (Bo a • v) (C.ne hv).symm : HS 2)
  have h1 : Bo a • (pairPt u v hv.symm : HS 2) =
      ((Bo a • pairPt u v hv.symm : HS.piece 2 .deSitter) : HS 2) := rfl
  rw [h1, smul_pairPt, pairPt_congr _ C.u_eq.symm rfl]

/-- **`Θ` carries the cut leaf onto the cut leaf.** -/
theorem theta_image_cutLeaf :
    theta C hζ hu hu' hP hP' '' (k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u}) =
      k₂ hζ hu' hP' '' {v | (v : HS 2) ∈ leaf u'} := by
  ext x
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨vMap C hζ hu hu' hP hP' v, (C.mem_leaf_iff hu hu').2 hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    refine ⟨_, ⟨vMap C.symm hζ hu' hu hP' hP v, (C.symm.mem_leaf_iff hu' hu).2 hv, rfl⟩, ?_⟩
    exact congrArg (k₂ hζ hu' hP') (vMap_vMap_symm C hζ hu hu' hP hP' v)

include C hu in
theorem inBand_Bo {σ : HS 2} (h : InBand ζ u σ) : InBand ζ u' (Bo a • σ) := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨boost_one_smul_mem_hsTorusOmega a h0, ?_, ?_⟩ <;>
    rw [C.F_eq hu, hsTorusF_boost a h0] <;> linarith

theorem theta_bandMap {σ : HS 2} (h : InBand ζ u σ) :
    theta C hζ hu hu' hP hP' (bandMap hζ hu hP (bandPt h)) =
      bandMap hζ hu' hP' (bandPt (inBand_Bo C hu h)) := rfl

theorem theta_mem_dsBand {p : Space hζ hu hP} (hp : p ∈ dsBand hζ hu hP) :
    theta C hζ hu hu' hP hP' p ∈ dsBand hζ hu' hP' := by
  rcases hp with ⟨v, rfl⟩ | ⟨σ, hd, hX, h, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨Bo a • σ, (HS.smul_mem_piece_iff _).2 hd,
      (X_Bo_pos_iff a (mem_closedDS_of_mem_deSitter hd)).2 hX, inBand_Bo C hu h, rfl⟩

/-- **`Θ` carries the surgered de Sitter region onto the surgered de Sitter region.** -/
theorem theta_image_dsBand :
    theta C hζ hu hu' hP hP' '' dsBand hζ hu hP = dsBand hζ hu' hP' := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact theta_mem_dsBand C hζ hu hu' hP hP' hp
  · intro p hp
    exact ⟨_, theta_mem_dsBand C.symm hζ hu' hu hP' hP hp,
      (theta C hζ hu hu' hP hP').apply_symm_apply p⟩

/-- **`Θ` carries the oriented leaf relation of `𝓕₂` to itself, both ways.** -/
theorem theta_isoFutLeafRel_iff {x y : Space hζ hu hP} :
    (surgered hζ hu' hP').IsoFutLeafRel 1 (theta C hζ hu hu' hP hP' x)
        (theta C hζ hu hu' hP hP' y) ↔ (surgered hζ hu hP).IsoFutLeafRel 1 x y := by
  refine ⟨fun h => ?_, fun h => (isIso_theta C hζ hu hu' hP hP').isoFutLeafRel_map (one_pow 2) rfl h⟩
  have := (isIso_theta C.symm hζ hu' hu hP' hP).isoFutLeafRel_map (one_pow 2) rfl h
  have e : ∀ z, theta C.symm hζ hu' hu hP' hP (theta C hζ hu hu' hP hP' z) = z :=
    thetaMap_symm_thetaMap C hζ hu hu' hP hP'
  simp only [Homeomorph.toOpenPartialHomeomorph_apply, e] at this
  exact this

/-- **`Θ` carries the leaves of `𝓕₂` onto the leaves of `𝓕₂`.** -/
theorem theta_image_isoFolLeaf (x : Space hζ hu hP) :
    theta C hζ hu hu' hP hP' '' (surgered hζ hu hP).isoFolLeaf 1 x =
      (surgered hζ hu' hP').isoFolLeaf 1 (theta C hζ hu hu' hP hP' x) :=
  (isIso_theta C hζ hu hu' hP hP').image_isoFolLeaf (one_pow 2) rfl rfl x

theorem theta_mem_regPiece {k : HSPiece} {x : Space hζ hu hP}
    (hx : x ∈ (surgered hζ hu hP).regPiece k) :
    theta C hζ hu hu' hP hP' x ∈ (surgered hζ hu' hP').regPiece k :=
  PosposLeafEnds.mem_regPiece_of_isIso (isIso_theta C hζ hu hu' hP hP') (mem_univ x) hx

theorem theta_futRay {p : Space hζ hu hP} {c : ℝ → Space hζ hu hP} {s t : ℝ}
    (h : FutRay hζ hu hP p c s t) :
    FutRay hζ hu' hP' (theta C hζ hu hu' hP hP' p) (theta C hζ hu hu' hP hP' ∘ c) s t := by
  refine ⟨h.lt, fun r hr => (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2 (h.rel r hr),
    fun r hr => ?_, fun r hr r' hr' hle =>
      (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2 (h.mono r hr r' hr' hle)⟩
  obtain ⟨m, hm⟩ := h.mem r hr
  exact ⟨mMap C hζ hu hu' m, by rw [Function.comp_apply, ← hm]; rfl⟩

theorem theta_pastRay {p : Space hζ hu hP} {c : ℝ → Space hζ hu hP} {s t : ℝ}
    (h : PastRay hζ hu hP p c s t) :
    PastRay hζ hu' hP' (theta C hζ hu hu' hP hP' p) (theta C hζ hu hu' hP hP' ∘ c) s t := by
  refine ⟨h.lt, fun r hr => (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2 (h.rel r hr),
    fun r hr => ?_, fun r hr r' hr' hle =>
      (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2 (h.mono r hr r' hr' hle)⟩
  obtain ⟨m, hm⟩ := h.mem r hr
  exact ⟨mMap C hζ hu hu' m, by rw [Function.comp_apply, ← hm]; rfl⟩

end Carries

/-! ## 4. The ends of a leaf, for any `(u, P)` -/

section Ends

variable (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)

/-- The future `1`-leaf from `p` runs to a photon of `regPiece .bdPlus`
(`GX.PosposLeafEvery.FutPhoton` for any `(u, P)`). -/
def FutPhotonAt (p : Space hζ hu hP) : Prop :=
  ∃ q ∈ (surgered hζ hu hP).regPiece .bdPlus, RunsTo hζ hu hP p q

/-- The past `1`-leaf from `p` runs to a photon of `regPiece .bdMinus`
(`GX.PosposLeafEvery.PastPhoton` for any `(u, P)`). -/
def PastPhotonAt (p : Space hζ hu hP) : Prop :=
  ∃ q ∈ (surgered hζ hu hP).regPiece .bdMinus, ComesFrom hζ hu hP p q

/-- The leaf of `p` passes the point `ℓpt w` of the cut leaf with `P w = B_ζ u`
(`GX.PosposLeafEvery.FutExceptional` for any `(u, P)`). -/
def FutExceptionalAt (p : Space hζ hu hP) : Prop :=
  ∃ w, ∃ hw : w ≠ u, P • w = Bo ζ • u ∧
    ((surgered hζ hu hP).IsoFutLeafRel 1 p (PosposClosedLeaves.leafPt hζ hu hP w hw) ∨
      (surgered hζ hu hP).IsoFutLeafRel 1 (PosposClosedLeaves.leafPt hζ hu hP w hw) p)

/-- The leaf of `p` passes the point `ℓpt w` of the cut leaf with `B_ζ w = u`
(`GX.PosposLeafEvery.PastExceptional` for any `(u, P)`). -/
def PastExceptionalAt (p : Space hζ hu hP) : Prop :=
  ∃ w, ∃ hw : w ≠ u, Bo ζ • w = u ∧
    ((surgered hζ hu hP).IsoFutLeafRel 1 (PosposClosedLeaves.leafPt hζ hu hP w hw) p ∨
      (surgered hζ hu hP).IsoFutLeafRel 1 p (PosposClosedLeaves.leafPt hζ hu hP w hw))

end Ends

section EndsTransport

variable (C : IsConj a u P u' P') (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2))
  (hu' : 0 < hsTorusX (u' : HS 2)) (hP : P • (u : HS 2) = u) (hP' : P' • (u' : HS 2) = u')

theorem theta_futPhotonAt {p : Space hζ hu hP} (h : FutPhotonAt hζ hu hP p) :
    FutPhotonAt hζ hu' hP' (theta C hζ hu hu' hP hP' p) := by
  obtain ⟨q, hq, c, s, t, hc, hT⟩ := h
  exact ⟨_, theta_mem_regPiece C hζ hu hu' hP hP' hq, _, s, t, theta_futRay C hζ hu hu' hP hP' hc,
    ((theta C hζ hu hu' hP hP').continuous.tendsto q).comp hT⟩

theorem theta_pastPhotonAt {p : Space hζ hu hP} (h : PastPhotonAt hζ hu hP p) :
    PastPhotonAt hζ hu' hP' (theta C hζ hu hu' hP hP' p) := by
  obtain ⟨q, hq, c, s, t, hc, hT⟩ := h
  exact ⟨_, theta_mem_regPiece C hζ hu hu' hP hP' hq, _, s, t, theta_pastRay C hζ hu hu' hP hP' hc,
    ((theta C hζ hu hu' hP hP').continuous.tendsto q).comp hT⟩

theorem theta_futExceptionalAt {p : Space hζ hu hP} (h : FutExceptionalAt hζ hu hP p) :
    FutExceptionalAt hζ hu' hP' (theta C hζ hu hu' hP hP' p) := by
  obtain ⟨w, hw, he, h⟩ := h
  refine ⟨Bo a • w, C.ne hw, ?_, ?_⟩
  · rw [C.smul_smul', he, C.u_eq, Bo_smul_smul', Bo_smul_smul', add_comm]
  · rw [← theta_leafPt C hζ hu hu' hP hP' hw]
    exact h.imp (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2
      (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2

theorem theta_pastExceptionalAt {p : Space hζ hu hP} (h : PastExceptionalAt hζ hu hP p) :
    PastExceptionalAt hζ hu' hP' (theta C hζ hu hu' hP hP' p) := by
  obtain ⟨w, hw, he, h⟩ := h
  refine ⟨Bo a • w, C.ne hw, ?_, ?_⟩
  · rw [Bo_smul_smul', add_comm, ← Bo_smul_smul', he, C.u_eq]
  · rw [← theta_leafPt C hζ hu hu' hP hP' hw]
    exact h.imp (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2
      (theta_isoFutLeafRel_iff C hζ hu hu' hP hP').2

end EndsTransport

/-! ## 5. The normal form: every photon over `I` is `B_a baseU`, every parabolic fixing it is
`B_a P_λ B_a⁻¹` -/

theorem F_Bo_baseU (a : ℝ) : 0 < hsTorusX ((Bo a • baseU : HS.piece 2 .bdPlus) : HS 2) ∧
    hsTorusF ((Bo a • baseU : HS.piece 2 .bdPlus) : HS 2) = 2 * a := boost_baseU a

/-- A photon over `I` is determined by `F`. -/
theorem eq_of_F_eq {w w' : HS.piece 2 .bdPlus} (hw : 0 < hsTorusX (w : HS 2))
    (hw' : 0 < hsTorusX (w' : HS 2)) (h : hsTorusF (w : HS 2) = hsTorusF (w' : HS 2)) : w = w' := by
  obtain ⟨s, hs, rfl⟩ := PosposLeaf.exists_window hw
  obtain ⟨t, ht, rfl⟩ := PosposLeaf.exists_window hw'
  rw [(window_bdPt hs).2, (window_bdPt ht).2] at h
  rw [strictMonoOn_angF.injOn hs ht h]

/-- **(1), the photon**: `u = B_a baseU` with `a = F(u)/2`, for every photon `u` over `I`. -/
theorem eq_Bo_baseU (hu : 0 < hsTorusX (u : HS 2)) :
    u = Bo (hsTorusF (u : HS 2) / 2) • baseU := by
  obtain ⟨h1, h2⟩ := F_Bo_baseU (hsTorusF (u : HS 2) / 2)
  exact eq_of_F_eq hu h1 (by rw [h2]; ring)

theorem parab_injective : Function.Injective PosposGlue.parab := by
  intro l l' h
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h0 := congrArg pslEquivLorentz.symm h
  rw [pslEquivLorentz_symm_parab, pslEquivLorentz_symm_parab] at h0
  have h1 := congrArg (fun g : PSL(2, ℝ) => g • RP1.mk Complex.I) h0
  simp only [pslMk_smul] at h1
  rw [slUpper_smul_mk _ hI, slUpper_smul_mk _ hI] at h1
  have hne : ∀ x : ℝ, (⟨Complex.I.re + x * Complex.I.im, Complex.I.im⟩ : ℂ) ≠ 0 := fun x h => by
    have := congrArg Complex.im h
    simp at this
  obtain ⟨c, hc⟩ := (RP1.mk_eq_mk_iff (hne _) (hne _)).1 h1
  have h2 := congrArg Complex.im hc
  have h3 := congrArg Complex.re hc
  simp at h2 h3
  rw [← h2] at h3
  linarith

/-- **The parabolic `B_a P_λ B_a⁻¹` at the photon `u`**, `a = F(u)/2`. -/
def parabAt (u : HS.piece 2 .bdPlus) (l : ℝ) : Causal.Flat.lorentz 2 :=
  Bo (hsTorusF (u : HS 2) / 2) * PosposGlue.parab l * (Bo (hsTorusF (u : HS 2) / 2))⁻¹

theorem parabAt_injective (u : HS.piece 2 .bdPlus) : Function.Injective (parabAt u) := by
  intro l l' h
  exact parab_injective (mul_left_cancel (mul_right_cancel h))

theorem isConj_parabAt (hu : 0 < hsTorusX (u : HS 2)) (l : ℝ) :
    IsConj (hsTorusF (u : HS 2) / 2) baseU (PosposGlue.parab l) u (parabAt u l) :=
  ⟨eq_Bo_baseU hu, rfl⟩

theorem parab_smul_baseU' (l : ℝ) : PosposGlue.parab l • baseU = baseU := Subtype.ext (parab_smul_baseU l)

theorem parabAt_smul (hu : 0 < hsTorusX (u : HS 2)) (l : ℝ) :
    parabAt u l • (u : HS 2) = u := by
  have C := isConj_parabAt hu l
  have h := C.smul_smul' baseU
  rw [parab_smul_baseU', ← C.u_eq] at h
  exact congrArg Subtype.val h

/-- `IsParabolic` is invariant under conjugation. -/
theorem isParabolic_conj_iff (c g : PSL(2, ℝ)) :
    PSL2.IsParabolic (c * g * c⁻¹) ↔ PSL2.IsParabolic g := by
  unfold PSL2.IsParabolic
  rw [PSL2.trSq_conj, ne_eq, ne_eq, conj_eq_one_iff]

theorem isParabolic_parabAt_iff (u : HS.piece 2 .bdPlus) (l : ℝ) :
    PSL2.IsParabolic (pslEquivLorentz.symm (parabAt u l)) ↔ l ≠ 0 := by
  rw [parabAt, map_mul, map_mul, map_inv, isParabolic_conj_iff, pslEquivLorentz_symm_parab]
  constructor
  · rintro h rfl
    apply h.2
    rw [mul_zero, neg_zero, slUpper_zero]
    rfl
  · intro h
    exact PSL2.isParabolic_slUpper (neg_ne_zero.2 (mul_ne_zero two_ne_zero h))

/-- **The parabolic elements fixing `baseU = [1 : 0]` are the `P_λ`.** -/
theorem exists_parab_of_baseU {Q : Causal.Flat.lorentz 2} (hQ : Q • baseU = baseU)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm Q)) : ∃ l, Q = PosposGlue.parab l := by
  obtain ⟨g, hg⟩ := pslMk_surjective (pslEquivLorentz.symm Q)
  have hQg : Q = spinLorentz g := by
    rw [← pslEquivLorentz_mk, hg, MulEquiv.apply_symm_apply]
  have hfix : g • RP1.mk 1 = RP1.mk 1 := by
    have h1 : (1 : RP1) = RP1.mk 1 := by
      have := RP1.mk_circle 1
      rw [Circle.coe_one, one_pow] at this
      exact this.symm
    rw [hQg, baseU, spinLorentz_smul_bdPlus] at hQ
    rw [← h1]
    exact rp1ToBdPlus.injective hQ
  rw [RP1.sl_smul_mk _ one_ne_zero, RP1.mk_eq_mk_iff (slLin_ne_zero g one_ne_zero) one_ne_zero]
    at hfix
  obtain ⟨c, hc⟩ := hfix
  rw [slLin_apply] at hc
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp only [Complex.one_im, Complex.one_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    mul_one, mul_zero, add_zero] at him hre
  have htr := hpar.1
  rw [← hg, PSL2.trSq_mk, Matrix.trace_fin_two] at htr
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  set p := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 with hp
  set q := (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 with hq
  set r := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 with hr
  set s := (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 with hs
  have hc0 : c ≠ 0 := fun h => by rw [h, zero_mul] at hre; exact one_ne_zero hre
  have hr0 : r = 0 := (mul_eq_zero.1 him.symm).resolve_left hc0
  rw [hr0, mul_zero, sub_zero] at hdet
  have hps : p = s := by
    have : (p - s) ^ 2 = 0 := by linear_combination htr - 4 * hdet
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  have hpp : (p - 1) * (p + 1) = 0 := by rw [← hps] at hdet; linear_combination hdet
  have key : ∀ x : ℝ, pslMk g = pslMk (slUpper x) → ∃ l, Q = PosposGlue.parab l := fun x h => by
    refine ⟨-x / 2, ?_⟩
    rw [hQg, PosposGlue.parab, ← pslEquivLorentz_mk, h, pslEquivLorentz_mk]
    congr 2
    ring
  rcases mul_eq_zero.1 hpp with h | h
  · have hp1 : p = 1 := by linarith
    refine key q (congrArg _ ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slUpper, ← hp, ← hq, ← hr, ← hs, hr0, ← hps, hp1]
  · have hp1 : p = -1 := by linarith
    refine key (-q) ?_
    rw [← pslMk_neg]
    refine congrArg _ ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slUpper, ← hp, ← hq, ← hr, ← hs, hr0, ← hps, hp1]

/-- **(1), the parabolic**: a parabolic `P` fixing `u` is `B_a P_λ B_a⁻¹`, `a = F(u)/2`. -/
theorem exists_parabAt (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) : ∃ l, P = parabAt u l := by
  set b := hsTorusF (u : HS 2) / 2 with hb
  have hP' : P • u = u := Subtype.ext hP
  have hQ : ((Bo b)⁻¹ * P * Bo b) • baseU = baseU := by
    rw [mul_smul, mul_smul, ← eq_Bo_baseU hu, hP', inv_smul_eq_iff]
    exact eq_Bo_baseU hu
  have hQp : PSL2.IsParabolic (pslEquivLorentz.symm ((Bo b)⁻¹ * P * Bo b)) := by
    have := (isParabolic_conj_iff (pslEquivLorentz.symm (Bo b))⁻¹ (pslEquivLorentz.symm P)).2 hpar
    rwa [inv_inv, ← map_inv, ← map_mul, ← map_mul] at this
  obtain ⟨l, hl⟩ := exists_parab_of_baseU hQ hQp
  exact ⟨l, by rw [parabAt, ← hl, ← hb]; group⟩

open Classical in
/-- **THE `λ` of `(u, P)`**: the `l` with `P = B_a P_l B_a⁻¹`, `a = F(u)/2`; `0` when there is none
(there is one, not `0`, as soon as `P` is a parabolic fixing `u`: `lam_spec`). -/
def lam (u : HS.piece 2 .bdPlus) (P : Causal.Flat.lorentz 2) : ℝ :=
  if h : ∃ l, P = parabAt u l then h.choose else 0

theorem lam_parabAt (u : HS.piece 2 .bdPlus) (l : ℝ) : lam u (parabAt u l) = l := by
  have h : ∃ l', parabAt u l = parabAt u l' := ⟨l, rfl⟩
  rw [lam, dif_pos h]
  exact (parabAt_injective u h.choose_spec).symm

/-- **(1)** For `u` over `I` and `P` a parabolic fixing `u`: `P = B_a P_λ B_a⁻¹` with `λ = lam u P`,
`a = F(u)/2`; `λ ≠ 0`; and no other `l` has this property. -/
theorem lam_spec (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) :
    P = Bo (hsTorusF (u : HS 2) / 2) * PosposGlue.parab (lam u P) *
        (Bo (hsTorusF (u : HS 2) / 2))⁻¹ ∧
      lam u P ≠ 0 ∧
      ∀ l, P = Bo (hsTorusF (u : HS 2) / 2) * PosposGlue.parab l *
        (Bo (hsTorusF (u : HS 2) / 2))⁻¹ → l = lam u P := by
  obtain ⟨l, rfl⟩ := exists_parabAt hu hP hpar
  rw [lam_parabAt]
  exact ⟨rfl, (isParabolic_parabAt_iff u l).1 hpar, fun l' h => (parabAt_injective u h).symm⟩

/-- **What « parabolic » says**: `P` is a parabolic fixing `u` iff `P = B_a P_l B_a⁻¹` for some
`l ≠ 0`. -/
theorem parabolic_fixing_iff (hu : 0 < hsTorusX (u : HS 2)) :
    (P • (u : HS 2) = u ∧ PSL2.IsParabolic (pslEquivLorentz.symm P)) ↔
      ∃ l, l ≠ 0 ∧ P = parabAt u l := by
  constructor
  · rintro ⟨hP, hpar⟩
    obtain ⟨h1, h2, -⟩ := lam_spec hu hP hpar
    exact ⟨_, h2, h1⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨parabAt_smul hu l, (isParabolic_parabAt_iff u l).2 hl⟩

theorem parabAt_Bo (hu : 0 < hsTorusX (u : HS 2)) (b l : ℝ) :
    parabAt (Bo b • u) l = Bo b * parabAt u l * (Bo b)⁻¹ := by
  have hF : hsTorusF ((Bo b • u : HS.piece 2 .bdPlus) : HS 2) / 2 =
      b + hsTorusF (u : HS 2) / 2 := by
    rw [coe_smul_piece, hsTorusF_boost b (mem_omega hu)]; ring
  rw [parabAt, parabAt, hF, Bo, boost_one_add]
  group

/-- **`λ` is unchanged by every boost `B_b`**, in particular by the deck transformation `B_ζ` of the
torus: `(B_b u, B_b P B_b⁻¹)` and `(u, P)` have the same `λ`. -/
theorem lam_Bo (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) (b : ℝ) :
    lam (Bo b • u) (Bo b * P * (Bo b)⁻¹) = lam u P := by
  obtain ⟨l, rfl⟩ := exists_parabAt hu hP hpar
  rw [← parabAt_Bo hu, lam_parabAt, lam_parabAt]

/-- **A parabolic fixes one photon of `∂ℍ²₊`**: `P` determines `u`. -/
theorem eq_of_parabolic_fixes (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) {w : HS.piece 2 .bdPlus}
    (hw : P • (w : HS 2) = w) : w = u := by
  obtain ⟨l, rfl⟩ := exists_parabAt hu hP hpar
  have hl := (isParabolic_parabAt_iff u l).1 hpar
  set b := hsTorusF (u : HS 2) / 2 with hb
  have hw' : PosposGlue.parab l • (Bo b)⁻¹ • w = (Bo b)⁻¹ • w := by
    have h : parabAt u l • w = w := Subtype.ext hw
    rw [parabAt, mul_smul, mul_smul, ← hb, ← eq_inv_smul_iff] at h
    exact h
  have key : (Bo b)⁻¹ • w = baseU := by
    obtain ⟨z, hz, hzw⟩ : ∃ z : ℂ, z ≠ 0 ∧ rp1ToBdPlus (RP1.mk z) = (Bo b)⁻¹ • w :=
      ⟨RP1.rep _, RP1.rep_ne_zero _, by
        rw [RP1.mk_rep (rp1ToBdPlus.symm ((Bo b)⁻¹ • w)), Homeomorph.apply_symm_apply]⟩
    rw [← hzw, PosposGlue.parab, spinLorentz_smul_bdPlus, slUpper_smul_mk _ hz] at hw'
    have hne : (⟨z.re + -(2 * l) * z.im, z.im⟩ : ℂ) ≠ 0 := by
      have := slLin_ne_zero (slUpper (-(2 * l))) hz
      rw [slLin_apply] at this
      simpa [slUpper] using this
    obtain ⟨c, hc⟩ := (RP1.mk_eq_mk_iff hne hz).1 (rp1ToBdPlus.injective hw')
    have him := congrArg Complex.im hc
    have hre := congrArg Complex.re hc
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] at him hre
    have h0 : z.im = 0 := by
      by_contra h
      have hc1 : c = 1 := by
        have : (c - 1) * z.im = 0 := by linear_combination -him
        linarith [(mul_eq_zero.1 this).resolve_right h]
      rw [hc1] at hre
      have : l * z.im = 0 := by linear_combination hre / 2
      exact (mul_ne_zero hl h) this
    rw [← hzw, baseU]
    refine congrArg _ ?_
    have h1 : (1 : RP1) = RP1.mk 1 := by
      have := RP1.mk_circle 1
      rw [Circle.coe_one, one_pow] at this
      exact this.symm
    rw [h1]
    exact ((RP1.mk_eq_mk_iff one_ne_zero hz).2 ⟨z.re, by
      apply Complex.ext <;> simp [h0]⟩).symm
  rw [inv_smul_eq_iff] at key
  rw [key, ← eq_Bo_baseU hu]

/-! ### Why « parabolic » is a hypothesis -/

/-- The hyperbolic `diag (2, 1/2)`. -/
def slHyp : SL(2, ℝ) := slDiag (Units.mk0 2 two_ne_zero)

/-- **`P u = u` alone allows hyperbolic elements**: `spinLorentz (diag (2, 1/2))` fixes `baseU`,
is hyperbolic, and is no `P_l`; so the surgery of DEC-296 is defined for it (`GX.PosposGlue.Space`)
and it has no `λ`. -/
theorem hyperbolic_fixes_baseU :
    spinLorentz slHyp • (baseU : HS 2) = baseU ∧
      PSL2.IsHyperbolic (pslEquivLorentz.symm (spinLorentz slHyp)) ∧
      ¬ PSL2.IsParabolic (pslEquivLorentz.symm (spinLorentz slHyp)) ∧
      ∀ l, spinLorentz slHyp ≠ parabAt baseU l := by
  have e : pslEquivLorentz.symm (spinLorentz slHyp) = pslMk slHyp := by
    rw [← pslEquivLorentz_mk, MulEquiv.symm_apply_apply]
  have hh : PSL2.IsHyperbolic (pslEquivLorentz.symm (spinLorentz slHyp)) := by
    rw [e]
    exact PSL2.isHyperbolic_slDiag (by simp [Units.val_mk0])
  have hnp : ¬ PSL2.IsParabolic (pslEquivLorentz.symm (spinLorentz slHyp)) := fun h =>
    (ne_of_gt hh) h.1
  refine ⟨?_, hh, hnp, fun l h => ?_⟩
  · rw [baseU, spinLorentz_smul_rp1ToBdPlus]
    congr 2
    have h1 : (1 : RP1) = RP1.mk 1 := by
      have := RP1.mk_circle 1
      rw [Circle.coe_one, one_pow] at this
      exact this.symm
    rw [h1, RP1.sl_smul_mk _ one_ne_zero,
      RP1.mk_eq_mk_iff (slLin_ne_zero _ one_ne_zero) one_ne_zero]
    refine ⟨1 / 2, ?_⟩
    rw [slLin_apply]
    apply Complex.ext <;> simp [slHyp, slDiag]
  · have h1 : PSL2.trSq (pslEquivLorentz.symm (parabAt baseU l)) = 4 := by
      rw [parabAt, map_mul, map_mul, map_inv, PSL2.trSq_conj, pslEquivLorentz_symm_parab,
        PSL2.trSq_mk, Matrix.trace_fin_two]
      simp [slUpper]
      norm_num
    rw [← h] at h1
    exact (ne_of_gt hh) h1

/-! ## 6. The surgery at `(u, P)`, `λ = lam u P` -/

section General

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M}
  {B : SingularHSStructure N}

theorem dsPart_eq_of_sing (hA : A.sing = ∅) : A.dsPart = A.regPiece .deSitter := by
  have : A.singPiece .deSitter = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨L, _, K, hL, -⟩ := hx
    have := hL.mem_sing
    rw [hA] at this
    exact this
  rw [SingularHSStructure.dsPart, this, union_empty]
  rfl

/-- **An HS-isomorphism between regular surfaces carries the de Sitter regions onto the de Sitter
regions.** -/
theorem dsRegions_image (Φ : M ≃ₜ N) (hΦ : A.IsIso B Φ.toOpenPartialHomeomorph) (hA : A.sing = ∅)
    (hB : B.sing = ∅) : B.dsRegions = (fun U => Φ '' U) '' A.dsRegions := by
  have hds : Φ '' A.dsPart = B.dsPart := by
    rw [dsPart_eq_of_sing hA, dsPart_eq_of_sing hB]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact PosposLeafEnds.mem_regPiece_of_isIso hΦ (mem_univ x) hx
    · intro y hy
      exact ⟨Φ.symm y, PosposLeafEnds.mem_regPiece_of_isIso hΦ.symm (mem_univ y) hy,
        Φ.apply_symm_apply y⟩
  ext U
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← hds] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← hds]; exact Φ.image_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨Φ x, hds ▸ mem_image_of_mem _ hx, by
      rw [← hds]; exact Φ.image_connectedComponentIn hx⟩

end General

section Surgery

variable (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
  (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P))

include hu hP hpar in
theorem isConj_lam :
    IsConj (hsTorusF (u : HS 2) / 2) baseU (PosposGlue.parab (lam u P)) u P :=
  ⟨eq_Bo_baseU hu, (lam_spec hu hP hpar).1⟩

/-- **(2) `Θ`**: the surgered surface at `baseU`, `P_λ`, `λ = lam u P`, is homeomorphic to the one
at `(u, P)`, by the map induced by `B_a`, `a = F(u)/2`, on both pieces. -/
def Theta : Sp hζ (lam u P) ≃ₜ Space hζ hu hP :=
  theta (isConj_lam hu hP hpar) hζ hsTorusX_baseU hu (parab_smul_baseU (lam u P)) hP

/-- **(2), all of it.** `Θ` is an HS-isomorphism; it is `ι₁ [σ] ↦ ι₁ [B_a σ]` on the torus piece and
`ι₂ σ ↦ ι₂ (B_a σ)` on the strip; it carries the cut leaf onto the cut leaf and its point `ℓpt v`
to `ℓpt (B_a v)`; it carries `IsoFutLeafRel 1` to itself in both directions and `isoFolLeaf 1` onto
`isoFolLeaf 1`; and `region` onto `dsBand`. -/
theorem Theta_spec :
    (Surf hζ (lam u P)).IsIso (surgered hζ hu hP) (Theta hζ hu hP hpar).toOpenPartialHomeomorph ∧
      (∀ (σ : HSTorus ζ) (h : orbitMk (Multiplicative ℤ) σ ∉ K ζ baseU),
        ∃ h' : orbitMk (Multiplicative ℤ) (boT (hsTorusF (u : HS 2) / 2) σ) ∉ K ζ u,
          Theta hζ hu hP hpar (i₁ hζ (lam u P) ⟨orbitMk (Multiplicative ℤ) σ, h⟩) =
            Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP)
              ⟨orbitMk (Multiplicative ℤ) (boT (hsTorusF (u : HS 2) / 2) σ), h'⟩) ∧
      (∀ v : V hζ hsTorusX_baseU (parab_smul_baseU (lam u P)),
        ∃ h' : Bo (hsTorusF (u : HS 2) / 2) • (v : HS 2) ∈ V hζ hu hP,
          Theta hζ hu hP hpar (i₂ hζ (lam u P) v) = k₂ hζ hu hP ⟨_, h'⟩) ∧
      Theta hζ hu hP hpar '' (i₂ hζ (lam u P) '' {v | (v : HS 2) ∈ leaf baseU}) =
        k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u} ∧
      (∀ (v : HS.piece 2 .bdPlus) (hv : v ≠ baseU),
        ∃ h' : Bo (hsTorusF (u : HS 2) / 2) • v ≠ u,
          Theta hζ hu hP hpar (cutPt hζ (lam u P) v hv) = PosposClosedLeaves.leafPt hζ hu hP _ h') ∧
      (∀ x y, (surgered hζ hu hP).IsoFutLeafRel 1 (Theta hζ hu hP hpar x) (Theta hζ hu hP hpar y) ↔
        (Surf hζ (lam u P)).IsoFutLeafRel 1 x y) ∧
      (∀ x, Theta hζ hu hP hpar '' (Surf hζ (lam u P)).isoFolLeaf 1 x =
        (surgered hζ hu hP).isoFolLeaf 1 (Theta hζ hu hP hpar x)) ∧
      Theta hζ hu hP hpar '' region hζ (lam u P) = dsBand hζ hu hP := by
  have C := isConj_lam hu hP hpar
  refine ⟨isIso_theta C hζ _ hu _ hP, fun σ h => ⟨fun h' => h (C.boTor_mem_K_iff.1 h'), rfl⟩,
    fun v => ⟨(vMap C hζ hsTorusX_baseU hu (parab_smul_baseU _) hP v).2, rfl⟩,
    theta_image_cutLeaf C hζ _ hu _ hP, fun v hv => ⟨C.ne hv, theta_leafPt C hζ _ hu _ hP hv⟩,
    fun x y => theta_isoFutLeafRel_iff C hζ _ hu _ hP,
    fun x => theta_image_isoFolLeaf C hζ _ hu _ hP x, ?_⟩
  rw [region_eq_dsBand]
  exact theta_image_dsBand C hζ _ hu _ hP

theorem Theta_image_region :
    Theta hζ hu hP hpar '' region hζ (lam u P) = dsBand hζ hu hP :=
  (Theta_spec hζ hu hP hpar).2.2.2.2.2.2.2

theorem isIso_Theta :
    (Surf hζ (lam u P)).IsIso (surgered hζ hu hP) (Theta hζ hu hP hpar).toOpenPartialHomeomorph :=
  (Theta_spec hζ hu hP hpar).1

theorem Theta_mem_iff {p : Sp hζ (lam u P)} :
    Theta hζ hu hP hpar p ∈ dsBand hζ hu hP ↔ p ∈ region hζ (lam u P) := by
  rw [← Theta_image_region hζ hu hP hpar]
  exact (Theta hζ hu hP hpar).injective.mem_set_image

include hpar in
/-- **(3) `D = Θ '' region = dsBand` is the de Sitter region containing the cut leaf**: a member of
`dsRegions`, open and connected, containing the cut leaf, and the only member of `dsRegions` that
meets it. -/
theorem dsBand_mem_dsRegions :
    dsBand hζ hu hP ∈ (surgered hζ hu hP).dsRegions ∧ IsOpen (dsBand hζ hu hP) ∧
      IsConnected (dsBand hζ hu hP) ∧
      k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u} ⊆ dsBand hζ hu hP ∧
      ∀ U ∈ (surgered hζ hu hP).dsRegions,
        (U ∩ k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u}).Nonempty → U = dsBand hζ hu hP := by
  have hreg := dsRegions_image (Theta hζ hu hP hpar) (isIso_Theta hζ hu hP hpar)
    (surgered_sing _ _ _) (surgered_sing hζ hu hP)
  have hmem : dsBand hζ hu hP ∈ (surgered hζ hu hP).dsRegions := by
    rw [hreg, (PosposRegions.dsRegions_eq hζ (lam u P)).1, ← Theta_image_region hζ hu hP hpar]
    exact ⟨_, Or.inl rfl, rfl⟩
  have hsub : k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u} ⊆ dsBand hζ hu hP := by
    rintro _ ⟨v, -, rfl⟩
    exact Or.inl ⟨v, rfl⟩
  refine ⟨hmem, ?_, ?_, hsub, fun U hU ⟨x, hx, hxL⟩ => ?_⟩
  · rw [← Theta_image_region hζ hu hP hpar]
    exact (Theta hζ hu hP hpar).isOpenMap _ (isOpen_region hζ _)
  · rw [← Theta_image_region hζ hu hP hpar]
    exact (PosposRegions.isConnected_region hζ _).image _ (Theta hζ hu hP hpar).continuous.continuousOn
  · by_contra hne
    exact Set.disjoint_left.1
      (SingularHSStructure.pairwiseDisjoint_dsRegions hU hmem hne) hx (hsub hxL)

/-- **The surgered region is the component `D_I` of the torus, off the cut**: a point of the torus
off the closed leaf `K` lies in `D` iff it lies in `D_I = W_I/⟨B_ζ⟩`. -/
theorem ι₁_mem_dsBand_iff (m : M₁ (ζ := ζ) hζ hu) :
    Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m ∈ dsBand hζ hu hP ↔
      (m : Tor ζ) ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ := by
  constructor
  · intro h
    rcases dsBand_cases hζ hu hP h with ⟨v, hv, he⟩ | ⟨σ, hd, hX, h, he⟩
    · exact absurd ⟨m, he⟩ (ι₂_ℓV_notMem_range_ι₁ hζ hu hP hv)
    · have := (PosposIso.isOpenEmbedding_ι₁S hζ hu hP).injective he
      rw [this]
      exact ⟨(bandPt h : HSTorus ζ), ⟨hd, hX⟩, rfl⟩
  · rintro ⟨σ, hσ, hm⟩
    set F₀ := hsTorusF (u : HS 2) with hF₀
    have h2 : (0 : ℝ) < 2 * ζ := by linarith
    set n : ℤ := ⌊(HSTorus.logF σ - F₀) / (2 * ζ)⌋ with hn
    have h3 : (n : ℝ) * (2 * ζ) ≤ HSTorus.logF σ - F₀ := by
      rw [← le_div_iff₀ h2]; exact Int.floor_le _
    have h4 : HSTorus.logF σ - F₀ < ((n : ℝ) + 1) * (2 * ζ) := by
      rw [← div_lt_iff₀ h2]; exact Int.lt_floor_add_one _
    set τ : HSTorus ζ := Multiplicative.ofAdd (-n) • σ with hτ
    have hτm : orbitMk (Multiplicative ℤ) τ = (m : Tor ζ) := by rw [hτ, orbitMk_smul, hm]
    have hτI : τ ∈ hsTorusWI ζ := smul_mem_hsTorusWI _ hσ
    have hτF : HSTorus.logF τ = HSTorus.logF σ - n * (2 * ζ) := by
      rw [hτ, HSTorus.logF_smul, toAdd_ofAdd]; push_cast; ring
    have hne : HSTorus.logF τ ≠ F₀ := fun h => m.2 (by
      rw [← hτm]
      exact ⟨τ, subset_closure ((PosposGlue.mem_leaf_iff hu).2 ⟨hτI.1, hτI.2, h⟩), rfl⟩)
    have hband : InBand ζ u τ.val := by
      refine ⟨τ.val_mem, lt_of_le_of_ne ?_ (Ne.symm hne), ?_⟩
      · show F₀ ≤ HSTorus.logF τ
        rw [hτF]; linarith
      · show HSTorus.logF τ < F₀ + 2 * ζ
        rw [hτF]; linarith
    exact Or.inr ⟨τ.val, hτI.1, hτI.2, hband, congrArg _ (Subtype.ext hτm.symm)⟩

include hpar in
/-- **(3), the threshold**: some closed causal curve meets `D` iff `λ ≥ −tanh(ζ/4)`. -/
theorem ccc_meets_dsBand_iff :
    (∃ γ : ℝ → Space hζ hu hP, (surgered hζ hu hP).IsClosedCausalCurve γ ∧
      ∃ s, γ s ∈ dsBand hζ hu hP) ↔ -Real.tanh (ζ / 4) ≤ lam u P := by
  rw [← PosposSurvival.ccc_meets_region_iff hζ (lam u P)]
  constructor
  · rintro ⟨γ, hγ, s, hs⟩
    refine ⟨(Theta hζ hu hP hpar).symm ∘ γ, isClosedCausalCurve_symm_comp
      (isIso_Theta hζ hu hP hpar) rfl hγ fun _ => trivial, s, ?_⟩
    rw [← Theta_mem_iff hζ hu hP hpar, Function.comp_apply, Homeomorph.apply_symm_apply]
    exact hs
  · rintro ⟨γ, hγ, s, hs⟩
    exact ⟨_, PosposSurvival.isClosedCausalCurve_comp_of_isIso (isIso_Theta hζ hu hP hpar) rfl hγ,
      s, (Theta_mem_iff hζ hu hP hpar).2 hs⟩

include hpar in
/-- **(3), causality**: for `λ < −tanh(ζ/4)`, `D`, with the restricted structure, is causal. -/
theorem isCausal_dsBand (hl : lam u P < -Real.tanh (ζ / 4)) (hD : IsOpen (dsBand hζ hu hP)) :
    ((surgered hζ hu hP).restrictTo ⟨dsBand hζ hu hP, hD⟩).IsCausal := by
  refine ⟨fun x hx => absurd hx ?_, fun ⟨γ, hγ⟩ => ?_⟩
  · show (x : Space hζ hu hP) ∉ (surgered hζ hu hP).sing
    rw [surgered_sing]; exact notMem_empty _
  · exact absurd ((ccc_meets_dsBand_iff hζ hu hP hpar).1
      ⟨_, isClosedCausalCurve_val hγ, 0, (γ 0).2⟩) (not_le.2 hl)

/-- The compact `1`-leaves through the points of `D` (`GX.PosposClosedLeaves.compactLeaves` for any
`(u, P)`). -/
def compactLeavesAt : Set (Set (Space hζ hu hP)) :=
  {L | ∃ p ∈ dsBand hζ hu hP, (surgered hζ hu hP).isoFolLeaf 1 p = L ∧ IsCompact L}

theorem compactLeavesAt_eq :
    compactLeavesAt hζ hu hP =
      (fun L => Theta hζ hu hP hpar '' L) '' compactLeaves hζ (lam u P) := by
  have hleaf := (Theta_spec hζ hu hP hpar).2.2.2.2.2.2.1
  ext L
  constructor
  · rintro ⟨p, hp, rfl, hK⟩
    rw [← Theta_image_region hζ hu hP hpar] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    rw [← hleaf] at hK ⊢
    exact ⟨_, ⟨p, hp, rfl, (Theta hζ hu hP hpar).isCompact_image.1 hK⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl, hK⟩, rfl⟩
    exact ⟨_, (Theta_mem_iff hζ hu hP hpar).2 hp, (hleaf p).symm,
      (Theta hζ hu hP hpar).isCompact_image.2 hK⟩

include hpar in
/-- **(3), the count**: `D` has `2`, `1`, `0` compact `1`-leaves as `λ` is `>`, `=`, `<`
`−tanh(ζ/4)`. -/
theorem encard_compactLeavesAt :
    (-Real.tanh (ζ / 4) < lam u P → (compactLeavesAt hζ hu hP).encard = 2) ∧
      (lam u P = -Real.tanh (ζ / 4) → (compactLeavesAt hζ hu hP).encard = 1) ∧
      (lam u P < -Real.tanh (ζ / 4) → (compactLeavesAt hζ hu hP).encard = 0) := by
  rw [compactLeavesAt_eq hζ hu hP hpar,
    (image_injective.2 (Theta hζ hu hP hpar).injective).encard_image]
  exact encard_compactLeaves hζ (lam u P)

include hpar in
/-- **(3), each compact leaf is a CCC**: the compact `1`-leaves of `D` are exactly the CCC leaves
contained in `D`. -/
theorem mem_compactLeavesAt_iff {L : Set (Space hζ hu hP)} :
    L ∈ compactLeavesAt hζ hu hP ↔ IsCCCLeaf (surgered hζ hu hP) L ∧ L ⊆ dsBand hζ hu hP := by
  constructor
  · rw [compactLeavesAt_eq hζ hu hP hpar]
    rintro ⟨L, hL, rfl⟩
    obtain ⟨h1, h2⟩ := isCCCLeaf_of_mem_compactLeaves hL
    refine ⟨h1.image (isIso_Theta hζ hu hP hpar) rfl ?_, ?_⟩
    · rw [surgered_sing, compl_empty]; rfl
    · show Theta hζ hu hP hpar '' L ⊆ _
      rw [← Theta_image_region hζ hu hP hpar]
      exact image_mono h2
  · rintro ⟨⟨⟨x, hx, rfl⟩, hK, -⟩, hsub⟩
    exact ⟨x, hsub (SingularHSStructure.isoLeafRel_refl hx), rfl, hK⟩

theorem futPhotonAt_iff {p : Sp hζ (lam u P)} :
    FutPhotonAt hζ hu hP (Theta hζ hu hP hpar p) ↔ FutPhoton hζ (lam u P) p := by
  have C := isConj_lam hu hP hpar
  refine ⟨fun h => ?_, fun h => theta_futPhotonAt C hζ _ hu _ hP h⟩
  have := theta_futPhotonAt C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P)) h
  rwa [show theta C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P))
    (Theta hζ hu hP hpar p) = p from (Theta hζ hu hP hpar).symm_apply_apply p] at this

theorem pastPhotonAt_iff {p : Sp hζ (lam u P)} :
    PastPhotonAt hζ hu hP (Theta hζ hu hP hpar p) ↔ PastPhoton hζ (lam u P) p := by
  have C := isConj_lam hu hP hpar
  refine ⟨fun h => ?_, fun h => theta_pastPhotonAt C hζ _ hu _ hP h⟩
  have := theta_pastPhotonAt C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P)) h
  rwa [show theta C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P))
    (Theta hζ hu hP hpar p) = p from (Theta hζ hu hP hpar).symm_apply_apply p] at this

theorem futExceptionalAt_iff {p : Sp hζ (lam u P)} :
    FutExceptionalAt hζ hu hP (Theta hζ hu hP hpar p) ↔ FutExceptional hζ (lam u P) p := by
  have C := isConj_lam hu hP hpar
  refine ⟨fun h => ?_, fun h => theta_futExceptionalAt C hζ _ hu _ hP h⟩
  have := theta_futExceptionalAt C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P)) h
  rwa [show theta C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P))
    (Theta hζ hu hP hpar p) = p from (Theta hζ hu hP hpar).symm_apply_apply p] at this

theorem pastExceptionalAt_iff {p : Sp hζ (lam u P)} :
    PastExceptionalAt hζ hu hP (Theta hζ hu hP hpar p) ↔ PastExceptional hζ (lam u P) p := by
  have C := isConj_lam hu hP hpar
  refine ⟨fun h => ?_, fun h => theta_pastExceptionalAt C hζ _ hu _ hP h⟩
  have := theta_pastExceptionalAt C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P)) h
  rwa [show theta C.symm hζ hu hsTorusX_baseU hP (parab_smul_baseU (lam u P))
    (Theta hζ hu hP hpar p) = p from (Theta hζ hu hP hpar).symm_apply_apply p] at this

include hpar in
/-- **The photon ends and the exceptional leaves exclude each other**, on each side
(`GX.PosposLeafEvery.futPhoton_iff_not_exceptional`, `pastPhoton_iff_not_exceptional`). -/
theorem photonAt_iff_not_exceptionalAt (hl : lam u P < -Real.tanh (ζ / 4)) {p : Space hζ hu hP}
    (hp : p ∈ dsBand hζ hu hP) :
    (FutPhotonAt hζ hu hP p ↔ ¬ FutExceptionalAt hζ hu hP p) ∧
      (PastPhotonAt hζ hu hP p ↔ ¬ PastExceptionalAt hζ hu hP p) := by
  rw [← Theta_image_region hζ hu hP hpar] at hp
  obtain ⟨p, hp, rfl⟩ := hp
  rw [futPhotonAt_iff, pastPhotonAt_iff, futExceptionalAt_iff, pastExceptionalAt_iff]
  exact ⟨futPhoton_iff_not_exceptional hζ hl hp, pastPhoton_iff_not_exceptional hζ hl hp⟩

/-- **Every leaf of `D` joins the past photons or `x̄` to the future photons or `ȳ`** (the
conclusion of `GX.PosposLeafEvery.region_leaf_every_completed`, the reading of DEC-316, for any
`(u, P)`). There are a compact singular HS-surface with exactly two singular points `x̄ ≠ ȳ` and an
HS-isomorphism `Φ` from the surgered surface at `(u, P)` onto the complement of `{x̄, ȳ}` such that,
for every `p ∈ D`: a past ray of the leaf of `p` comes from a photon of `regPiece .bdMinus`, or the
leaf is exceptional in the past and a past ray comes, read by `Φ`, from `x̄`; and a future ray runs to
a photon of `regPiece .bdPlus`, or the leaf is exceptional in the future and a future ray runs, read
by `Φ`, to `ȳ`. The link circle at `x̄` is based at `GX.PosposLink.xPt` and has type
`.lightlike false true 2`. The completed surface is the one built at `baseU` (`D.Space hζ hsTorusX_baseU`), and
`Φ` reads `ι₁ m ↦ ι₁ (β_{−a} m)`, `a = F(u)/2`, on the torus piece. -/
def JoinsOnCompletion : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
    (D : PosposComplete.CutChart C baseU)
    (Φ : OpenPartialHomeomorph (Space hζ hu hP) (D.Space hζ hsTorusX_baseU)),
    C.pt = PosposLink.xPt ∧ C.HasType (.lightlike false true 2) ∧
    CompactSpace (D.Space hζ hsTorusX_baseU) ∧
    IsSingularHSSurface (D.Space hζ hsTorusX_baseU) (D.completed hζ hsTorusX_baseU) ∧
    (D.completed hζ hsTorusX_baseU).sing =
      {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU} ∧
    D.xBar hζ hsTorusX_baseU ≠ D.yBar hζ hsTorusX_baseU ∧
    Φ.source = univ ∧ Φ.target = {D.xBar hζ hsTorusX_baseU, D.yBar hζ hsTorusX_baseU}ᶜ ∧
    (surgered hζ hu hP).IsIso (D.completed hζ hsTorusX_baseU) Φ ∧
    (∀ (m : M₁ (ζ := ζ) hζ hu),
      ∃ h : boTor (-(hsTorusF (u : HS 2) / 2)) (m : Tor ζ) ∉ K ζ baseU,
        Φ (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m) =
          Causal.Gluing.ι₁ (D.j₁ hζ hsTorusX_baseU) (D.j₂ hζ hsTorusX_baseU) ⟨_, h⟩) ∧
    ∀ p ∈ dsBand hζ hu hP,
      (PastPhotonAt hζ hu hP p ∨ (PastExceptionalAt hζ hu hP p ∧
        ∃ (c : ℝ → Space hζ hu hP) (s t : ℝ), PastRay hζ hu hP p c s t ∧
          Tendsto (Φ ∘ c) (𝓝[>] s) (𝓝 (D.xBar hζ hsTorusX_baseU)))) ∧
      (FutPhotonAt hζ hu hP p ∨ (FutExceptionalAt hζ hu hP p ∧
        ∃ (c : ℝ → Space hζ hu hP) (s t : ℝ), FutRay hζ hu hP p c s t ∧
          Tendsto (Φ ∘ c) (𝓝[<] t) (𝓝 (D.yBar hζ hsTorusX_baseU))))

include hpar in
/-- **(3), every leaf, on a completed surface**: `JoinsOnCompletion`, for `λ < −tanh(ζ/4)`. -/
theorem dsBand_leaf_every_completed (hl : lam u P < -Real.tanh (ζ / 4)) :
    JoinsOnCompletion hζ hu hP := by
  obtain ⟨L, _, C, D, Φ, hpt, hty, hsurf, hsing, hsrc, htgt, hiso, hΦ, hev⟩ :=
    region_leaf_every_completed hζ hl
  have J := isConj_lam hu hP hpar
  set T := Theta hζ hu hP hpar with hT
  have hcomp : ∀ c : ℝ → Sp hζ (lam u P),
      (T.symm.toOpenPartialHomeomorph.trans Φ : Space hζ hu hP → _) ∘ (T ∘ c) = Φ ∘ c := fun c => by
    funext s
    show Φ (T.symm (T (c s))) = Φ (c s)
    rw [T.symm_apply_apply]
  refine ⟨L, inferInstance, C, D, T.symm.toOpenPartialHomeomorph.trans Φ, hpt, hty,
    D.compactSpace hζ _, hsurf, hsing, D.xBar_ne_yBar hζ _, ?_, ?_,
    (isIso_Theta hζ hu hP hpar).symm.trans hiso, fun m => ?_, fun p hp => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hsrc, preimage_univ, inter_univ]; rfl
  · rw [OpenPartialHomeomorph.trans_target, ← htgt]
    exact inter_eq_left.2 fun _ _ => trivial
  · refine ⟨fun h => m.2 (J.symm.boTor_mem_K_iff.1 h), ?_⟩
    exact hΦ (mMap J.symm hζ hu hsTorusX_baseU m)
  · rw [← Theta_image_region hζ hu hP hpar] at hp
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := hev p hp
    constructor
    · refine h1.imp (pastPhotonAt_iff hζ hu hP hpar).2 ?_
      rintro ⟨hx, c, s, t, hc, hc'⟩
      exact ⟨(pastExceptionalAt_iff hζ hu hP hpar).2 hx, T ∘ c, s, t,
        theta_pastRay J hζ _ hu _ hP hc, by rw [hcomp]; exact hc'⟩
    · refine h2.imp (futPhotonAt_iff hζ hu hP hpar).2 ?_
      rintro ⟨hx, c, s, t, hc, hc'⟩
      exact ⟨(futExceptionalAt_iff hζ hu hP hpar).2 hx, T ∘ c, s, t,
        theta_futRay J hζ _ hu _ hP hc, by rw [hcomp]; exact hc'⟩

end Surgery

/-! ## 7. Every photon of the past boundary of the component is the class of some `−u` -/

theorem neg_mem_closedDS (u : HS.piece 2 .bdPlus) : -(u : HS 2) ∈ HS.closedDS :=
  HS.mem_closedDS_iff.2 (Or.inr (Or.inr (HS.neg_mem_bdMinus_iff.2 u.2)))

/-- `X(−u) = X(u)` on photons: `X` is read off the label `ι₁`, and `ι₁ (−u) = u`. -/
theorem X_neg (u : HS.piece 2 .bdPlus) : hsTorusX (-(u : HS 2)) = hsTorusX (u : HS 2) := by
  have h := hsTorusX_iota (neg_mem_closedDS u)
  rw [iota_of_mem_bdMinus (one_pow 2) (σ := ⟨_, neg_mem_closedDS u⟩)
    (HS.neg_mem_bdMinus_iff.2 u.2), neg_neg] at h
  exact h.symm

theorem neg_mem_omega (hu : 0 < hsTorusX (u : HS 2)) : -(u : HS 2) ∈ hsTorusOmega :=
  (mem_hsTorusOmega_iff_of_mem_closedDS (neg_mem_closedDS u)).2 (by rw [X_neg]; exact hu.ne')

/-- **The photon `x = [−u]` of the torus**, where the cut leaf over `u` starts. -/
def xTor (ζ : ℝ) (hu : 0 < hsTorusX (u : HS 2)) : Tor ζ :=
  orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (-(u : HS 2)) (neg_mem_omega hu))

/-- **The photon `y = [u]` of the torus**, where the cut leaf over `u` ends. -/
def yTor (ζ : ℝ) (hu : 0 < hsTorusX (u : HS 2)) : Tor ζ :=
  orbitMk (Multiplicative ℤ) (HSTorus.mk ζ (u : HS 2) (mem_omega hu))

/-- The class of a point of the closed leaf over `u`, `X(u) > 0`, is in the closure of `D_I`. -/
theorem mem_closure_DI_of_mem_closure_leaf (hu : 0 < hsTorusX (u : HS 2)) {σ : HSTorus ζ}
    (hσ : σ.val ∈ closure (leaf u)) :
    orbitMk (Multiplicative ℤ) σ ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) := by
  have h1 : σ ∈ closure (HSTorus.val ⁻¹' leaf u : Set (HSTorus ζ)) := by
    rw [HSTorus.isEmbedding_val.closure_eq_preimage_closure_image]
    show σ.val ∈ closure (HSTorus.val '' (HSTorus.val ⁻¹' leaf u))
    rw [image_preimage_eq_of_subset]
    · exact hσ
    · intro τ hτ
      exact ⟨HSTorus.mk ζ τ (closure_leaf_subset_omega hu (subset_closure hτ)), rfl⟩
  have h2 : Continuous (orbitMk (Multiplicative ℤ) : HSTorus ζ → Tor ζ) := continuous_quot_mk
  refine closure_mono ?_ (image_closure_subset_closure_image h2 (mem_image_of_mem _ h1))
  rintro _ ⟨τ, hτ, rfl⟩
  obtain ⟨hd, hX, -⟩ := (PosposGlue.mem_leaf_iff hu).1 hτ
  exact ⟨τ, ⟨hd, hX⟩, rfl⟩

/-- A class in the closure of `D_I` has no representative with `X < 0`. -/
theorem not_X_neg_of_mem_closure_DI {σ : HSTorus ζ}
    (h : orbitMk (Multiplicative ℤ) σ ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)) :
    ¬ hsTorusX σ.val < 0 := by
  intro hX
  have hO : IsOpen (orbitMk (Multiplicative ℤ) '' {τ : HSTorus ζ | hsTorusX τ.val < 0}) :=
    isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _
      (isOpen_lt (continuous_hsTorusX.comp HSTorus.continuous_val) continuous_const)
  obtain ⟨_, ⟨τ, hτ, rfl⟩, ⟨ρ, hρ, he⟩⟩ := mem_closure_iff.1 h _ hO ⟨σ, hX, rfl⟩
  obtain ⟨n, rfl⟩ := exists_smul_eq_of_orbitMk_eq he
  exact lt_asymm hτ (smul_mem_hsTorusWI n hρ).2

/-- **(4) The past boundary of `D_I`**: the photons of `regPiece .bdMinus` of the torus in the closure
of `D_I = W_I/⟨B_ζ⟩` are exactly the classes `[−u]`, `u ∈ ∂ℍ²₊`, `X(u) > 0`. -/
theorem past_boundary_DI (hζ : 0 < ζ) (x : Tor ζ) :
    (x ∈ (hsTorusQuotient hζ).regPiece .bdMinus ∧
        x ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)) ↔
      ∃ (u : HS.piece 2 .bdPlus) (hu : 0 < hsTorusX (u : HS 2)), x = xTor ζ hu := by
  constructor
  · rintro ⟨h1, h2⟩
    induction x using Quotient.inductionOn with
    | h σ =>
    have hσ : σ.val ∈ HS.piece 2 .bdMinus :=
      (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ σ _).1 h1
    let u : HS.piece 2 .bdPlus := ⟨-σ.val, HS.neg_mem_bdMinus_iff.1 (by rw [neg_neg]; exact hσ)⟩
    have hneg : -(u : HS 2) = σ.val := neg_neg _
    have hX : hsTorusX (u : HS 2) = hsTorusX σ.val := by rw [← X_neg, hneg]
    have hne : hsTorusX σ.val ≠ 0 :=
      (mem_hsTorusOmega_iff_of_mem_closedDS (hneg ▸ neg_mem_closedDS u)).1 σ.val_mem
    have hu : 0 < hsTorusX (u : HS 2) := by
      rw [hX]
      exact lt_of_le_of_ne (not_lt.1 (not_X_neg_of_mem_closure_DI h2)) hne.symm
    exact ⟨u, hu, congrArg (orbitMk (Multiplicative ℤ)) (HSTorus.ext hneg.symm)⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(orbitMk_mem_regPiece_hsTorusQuotient_iff hζ _ _).2 (HS.neg_mem_bdMinus_iff.2 u.2),
      mem_closure_DI_of_mem_closure_leaf hu ?_⟩
    rw [leaf, closure_leafOver]
    exact Or.inr (Or.inr rfl)

/-- **The other end** (l.2166): the class `y = [u]` is a photon of `regPiece .bdPlus` in the closure
of `D_I`. -/
theorem yTor_mem (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) :
    yTor ζ hu ∈ (hsTorusQuotient hζ).regPiece .bdPlus ∧
      yTor ζ hu ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ) := by
  refine ⟨(orbitMk_mem_regPiece_hsTorusQuotient_iff hζ _ _).2 u.2,
    mem_closure_DI_of_mem_closure_leaf hu ?_⟩
  rw [leaf, closure_leafOver]
  exact Or.inr (Or.inl rfl)

/-- **`λ` belongs to the photon of the torus and the parabolic**: if `[−u] = [−u']` in the torus, then
`u' = B_{nζ} u` for one `n ∈ ℤ`, the deck transformation `B_{nζ}` conjugates the parabolics fixing `u`
to those fixing `u'`, and `(u', B_{nζ} P B_{nζ}⁻¹)` has the `λ` of `(u, P)`. -/
theorem lam_of_xTor_eq (hζ : 0 < ζ) {u' : HS.piece 2 .bdPlus} (hu : 0 < hsTorusX (u : HS 2))
    (hu' : 0 < hsTorusX (u' : HS 2)) (h : xTor ζ hu = xTor ζ hu') :
    ∃! n : ℤ, u' = Bo (n * ζ) • u ∧
      ∀ P : Causal.Flat.lorentz 2, P • (u : HS 2) = u →
        PSL2.IsParabolic (pslEquivLorentz.symm P) →
        (Bo (n * ζ) * P * (Bo (n * ζ))⁻¹) • (u' : HS 2) = u' ∧
          PSL2.IsParabolic (pslEquivLorentz.symm (Bo (n * ζ) * P * (Bo (n * ζ))⁻¹)) ∧
          lam u' (Bo (n * ζ) * P * (Bo (n * ζ))⁻¹) = lam u P := by
  obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq h
  have h1 : Bo (γ.toAdd * ζ) • -(u : HS 2) = -(u' : HS 2) := congrArg HSTorus.val hγ
  rw [hs_smul_neg, neg_inj] at h1
  have h2 : u' = Bo (γ.toAdd * ζ) • u := Subtype.ext h1.symm
  refine ⟨γ.toAdd, ⟨h2, fun P hP hpar => ⟨?_, ?_, ?_⟩⟩, fun m ⟨hm, _⟩ => ?_⟩
  · rw [← h1, mul_smul, mul_smul, inv_smul_smul, hP]
  · rw [map_mul, map_mul, map_inv]
    exact (isParabolic_conj_iff _ _).2 hpar
  · rw [h2]
    exact lam_Bo hu hP hpar _
  · have hF : ∀ b : ℝ, hsTorusF ((Bo b • u : HS.piece 2 .bdPlus) : HS 2) =
        hsTorusF (u : HS 2) + 2 * b := fun b => by
      rw [coe_smul_piece, hsTorusF_boost b (mem_omega hu)]
    have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusF (w : HS 2)) (hm.symm.trans h2)
    simp only [hF] at this
    have h3 : ((m : ℝ) - (γ.toAdd : ℝ)) * ζ = 0 := by linear_combination this / 2
    have h4 : (m : ℝ) = (γ.toAdd : ℝ) := by
      linarith [(mul_eq_zero.1 h3).resolve_right hζ.ne']
    exact_mod_cast h4

/-- **(4) with the frontier**: a photon of `regPiece .bdMinus` is in the closure of `D_I` iff it is on
its frontier. -/
theorem past_boundary_DI_frontier (hζ : 0 < ζ) (x : Tor ζ) :
    (x ∈ (hsTorusQuotient hζ).regPiece .bdMinus ∧
        x ∈ frontier (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)) ↔
      ∃ (u : HS.piece 2 .bdPlus) (hu : 0 < hsTorusX (u : HS 2)), x = xTor ζ hu := by
  rw [← past_boundary_DI hζ]
  refine and_congr_right fun h1 => ⟨fun h => frontier_subset_closure h, fun h => ?_⟩
  rw [(hsTorus_isOpen_image isOpen_hsTorusWI fun n _ h => smul_mem_hsTorusWI n h).frontier_eq]
  refine ⟨h, ?_⟩
  rintro ⟨τ, hτ, rfl⟩
  have h2 := HS.mem_bdMinus_iff.1 ((orbitMk_mem_regPiece_hsTorusQuotient_iff hζ τ _).1 h1)
  have h3 := (HS.mem_deSitter_iff.1 hτ.1).1
  rw [h2.1] at h3
  norm_num at h3

/-! ## 8. The deck transformations, the assembly, the instances -/

/-- **`B_{nζ}` acts trivially on the torus.** -/
theorem boTor_deck (n : ℤ) (x : Tor ζ) : boTor (n * ζ) x = x := by
  induction x using Quotient.inductionOn with
  | h σ =>
    show orbitMk (Multiplicative ℤ) (boT (n * ζ) σ) = orbitMk (Multiplicative ℤ) σ
    rw [← orbitMk_smul (Multiplicative.ofAdd n) σ]
    exact congrArg _ (HSTorus.ext (by rw [boT_val, HSTorus.val_smul, toAdd_ofAdd]))

/-- **The surgery does not depend on the lift of the photon**: the surgered surfaces of `(u, P)` and
of `(B_{nζ} u, B_{nζ} P B_{nζ}⁻¹)` are HS-isomorphic by a homeomorphism that is the identity on the
torus off the cut, `ι₁ m ↦ ι₁ m`. -/
theorem deck_iso (hζ : 0 < ζ) (n : ℤ) (C : IsConj (n * ζ) u P u' P') (hu : 0 < hsTorusX (u : HS 2))
    (hu' : 0 < hsTorusX (u' : HS 2)) (hP : P • (u : HS 2) = u) (hP' : P' • (u' : HS 2) = u') :
    ∃ Ψ : Space hζ hu hP ≃ₜ Space hζ hu' hP',
      (surgered hζ hu hP).IsIso (surgered hζ hu' hP') Ψ.toOpenPartialHomeomorph ∧
      ∀ m : M₁ (ζ := ζ) hζ hu, ∃ h : (m : Tor ζ) ∉ K ζ u',
        Ψ (Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m) =
          Causal.Gluing.ι₁ (j₁ hζ hu') (j₂ hζ hu' hP') ⟨m, h⟩ := by
  refine ⟨theta C hζ hu hu' hP hP', isIso_theta C hζ hu hu' hP hP', fun m => ?_⟩
  have h : (m : Tor ζ) ∉ K ζ u' := by
    have := (mMap C hζ hu hu' m).2
    rwa [show ((mMap C hζ hu hu' m : M₁ (ζ := ζ) hζ hu') : Tor ζ) = m from boTor_deck n _] at this
  exact ⟨h, congrArg (Causal.Gluing.ι₁ (j₁ hζ hu') (j₂ hζ hu' hP')) (Subtype.ext (boTor_deck n _))⟩

/-- **The conclusions of the surgery at `(u, P)`**, with `λ = lam u P` and `D = dsBand hζ hu hP`. -/
structure SurgeryConclusion (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u) :
    Prop where
  /-- `λ ≠ 0` -/
  lam_ne_zero : lam u P ≠ 0
  /-- `D` is a de Sitter region of the surgered surface … -/
  mem_dsRegions : dsBand hζ hu hP ∈ (surgered hζ hu hP).dsRegions
  /-- … containing the cut leaf; -/
  cutLeaf_subset : k₂ hζ hu hP '' {v | (v : HS 2) ∈ leaf u} ⊆ dsBand hζ hu hP
  /-- off the cut it is the component `D_I` of the torus. -/
  component : ∀ m : M₁ (ζ := ζ) hζ hu,
    Causal.Gluing.ι₁ (j₁ hζ hu) (j₂ hζ hu hP) m ∈ dsBand hζ hu hP ↔
      (m : Tor ζ) ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ
  /-- Some CCC meets `D` iff `λ ≥ −tanh(ζ/4)`. -/
  ccc_iff : (∃ γ : ℝ → Space hζ hu hP, (surgered hζ hu hP).IsClosedCausalCurve γ ∧
    ∃ s, γ s ∈ dsBand hζ hu hP) ↔ -Real.tanh (ζ / 4) ≤ lam u P
  /-- The compact `1`-leaves of `D` are the CCC leaves contained in `D`; -/
  compact_iff_ccc : ∀ L, L ∈ compactLeavesAt hζ hu hP ↔
    IsCCCLeaf (surgered hζ hu hP) L ∧ L ⊆ dsBand hζ hu hP
  /-- there are two for `λ > −tanh(ζ/4)`, -/
  two : -Real.tanh (ζ / 4) < lam u P → (compactLeavesAt hζ hu hP).encard = 2
  /-- one for `λ = −tanh(ζ/4)`, -/
  one : lam u P = -Real.tanh (ζ / 4) → (compactLeavesAt hζ hu hP).encard = 1
  /-- none for `λ < −tanh(ζ/4)`. -/
  none : lam u P < -Real.tanh (ζ / 4) → (compactLeavesAt hζ hu hP).encard = 0
  /-- For `λ < −tanh(ζ/4)`, `D` is causal … -/
  causal : lam u P < -Real.tanh (ζ / 4) → ∃ hD : IsOpen (dsBand hζ hu hP),
    ((surgered hζ hu hP).restrictTo ⟨dsBand hζ hu hP, hD⟩).IsCausal
  /-- … and every leaf of `D` joins the photons of the two signs on a completed surface, `x̄` and `ȳ`
  counted among them. -/
  joins : lam u P < -Real.tanh (ζ / 4) → JoinsOnCompletion hζ hu hP

/-- **The surgery at any `(u, P)`**, `u` a photon with `X(u) > 0`, `P` a parabolic fixing it:
`SurgeryConclusion` holds. -/
theorem surgery_spec (hζ : 0 < ζ) (hu : 0 < hsTorusX (u : HS 2)) (hP : P • (u : HS 2) = u)
    (hpar : PSL2.IsParabolic (pslEquivLorentz.symm P)) : SurgeryConclusion hζ hu hP := by
  obtain ⟨h1, hD, -, h2, -⟩ := dsBand_mem_dsRegions hζ hu hP hpar
  obtain ⟨c1, c2, c3⟩ := encard_compactLeavesAt hζ hu hP hpar
  exact ⟨(lam_spec hu hP hpar).2.1, h1, h2, ι₁_mem_dsBand_iff hζ hu hP,
    ccc_meets_dsBand_iff hζ hu hP hpar, fun L => mem_compactLeavesAt_iff hζ hu hP hpar, c1, c2, c3,
    fun hl => ⟨hD, isCausal_dsBand hζ hu hP hpar hl hD⟩,
    dsBand_leaf_every_completed hζ hu hP hpar⟩

/-- **The surgery at an arbitrary photon `x` of the past boundary of `D_I`** (l.2165–2167): `x` is the
class `[−u]` of a photon `u` with `X(u) > 0`, and for every such `u`: `y = [u]` is a photon of
`regPiece .bdPlus` in the closure of `D_I`, and `SurgeryConclusion` holds for every parabolic `P`
fixing `u`. Two such `u`, `u'` differ by one deck transformation `B_{nζ}`, and `(u, P)`,
`(u', B_{nζ} P B_{nζ}⁻¹)` have the same `λ`. -/
theorem surgery_at_every_photon (hζ : 0 < ζ) {x : Tor ζ}
    (hx : x ∈ (hsTorusQuotient hζ).regPiece .bdMinus)
    (hxD : x ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)) :
    (∃ (u : HS.piece 2 .bdPlus) (hu : 0 < hsTorusX (u : HS 2)), x = xTor ζ hu) ∧
      ∀ (u : HS.piece 2 .bdPlus) (hu : 0 < hsTorusX (u : HS 2)), x = xTor ζ hu →
        (yTor ζ hu ∈ (hsTorusQuotient hζ).regPiece .bdPlus ∧
          yTor ζ hu ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI ζ)) ∧
        ∀ (P : Causal.Flat.lorentz 2) (hP : P • (u : HS 2) = u),
          PSL2.IsParabolic (pslEquivLorentz.symm P) →
          SurgeryConclusion hζ hu hP ∧
          ∀ (u' : HS.piece 2 .bdPlus) (hu' : 0 < hsTorusX (u' : HS 2)), x = xTor ζ hu' →
            ∃! n : ℤ, u' = Bo (n * ζ) • u ∧
              lam u' (Bo (n * ζ) * P * (Bo (n * ζ))⁻¹) = lam u P := by
  refine ⟨(past_boundary_DI hζ x).1 ⟨hx, hxD⟩, fun u hu hxu => ⟨yTor_mem hζ hu, fun P hP hpar =>
    ⟨surgery_spec hζ hu hP hpar, fun u' hu' hxu' => ?_⟩⟩⟩
  obtain ⟨n, ⟨hn, hn'⟩, huniq⟩ := lam_of_xTor_eq hζ hu hu' (hxu.symm.trans hxu')
  refine ⟨n, ⟨hn, (hn' P hP hpar).2.2⟩, fun m ⟨hm, _⟩ => huniq m ⟨hm, fun Q hQ hQp => ?_⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hm, coe_smul_piece, mul_smul, mul_smul, inv_smul_smul, hQ]
  · rw [map_mul, map_mul, map_inv]
    exact (isParabolic_conj_iff _ _).2 hQp
  · rw [hm]
    exact lam_Bo hu hQ hQp _

/-- The instance's photon `B_{1/2} baseU`. -/
def uHalf : HS.piece 2 .bdPlus := Bo (1 / 2) • baseU

/-- The instance's parabolic `B_{1/2} P_l B_{1/2}⁻¹`. -/
def PHalf (l : ℝ) : Causal.Flat.lorentz 2 := Bo (1 / 2) * PosposGlue.parab l * (Bo (1 / 2))⁻¹

theorem X_uHalf : 0 < hsTorusX (uHalf : HS 2) := (F_Bo_baseU _).1

theorem F_uHalf : hsTorusF (uHalf : HS 2) = 1 := by
  rw [uHalf, (F_Bo_baseU _).2]; norm_num

theorem PHalf_eq (l : ℝ) : PHalf l = parabAt uHalf l := by rw [PHalf, parabAt, F_uHalf]

theorem PHalf_smul (l : ℝ) : PHalf l • (uHalf : HS 2) = uHalf := by
  rw [PHalf_eq]; exact parabAt_smul X_uHalf l

theorem lam_PHalf (l : ℝ) : lam uHalf (PHalf l) = l := by rw [PHalf_eq, lam_parabAt]

theorem isParabolic_PHalf {l : ℝ} (hl : l ≠ 0) :
    PSL2.IsParabolic (pslEquivLorentz.symm (PHalf l)) := by
  rw [PHalf_eq]; exact (isParabolic_parabAt_iff _ _).2 hl

theorem uHalf_ne : uHalf ≠ baseU := fun h => by
  have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusF (w : HS 2)) h
  simp only [F_uHalf, hsTorusF_baseU] at this
  exact one_ne_zero this

/-- **The instance** `ζ = 1`, `u = B_{1/2} baseU ≠ baseU`, `P = B_{1/2} P_{−1} B_{1/2}⁻¹`: the
hypotheses are met (`X(u) > 0`, `P u = u`, `P` parabolic, `λ = −1 < −tanh(1/4)`), `x = [−u]` is a
photon of `regPiece .bdMinus` in the closure of `D_I`; `D` has no compact `1`-leaf, no CCC meets it,
every leaf of `D` joins the photons of the two signs on a completed surface, and some `p ∈ D` has a
leaf with a photon at each end, exceptional on neither side. -/
theorem half_instance :
    uHalf ≠ baseU ∧ 0 < hsTorusX (uHalf : HS 2) ∧ PHalf (-1) • (uHalf : HS 2) = uHalf ∧
      PSL2.IsParabolic (pslEquivLorentz.symm (PHalf (-1))) ∧
      lam uHalf (PHalf (-1)) = -1 ∧ lam uHalf (PHalf (-1)) < -Real.tanh (1 / 4) ∧
      (xTor 1 X_uHalf ∈ (hsTorusQuotient one_pos).regPiece .bdMinus ∧
        xTor 1 X_uHalf ∈ closure (orbitMk (Multiplicative ℤ) '' hsTorusWI 1)) ∧
      compactLeavesAt one_pos X_uHalf (PHalf_smul (-1)) = ∅ ∧
      (∀ γ : ℝ → Space one_pos X_uHalf (PHalf_smul (-1)),
        (surgered one_pos X_uHalf (PHalf_smul (-1))).IsClosedCausalCurve γ →
          ∀ s, γ s ∉ dsBand one_pos X_uHalf (PHalf_smul (-1))) ∧
      JoinsOnCompletion one_pos X_uHalf (PHalf_smul (-1)) ∧
      ∃ p ∈ dsBand one_pos X_uHalf (PHalf_smul (-1)),
        PastPhotonAt one_pos X_uHalf (PHalf_smul (-1)) p ∧
        FutPhotonAt one_pos X_uHalf (PHalf_smul (-1)) p ∧
        ¬ PastExceptionalAt one_pos X_uHalf (PHalf_smul (-1)) p ∧
        ¬ FutExceptionalAt one_pos X_uHalf (PHalf_smul (-1)) p := by
  obtain ⟨hl, h, h₁, h₂, hp, -, -, -, r1, r2, r3, r4, -, -⟩ := leaf_every_one_instance
  have hpar := isParabolic_PHalf (l := -1) (by norm_num)
  have hlam := lam_PHalf (-1)
  have hl' : lam uHalf (PHalf (-1)) < -Real.tanh (1 / 4) := by rw [hlam]; exact hl
  have S := surgery_spec one_pos X_uHalf (PHalf_smul (-1)) hpar
  have hex : ∃ p ∈ dsBand one_pos X_uHalf (PHalf_smul (-1)),
      PastPhotonAt one_pos X_uHalf (PHalf_smul (-1)) p ∧
        FutPhotonAt one_pos X_uHalf (PHalf_smul (-1)) p := by
    have C : IsConj (1 / 2) baseU (PosposGlue.parab (-1)) uHalf (PHalf (-1)) := ⟨rfl, rfl⟩
    refine ⟨theta C one_pos hsTorusX_baseU X_uHalf (parab_smul_baseU (-1)) (PHalf_smul (-1)) _,
      theta_mem_dsBand C one_pos _ _ _ _ ?_,
      theta_pastPhotonAt C one_pos _ _ _ _ ⟨_, r1, r2⟩,
      theta_futPhotonAt C one_pos _ _ _ _ ⟨_, r3, r4⟩⟩
    rw [← region_eq_dsBand]
    exact hp
  obtain ⟨p, hp, hpP, hpF⟩ := hex
  have hx := photonAt_iff_not_exceptionalAt one_pos X_uHalf (PHalf_smul (-1)) hpar hl' hp
  exact ⟨uHalf_ne, X_uHalf, PHalf_smul (-1), hpar, hlam, hl',
    (past_boundary_DI one_pos _).2 ⟨_, X_uHalf, rfl⟩, encard_eq_zero.1 (S.none hl'),
    fun γ hγ s hs => absurd (S.ccc_iff.1 ⟨γ, hγ, s, hs⟩) (not_le.2 hl'), S.joins hl',
    p, hp, hpP, hpF, hx.2.1 hpP, hx.1.1 hpF⟩

/-- **The two other regimes** at `ζ = 1`, `u = B_{1/2} baseU`: `P = B_{1/2} P_1 B_{1/2}⁻¹` has
`λ = 1` and `D` has two compact `1`-leaves; `P = B_{1/2} P_l B_{1/2}⁻¹` with `l = −tanh(1/4) ≠ 0` has
`λ = −tanh(1/4)` and `D` has one. Both `P` are parabolic. -/
theorem half_instance_other_regimes :
    (PSL2.IsParabolic (pslEquivLorentz.symm (PHalf 1)) ∧ lam uHalf (PHalf 1) = 1 ∧
      (compactLeavesAt one_pos X_uHalf (PHalf_smul 1)).encard = 2) ∧
    (PSL2.IsParabolic (pslEquivLorentz.symm (PHalf (-Real.tanh (1 / 4)))) ∧
      lam uHalf (PHalf (-Real.tanh (1 / 4))) = -Real.tanh (1 / 4) ∧
      (compactLeavesAt one_pos X_uHalf (PHalf_smul (-Real.tanh (1 / 4)))).encard = 1) := by
  have ht : 0 < Real.tanh (1 / 4) := Pospos.tanh_quarter_pos (ζ := 1) one_pos
  have h1 := isParabolic_PHalf (l := 1) one_ne_zero
  have h2 := isParabolic_PHalf (l := -Real.tanh (1 / 4)) (neg_ne_zero.2 ht.ne')
  exact ⟨⟨h1, lam_PHalf _, (encard_compactLeavesAt one_pos _ _ h1).1 (by rw [lam_PHalf]; linarith)⟩,
    ⟨h2, lam_PHalf _, (encard_compactLeavesAt one_pos _ _ h2).2.1 (lam_PHalf _)⟩⟩

/-- **`−B_{nζ} u` is a lift of the photon `[−u]`.** -/
theorem xTor_deck (n : ℤ) (hu : 0 < hsTorusX (u : HS 2))
    (hu' : 0 < hsTorusX ((Bo (n * ζ) • u : HS.piece 2 .bdPlus) : HS 2)) :
    xTor ζ hu = xTor ζ hu' := by
  rw [xTor, xTor, ← orbitMk_smul (Multiplicative.ofAdd n) (HSTorus.mk ζ (-(u : HS 2)) _)]
  refine congrArg _ (HSTorus.ext ?_)
  show Bo (n * ζ) • -(u : HS 2) = -((Bo (n * ζ) • u : HS.piece 2 .bdPlus) : HS 2)
  rw [hs_smul_neg, coe_smul_piece]

/-- **The other lift of the instance's photon**: `B_1 u ≠ u`, `u = B_{1/2} baseU`, gives the same
photon of the torus of `ζ = 1`, and `B_1 P B_1⁻¹` has the same `λ = −1`. -/
theorem half_instance_deck :
    Bo 1 • uHalf ≠ uHalf ∧
      (∃ hu' : 0 < hsTorusX ((Bo 1 • uHalf : HS.piece 2 .bdPlus) : HS 2),
        xTor 1 X_uHalf = xTor 1 hu') ∧
      lam (Bo 1 • uHalf) (Bo 1 * PHalf (-1) * (Bo 1)⁻¹) = -1 := by
  have h1 : ((1 : ℤ) : ℝ) * 1 = 1 := by norm_num
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have := congrArg (fun w : HS.piece 2 .bdPlus => hsTorusF (w : HS 2)) h
    simp only [coe_smul_piece] at this
    rw [hsTorusF_boost 1 (mem_omega X_uHalf)] at this
    linarith
  · have hu' : 0 < hsTorusX ((Bo 1 • uHalf : HS.piece 2 .bdPlus) : HS 2) := by
      rw [coe_smul_piece]
      exact (X_Bo_pos_iff 1 (bdPlus_mem_closedDS uHalf)).2 X_uHalf
    have h := xTor_deck (ζ := 1) 1 X_uHalf (by rw [h1]; exact hu')
    simp only [h1] at h
    exact ⟨hu', h⟩
  · rw [lam_Bo X_uHalf (PHalf_smul (-1)) (isParabolic_PHalf (by norm_num)), lam_PHalf]

end GX.PosposNormalisation
