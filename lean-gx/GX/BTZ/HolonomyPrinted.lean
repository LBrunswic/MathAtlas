import GX.BTZ.E0Class
import GX.BTZ.SurfaceGroupNonMetabelian

/-!
# btz § 4.1, l.1153: the holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible

Target T-btz-holonomy-printed (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard
axioms, no cited input. The row `btzprop:holonomy_globally_hyperbolic_cauchy_compact` (l.1153–1155) is not marked here: the hypothesis is « `reg(M)` is
Cauchy-complete ». With « Cauchy-compact » as in l.227, `M` Cauchy-maximal or not, it is `isAdmissible_holonomy_printed`, `HolonomyPrintedCor.lean`.

> Let $M$ be a globally hyperbolic Cauchy-compact Cauchy-maximal $\mass{0}$-manifold with a Cauchy-surface homeomorphic to $\Sigma$ and with exactly $s$
> BTZ lines. These notations will be used throughout the section. (l.1124)
>
> Let […] be generators of $\pi_1(\Sigma^*)$ such that $(a_i,b_i)$ are interior each associated to a handle of $\Sigma^*$ and $(c_i)$ are peripheral each
> associated to a puncture. (l.1131–1132)
>
> The holonomy of a globally hyperbolic Cauchy-compact $\mass{0}$-manifold is admissible. (l.1154)

## Results, for the `𝔼₀`-manifolds of l.261–273, no atlas being chosen

* **Loops around a BTZ line.** `IsLoopAround U p γ`: `γ` is the class of `σ · C · σ⁻¹`, `C` the circle `t ↦ (τ, r e^{2πit})` around `p = (τ, 0)` in any
  isomorphism chart at `p` into `𝔼₀`, `σ` any path. `isLoopAround_iff_isConj`: the loops around a singular line are **one conjugacy class** of
  `π₁(reg(M))`; neither the chart, nor the radius, nor `σ`, nor the point of the line matters. `exists_isLoopAround`: there are some.
  `isBTZLoop_iff`: `GX.BTZAdm.IsBTZLoop`, which names the chart of an atlas, is the same thing for each atlas.
* **The holonomy around a line.** `holonomy_isLoopAround`: conjugate to that of `𝔼₀`, `GX.btzHol 0 (2π)`; so parabolic with tangent translation part, in
  both directions (`parabolic_tangent_of_isLoopAround`). Barbot § 7.3, quoted at l.1150, is not used.
* **The marking.** `Marking M g s x₀`: an isomorphism `Γ ≃* π₁(reg(M), x₀)`, a bijection of `{1, …, s}` with the singular lines (`SingLine M`), and `cⱼ`
  a loop around the `j`-th.
* **The proposition.** `isAdmissible_holonomy`; `isAdmissible_of_injective`, where the marking is only an injective morphism, any `cⱼ` around any line.
  `isAdmissible_iff`: the definition of l.1139–1146 word for word, with the line of the fixed points of `ρ_L(cⱼ)`.
* **Instance.** `exists_instance`: `𝔼₀`, with a loop around its line that is not trivial.

**The proof.** Two charts at a singular point differ by `(τ, z) ↦ (τ + a, e^{ib} z)` (`exists_transition`, from l.378), so a small circle of one is a turned
circle of the other; two points of the axis near one another have homotopic circles; a line is connected. The holonomy of one loop is that of
`GX.BTZAdm.holonomy_circleLoop`. « Discrete and faithful » is `GX.BTZAdm.linearPart_comp_faithful_discrete`, Barbot's theorem as proved in the library.

## Hypothesis checklist (`isAdmissible_holonomy`)

| paper | here |
|---|---|
| `𝔼₀`-manifold (l.261–273) | ✓ `IsSpacetime C`, `IsEManifold M {0}` |
| `M` connected | ✓ follows from `Σ` connected (l.1124); supposed |
| globally hyperbolic | ⚠ reading (DEC-358): causal with compact diamonds |
| Cauchy-compact, Cauchy-maximal (l.227, l.1124) | ⚠ replaced by what the proof uses of them (l.1149): `reg(M)` is Cauchy-complete, `Causal.Flat.IsCauchyComplete 2 (regFlat M)`, weaker than l.227 (the surface is space-like Lipschitz) |
| `2g − 2 + s > 0` (l.1124) | ✓ |
| « exactly `s` BTZ lines » | ✓ `Marking.line`, a bijection |
| `(aᵢ, bᵢ)` associated to the handles | ⚠ weakened: they are generators with `(cⱼ)` and the relation of l.1140; nothing is asked of their shape |
| `cⱼ` peripheral, associated to a puncture | ⚠ definition: `cⱼ` or `cⱼ⁻¹` is a loop around the `j`-th line. On the other side, one direction could be asked for all `j`; it is a case of this one. By hand, for `M ≅ Σ × ℝ`, the direction of a marking is the same for all `j`, by the relation in `H₁` |
| the holonomy `ρ` | ✓ each developing pair of `reg(M)`, read on `π₁` by `Causal.UniversalCover.deckHom` |
| admissible (l.1139) | ✓ `GX.BTZAdm.IsAdmissible`; « discrete »: its image is |

## SCOPE (disclosed)

* **Cauchy-compact, Cauchy-maximal.** That a Cauchy-maximal Cauchy-compact `M` has a Cauchy-complete `reg(M)` is in `CuspCauchy.lean`, not imported. If
  `M` is not Cauchy-maximal `reg(M)` need not be Cauchy-complete, and the proposition is proved through a maximal extension. Both are in
  `HolonomyPrintedCor.lean`.
* **The marking is data.** That a homeomorphism `M ≅ Σ × ℝ` that sends the lines to `S × ℝ` gives a `Marking` is by hand. An isomorphism of `π₁(Σ*)` with
  `π₁(reg(M))` for which some `cⱼ` is no loop around a line is not one: for it the conclusion may fail, `ρ_L(cⱼ)` being then hyperbolic for some, by hand.
* **The direction** of the `cⱼ` is not fixed here; in the main theorem it is (DEC-393, `GX/BTZ/Headline.lean`). With each marking, the one composed with a reflection of `Σ` is one too, for the opposite direction.
* « Peripheral » is not said for the ends of `reg(M)`, but for the lines.
* **An instance of all the hypotheses at once** is not in this file: `𝔼₀` has no marking with `2g − 2 + s > 0`. It is `GX.SurjConstruct.exists_level_two`
  (`GX/BTZ/SurjConstruct.lean`), `(g, s) = (0, 3)`, from the level 2 subgroup of `PSL₂(ℤ)`; and one for each admissible `ρ`, `s ≥ 1`: `exists_of_isAdmissible`.
* The carriers are in `Type`, as in `GX.E0Class`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real unitInterval

namespace HolonomyPrinted

open EGeZeroBridge E0Class BTZAdm

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr e0YStr

/-! ## 1. Classes of loops, up to conjugation -/

section Homotopy

variable {X : Type*} [TopologicalSpace X] {x₀ c c' : X}

/-- The class of `w · C · w⁻¹` in `π₁(X, x₀)`, for a loop `C` at `c` and a path `w` from `x₀` to `c`. -/
noncomputable def cls (w : Path x₀ c) (C : Path c c) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (w.trans (C.trans w.symm)))

theorem homotopic_of_eq {a b a' b' : X} {p q : Path a b} (h : p.Homotopic q) {p' q' : Path a' b'} (hp : ∀ t, p' t = p t) (hq : ∀ t, q' t = q t) :
    p'.Homotopic q' := by
  obtain rfl : a = a' := by rw [← p.source, ← hp, p'.source]
  obtain rfl : b = b' := by rw [← p.target, ← hp, p'.target]
  rwa [show p' = p from Path.ext (funext hp), show q' = q from Path.ext (funext hq)]

theorem quot_symm_trans_cancel {a b d : X} (P : Path.Homotopic.Quotient a b) (Q : Path.Homotopic.Quotient b d) : P.symm.trans (P.trans Q) = Q := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- **Freely homotopic loops give conjugate classes**, whatever the paths from the base point. -/
theorem isConj_cls {G : I × I → X} (hG : Continuous G) (h : ∀ s, G (s, 0) = G (s, 1)) {C : Path c c} {C' : Path c' c'} (hC : ∀ t, C t = G (0, t))
    (hC' : ∀ t, C' t = G (1, t)) (w : Path x₀ c) (w' : Path x₀ c') : IsConj (cls w C) (cls w' C') := by
  let β : Path c c' := ⟨⟨fun s => G (s, 0), by fun_prop⟩, by rw [← C.source, hC], by rw [← C'.source, hC']⟩
  have hβ : ∀ s, β s = G (s, 0) := fun _ => rfl
  let a1 : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun t => (0, t), by fun_prop⟩, rfl, rfl⟩
  let a2 : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun t => (t, 1), by fun_prop⟩, rfl, rfl⟩
  let b1 : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun t => (t, 0), by fun_prop⟩, rfl, rfl⟩
  let b2 : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun t => (1, t), by fun_prop⟩, rfl, rfl⟩
  haveI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have hsq : (a1.trans a2).Homotopic (b1.trans b2) := SimplyConnectedSpace.paths_homotopic _ _
  have hk : (C.trans β).Homotopic (β.trans C') := by
    refine homotopic_of_eq (hsq.map ⟨G, hG⟩) (fun t => ?_) (fun t => ?_)
    · rw [Path.map_coe, comp_apply, Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hC _
      · exact (hβ _).trans (h _)
    · rw [Path.map_coe, comp_apply, Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact hβ _
      · exact hC' _
  have hq : (Path.Homotopic.Quotient.mk C).trans (Path.Homotopic.Quotient.mk β) = (Path.Homotopic.Quotient.mk β).trans (Path.Homotopic.Quotient.mk C') := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]; exact Quotient.sound hk
  refine isConj_iff.2 ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (w.trans (β.trans w'.symm))), mul_inv_eq_iff_eq_mul.2 ?_⟩
  show (Path.Homotopic.Quotient.mk (w.trans (C.trans w.symm))).trans (Path.Homotopic.Quotient.mk (w.trans (β.trans w'.symm))) =
    (Path.Homotopic.Quotient.mk (w.trans (β.trans w'.symm))).trans (Path.Homotopic.Quotient.mk (w'.trans (C'.trans w'.symm)))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [quot_symm_trans_cancel, quot_symm_trans_cancel, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk C), hq,
    Path.Homotopic.Quotient.trans_assoc]

/-- The classes `w · C · w⁻¹`, `w` any path, are closed under conjugation. -/
theorem exists_cls_of_isConj {w : Path x₀ c} {C : Path c c} {γ : FundamentalGroup X x₀} (h : IsConj γ (cls w C)) : ∃ w' : Path x₀ c, γ = cls w' C := by
  obtain ⟨δ, hδ⟩ := isConj_iff.1 h.symm
  obtain ⟨d, hd⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath δ⁻¹)
  refine ⟨d.trans w, ?_⟩
  have h1 : γ = δ * cls w C * (δ⁻¹) := hδ.symm
  have h2 : Path.Homotopic.Quotient.symm (Path.Homotopic.Quotient.mk d) = FundamentalGroup.toPath δ := by
    rw [hd]
    show FundamentalGroup.toPath (δ⁻¹)⁻¹ = _
    rw [inv_inv]
  rw [h1]
  show (FundamentalGroup.toPath δ⁻¹).trans ((Path.Homotopic.Quotient.mk (w.trans (C.trans w.symm))).trans (FundamentalGroup.toPath δ)) =
    Path.Homotopic.Quotient.mk ((d.trans w).trans (C.trans (d.trans w).symm))
  rw [← hd, ← h2, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]

end Homotopy

/-! ## 2. Loops around a BTZ line -/

section Loops

/-- The point `(τ, r e^{iθ})` of `𝔼₀`. -/
noncomputable def circ (τ r θ : ℝ) : BTZE0 := E0.toPaper.symm (paperPt (τ, r, θ))

theorem continuous_circ : Continuous fun q : ℝ × ℝ × ℝ => circ q.1 q.2.1 q.2.2 := E0.toPaper.symm.continuous.comp continuous_paperPt

theorem circ_add_two_pi (τ r θ : ℝ) : circ τ r (θ + 2 * π) = circ τ r θ := by rw [circ, BTZCircle.paperPt_add_two_pi]; rfl

theorem isomE0_circ (a b τ r θ : ℝ) : BTZIsom.isomE0 a b (circ τ r θ) = circ (τ + a) r (θ + b) := by
  apply E0.toPaper.injective
  rw [BTZIsom.toPaper_isomE0, circ, circ, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, BTZIsom.paperIsom_apply]
  refine Prod.ext rfl ?_
  simp only [paperPt]
  push_cast
  rw [add_mul, Complex.exp_add]; ring

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- `γ ∈ π₁(U, x₀)` is the class of `w · C · w⁻¹`, where `C` is the circle `t ↦ (τ, r e^{2πit})` read in the chart `e`, `w` a path in `U`. -/
def IsCircle (U : Opens M) {x₀ : U} (e : OpenPartialHomeomorph M BTZE0) (τ r : ℝ) (γ : FundamentalGroup U x₀) : Prop :=
  ∃ (c : U) (C : Path c c) (w : Path x₀ c), (∀ t : I, (C t : M) = e.symm (circ τ r (2 * π * t))) ∧ γ = cls w C

/-- **A loop around the singular point `p`** of type `0`. There is a chart `e` at `p`, that is an isomorphism of an open neighbourhood of `p` onto an
open part of `𝔼₀`, any one and not one of an atlas; `p` is `(τ, 0)` in it, the closed disc `{τ} × {|z| ≤ r}` is in its image, and `γ` is the class in
`π₁(U, x₀)` of `w · C · w⁻¹`, where `C` is `t ↦ (τ, r e^{2πit})` and `w` is any path in `U`. For `U = reg(M)`. -/
def IsLoopAround (U : Opens M) (p : M) {x₀ : U} (γ : FundamentalGroup U x₀) : Prop :=
  ∃ (e : OpenPartialHomeomorph M BTZE0) (τ r : ℝ), IsIsoChart e ∧ p ∈ e.source ∧ E0.toPaper (e p) = (τ, 0) ∧ 0 < r ∧
    (∀ r' ∈ Icc 0 r, ∀ θ, circ τ r' θ ∈ e.target) ∧ IsCircle U e τ r γ

variable {U : Opens M} {x₀ : U} {e e₀ : OpenPartialHomeomorph M BTZE0} {γ γ' : FundamentalGroup U x₀} {p : M}

/-- A circle around the axis is in `reg(M)`. -/
theorem symm_circ_mem (he : IsIsoChart e) (hU : Reg 𝐆 𝐗 M ⊆ U) {τ r θ : ℝ} (hr : 0 < r) (h : circ τ r θ ∈ e.target) : e.symm (circ τ r θ) ∈ U := by
  refine hU (((isIsoChart_iff.1 he).symm.mem_reg_iff h).1 ((E0.mem_reg_iff_toPaper _).2 ?_))
  rw [circ, Homeomorph.apply_symm_apply]
  exact paperPt_snd_ne_zero hr.ne' τ θ

/-- **Two circles joined by circles in one chart are conjugate.** -/
theorem isConj_of_family (he : IsIsoChart e) (hU : Reg 𝐆 𝐗 M ⊆ U) {τ r a : ℝ → ℝ} (hτ : Continuous τ) (hr : Continuous r) (ha : Continuous a)
    (hr0 : ∀ s : I, 0 < r s) (h : ∀ (s : I) (θ : ℝ), circ (τ s) (r s) θ ∈ e.target) {c c' : U} {C : Path c c} {C' : Path c' c'}
    (hC : ∀ t : I, (C t : M) = e.symm (circ (τ 0) (r 0) (2 * π * t + a 0))) (hC' : ∀ t : I, (C' t : M) = e.symm (circ (τ 1) (r 1) (2 * π * t + a 1)))
    (w : Path x₀ c) (w' : Path x₀ c') : IsConj (cls w C) (cls w' C') := by
  let G : I × I → U := fun q => ⟨e.symm (circ (τ q.1) (r q.1) (2 * π * q.2 + a q.1)), symm_circ_mem he hU (hr0 q.1) (h q.1 _)⟩
  have hG : Continuous G := by
    have h1 : Continuous fun q : I × I => circ (τ q.1) (r q.1) (2 * π * q.2 + a q.1) := continuous_circ.comp
      (f := fun q : I × I => (τ q.1, r q.1, 2 * π * (q.2 : ℝ) + a q.1)) (by fun_prop)
    exact (e.continuousOn_symm.comp_continuous h1 fun q => h q.1 _).subtype_mk _
  refine isConj_cls hG (fun s => Subtype.ext ?_) (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_) w w'
  · show e.symm (circ (τ s) (r s) (2 * π * ((0 : I) : ℝ) + a s)) = e.symm (circ (τ s) (r s) (2 * π * ((1 : I) : ℝ) + a s))
    rw [← circ_add_two_pi (τ s) (r s) (2 * π * ((0 : I) : ℝ) + a s), Set.Icc.coe_one, Set.Icc.coe_zero, mul_zero, zero_add, mul_one, add_comm]
  · show (C t : M) = e.symm (circ (τ ((0 : I) : ℝ)) (r ((0 : I) : ℝ)) (2 * π * t + a ((0 : I) : ℝ)))
    rw [hC, Set.Icc.coe_zero]
  · show (C' t : M) = e.symm (circ (τ ((1 : I) : ℝ)) (r ((1 : I) : ℝ)) (2 * π * t + a ((1 : I) : ℝ)))
    rw [hC', Set.Icc.coe_one]

/-- There is a circle for each radius and each height. -/
theorem exists_isCircle [PathConnectedSpace U] (he : IsIsoChart e) (hU : Reg 𝐆 𝐗 M ⊆ U) {τ r : ℝ} (hr : 0 < r) (h : ∀ θ, circ τ r θ ∈ e.target) :
    ∃ γ : FundamentalGroup U x₀, IsCircle U e τ r γ := by
  let f : I → U := fun t => ⟨e.symm (circ τ r (2 * π * t)), symm_circ_mem he hU hr (h _)⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (e.continuousOn_symm.comp_continuous ?_ fun q => h _) _
    exact continuous_circ.comp (by fun_prop : Continuous fun q : I => (τ, r, 2 * π * (q : ℝ)))
  have h1 : f 1 = f 0 := by
    refine Subtype.ext ?_
    show e.symm (circ τ r (2 * π * ((1 : I) : ℝ))) = e.symm (circ τ r (2 * π * ((0 : I) : ℝ)))
    rw [← circ_add_two_pi τ r (2 * π * ((0 : I) : ℝ)), Set.Icc.coe_one, Set.Icc.coe_zero, mul_zero, zero_add, mul_one]
  let C : Path (f 0) (f 0) := ⟨⟨f, hf⟩, rfl, h1⟩
  have hC : ∀ t : I, (C t : M) = e.symm (circ τ r (2 * π * t)) := fun t => rfl
  exact ⟨_, f 0, C, PathConnectedSpace.somePath _ _, hC, rfl⟩

/-- The set of the loops around `p` is closed under conjugation. -/
theorem IsLoopAround.of_isConj (h : IsLoopAround U p γ) (hγ : IsConj γ' γ) : IsLoopAround U p γ' := by
  obtain ⟨e, τ, r, he, hp, h0, hr, hd, c, C, w, hC, rfl⟩ := h
  obtain ⟨w', h'⟩ := exists_cls_of_isConj hγ
  exact ⟨e, τ, r, he, hp, h0, hr, hd, c, C, w', hC, h'⟩

/-- A point with a loop around it is singular. -/
theorem IsLoopAround.mem_sing (h : IsLoopAround U p γ) : p ∈ Sing 𝐆 𝐗 M := by
  obtain ⟨e, τ, r, he, hp, h0, -⟩ := h
  intro hr
  exact (E0.mem_reg_iff_toPaper _).1 (((isIsoChart_iff.1 he).mem_reg_iff hp).1 hr) (by rw [h0]; rfl)

/-- A singular point is on the axis in each chart. -/
theorem toPaper_eq (he : IsIsoChart e) (hp : p ∈ e.source) (hs : p ∈ Sing 𝐆 𝐗 M) : E0.toPaper (e p) = ((E0.toPaper (e p)).1, 0) := by
  refine Prod.ext rfl ?_
  by_contra h
  exact hs (((isIsoChart_iff.1 he).mem_reg_iff hp).2 ((E0.mem_reg_iff_toPaper _).2 h))

/-- **Two charts at a singular point differ by an element of `isom(𝔼₀)`**: `(τ, z) ↦ (τ + a, e^{ib} z)` (l.378, `GX.BTZIsom.btzprop_isom_e0`). -/
theorem exists_transition (he : IsIsoChart e) (he₀ : IsIsoChart e₀) (hp : p ∈ e.source) (hp₀ : p ∈ e₀.source) (hs : p ∈ Sing 𝐆 𝐗 M) :
    ∃ a b : ℝ, ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ y ∈ e₀.source ∧ e₀ y = BTZIsom.isomE0 a b (e y) := by
  haveI : LocPathConnectedSpace BTZE0 := (btz_instances btz_two_pi_ne_zero).2.1
  set k := e.symm.trans e₀ with hk
  have hkc : Causal.IsAEChart 𝐆 𝐗 k := (isIsoChart_iff.1 he).symm.trans (isIsoChart_iff.1 he₀)
  have hpk : e p ∈ k.source := ⟨e.map_source hp, by show e.symm (e p) ∈ e₀.source; rwa [e.left_inv hp]⟩
  set W := connectedComponentIn k.source (e p) with hW
  have hWo : IsOpen W := k.open_source.connectedComponentIn
  have hWk : W ⊆ k.source := connectedComponentIn_subset _ _
  set k' := k.restrOpen W hWo with hk'
  have hk'c : Causal.IsAEChart 𝐆 𝐗 k' := isAEChart_of_locally fun x hx => ⟨k, hkc, hx.1, Eventually.of_forall fun _ => rfl⟩
  have hks : k'.source = W := by rw [hk', OpenPartialHomeomorph.restrOpen_source]; exact inter_eq_right.2 hWk
  let O : Opens BTZE0 := ⟨k'.source, k'.open_source⟩
  let V : Opens BTZE0 := ⟨k'.target, k'.open_target⟩
  have h1 := Causal.isAEMorphism_of_isAEChart hk'c (U := O) (V := V) k'.toHomeomorphSourceTarget rfl fun _ => rfl
  rw [← causalStr_opens, ← causalStr_opens, ← isAEMorphism_iff_causal] at h1
  have h2 : IsAEMorphism 𝐆 𝐗 (fun x : O => k' x) := (isAEMorphism_opensSingular_val V).comp h1
  have hloc : IsLocalHomeomorph (fun x : O => k' x) :=
    (V.isOpen.isOpenEmbedding_subtypeVal.comp k'.toHomeomorphSourceTarget.isOpenEmbedding).isLocalHomeomorph
  obtain ⟨a, b, hab⟩ := BTZIsom.btzprop_isom_e0 O (by show IsConnected k'.source; rw [hks]; exact isConnected_connectedComponentIn_iff.2 hpk)
    ⟨e p, by show e p ∈ k'.source; rw [hks]; exact mem_connectedComponentIn hpk,
      fun h => hs (((isIsoChart_iff.1 he).mem_reg_iff hp).2 h)⟩ _ h2 hloc
  refine ⟨a, b, ?_⟩
  filter_upwards [e.open_source.mem_nhds hp, e₀.open_source.mem_nhds hp₀,
    (e.continuousAt hp).preimage_mem_nhds (hWo.mem_nhds (mem_connectedComponentIn hpk))] with y h3 h4 h5
  refine ⟨h3, h4, ?_⟩
  have h6 := hab ⟨e y, by show e y ∈ k'.source; rw [hks]; exact h5⟩
  have h7 : k' (e y) = e₀ y := by show e₀ (e.symm (e y)) = e₀ y; rw [e.left_inv h3]
  rw [← h7]; exact h6

omit [SingularGXStructure 𝐆 𝐗 M] in
/-- Near `(τ, 0)` everything is in a given neighbourhood of `p`. -/
theorem exists_ball (hp : p ∈ e.source) {τ : ℝ} (h0 : E0.toPaper (e p) = (τ, 0)) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ ε > 0, ∀ τ' r θ : ℝ, |τ' - τ| < ε → 0 ≤ r → r < ε → circ τ' r θ ∈ e.target ∧ e.symm (circ τ' r θ) ∈ W := by
  have hep : e p = E0.toPaper.symm (τ, 0) := by rw [← h0, Homeomorph.symm_apply_apply]
  have h1 : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (e p) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hp)) ((e.continuousAt_symm (e.map_source hp)).preimage_mem_nhds (by rwa [e.left_inv hp]))
  rw [hep] at h1
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (E0.toPaper.symm.continuous.continuousAt.preimage_mem_nhds h1)
  refine ⟨ε, hε, fun τ' r θ h2 h3 h4 => hb ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq]
  refine max_lt (by rwa [Real.dist_eq]) ?_
  show dist ((r : ℂ) * Complex.exp (θ * Complex.I)) 0 < ε
  rwa [dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]

/-- **A loop around `p` is conjugate to a small circle of any other chart at `p`.** -/
theorem IsLoopAround.exists_isCircle (hU : Reg 𝐆 𝐗 M ⊆ U) (h : IsLoopAround U p γ) (he₀ : IsIsoChart e₀) (hp₀ : p ∈ e₀.source) :
    ∃ ε > 0, ∀ r, 0 < r → r < ε → ∀ γ₁ : FundamentalGroup U x₀, IsCircle U e₀ (E0.toPaper (e₀ p)).1 r γ₁ → IsConj γ γ₁ := by
  have hs := h.mem_sing
  obtain ⟨e, τ, R, he, hp, h0, hR, hd, c, C, w, hC, rfl⟩ := h
  obtain ⟨a, b, hab⟩ := exists_transition he he₀ hp hp₀ hs
  obtain ⟨ε, hε, hW⟩ := exists_ball hp h0 hab
  have hτ : (E0.toPaper (e₀ p)).1 = τ + a := by rw [hab.self_of_nhds.2.2, BTZIsom.toPaper_isomE0, h0, BTZIsom.paperIsom_apply]
  refine ⟨min ε R, lt_min hε hR, fun r hr hrε γ₁ hγ₁ => ?_⟩
  obtain ⟨c', C', w', hC', rfl⟩ := hγ₁
  have hrR := hrε.trans_le (min_le_right _ _)
  refine isConj_of_family he hU (τ := fun _ => τ) (r := fun s => (1 - s) * R + s * r) (a := fun s => -(s * b)) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s => ?_) (fun s θ => hd _ ⟨?_, ?_⟩ θ) (fun t => ?_) (fun t => ?_) w w'
  · nlinarith [s.2.1, s.2.2, mul_nonneg s.2.1 hr.le, mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hrR.le)]
  · nlinarith [s.2.1, s.2.2, mul_nonneg s.2.1 hr.le, mul_nonneg (sub_nonneg.2 s.2.2) hR.le]
  · nlinarith [s.2.1, s.2.2, mul_nonneg s.2.1 (sub_nonneg.2 hrR.le)]
  · rw [hC]; simp
  · rw [hC', hτ]
    simp only [sub_self, zero_mul, one_mul, zero_add]
    obtain ⟨h1, h2, h3, h4⟩ := hW τ r (2 * π * t + -b) (by simpa using hε) hr.le (hrε.trans_le (min_le_left _ _))
    rw [e.right_inv h1, isomE0_circ, neg_add_cancel_right] at h4
    rw [← h4, e₀.left_inv h3]

/-- **Loops around two singular points that are near one another are conjugate.** -/
theorem eventually_isConj [PathConnectedSpace U] (hU : Reg 𝐆 𝐗 M ⊆ U) (he : IsIsoChart e) (hp : p ∈ e.source) (hs : p ∈ Sing 𝐆 𝐗 M) :
    ∀ᶠ q in 𝓝 p, ∀ γ γ' : FundamentalGroup U x₀, IsLoopAround U p γ → IsLoopAround U q γ' → IsConj γ γ' := by
  obtain ⟨δ, hδ, hb⟩ := exists_ball hp (toPaper_eq he hp hs) univ_mem
  have hc : ContinuousAt (fun q => (E0.toPaper (e q)).1) p := (continuous_fst.comp E0.toPaper.continuous).continuousAt.comp (e.continuousAt hp)
  filter_upwards [e.open_source.mem_nhds hp, hc.eventually (Metric.ball_mem_nhds _ hδ)] with q hq hqδ γ γ' h h'
  obtain ⟨ε, hε, h1⟩ := h.exists_isCircle hU he hp
  obtain ⟨ε', hε', h1'⟩ := h'.exists_isCircle hU he hq
  set r := min δ (min ε ε') / 2 with hr
  have h2 : 0 < min δ (min ε ε') := lt_min hδ (lt_min hε hε')
  have h3 : r < min δ (min ε ε') := half_lt_self h2
  have hr0 : 0 < r := half_pos h2
  have hrδ := h3.trans_le (min_le_left _ _)
  have hrε := h3.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrε' := h3.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hqδ' : |(E0.toPaper (e q)).1 - (E0.toPaper (e p)).1| < δ := by rw [← Real.dist_eq]; exact hqδ
  obtain ⟨γ₁, h4⟩ := HolonomyPrinted.exists_isCircle (x₀ := x₀) he hU hr0 fun θ => (hb (E0.toPaper (e p)).1 r θ (by simpa using hδ) hr0.le hrδ).1
  obtain ⟨γ₂, h5⟩ := HolonomyPrinted.exists_isCircle (x₀ := x₀) he hU hr0 fun θ => (hb (E0.toPaper (e q)).1 r θ hqδ' hr0.le hrδ).1
  refine (h1 r hr0 hrε γ₁ h4).trans (IsConj.trans ?_ (h1' r hr0 hrε' γ₂ h5).symm)
  obtain ⟨c, C, w, hC, rfl⟩ := h4
  obtain ⟨c', C', w', hC', rfl⟩ := h5
  set τ := (E0.toPaper (e p)).1
  set τ' := (E0.toPaper (e q)).1
  refine isConj_of_family he hU (τ := fun s => τ + s * (τ' - τ)) (r := fun _ => r) (a := fun _ => 0) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun _ => hr0) (fun s θ => (hb _ r θ ?_ hr0.le hrδ).1) (fun t => by rw [hC]; simp) (fun t => by rw [hC']; simp) w w'
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg s.2.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans_lt hqδ'

/-- There are loops around each singular point of type `0`. -/
theorem exists_isLoopAround [PathConnectedSpace U] (hU : Reg 𝐆 𝐗 M ⊆ U) (hs : p ∈ Sing 𝐆 𝐗 M) (h0 : BTZType.HasType 0 p) (x₀ : U) :
    ∃ γ : FundamentalGroup U x₀, IsLoopAround U p γ := by
  haveI : LocallyConnectedSpace BTZE0 := by
    haveI : LocPathConnectedSpace BTZE0 := (btz_instances btz_two_pi_ne_zero).2.1
    infer_instance
  obtain ⟨-, h⟩ | ⟨h, -⟩ := h0
  · obtain ⟨e, he, hp⟩ := embedsIn_iff_exists_isAEChart.1 h
    rw [← isIsoChart_iff] at he
    have h0 := toPaper_eq he hp hs
    obtain ⟨δ, hδ, hb⟩ := exists_ball hp h0 univ_mem
    have h1 : ∀ r' ∈ Icc 0 (δ / 2), ∀ θ, circ (E0.toPaper (e p)).1 r' θ ∈ e.target := fun r' hr' θ =>
      (hb _ r' θ (by simpa using hδ) hr'.1 (hr'.2.trans_lt (half_lt_self hδ))).1
    obtain ⟨γ, hγ⟩ := exists_isCircle (x₀ := x₀) he hU (half_pos hδ) (h1 _ ⟨(half_pos hδ).le, le_rfl⟩)
    exact ⟨γ, e, _, _, he, hp, h0, half_pos hδ, h1, hγ⟩
  · exact absurd h (lt_irrefl 0)

/-- **The loops around a singular line are one conjugacy class of `π₁(reg(M))`**: neither the chart, nor the radius, nor the path `w`, nor the point of
the line matters. `Δ`, the connected component of `sing(M)` that contains `p` and `q`, is the « singular line » of l.273. -/
theorem isLoopAround_iff_isConj [PathConnectedSpace U] (hM : BTZType.IsEManifold M {0}) (hU : Reg 𝐆 𝐗 M ⊆ U) (h : IsLoopAround U p γ) {q : M}
    (hq : q ∈ connectedComponentIn (Sing 𝐆 𝐗 M) p) : IsLoopAround U q γ' ↔ IsConj γ γ' := by
  have hs := h.mem_sing
  have h0 : ∀ x ∈ Sing 𝐆 𝐗 M, BTZType.HasType 0 x := fun x hx => by
    obtain ⟨α, hα, h1⟩ := hM x hx
    obtain rfl : α = 0 := hα
    exact h1
  have hsub : connectedComponentIn (Sing 𝐆 𝐗 M) p ⊆ Sing 𝐆 𝐗 M := connectedComponentIn_subset _ _
  have key : ∀ x ∈ connectedComponentIn (Sing 𝐆 𝐗 M) p, ∀ y ∈ connectedComponentIn (Sing 𝐆 𝐗 M) p,
      ∀ γ γ' : FundamentalGroup U x₀, IsLoopAround U x γ → IsLoopAround U y γ' → IsConj γ γ' := fun x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂ (fun x y => ∀ γ γ' : FundamentalGroup U x₀, IsLoopAround U x γ → IsLoopAround U y γ' → IsConj γ γ')
      (fun x hx => by
        obtain ⟨γ, e, τ, r, he, hxe, -⟩ := exists_isLoopAround hU (hsub hx) (h0 x (hsub hx)) x₀
        exact nhdsWithin_le_nhds (eventually_isConj hU he hxe (hsub hx)))
      (fun x y z _ hy _ h1 h2 γ γ' h3 h4 => by
        obtain ⟨γ₁, h5⟩ := exists_isLoopAround hU (hsub hy) (h0 y (hsub hy)) x₀
        exact (h1 _ _ h3 h5).trans (h2 _ _ h5 h4))
      (fun x y _ _ h1 γ γ' h2 h3 => (h1 _ _ h3 h2).symm) hx hy
  constructor
  · exact key p (mem_connectedComponentIn hs) q hq γ γ' h
  · intro h1
    obtain ⟨γ₁, h2⟩ := exists_isLoopAround hU (hsub hq) (h0 q (hsub hq)) x₀
    exact h2.of_isConj (h1.symm.trans (key p (mem_connectedComponentIn hs) q hq γ γ₁ h h2))

end Loops

/-! ## 3. The loops of the charted class are the same -/

section Charted

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- `reg(M)` is path connected. -/
theorem pathConnectedSpace_of_subset_reg [T2Space M] (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U] : PathConnectedSpace U := by
  letI := E0Class.regChartedSpace U hU
  haveI : LocPathConnectedSpace U := Causal.Flat.locPathConnectedSpace_of_flat 2 U
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

variable [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] [T2Space M] [ConnectedSpace M]

/-- The circles of `GX.BTZAdm.BTZCircle` are circles in the sense of `IsLoopAround`. -/
theorem isLoopAround_cls_loop (h : IsSame M) (x₀ : E0LM.e0RegM M) (C : BTZCircle M) (w : Path x₀ (C.pt 0)) (hx : C.x ∉ E0LM.e0RegM M)
    (h0 : E0.paperOfY (chartAt E0Y C.x C.x) = (C.τ, 0))
    (hd : ∀ r' ∈ Icc 0 C.r, ∀ θ : ℝ, E0.paperInY (paperPt (C.τ, r', θ)) ∈ (chartAt E0Y C.x).target) :
    IsLoopAround (E0LM.e0RegM M) C.x (cls (X := E0LM.e0RegM M) w C.loop) := by
  set k := chartAt E0Y C.x with hk
  have hxk : C.x ∈ k.source := mem_chart_source E0Y C.x
  obtain ⟨u, hu⟩ : ∃ u, k C.x = Sum.inr u := by
    rcases hh : k C.x with m | u
    · exact absurd ((E0LM.mem_e0RegM_iff hxk).2 (hh ▸ inl_mem_e0Reg m)) hx
    · exact ⟨u, rfl⟩
  refine ⟨k.trans e0Inr.symm, C.τ, C.r, isIsoChart_iff.2 ((h.isAEChart_chartAt C.x).trans isAEChart_e0Inr.symm), ⟨hxk, ?_⟩, ?_, C.r_pos,
    fun r' hr' θ => ⟨?_, ?_⟩, C.pt 0, C.loop, w, fun t => rfl, rfl⟩
  · show k C.x ∈ e0Inr.symm.source
    rw [e0Inr_symm_source, hu]; exact ⟨u, rfl⟩
  · show E0.toPaper (e0Inr.symm (k C.x)) = _
    rw [← h0, hu]; rfl
  · show circ C.τ r' θ ∈ e0Inr.source
    rw [e0Inr_source]; trivial
  · exact hd r' hr' θ

/-- **`GX.BTZAdm.IsBTZLoop` does not depend on the atlas**: it is, for each atlas that agrees with the singular structure, to be a loop around a
singular point in the sense of `IsLoopAround`. -/
theorem isBTZLoop_iff (h : IsSame M) (x₀ : E0LM.e0RegM M) (γ : FundamentalGroup (E0LM.e0RegM M) x₀) :
    IsBTZLoop (M := M) x₀ (Causal.UniversalCover.deckHom γ) ↔ ∃ p, IsLoopAround (E0LM.e0RegM M) p γ := by
  haveI := e0RegM_connectedSpace M
  haveI := pathConnectedSpace_of_subset_reg (E0LM.e0RegM M) h.reg_eq.symm.subset
  constructor
  · rintro ⟨C, w, hx, h0, hd, hγ⟩
    exact ⟨C.x, (Causal.UniversalCover.deckHom_injective hγ) ▸ isLoopAround_cls_loop h x₀ C w hx h0 hd⟩
  · rintro ⟨p, hp⟩
    have hx : p ∉ E0LM.e0RegM M := fun h1 => hp.mem_sing (h.reg_eq.symm.subset h1)
    obtain ⟨C, rfl, h0, hd⟩ := exists_btzCircle p hx
    let w : Path x₀ (C.pt 0) := PathConnectedSpace.somePath _ _
    obtain ⟨w', rfl⟩ := exists_cls_of_isConj ((isLoopAround_iff_isConj h.isEManifold h.reg_eq.subset (isLoopAround_cls_loop h x₀ C w hx h0 hd)
      (mem_connectedComponentIn hp.mem_sing)).1 hp).symm
    exact ⟨C, w', hx, h0, hd, rfl⟩

end Charted

/-! ## 4. The holonomy around a BTZ line -/

section Holonomy

open Causal.Flat

/-- The inverse of a parabolic isometry with tangent translation part is one. -/
theorem parabolic_tangent_inv {φ : isom 2} (h : IsParabolic (linOf φ)) (h' : IsTangentTranslation φ) :
    IsParabolic (linOf φ⁻¹) ∧ IsTangentTranslation φ⁻¹ := by
  refine ⟨?_, ?_⟩
  · have h1 := h.zpow_linOf (n := -1) (by norm_num)
    rwa [zpow_neg_one] at h1
  · rw [isTangentTranslation_iff_isTangentAt_zero, isTangentAt_iff _ 0 (φ • 0)]
    intro v hv
    have h1 : linOf φ v = v := by
      rw [linOf_inv] at hv
      conv_lhs => rw [← hv]
      exact (linOf φ).apply_symm_apply v
    have h2 := (isTangentTranslation_iff_isTangentAt_zero φ).1 h' v h1
    rw [inv_smul_smul, ← neg_sub, minkB_neg_left, h2, neg_zero]

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M]

/-- **The holonomy around a BTZ line** (l.1150): for each developing pair `(D, ρ)` of `reg(M)`, the holonomy of a loop around a singular line is
conjugate in `Isom₀(𝕄)` to `GX.btzHol 0 (2π)`, the holonomy of `𝔼₀`. -/
theorem holonomy_isLoopAround (hM : BTZType.IsEManifold M {0}) {x₀ : regOpens M} {D : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
    {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆} (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ) {p : M}
    {γ : FundamentalGroup (regOpens M) x₀} (h : IsLoopAround (regOpens M) p γ) :
    ∃ g : 𝐆, ρ (Causal.UniversalCover.deckHom γ) = g * btzHol 0 (2 * π) * g⁻¹ := by
  letI := e0ChartedSpace hM
  have hs := isSame_e0ChartedSpace hM
  haveI := hs.hasGroupoid
  have key : ∀ (U : Opens M) (hU : (U : Set M) ⊆ Reg 𝐆 𝐗 M) [ConnectedSpace U], U = E0LM.e0RegM M → ∀ (x₀ : U)
      (D : Causal.UniversalCover (flatOf U hU) x₀ → 𝐗) (ρ : Causal.Deck (Causal.UniversalCover.proj (flatOf U hU) x₀) →* 𝐆),
      IsDevelopingPair (M := flatOf U hU) x₀ D ρ → ∀ γ : FundamentalGroup U x₀, IsLoopAround U p γ →
        ∃ g : 𝐆, ρ (Causal.UniversalCover.deckHom γ) = g * btzHol 0 (2 * π) * g⁻¹ := by
    rintro U hU _ rfl x₀ D ρ hpair γ h
    exact holonomy_btzLoop ((hs.isDevelopingPair_iff x₀ D ρ).2 hpair) ((isBTZLoop_iff hs x₀ γ).2 ⟨p, h⟩)
  exact key (regOpens M) subset_rfl hs.e0RegM_eq.symm x₀ D ρ hpair γ h

/-- Hence it is parabolic, with tangent translation part; for the two orientations of the loop. -/
theorem parabolic_tangent_of_isLoopAround (hM : BTZType.IsEManifold M {0}) {x₀ : regOpens M} {D : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
    {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆} (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ) {p : M}
    {γ : FundamentalGroup (regOpens M) x₀} (h : IsLoopAround (regOpens M) p γ ∨ IsLoopAround (regOpens M) p γ⁻¹) :
    IsParabolic (linOf (ρ (Causal.UniversalCover.deckHom γ))) ∧ IsTangentTranslation (ρ (Causal.UniversalCover.deckHom γ)) := by
  have key : ∀ γ : FundamentalGroup (regOpens M) x₀, IsLoopAround (regOpens M) p γ →
      IsParabolic (linOf (ρ (Causal.UniversalCover.deckHom γ))) ∧ IsTangentTranslation (ρ (Causal.UniversalCover.deckHom γ)) := by
    intro γ h
    obtain ⟨g, hg⟩ := holonomy_isLoopAround hM hpair h
    have h1 := btzHol_isParabolic 0 (by positivity : (2 * π : ℝ) ≠ 0)
    rw [← linOf_eq_linearPart] at h1
    rw [hg, isTangentTranslation_conj, linOf_mul, linOf_mul, linOf_inv]
    exact ⟨h1.conj (linOf_mem g), isTangentTranslation_btzHol _⟩
  rcases h with h | h
  · exact key γ h
  · obtain ⟨h1, h2⟩ := key _ h
    have h3 := parabolic_tangent_inv h1 h2
    have h4 : (ρ (Causal.UniversalCover.deckHom γ⁻¹))⁻¹ = ρ (Causal.UniversalCover.deckHom γ) := by rw [map_inv, map_inv, inv_inv]
    exact Eq.mp (congrArg (fun φ : 𝐆 => IsParabolic (linOf φ) ∧ IsTangentTranslation φ) h4) h3

end Holonomy

/-! ## 5. The marking, and the proposition -/

section Marked

open Causal.Flat

variable (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- The **singular lines** of `M`, the connected components of `sing(M)` (l.273); in an `𝔼₀`-manifold these are the BTZ lines. -/
def SingLine : Type := {Δ : Set M // ∃ p ∈ Sing 𝐆 𝐗 M, Δ = connectedComponentIn (Sing 𝐆 𝐗 M) p}

/-- **A marking of `reg(M)`** by the surface group of genus `g` with `s` punctures (l.1124–1140): the generators `a₁, b₁, …, c₁, …, c_s` of
`π₁(reg(M), x₀)`, with the one relation `∏ [aᵢ, bᵢ] ∏ cⱼ = 1`, given as an isomorphism from `Γ`; a numbering of the singular lines, exactly `s` of them;
and `cⱼ` is peripheral, a loop around the `j`-th line, in one direction or the other. -/
structure Marking (g s : ℕ) (x₀ : regOpens M) where
  /-- The generators. -/
  equiv : SurfaceGroup g s ≃* FundamentalGroup (regOpens M) x₀
  /-- The puncture, that is the BTZ line, to which `cⱼ` is associated. -/
  line : Fin s ≃ SingLine M
  /-- `cⱼ` turns once around it. -/
  peripheral : ∀ j, ∃ p ∈ (line j).1, IsLoopAround (regOpens M) p (equiv (SurfaceGroup.c j)) ∨
    IsLoopAround (regOpens M) p (equiv (SurfaceGroup.c j))⁻¹

variable {M}

/-- **« Admissible », word for word** (l.1139–1146, with l.1135–1137): the linear part `ρ_L` is faithful and discrete; each `ρ_L(cⱼ)` is parabolic; and
`τ_ρ(cⱼ)` is normal to the line `ℝu` of the fixed points of `ρ_L(cⱼ)`. -/
theorem isAdmissible_iff {g s : ℕ} (ρ : SurfaceGroup g s →* 𝐆) : IsAdmissible ρ ↔
    (Injective (linearPart.comp ρ) ∧ DiscreteTopology (linearPart.comp ρ).range) ∧ (∀ j, IsParabolic (linOf (ρ (SurfaceGroup.c j)))) ∧
      ∀ j, ∃ u : 𝐗, u ≠ 0 ∧ (∀ v, linOf (ρ (SurfaceGroup.c j)) v = v ↔ ∃ t : ℝ, v = t • u) ∧ minkB (trOf (ρ (SurfaceGroup.c j))) u = 0 := by
  constructor
  · intro h
    refine ⟨⟨h.1, h.2⟩, h.3, fun j => ?_⟩
    obtain ⟨u, h1, -, h2⟩ := exists_fixedLine_of_isParabolic (linOf_mem _) (h.3 j)
    exact ⟨u, h1, h2, (isTangentTranslation_iff_of_isParabolic h2).1 (h.4 j)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.1, h1.2, h2, fun j => by
      obtain ⟨u, -, h4, h5⟩ := h3 j
      exact (isTangentTranslation_iff_of_isParabolic h4).2 h5⟩

variable [T2Space M] [ConnectedSpace M] {C : Causal.Causality M}

/-- The form with the weakest hypothesis on the marking: an injective `μ : Γ → π₁(reg(M))` that sends each `cⱼ` to a loop around a singular line, in one
direction or the other. -/
theorem isAdmissible_of_injective (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : Causal.Flat.IsCauchyComplete 2 (regFlat M)) {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {D : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ) (μ : SurfaceGroup g s →* FundamentalGroup (regOpens M) x₀) (hμ : Injective μ)
    (hc : ∀ j, ∃ p, IsLoopAround (regOpens M) p (μ (SurfaceGroup.c j)) ∨ IsLoopAround (regOpens M) p (μ (SurfaceGroup.c j))⁻¹) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ) := by
  have hGr : GH (regFlat M) := by
    letI := e0ChartedSpace hM
    have h := isSame_e0ChartedSpace hM
    haveI := h.hasGroupoid
    haveI := hC.secondCountable
    obtain ⟨-, -, rfl⟩ := h.isSpacetime_iff.1 hC
    exact h.gh_iff.2 (E0AbsMax.gh_e0RegMFlat_e0 hG)
  let ν : SurfaceGroup g s →* Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) :=
    (Causal.UniversalCover.deckHom (Y := regFlat M) (y₀ := x₀)).comp μ
  have hν : Injective ν := Causal.UniversalCover.deckHom_injective.comp hμ
  have hnm := not_isMetabelianGroup_of_injective ν hν (SurfaceGroup.not_isMetabelianGroup hgs)
  obtain ⟨hlox, -, hρ, -, htf, -⟩ := holonomy_package_of_isCauchyComplete (regFlat M) hGr hK x₀ hnm D ρ hpair
  obtain ⟨S, hS⟩ := Causal.Flat.exists_developsCC_of_isCauchyComplete' (regFlat M) hGr hK hpair
  obtain ⟨hinj, hdisc⟩ := linearPart_comp_faithful_discrete (Causal.Flat.ccAction_of_developsCC hpair hS) hρ hlox
    (not_isMetabelianOn_range hρ hnm) htf
  have hle : (linearPart.comp (ρ.comp ν)).range ≤ (linearPart.comp ρ).range := by
    rintro _ ⟨a, rfl⟩
    exact ⟨ν a, rfl⟩
  have h1 := fun j => (hc j).imp fun p hp => parabolic_tangent_of_isLoopAround hM hpair hp
  refine ⟨fun a b h => hν (hinj h), ?_, fun j => (h1 j).choose_spec.1, fun j => (h1 j).choose_spec.2⟩
  haveI := hdisc
  exact DiscreteTopology.of_continuous_injective (f := Subgroup.inclusion hle)
    (Continuous.subtype_mk continuous_subtype_val _) (Subgroup.inclusion_injective hle)

/-- **The holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible** (l.1153–1155), from its regular part. `M` is a connected globally
hyperbolic `𝔼₀`-manifold in the sense of l.261–273 with a marking, `2g − 2 + s > 0`, and `reg(M)` is Cauchy-complete, which is what the proof uses of
« Cauchy-compact » and « Cauchy-maximal » (l.1149). Then `ρ`, read on `Γ` by the marking, is admissible, for each developing pair `(D, ρ)`. -/
theorem isAdmissible_holonomy (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : Causal.Flat.IsCauchyComplete 2 (regFlat M)) {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {D : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : IsDevelopingPair (M := regFlat M) x₀ D ρ) (μ : Marking M g s x₀) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) :=
  isAdmissible_of_injective hC hM hG hK hgs hpair _ μ.equiv.injective fun j => (μ.peripheral j).imp fun _ h => h.2

end Marked

/-! ## 6. An instance: `𝔼₀` -/

section Instance

/-- **An instance, `𝔼₀`**: a connected globally hyperbolic `𝔼₀`-manifold, and a loop around its BTZ line, whose holonomy is parabolic with tangent
translation part for each developing pair; so it is not the unit of `π₁(reg(𝔼₀))`. It has no marking of a surface with `2g − 2 + s > 0`. -/
theorem exists_instance : ∃ (x₀ : regOpens (IsomFamily.EAll none)) (γ : FundamentalGroup (regOpens (IsomFamily.EAll none)) x₀),
    IsSpacetime (modelCausality none) ∧ (modelCausality none).GloballyHyperbolic ∧ BTZType.IsEManifold (IsomFamily.EAll none) {0} ∧ IsLoopAround (regOpens (IsomFamily.EAll none)) (E0.toPaper.symm (0, 0)) γ ∧ γ ≠ 1 := by
  have hs := axis_mem_sing 0
  haveI := pathConnectedSpace_of_subset_reg (regOpens (IsomFamily.EAll none)) subset_rfl
  obtain ⟨x₀⟩ : Nonempty (regOpens (IsomFamily.EAll none)) := inferInstance
  obtain ⟨γ, hγ⟩ := exists_isLoopAround (U := regOpens (IsomFamily.EAll none)) subset_rfl hs (hasType_model none _) x₀
  refine ⟨x₀, γ, isSpacetime_model none, globallyHyperbolic_model none, isEManifold_model, hγ, ?_⟩
  rintro rfl
  obtain ⟨D, ρ, hpair⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) (M := regFlat (IsomFamily.EAll none)) x₀
  have h1 := (parabolic_tangent_of_isLoopAround isEManifold_model hpair (Or.inl hγ)).1
  have h2 : ρ (Causal.UniversalCover.deckHom (1 : FundamentalGroup (regOpens (IsomFamily.EAll none)) x₀)) = 1 :=
    (congrArg ρ (map_one (Causal.UniversalCover.deckHom (Y := regFlat (IsomFamily.EAll none)) (y₀ := x₀)))).trans (map_one ρ)
  rw [h2] at h1
  exact (exists_fixed_null_of_isParabolic (Causal.Flat.linOf_mem 1) h1).1 Causal.Flat.linOf_one'

end Instance

end HolonomyPrinted

end GX
