import GX.BTZ.CuspPotential
import GX.BTZ.LevelFourInstance

/-!
# Each admissible representation is the holonomy of a Cauchy-maximal, Cauchy-compact `𝔼₀`-manifold with `s` marked BTZ lines

Target `T-btz-surj-construct` (`roadmap/roadmap.toml`; plan: `lean-gx/campaign/T-btz-headline-repr/PLAN.md` § 2, step 11). `papers/btz/legacy/labeled/BTZ_1.tex`, § 4.2.
0 `sorry`, standard axioms, no cited input. **No row is marked**: `btzprop:surjective` (l.1250) is about a map between two sets of classes, which are not defined here; what is
proved is what its surjectivity asks of the manifolds. The map is onto, and the row is certified: `GX.DeformationSpace.btzprop_surjective` (`GX/BTZ/Headline.lean`).

> Starting from such an admissible representation $\rho: \Gamma \rightarrow \isom(\mass{})$, our goal is to construct a globally hyperbolic Cauchy-complete spacetime of given
> admissible holonomy. (l.1183)

> The holonomy map $$ \M_{g,s}(\mass{0}) \xrightarrow{~\reg~\circ~\Hol~} T\T_{g,s}$$ is surjective. (l.1250)

> […] we construct globally hyperbolic Cauchy-compact $\mass{0}$-manifold of arbitrary admissible holonomy via polyedron gluings; Choquet-Bruhat-Geroch Theorem then gives a
> Cauchy-maximal such $\mass{0}$-manifold. (l.318)

## Results

`Γ` is the surface group of genus `g` with `s` punctures, `ρ : Γ → Isom₀(𝕄)` is admissible (`GX.BTZAdm.IsAdmissible`), `s ≥ 1`, `2g − 2 + s > 0`.

* `exists_of_isAdmissible`: there is a connected globally hyperbolic, Cauchy-maximal, Cauchy-compact `𝔼₀`-manifold `N`, a marking `μ : Γ ≅ π₁(reg(N))`
  (`GX.HolonomyPrinted.Marking`: exactly `s` singular lines, `cⱼ` or `cⱼ⁻¹` a loop once around the `j`-th), and a developing pair `(𝒟, ϱ)` of `reg(N)` with `ϱ ∘ μ = ρ`: an equality,
  not a conjugation.
* `exists_of_isAdmissible_printed`: the same, with `N ≅ Σ × ℝ`, `Σ` a compact connected smooth Cauchy surface, the `j`-th line being `{q_j} × ℝ`, and `π₁(Σ ∖ {q_1, …, q_s}) ≅ Γ`.
* `exists_filling_of_isAdmissible`: the manifold `M` before the maximal extension, with its construction: `reg(M) = ρ(Γ)∖D(S)`, and the lines are the axes of the tubes put in.
* `exists_realization`: the manifold `M` alone, in the form that `GX.DeformationSpace.hol_surjective_iff` asks (`IsRealized ρ`, unfolded).
* `exists_level_two`: an instance, `(g, s) = (0, 3)`, of all the hypotheses of l.1153 (`GX.HolonomyPrinted.isAdmissible_holonomy_printed`), marking included.

For any manifold:
* `exists_maximal_extension`: a marked Cauchy-compact manifold has a Cauchy-maximal extension, Cauchy-compact, with the marking `φ_* ∘ μ`, the lines prolonged, and a developing
  pair with the same holonomy. `surjective_map_regIncl`: a Cauchy extension is onto on `π₁` of the regular parts; `exists_marking_extension`.
* `exists_product_of_marking`: a marked manifold is `S × ℝ` for each Cauchy surface `S`, with the lines `{q_j} × ℝ`, and `π₁(S ∖ {q_j}) ≅ Γ`.
* `exists_marked_filling`, `exists_cls_hol`: the marking of a filling of `Γ∖D(S)`; the holonomy of a loop read on `D(S)`.

## The proof

`GX.CuspPotential.exists_cusps` gives `S = {κx + f(x)}` with all the hypotheses of `GX.CuspFillCauchy.exists_fill_cauchyCompact`, so `B = ρ(Γ)∖D(S)` and the filling `M`, Cauchy-compact.
`D(S)` is convex, so there is a developing pair of `B`, injective, of image `D(S)`, whose holonomy is an isomorphism of `π₁(B)` onto `ρ(Γ)`
(`GX.DomainQuotient.exists_devPair`); as `ρ` is injective this is an isomorphism `μ : Γ ≅ π₁(B)` with `ϱ ∘ μ = ρ`. The circle `t ↦ (τ, r e^{2πit})` of the `j`-th tube lifts to
`t ↦ g_j 𝒟₀(τ, r, 2πt)`, from `P` to `k P`, `k = g_j btzHol(−2π) g_j⁻¹`, which is `ρ(cⱼ)` or its inverse; so, joined to the base point by a suitable path, it is `μ(cⱼ)` or its
inverse (`exists_cls_hol`). `B ≅ reg(M)` carries this to `M`. The maximal Cauchy extension `φ : M → N`: `N` retracts on a Cauchy surface that is in `φ(M)`, along causal curves which
keep the lines and `φ(M)`, so `φ_*` is an isomorphism of `π₁(reg)`; the lines correspond (`GX.LevelFour.exists_singLineEquiv`).

## Hypothesis checklist (`exists_of_isAdmissible`)

| the text | here |
|---|---|
| `ρ` admissible (l.1139–1146) | ✓ `IsAdmissible ρ` |
| `s > 0`, `2g − 2 + s > 0` (l.1181) | ✓ carried: the assumptions of § 4.2, so of l.1250. In l.291 and l.1648 `s > 0` is missing, and is added by the author (DEC-394) |
| `𝔼₀`-manifold (l.261–273) | ✓ `IsSpacetime D`, `IsEManifold N {0}` |
| globally hyperbolic | ⚠ reading (DEC-358): causal with compact diamonds; it has a Cauchy surface |
| Cauchy-maximal | ✓ `IsCauchyMaximal D {0}` |
| Cauchy-compact (l.227) | ✓ strong form, `IsSmoothCauchyCompact`: compact, `C^∞` at the BTZ points too, space-like at the regular ones |
| homeomorphic to `Σ × ℝ` with exactly `s` marked singular lines (l.291) | ✓ `exists_of_isAdmissible_printed`; ⚠ that `Σ` has genus `g` is by hand: see SCOPE (a) |
| the holonomy is `ρ` | ✓ exactly, for a developing pair; for any other one, up to conjugation |

## SCOPE (disclosed)

* (a) **The genus.** `Σ` is compact, connected, a smooth surface in `N`, and `π₁(Σ ∖ {q_j}) ≅ Γ`. That it is then the closed orientable surface of genus `g` is by hand:
  `reg(N) ≅ (Σ ∖ {q_j}) × ℝ` is oriented, so `Σ` is orientable; `Γ` is free on `2g + s − 1` generators, which gives the genus, by the classification of surfaces. The group
  `π₁(Σ ∖ {q_j})` alone does not say that `Σ` is orientable: a Klein bottle has the same one as a torus, with `s` points taken out of
  each. The marking is an isomorphism of groups that respects the punctures; that it comes from a homeomorphism is not said.
* (b) **The direction.** It is not said which of `cⱼ`, `cⱼ⁻¹` is the loop. By `GX.HolonomyPrinted.Marking.isDirect_iff` it is `cⱼ` for all `j` if and only if `ρ` is direct.
  « Direct » is a word for the loops, and mathlib's `a * b` in `π₁` is « `b`, then `a` »: the holonomy of a direct `cⱼ` is conjugate to `btzHol 0 (2π)`, which is `θ ↦ θ − 2π`
  (`GX.CuspTube.btzHol_smul_dev`). The text has `θ ↦ θ + Θ`, `Θ > 0` (l.1242): these `ρ` are the opposite ones here. The theorem is for both; the main theorem takes the direct ones (DEC-393).
* (c) The two sets of classes and the map are in `GX/BTZ/DeformationSpace.lean`, not imported; `GX/BTZ/Headline.lean`
  joins the two files. The first has also the passage of a marking to a Cauchy extension, proved here
  independently, and here the holonomy is kept exactly. That `N` is unique, or depends continuously on `ρ`, is not here.
* (d) `N` is not compared with the manifold of the text, built from an ideal triangulation (l.1190–1246).
* (e) `s = 0` is not covered. The instance is of genus `0` and linear; no admissible `ρ` of genus `g ≥ 1` is exhibited here. For
  `(1, 1)`, with translation parts that no conjugation removes: `GX.TorusInstance.exists_mfd` (`GX/BTZ/TorusInstance.lean`).
* (f) The carriers are in `Type`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX.SurjConstruct

open Set Filter Topology Function TopologicalSpace
open scoped Real unitInterval Pointwise
open EGeZeroBridge E0Class HolonomyPrinted BTZAdm
open DomainQuotient (IsQuotProj domOpens)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr e0YStr

/-! ## 1. `π₁` and homotopies -/

section Topological

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- **Freely homotopic loops, with the path of the base points**: if `G(s, ·)` is a loop for each `s`, `C = G(0, ·)`, `C' = G(1, ·)` and `β = G(·, 0)`, then `C` and
`β · C' · β⁻¹` have one class. `GX.HolonomyPrinted.isConj_cls` says only that the classes are conjugate. -/
theorem cls_eq_of_homotopy {x₀ c c' : A} {G : I × I → A} (hG : Continuous G) (h : ∀ s, G (s, 0) = G (s, 1)) {C : Path c c} {C' : Path c' c'}
    (hC : ∀ t, C t = G (0, t)) (hC' : ∀ t, C' t = G (1, t)) {β : Path c c'} (hβ : ∀ s, β s = G (s, 0)) (w : Path x₀ c) : cls w C = cls (w.trans β) C' := by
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
  show Path.Homotopic.Quotient.mk (w.trans (C.trans w.symm)) = Path.Homotopic.Quotient.mk ((w.trans β).trans (C'.trans (w.trans β).symm))
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk β) (Path.Homotopic.Quotient.mk C'), ← hq, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk β), Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- **A map with a right inverse up to homotopy is onto on `π₁`**, if the homotopy `H` from the identity to `j ∘ r` moves the base point `j(a₀)` along a path that comes
from `A`. -/
theorem map_surjective_of_homotopy (j : C(A, B)) (r : C(B, A)) {H : I × B → B} (hH : Continuous H) (h0 : ∀ b, H (0, b) = b)
    (h1 : ∀ b, H (1, b) = j (r b)) (a₀ : A) (α : Path a₀ (r (j a₀))) (hα : ∀ s, j (α s) = H (s, j a₀)) : Surjective (FundamentalGroup.map j a₀) := fun γ => by
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  refine ⟨cls α (p.map r.continuous), ?_⟩
  have h2 : cls (Path.refl (j a₀)) p = γ := by
    show Path.Homotopic.Quotient.mk ((Path.refl (j a₀)).trans (p.trans (Path.refl (j a₀)).symm)) = FundamentalGroup.toPath γ
    rw [Path.refl_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl, hp]
  have h3 := cls_eq_of_homotopy (G := fun q : I × I => H (q.1, p q.2)) (by fun_prop) (fun s => by simp) (C := p) (C' := (p.map r.continuous).map j.continuous)
    (fun t => (h0 _).symm) (fun t => (h1 _).symm) (β := α.map j.continuous) (fun s => by simp [hα]) (Path.refl _)
  rw [map_cls, ← h2, h3]
  show Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk _
  rw [Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  congr 3
  exact (Path.Homotopic.Quotient.trans_refl _).symm

/-- A homeomorphism is bijective on `π₁`. -/
theorem bijective_map_homeomorph (f : A ≃ₜ B) (a₀ : A) : Bijective (FundamentalGroup.map (f : C(A, B)) a₀) :=
  ⟨map_injective_of_homotopy (f : C(A, B)) (f.symm : C(B, A)) (H := fun q => q.2) continuous_snd (fun _ => rfl) (fun a => (f.symm_apply_apply a).symm) _,
    map_surjective_of_homotopy (f : C(A, B)) (f.symm : C(B, A)) (H := fun q => q.2) continuous_snd (fun _ => rfl) (fun b => (f.apply_symm_apply b).symm) _
      ((Path.refl a₀).cast rfl (f.symm_apply_apply a₀)) fun _ => rfl⟩

end Topological

/-! ## 2. The holonomy along a local isometry, exactly -/

section Transport

open Causal.Flat

/-- **A developing pair of `Q` with the holonomy of `P`, exactly**: for `f : P → Q` a local isometry, `(𝒟, ϱ)` a developing pair of `P`, there is one `(𝒟', ϱ')` of `Q`
with `ϱ' ∘ π₁(f) = ϱ`. -/
theorem exists_devPair_map {P Q : FlatSpacetime.{0} 2} {f : C(P, Q)} (hf : IsLocalIsometry 2 f) {p₀ : P} {𝒟 : Causal.UniversalCover P p₀ → 𝐗}
    {ϱ : Causal.Deck (Causal.UniversalCover.proj P p₀) →* 𝐆} (hpair : IsDevelopingPair p₀ 𝒟 ϱ) :
    ∃ (𝒟' : Causal.UniversalCover Q (f p₀) → 𝐗) (ϱ' : Causal.Deck (Causal.UniversalCover.proj Q (f p₀)) →* 𝐆), IsDevelopingPair (f p₀) 𝒟' ϱ' ∧
      ∀ γ : FundamentalGroup P p₀, ϱ' (Causal.UniversalCover.deckHom (FundamentalGroup.map f p₀ γ)) = ϱ (Causal.UniversalCover.deckHom γ) := by
  obtain ⟨𝒟₁, ϱ₁, h1⟩ := exists_isDevelopingPair (d := 2) (M := Q) (f p₀)
  have hL := continuous_coverMap f p₀
  obtain ⟨g, hg, -⟩ := BTZHolInj.exists_conj_of_lift hpair h1 hf hL fun _ => rfl
  refine ⟨_, _, BTZHolInj.isDevelopingPair_conj h1 g⁻¹, fun γ => ?_⟩
  haveI : Nonempty (Causal.UniversalCover P p₀) := ⟨Causal.UniversalCover.base _⟩
  refine BTZHolInj.isom_eq_of_smul_dev (E := 𝒟) ?_ fun z => ?_
  · letI := flatCoverChartedSpace 2 P p₀
    exact (BTZHolInj.isLocalIsometry_dev hpair).isOpenMap
  · have h2 : 𝒟 z = g⁻¹ • 𝒟₁ (coverMap f p₀ z) := by rw [hg, inv_smul_smul]
    rw [← hpair.equiv, h2, ← (BTZHolInj.isDevelopingPair_conj h1 g⁻¹).equiv, ← coverMap_deckHom, hg, inv_smul_smul]

end Transport

/-! ## 3. A Cauchy extension carries the marking and the holonomy -/

section Extension

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N}

/-- **A Cauchy embedding is onto on the `π₁` of the regular parts.** With `GX.HolonomyPrinted.injective_map_regIncl` it is an isomorphism. -/
theorem surjective_map_regIncl (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) (x₀ : regOpens M) :
    Surjective (FundamentalGroup.map (regIncl h) x₀) := by
  haveI := hD.t2
  haveI := hD.secondCountable
  have hE := isCauchyEmbedding hC hD h
  obtain ⟨S, hS⟩ := h.exists_cauchy
  obtain ⟨H, hH, h0, h1, hreg, hle⟩ := exists_retraction hD h.2 hS.2
  have hφ := h.isOpenEmbedding
  -- `φ(M)` is causally convex, so the retraction on `φ(S)` keeps it
  have hcv : D.CausallyConvexIn (range φ) ⊤ := by
    have h2 : (hE.rangeOpens : Set N) = range φ := hE.coe_rangeOpens
    rw [← h2]
    exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hE.2.1 (EGeZeroCausality.singularFlatAxioms hD).causallyArcConnected
      le_top (by rw [h2]; exact image_subset_range _ _) ((hE.isEMorphism.isCauchySurface_iff hE.injective S).1 hS.1) hS.2
  have h1' : ∀ y, H (1, y) ∈ range φ := fun y => image_subset_range _ _ (h1 y)
  have hr : ∀ (s : I) (x : M), H (s, φ x) ∈ range φ := fun s x => by
    rcases hle s (φ x) with h2 | h2
    · exact hcv.2 _ (h1' _) _ ⟨x, rfl⟩ (Causal.Causality.mem_diamond.2 h2)
    · exact hcv.2 _ ⟨x, rfl⟩ _ (h1' _) (Causal.Causality.mem_diamond.2 h2)
  let e := hφ.isEmbedding.toHomeomorph
  have he : ∀ y, φ (e.symm y) = y := fun y => congrArg Subtype.val (e.apply_symm_apply y)
  have hm : ∀ y : range φ, (y : N) ∈ Reg 𝐆 𝐗 N → e.symm y ∈ Reg 𝐆 𝐗 M := fun y hy =>
    (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding hφ h.isAEMorphism _).1 ((he y).symm ▸ hy)
  let r : C(regOpens N, regOpens M) := ⟨fun y => ⟨e.symm ⟨H (1, y), h1' y⟩, hm _ (hreg 1 y y.2)⟩,
    (e.symm.continuous.comp ((hH.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)).subtype_mk _⟩
  -- the path of the base point, in `M`
  let α : Path x₀ (r (regIncl h x₀)) := ⟨⟨fun s => ⟨e.symm ⟨H (s, φ x₀), hr _ _⟩, hm _ (hreg _ _ (regIncl h x₀).2)⟩,
      (e.symm.continuous.comp ((hH.comp (continuous_id.prodMk continuous_const)).subtype_mk _)).subtype_mk _⟩,
    Subtype.ext (hφ.injective ((he _).trans (h0 _))), rfl⟩
  exact map_surjective_of_homotopy (regIncl h) r (H := fun q => ⟨H (q.1, q.2), hreg _ _ q.2.2⟩)
    ((hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _) (fun b => Subtype.ext (h0 _))
    (fun b => Subtype.ext (he ⟨H (1, b), h1' b⟩).symm) x₀ α fun s => Subtype.ext (he _)

/-- **A Cauchy extension carries the marking**: the generators are the images of those of `M`, and the `j`-th line is the one that prolongs the `j`-th line of `M`. -/
theorem exists_marking_extension (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) {g s : ℕ} {x₀ : regOpens M} (μ : Marking M g s x₀) :
    ∃ ν : Marking N g s (regIncl h x₀), (∀ γ, ν.equiv γ = FundamentalGroup.map (regIncl h) x₀ (μ.equiv γ)) ∧ ∀ j, φ '' (μ.line j).1 ⊆ (ν.line j).1 := by
  obtain ⟨L, hL⟩ := LevelFour.exists_singLineEquiv hC hD h
  refine ⟨⟨μ.equiv.trans (MulEquiv.ofBijective _ ⟨injective_map_regIncl hC hD h x₀, surjective_map_regIncl hC hD h x₀⟩), μ.line.trans L, fun j => ?_⟩,
    fun γ => rfl, fun j => hL _⟩
  obtain ⟨p, hp, h1⟩ := μ.peripheral j
  refine ⟨φ p, hL _ ⟨p, hp, rfl⟩, h1.imp (fun h2 => h2.map_regIncl h) fun h2 => ?_⟩
  have h3 := h2.map_regIncl h
  rw [map_inv] at h3
  exact h3

/-- **The Cauchy-maximal extension, with the marking and the holonomy** (l.233, l.318): `M` a connected globally hyperbolic Cauchy-compact `𝔼₀`-manifold with a marking `μ` and
a developing pair `(𝒟, ϱ)` of its regular part. It has a Cauchy-maximal extension `φ : M → N` of the same kind, Cauchy-compact, with a marking `ν = φ_* ∘ μ`, whose lines
prolong those of `M`, and a developing pair with the same holonomy, `ϱ' ∘ ν = ϱ ∘ μ`, not only up to conjugation. -/
theorem exists_maximal_extension [T2Space M] [ConnectedSpace M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : SmoothCauchy.IsSmoothCauchyCompact C) {g s : ℕ} {x₀ : regOpens M} (μ : Marking M g s x₀) {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗}
    {ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆} (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ϱ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (_ : T2Space N) (_ : ConnectedSpace N) (D : Causal.Causality N) (φ : M → N)
      (h : IsCauchyEmb C D φ), IsSpacetime D ∧ BTZType.IsEManifold N {0} ∧ D.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact D ∧ IsCauchyMaximal D {0} ∧
        ∃ ν : Marking N g s (regIncl h x₀), (∀ γ, ν.equiv γ = FundamentalGroup.map (regIncl h) x₀ (μ.equiv γ)) ∧ (∀ j, φ '' (μ.line j).1 ⊆ (ν.line j).1) ∧
          ∃ (𝒟' : Causal.UniversalCover (regFlat N) (regIncl h x₀) → 𝐗) (ϱ' : Causal.Deck (Causal.UniversalCover.proj (regFlat N) (regIncl h x₀)) →* 𝐆),
            Causal.Flat.IsDevelopingPair (M := regFlat N) (regIncl h x₀) 𝒟' ϱ' ∧
              ∀ γ, ϱ' (Causal.UniversalCover.deckHom (ν.equiv γ)) = ϱ (Causal.UniversalCover.deckHom (μ.equiv γ)) := by
  obtain ⟨N, _, st, D, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hC) hG
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm st
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb C D φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hC hD).2 h2
  haveI := hφ.connectedSpace hD
  haveI := hD.t2
  have hN := hφ.isEManifold hD hM
  obtain ⟨ν, h4, h5⟩ := exists_marking_extension hC hD hφ μ
  obtain ⟨𝒟', ϱ', h6, h7⟩ := exists_devPair_map (P := regFlat M) (Q := regFlat N) (f := regIncl hφ) (isLocalIsometry_regIncl hφ) hpair
  refine ⟨N, _, _, inferInstance, inferInstance, D, φ, hφ, hD, hN, hφ.2, LevelFour.isSmoothCauchyCompact_of_isCauchyEmb hC hD hφ hK,
    (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hN).2 h3, ν, h4, h5, 𝒟', ϱ', h6, fun γ => ?_⟩
  rw [h4]
  exact h7 (μ.equiv γ)

end Extension

/-! ## 4. The holonomy of a loop of `Γ∖D(S)`, read on `D(S)` -/

section Quotient

open Causal.Flat

variable {Γ : Subgroup 𝐆} {S : Set 𝐗} {B : FlatSpacetime.{0} 2} {b₀ : B} {𝒟 : Causal.UniversalCover B b₀ → 𝐗}
  {ϱ : Causal.Deck (Causal.UniversalCover.proj B b₀) →* 𝐆} {π' : domOpens S → B}

/-- `Γ` is free on `D(S)`: two elements that agree at one point are equal. -/
theorem eq_of_smul_eq (hS : CCAction Γ S) {k k' : 𝐆} (hk : k ∈ Γ) (hk' : k' ∈ Γ) {x : 𝐗} (hx : x ∈ domOpens S) (h : k • x = k' • x) : k = k' := by
  by_contra hne
  have h1 := DomainQuotient.minkQ_pos hS (Γ.mul_mem (Γ.inv_mem hk') hk) (fun h0 => hne (inv_mul_eq_one.1 h0).symm) hx
  rw [mul_smul, h, inv_smul_smul, sub_self, minkQ_zero] at h1
  exact lt_irrefl _ h1

/-- **The holonomy of a loop of `Γ∖D(S)`**: let `P` be a path of `D(S)` over a loop `K` of `Γ∖D(S)`, from `P(0)` to `kP(0)`, `k ∈ Γ`. For some path `w` from the base point,
the class of `w · K · w⁻¹` has the holonomy `k⁻¹`; the inverse comes from the composition of `π₁` in mathlib, for which `a * b` is « `b`, then `a` ». -/
theorem exists_cls_hol (hS : CCAction Γ S) (hpair : IsDevelopingPair b₀ 𝒟 ϱ) (hr : range 𝒟 = domOpens S) (hϱ : ϱ.range = Γ) (hπ : IsQuotProj Γ π')
    (hD : ∀ (z) (p : domOpens S), 𝒟 z = p → Causal.UniversalCover.proj B b₀ z = π' p) {c : B} (K : Path c c) {P : I → 𝐗} (hP : Continuous P)
    (hPS : ∀ t, P t ∈ domOpens S) (hPK : ∀ t, π' ⟨P t, hPS t⟩ = K t) {k : 𝐆} (hk : k ∈ Γ) (h1 : P 1 = k • P 0) :
    ∃ w : Path b₀ c, ϱ (Causal.UniversalCover.deckHom (cls w K)) = k⁻¹ := by
  have hDc : Continuous 𝒟 := by
    letI := flatCoverChartedSpace 2 B b₀
    exact (BTZHolInj.isLocalIsometry_dev hpair).continuous
  have hDS : ∀ z, 𝒟 z ∈ domOpens S := fun z => hr.subset ⟨z, rfl⟩
  -- the point of the universal cover over `P(0)`, and a path that represents it
  obtain ⟨⟨c', q⟩, hz⟩ : P 0 ∈ range 𝒟 := by rw [hr]; exact hPS 0
  obtain rfl : c' = c := (hD _ ⟨P 0, hPS 0⟩ hz).trans ((hPK 0).trans K.source)
  obtain ⟨w, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  refine ⟨w, ?_⟩
  -- the lift of `K` from it is `P`
  let L := Causal.UniversalCover.liftFrom (Path.Homotopic.Quotient.mk w) K
  have hL : (fun t => (⟨𝒟 (L t), hDS _⟩ : domOpens S)) = fun t => ⟨P t, hPS t⟩ := by
    refine hπ.covering.eq_of_comp_eq ((hDc.comp L.continuous).subtype_mk _) (hP.subtype_mk _) (funext fun t => ?_) 0 (Subtype.ext ?_)
    · show π' ⟨𝒟 (L t), hDS _⟩ = π' ⟨P t, hPS t⟩
      rw [← hD (L t) _ rfl, hPK]; rfl
    · show 𝒟 (L 0) = P 0
      rw [L.source]; exact hz
  have h2 : 𝒟 (L 1) = P 1 := congrArg Subtype.val (congrFun hL 1)
  -- its end is the image of its origin by the deck transformation of `(w · K · w⁻¹)⁻¹`
  have h3 : L 1 = (Causal.UniversalCover.deckHom (cls w K)⁻¹).1 ⟨c', Path.Homotopic.Quotient.mk w⟩ := by
    rw [L.target, Causal.UniversalCover.deckHom_apply, inv_inv]
    refine Causal.UniversalCover.ext rfl (heq_of_eq ?_)
    show (Path.Homotopic.Quotient.mk w).trans (Path.Homotopic.Quotient.mk K) =
      (Path.Homotopic.Quotient.mk (w.trans (K.trans w.symm))).trans (Path.Homotopic.Quotient.mk w)
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [h3, hpair.equiv, hz, h1] at h2
  have h4 := eq_of_smul_eq hS (hϱ ▸ ⟨_, rfl⟩) hk (hPS 0) h2
  rw [map_inv, map_inv] at h4
  rw [← h4, inv_inv]

/-- **`π₁(Γ∖D(S)) ≅ Γ`, for a representation**: if `ρ : G → Isom₀(𝕄)` is injective of image `Γ`, there is an isomorphism `μ : G → π₁(Γ∖D(S))` with `ϱ ∘ μ = ρ`. -/
theorem exists_mulEquiv {G : Type*} [Group G] {ρ : G →* 𝐆} (hρ : Injective ρ) (hi : Injective ϱ) (hr : ϱ.range = ρ.range) :
    ∃ μ : G ≃* FundamentalGroup B b₀, ∀ γ, ϱ (Causal.UniversalCover.deckHom (μ γ)) = ρ γ := by
  haveI := locPathConnectedSpace_of_flat 2 B
  let ϱ' := ϱ.comp (Causal.UniversalCover.deckHom (Y := B) (y₀ := b₀))
  have hi' : Injective ϱ' := hi.comp Causal.UniversalCover.deckHom_injective
  have hr' : ϱ'.range = ρ.range := by
    rw [← hr, MonoidHom.range_comp, MonoidHom.range_eq_top.2 (Causal.UniversalCover.deckHom_surjective (semilocallySimplyConnected_of_flat 2 B)),
      ← MonoidHom.range_eq_map]
  let e : FundamentalGroup B b₀ ≃* ρ.range := (MonoidHom.ofInjective hi').trans (MulEquiv.subgroupCongr hr')
  refine ⟨(MonoidHom.ofInjective hρ).trans e.symm, fun γ => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (MonoidHom.ofInjective hρ γ))

end Quotient

/-! ## 5. The marking of a filling -/

section Filled

open Causal.Flat
open CuspFill (CuspFamily Filling bluntTube tube)

/-- `B → reg(M)` is a local isometry of the flat structures, `M` a filling of the cusps of `B`. -/
theorem isLocalIsometry_incl {B : FlatSpacetime.{0} 2} {ι : Type} {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M] :
    letI := CuspFill.flatStr B
    ∀ {𝒯 : CuspFamily B ι} (E : Filling 𝒯 M) (f : C(B, regOpens M)), (∀ b, (f b : M) = E.incl b) → IsOpenEmbedding E.incl →
      IsLocalIsometry 2 (M := B) (N := regFlat M) f := by
  letI := CuspFill.flatStr B
  intro 𝒯 E f hf ho
  refine isLocalIsometry_iff_eventually.2 ⟨f.continuous, fun x => ?_⟩
  haveI : Nonempty B := ⟨x⟩
  have hk := isAEChart_of_isOpenEmbedding E.isBTZEmbedding.2 ho (e := ho.toOpenPartialHomeomorph E.incl) rfl
  have h2 := (mem_support.1 (f x).2).choose_spec
  have h3 : E.incl x ∈ (mem_support.1 (f x).2).choose.source := by rw [← hf]; exact h2.2
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 B).1.1.eventually_smul_eq (CuspFill.mem_aeAtlas_flatStr (chart_mem_atlas 𝐗 x)) (hk.trans_chart_mem_aeAtlas h2.1)
    (mem_chart_source 𝐗 x) ⟨trivial, h3⟩
  refine ⟨g, ?_⟩
  filter_upwards [hg] with y hy
  exact (congrArg (mem_support.1 (f x).2).choose (hf y)).trans hy

variable {g s : ℕ} {ρ : SurfaceGroup g s →* 𝐆}

/-- **The marked filling.** `ρ` injective, `S` a surface with `CCAction ρ(Γ) S`, smooth, with cusps at the `s` points `pⱼ` for the `ρ(cⱼ)`, disjoint modulo `ρ(Γ)`, and the rest
compact. Then `ρ(Γ)∖D(S)` with its `s` cusps filled is a connected globally hyperbolic Cauchy-compact `𝔼₀`-manifold `M`, with a marking `μ`, `cⱼ` going once around the
`j`-th line, and a developing pair of `reg(M)` with holonomy `ϱ ∘ μ = ρ`. -/
theorem exists_marked_filling (hρ : Injective ρ) {S : Set 𝐗} (hS : CCAction ρ.range S) (hsm : ∀ x ∈ S, CuspFillCauchy.EqAt ⊤ S x) {p u : Fin s → 𝐗} {κ r₀ : Fin s → ℝ}
    (hc : ∀ j, CuspTube.IsCusp ρ.range S (p j) (u j) (κ j) (r₀ j) (ρ (SurfaceGroup.c j)))
    (hd : Pairwise fun i j => ∀ γ ∈ ρ.range, Disjoint (γ • CuspTube.cuspPart (p i) (u i) (κ i) (r₀ i)) (CuspTube.cuspPart (p j) (u j) (κ j) (r₀ j)))
    {K : Set 𝐗} (hK : K ⊆ S) (hKc : IsCompact K) {r : Fin s → ℝ} (hr : ∀ j, r j < r₀ j)
    (hcov : ∀ x ∈ S, ∃ γ ∈ ρ.range, γ • x ∈ K ∨ ∃ j, γ • x ∈ CuspTube.cuspPart (p j) (u j) (κ j) (r j)) :
    ∃ B : FlatSpacetime.{0} 2, IsQuotientOf B ρ.range (domOpens S) ∧
      letI := CuspFill.flatStr B
      ∃ (𝒯 : CuspFamily B (Fin s)) (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (_ : T2Space M) (_ : ConnectedSpace M) (C : Causal.Causality M)
        (E : Filling 𝒯 M), IsSpacetime C ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ range E.incl = Reg 𝐆 𝐗 M ∧
          ∃ (x₀ : regOpens M) (μ : Marking M g s x₀) (𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗)
            (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆), (∀ j, (μ.line j).1 = E.line j) ∧ IsDevelopingPair (M := regFlat M) x₀ 𝒟 ϱ ∧
              ∀ γ, ϱ (Causal.UniversalCover.deckHom (μ.equiv γ)) = ρ γ := by
  -- the quotient, its developing pair and `Γ ≅ π₁`
  obtain ⟨B, hB⟩ := DomainQuotient.exists_quotient_dependenceDomain hS
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  obtain ⟨𝒟, ϱ, pr, hpair, -, hr𝒟, hi, hrϱ, hπ, hD⟩ := DomainQuotient.exists_devPair hS hB b₀
  obtain ⟨μ, hμ⟩ := exists_mulEquiv (b₀ := b₀) hρ hi hrϱ
  refine ⟨B, hB, ?_⟩
  letI := CuspFill.flatStr B
  -- the filling
  obtain ⟨l, q, 𝒯, ⟨hl, -, hφ⟩, ⟨M, i1, i2, C, E, hC, hG, hM, hreg, hcn, L, hL⟩, hfill⟩ := CuspFillCauchy.exists_fill_cauchyCompact hS hπ hsm hc hd
  haveI := hC.t2
  haveI := hcn
  obtain ⟨f, hf⟩ := LevelFour.exists_regHomeo E hreg
  have ho : IsOpenEmbedding E.incl :=
    EGeZeroExtensionCausality.isOpenEmbedding (CuspFill.isSpacetime_flatStr B) hC E.isBTZEmbedding.2 E.isBTZEmbedding.1.injective
  let F : C(B, regOpens M) := f
  -- the circle of the `j`-th tube is `cⱼ` or its inverse
  have hper : ∀ j, ∃ x ∈ (L j).1, IsLoopAround (regOpens M) x (FundamentalGroup.map F b₀ (μ (SurfaceGroup.c j))) ∨
      IsLoopAround (regOpens M) x (FundamentalGroup.map F b₀ (μ (SurfaceGroup.c j)))⁻¹ := fun j => by
    have hR := 𝒯.R_pos j
    set ε := 𝒯.R j / 2 with hε
    set τ := 𝒯.a j + 𝒯.R j with hτ
    have hε0 : 0 < ε := half_pos hR
    have hco : ∀ θ, EGeZeroSpears.co (circ τ ε θ) = paperPt (τ, ε, θ) := fun θ => EGeZeroSpears.co.apply_symm_apply _
    have hrad : ∀ θ, E0.rad (EGeZeroSpears.co (circ τ ε θ)) = ε := fun θ => by
      rw [hco]
      show ‖(ε : ℂ) * Complex.exp (θ * Complex.I)‖ = ε
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hb : ∀ θ, circ τ ε θ ∈ bluntTube (𝒯.a j) (𝒯.R j) := fun θ => by
      refine ⟨?_, by rw [hrad]; exact hε0, by rw [hrad]; exact half_lt_self hR⟩
      rw [E0.fcoord, hrad, hco]
      show 𝒯.a j < τ - ε / 2
      linarith
    let y : ℝ → bluntTube (𝒯.a j) (𝒯.R j) := fun θ => ⟨circ τ ε θ, hb θ⟩
    have hy : Continuous y := (continuous_circ.comp (by fun_prop : Continuous fun θ : ℝ => (τ, ε, θ))).subtype_mk _
    have hy1 : y (2 * π) = y 0 := Subtype.ext (by have := circ_add_two_pi τ ε 0; rwa [zero_add] at this)
    let K' : Path (𝒯.φ j (y 0)) (𝒯.φ j (y 0)) := ⟨⟨fun t => 𝒯.φ j (y (2 * π * t)), by
        exact (IsAEMorphismOf.continuous (𝒯.isAEMorphism j)).comp (hy.comp (by fun_prop))⟩, by simp, by simp [hy1]⟩
    -- its lift in `D(S)`
    let P : I → 𝐗 := fun t => q j • btzPaperDev (τ, ε, 2 * π * t)
    have hPy : ∀ t : I, ∃ h : P t ∈ domOpens S, 𝒯.φ j (y (2 * π * t)) = pr ⟨P t, h⟩ := fun t => by
      have h1 := hφ j (y (2 * π * t)) (2 * π * t) (by rw [E0.Polar, hrad, hco]; rfl)
      rw [hrad, hco] at h1
      exact h1
    have hPc : Continuous P := (continuous_const_smul (q j)).comp (E0BluntSpear.continuous_btzPaperDev.comp (by fun_prop : Continuous fun t : I => (τ, ε, 2 * π * (t : ℝ))))
    set k := q j * btzHol 0 (-(2 * π)) * (q j)⁻¹ with hk
    have hinv : k⁻¹ = q j * btzHol 0 (2 * π) * (q j)⁻¹ := by
      have h1 := CuspTube.btzHol_zpow (2 * π) (-1)
      rw [zpow_neg_one] at h1
      have h2 : btzHol 0 (-(2 * π)) = (btzHol 0 (2 * π))⁻¹ := by rw [h1]; congr 1; push_cast; ring
      rw [hk, h2]; group
    have hck : ρ (SurfaceGroup.c j) = k⁻¹ ∨ ρ (SurfaceGroup.c j) = k := by rw [hinv]; exact (hl j).2.2.2
    have hkΓ : k ∈ ρ.range := hck.elim (fun h => by rw [← inv_inv k, ← h]; exact inv_mem ⟨_, rfl⟩) fun h => h ▸ ⟨_, rfl⟩
    have hP1 : P 1 = k • P 0 := by
      show q j • btzPaperDev (τ, ε, 2 * π * ((1 : I) : ℝ)) = k • q j • btzPaperDev (τ, ε, 2 * π * ((0 : I) : ℝ))
      rw [hk, mul_smul, mul_smul, inv_smul_smul, CuspTube.btzHol_smul_dev]
      simp
    obtain ⟨w, hw⟩ := exists_cls_hol hS hpair hr𝒟 hrϱ hπ hD K' hPc (fun t => (hPy t).choose) (fun t => (hPy t).choose_spec.symm) hkΓ hP1
    have hcls : cls w K' = μ (SurfaceGroup.c j) ∨ cls w K' = (μ (SurfaceGroup.c j))⁻¹ := by
      have hinj : Injective fun γ => ϱ (Causal.UniversalCover.deckHom (Y := B) (y₀ := b₀) γ) := hi.comp Causal.UniversalCover.deckHom_injective
      refine hck.imp (fun h => hinj ?_) fun h => hinj ?_
      · show ϱ _ = ϱ _
        rw [hw, hμ, h]
      · show ϱ _ = ϱ _
        rw [hw, map_inv, map_inv, hμ, h]
    -- the loop in `M`
    obtain ⟨x, hx, hloop⟩ := E.exists_isLoopAround j (τ := τ) (r := ε) hε0 (half_lt_self hR) (by linarith)
    refine ⟨x, by rw [hL]; exact hx, ?_⟩
    have h1 : IsLoopAround (regOpens M) x (FundamentalGroup.map F b₀ (cls w K')) := hloop ⟨F (𝒯.φ j (y 0)), K'.map F.continuous, w.map F.continuous,
      fun t => ⟨CuspFill.bluntTube_le _ _ (hb _), (hf _).trans (E.full_eq j (y (2 * π * t))).symm⟩, map_cls F w K'⟩
    rcases hcls with h | h
    · exact Or.inl (h ▸ h1)
    · refine Or.inr ?_
      rw [h, map_inv] at h1; exact h1
  obtain ⟨𝒟', ϱ', h1, h2⟩ := exists_devPair_map (P := B) (Q := regFlat M) (f := F) (isLocalIsometry_incl E F hf ho) hpair
  refine ⟨𝒯, M, i1, i2, inferInstance, inferInstance, C, E, hC, hM, hG, (hfill M C E hC).2 K r hK hKc hr hcov, hreg, F b₀,
    ⟨μ.trans (MulEquiv.ofBijective _ (bijective_map_homeomorph f b₀)), L, hper⟩, 𝒟', ϱ', hL, h1, fun γ => ?_⟩
  exact (h2 (μ γ)).trans (hμ γ)

end Filled

/-! ## 6. `N ≅ Σ × ℝ`, with the lines `{q_j} × ℝ` -/

section Product

variable {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N}

/-- **A globally hyperbolic `𝔼_{≥0}`-manifold is `S × ℝ`** for each Cauchy surface `S`, and its singular part is `(S ∩ sing) × ℝ` (l.232). -/
theorem exists_product (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) {S : Set N} (hS : D.IsCauchySurface S) :
    ∃ ψ : S × ℝ ≃ₜ N, (∀ x, ψ (x, 0) = x) ∧ ∀ x t, ψ (x, t) ∈ Sing 𝐆 𝐗 N ↔ (x : N) ∈ Sing 𝐆 𝐗 N := by
  haveI := hD.t2
  haveI := hD.secondCountable
  obtain ⟨-, -, φ, -, -, -, hφ, hsing⟩ := Causal.SingularSmooth.exists_vecteur_isCausalFlow (isNatural_iff.1 hD.isNatural) Causal.SingularSmooth.AxisChange.refl
  obtain ⟨ψ, hψ, -⟩ := Causal.SingularRowsSplitting.geroch_sing_split_of_isCausalFlow hD.absolutelyMinimal (isNatural_iff.1 hD.isNatural) hG.1 hφ hS
  refine ⟨ψ, fun x => by rw [hψ, Flow.map_zero_apply], fun x t => ⟨fun h => ?_, fun h => by rw [hψ]; exact hsing _ h t⟩⟩
  have h1 := hsing _ h (-t)
  rwa [hψ, ← φ.map_add, neg_add_cancel, Flow.map_zero_apply] at h1

/-- **A marked manifold is `Σ × ℝ` with `s` marked singular lines** (l.291): `N` a connected globally hyperbolic `𝔼₀`-manifold with a marking `μ`, `S` any Cauchy surface. `S` is
connected; there are a homeomorphism `ψ : S × ℝ → N`, the inclusion on `S × {0}`, and `s` distinct points `q_j` of `S` such that the `j`-th line is `ψ({q_j} × ℝ)` and there is no
other singular point; and `π₁(S ∖ {q_1, …, q_s})` is the surface group `Γ` of genus `g` with `s` punctures. -/
theorem exists_product_of_marking [T2Space N] [ConnectedSpace N] (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) {S : Set N} (hS : D.IsCauchySurface S)
    {g s : ℕ} {x₀ : regOpens N} (μ : Marking N g s x₀) :
    IsConnected S ∧ ∃ (ψ : S × ℝ ≃ₜ N) (q : Fin s → S), (∀ x, ψ (x, 0) = x) ∧ Injective q ∧ (∀ j, (μ.line j).1 = ψ '' ({q j} ×ˢ univ)) ∧
      Sing 𝐆 𝐗 N = ψ '' (range q ×ˢ univ) ∧ ∀ c : ((range q)ᶜ : Set S), Nonempty (SurfaceGroup g s ≃* FundamentalGroup ((range q)ᶜ : Set S) c) := by
  obtain ⟨ψ, h0, hs⟩ := exists_product hD hG hS
  -- the point of the `j`-th line on `S`
  have hq : ∀ j, ∃ x : S, (x : N) ∈ (μ.line j).1 ∧ ∀ y ∈ (μ.line j).1, y ∈ S → y = x := fun j => by
    obtain ⟨p, hp, h⟩ := (μ.line j).2
    obtain ⟨x, ⟨h1, h2⟩, h3⟩ := LevelFour.existsUnique_mem_singLine hD hS hp
    exact ⟨⟨x, h2⟩, h ▸ h1, fun y hy hyS => h3 y ⟨h ▸ hy, hyS⟩⟩
  choose q hq1 hq2 using hq
  have hsub : ∀ j, (μ.line j).1 ⊆ Sing 𝐆 𝐗 N := fun j => by
    obtain ⟨p, -, h⟩ := (μ.line j).2
    rw [h]; exact connectedComponentIn_subset _ _
  have hcomp : ∀ j, ∀ y ∈ (μ.line j).1, (μ.line j).1 = connectedComponentIn (Sing 𝐆 𝐗 N) y := fun j y hy => by
    obtain ⟨p, -, h⟩ := (μ.line j).2
    rw [h] at hy ⊢
    exact connectedComponentIn_eq hy
  -- the vertical line of a singular point is in one component
  have hver : ∀ (x : S) (t t' : ℝ), ψ (x, t) ∈ Sing 𝐆 𝐗 N → ψ (x, t') ∈ connectedComponentIn (Sing 𝐆 𝐗 N) (ψ (x, t)) := fun x t t' h => by
    have h1 : IsPreconnected (range fun a : ℝ => ψ (x, a)) := isPreconnected_range (ψ.continuous.comp (by fun_prop))
    refine h1.subset_connectedComponentIn ⟨t, rfl⟩ ?_ ⟨t', rfl⟩
    rintro _ ⟨a, rfl⟩
    exact (hs x a).2 ((hs x t).1 h)
  have hline : ∀ j, (μ.line j).1 = ψ '' ({q j} ×ˢ univ) := fun j => by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨x, t⟩, rfl⟩ := ψ.surjective y
      have h1 := hver x t 0 (hsub j hy)
      rw [h0, ← hcomp j _ hy] at h1
      exact ⟨(x, t), ⟨Subtype.ext (hq2 j x h1 x.2), trivial⟩, rfl⟩
    · rintro ⟨⟨x, t⟩, ⟨rfl, -⟩, rfl⟩
      have h1 := hver (q j) 0 t ((hs _ _).2 (hsub j (hq1 j)))
      rwa [h0, ← hcomp j _ (hq1 j)] at h1
  have hsing : ∀ x : S, (x : N) ∈ Sing 𝐆 𝐗 N ↔ x ∈ range q := fun x => by
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := μ.line.surjective ⟨_, x, hx, rfl⟩
      have h1 : (x : N) ∈ (μ.line j).1 := by rw [hj]; exact mem_connectedComponentIn hx
      exact ⟨j, (Subtype.ext (hq2 j x h1 x.2)).symm⟩
    · rintro ⟨j, rfl⟩; exact hsub j (hq1 j)
  refine ⟨?_, ψ, q, h0, fun i j hij => ?_, hline, ?_, fun c => ?_⟩
  · have h1 : range (fun y : N => ((ψ.symm y).1 : N)) = S := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact (ψ.symm y).1.2
      · intro hx; exact ⟨ψ (⟨x, hx⟩, 0), by simp⟩
    rw [← h1]
    exact isConnected_range (continuous_subtype_val.comp (continuous_fst.comp ψ.symm.continuous))
  · refine μ.line.injective (Subtype.ext ?_)
    rw [hline, hline, hij]
  · ext y
    obtain ⟨⟨x, t⟩, rfl⟩ := ψ.surjective y
    rw [ψ.injective.mem_set_image, hs, hsing]
    exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  · -- `S ∖ {q_j} → reg(N)` is a homotopy equivalence
    haveI := pathConnectedSpace_of_subset_reg (regOpens N) subset_rfl
    have hreg : ∀ (x : S) (t : ℝ), ψ (x, t) ∈ Reg 𝐆 𝐗 N ↔ x ∉ range q := fun x t => by rw [← hsing, ← hs x t]; exact not_not.symm
    let j : C(((range q)ᶜ : Set S), regOpens N) := ⟨fun x => ⟨ψ (x, 0), (hreg _ _).2 x.2⟩, (ψ.continuous.comp (by fun_prop)).subtype_mk _⟩
    let r : C(regOpens N, ((range q)ᶜ : Set S)) := ⟨fun y => ⟨(ψ.symm y).1, (hreg _ (ψ.symm y).2).1 (by rw [ψ.apply_symm_apply]; exact y.2)⟩,
      ((continuous_fst.comp ψ.symm.continuous).comp continuous_subtype_val).subtype_mk _⟩
    have hrj : ∀ x, r (j x) = x := fun x => Subtype.ext (by show (ψ.symm (ψ (x, 0))).1 = x; rw [ψ.symm_apply_apply])
    let H : I × regOpens N → regOpens N := fun a => ⟨ψ ((ψ.symm a.2).1, (1 - a.1) * (ψ.symm a.2).2), (hreg _ _).2 (r a.2).2⟩
    have hH : Continuous H := by
      have h1 : Continuous fun a : I × regOpens N => ψ.symm a.2 := ψ.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
      exact (ψ.continuous.comp ((continuous_fst.comp h1).prodMk (by fun_prop))).subtype_mk _
    have h1 : Bijective (FundamentalGroup.map j c) := ⟨map_injective_of_homotopy j r (H := fun a => a.2) continuous_snd (fun _ => rfl) (fun a => (hrj a).symm) c,
      map_surjective_of_homotopy j r hH (fun y => Subtype.ext (by simp [H])) (fun y => Subtype.ext (by simp [H, j, r])) c ((Path.refl c).cast rfl (hrj c))
        fun a => Subtype.ext (by simp [H, j])⟩
    exact ⟨μ.equiv.trans ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ (j c)).trans (MulEquiv.ofBijective _ h1).symm)⟩

end Product

/-! ## 7. Each admissible representation is a holonomy -/

section Main

open Causal.Flat
open CuspFill (CuspFamily Filling)

variable {g s : ℕ} {ρ : SurfaceGroup g s →* 𝐆}

/-- **The construction**: for each admissible `ρ`, `s ≥ 1`, `2g − 2 + s > 0`, there is a surface `S ⊆ 𝕄` with `CCAction ρ(Γ) S` such that `B = ρ(Γ)∖D(S)` with its `s` cusps filled
by BTZ lines is a connected globally hyperbolic Cauchy-compact `𝔼₀`-manifold `M`, `reg(M) = B`, with a marking `μ` and a developing pair of `reg(M)` whose holonomy, read by `μ`,
is `ρ`. -/
theorem exists_filling_of_isAdmissible (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) :
    ∃ (S : Set 𝐗) (B : FlatSpacetime.{0} 2), CCAction ρ.range S ∧ IsQuotientOf B ρ.range (domOpens S) ∧
      letI := CuspFill.flatStr B
      ∃ (𝒯 : CuspFamily B (Fin s)) (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (_ : T2Space M) (_ : ConnectedSpace M) (C : Causal.Causality M)
        (E : Filling 𝒯 M), IsSpacetime C ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ range E.incl = Reg 𝐆 𝐗 M ∧
          ∃ (x₀ : regOpens M) (μ : Marking M g s x₀) (𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗)
            (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆), (∀ j, (μ.line j).1 = E.line j) ∧ IsDevelopingPair (M := regFlat M) x₀ 𝒟 ϱ ∧
              ∀ γ, ϱ (Causal.UniversalCover.deckHom (μ.equiv γ)) = ρ γ := by
  obtain ⟨u, hu⟩ := CuspOrbits.exists_isCuspVec h
  obtain ⟨S, p, κ, r₀, hS, hsm, hc, hd, K, hK, hKc, r, hr, hrest⟩ := CuspPotential.exists_cusps hgs hs h hu
  obtain ⟨B, hB, h1⟩ := exists_marked_filling (Injective.of_comp (f := linearPart) h.faithful) hS hsm hc hd hK hKc (r := fun _ => r) (fun _ => hr) hrest
  exact ⟨S, B, hS, hB, h1⟩

/-- **Each admissible representation is the holonomy of a manifold of the theorem** (l.1181–1250, l.291, l.318). For each admissible `ρ : Γ → Isom₀(𝕄)`, `Γ` the surface group of
genus `g` with `s` punctures, `s ≥ 1`, `2g − 2 + s > 0`, there is a connected globally hyperbolic, Cauchy-maximal, Cauchy-compact `𝔼₀`-manifold `N` with a marking `μ` of its
regular part, so with exactly `s` BTZ lines, and a developing pair `(𝒟, ϱ)` of `reg(N)` with `ϱ ∘ μ = ρ`, not only up to conjugation. It is Cauchy-compact in the strong sense: the
surface is smooth at the BTZ points too. -/
theorem exists_of_isAdmissible (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (_ : T2Space N) (_ : ConnectedSpace N) (D : Causal.Causality N),
      IsSpacetime D ∧ BTZType.IsEManifold N {0} ∧ D.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact D ∧ IsCauchyMaximal D {0} ∧
        ∃ (x₀ : regOpens N) (μ : Marking N g s x₀) (𝒟 : Causal.UniversalCover (regFlat N) x₀ → 𝐗)
          (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat N) x₀) →* 𝐆), IsDevelopingPair (M := regFlat N) x₀ 𝒟 ϱ ∧
            (ϱ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom = ρ := by
  obtain ⟨S, B, -, -, 𝒯, M, _, _, _, _, C, E, h1, h2, h3, h4, -, x₀, μ, 𝒟, ϱ, -, h5, h6⟩ := exists_filling_of_isAdmissible hgs hs h
  obtain ⟨N, _, _, _, _, D, φ, hφ, k1, k2, k3, k4, k5, ν, -, -, 𝒟', ϱ', k6, k7⟩ := exists_maximal_extension h1 h2 h3 h4 μ h5
  exact ⟨N, _, _, _, _, D, k1, k2, k3, k4, k5, _, ν, 𝒟', ϱ', k6, MonoidHom.ext fun γ => (k7 γ).trans (h6 γ)⟩

/-- **The same in the words of l.291 and l.1250**: moreover `N` is homeomorphic to `Σ × ℝ`, `Σ` a connected Cauchy surface, smooth, space-like and compact, the inclusion on
`Σ × {0}`, with `s` distinct points `q_j` of `Σ` such that the `j`-th marked line is `{q_j} × ℝ` and there is no other singular point; and `Σ ∖ {q_1, …, q_s}` has the `π₁` of the
surface of genus `g` with `s` punctures. -/
theorem exists_of_isAdmissible_printed (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (_ : T2Space N) (_ : ConnectedSpace N) (D : Causal.Causality N) (Sig : Set N),
      (IsSpacetime D ∧ BTZType.IsEManifold N {0} ∧ D.GloballyHyperbolic ∧ IsCauchyMaximal D {0}) ∧
      (CuspCauchy.IsSmoothCauchySurface D Sig ∧ EGeZeroAddParam.IsSurface (⊤ : ℕ∞) Sig ∧ IsCompact Sig ∧ IsConnected Sig) ∧
        ∃ (x₀ : regOpens N) (μ : Marking N g s x₀),
          (∃ (ψ : Sig × ℝ ≃ₜ N) (q : Fin s → Sig), (∀ x, ψ (x, 0) = x) ∧ Injective q ∧ (∀ j, (μ.line j).1 = ψ '' ({q j} ×ˢ univ)) ∧
            Sing 𝐆 𝐗 N = ψ '' (range q ×ˢ univ) ∧ ∀ c : ((range q)ᶜ : Set Sig), Nonempty (SurfaceGroup g s ≃* FundamentalGroup ((range q)ᶜ : Set Sig) c)) ∧
          ∃ (𝒟 : Causal.UniversalCover (regFlat N) x₀ → 𝐗) (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat N) x₀) →* 𝐆),
            IsDevelopingPair (M := regFlat N) x₀ 𝒟 ϱ ∧ (ϱ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom = ρ := by
  obtain ⟨N, _, _, _, _, D, h1, h2, h3, ⟨Sig, h4, h5, h6⟩, h7, x₀, μ, 𝒟, ϱ, h8, h9⟩ := exists_of_isAdmissible hgs hs h
  obtain ⟨h10, h11⟩ := exists_product_of_marking h1 h3 h4.cauchy μ
  exact ⟨N, _, _, _, _, D, Sig, ⟨h1, h2, h3, h7⟩, ⟨h4, h5, h6, h10⟩, x₀, μ, h11, 𝒟, ϱ, h8, h9⟩

/-- **An instance of all the hypotheses of l.1153, and of l.1250, at once**: `(g, s) = (0, 3)`, `ρ = GX.BTZAdm.LevelTwo.rep`, of level 2. A connected globally hyperbolic,
Cauchy-compact, Cauchy-maximal `𝔼₀`-manifold with a `Marking`, `2g − 2 + s > 0`, and the holonomy `ρ`, which is admissible. -/
theorem exists_level_two : 0 < 2 * ((0 : ℕ) : ℤ) - 2 + (3 : ℕ) ∧ IsAdmissible LevelTwo.rep ∧
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (_ : T2Space N) (_ : ConnectedSpace N) (D : Causal.Causality N),
      IsSpacetime D ∧ BTZType.IsEManifold N {0} ∧ D.GloballyHyperbolic ∧ CuspCauchy.IsCauchyCompact D ∧ IsCauchyMaximal D {0} ∧
        ∃ (x₀ : regOpens N) (μ : Marking N 0 3 x₀) (𝒟 : Causal.UniversalCover (regFlat N) x₀ → 𝐗)
          (ϱ : Causal.Deck (Causal.UniversalCover.proj (regFlat N) x₀) →* 𝐆), IsDevelopingPair (M := regFlat N) x₀ 𝒟 ϱ ∧
            (ϱ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom = LevelTwo.rep := by
  have h := LevelTwo.isAdmissible_rep.1
  obtain ⟨N, _, _, _, _, D, h1, h2, h3, h4, h5⟩ := exists_of_isAdmissible (by norm_num) (by norm_num) h
  exact ⟨by norm_num, h, N, _, _, _, _, D, h1, h2, h3, h4.weak, h5⟩

/-- **Each admissible representation is realized** (l.1181–1250), in the form in which the surjectivity of `Hol ∘ Reg` asks it, with no maximal extension: `ρ` is the holonomy of a
marked, connected, globally hyperbolic, Cauchy-compact `𝔼₀`-manifold. It is `IsRealized ρ` of `GX/BTZ/DeformationSpace.lean`, unfolded; that file is not imported. -/
theorem exists_realization (hgs : 0 < 2 * (g : ℤ) - 2 + s) (hs : 0 < s) (h : IsAdmissible ρ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (_ : T2Space M) (_ : ConnectedSpace M) (C : Causal.Causality M) (x₀ : regOpens M)
      (μ : Marking M g s x₀) (𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗) (ρ₀ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆),
      IsSpacetime C ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyCompact C ∧ IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ₀ ∧
        ρ = (ρ₀.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom := by
  obtain ⟨S, B, -, -, 𝒯, M, _, _, _, _, C, E, h1, h2, h3, h4, -, x₀, μ, 𝒟, ϱ, -, h5, h6⟩ := exists_filling_of_isAdmissible hgs hs h
  exact ⟨M, _, _, _, _, C, x₀, μ, 𝒟, ϱ, h1, h2, h3, h4, h5, MonoidHom.ext fun γ => (h6 γ).symm⟩

end Main

end GX.SurjConstruct
