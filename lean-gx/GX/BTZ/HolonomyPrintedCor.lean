import GX.BTZ.HolonomyPrinted
import GX.BTZ.CuspCauchy
import GX.BTZ.HolInjective
import Causal.Remarks.SingularFlow

/-!
# btz l.1153 in the words of l.227, `M` Cauchy-maximal or not

Target T-btz-holonomy-printed. `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no cited input.

* **`btzprop:holonomy_globally_hyperbolic_cauchy_compact`** — l.1153–1155: `isAdmissible_holonomy_printed`; the marking as in DEC-367.

> The holonomy of a globally hyperbolic Cauchy-compact $\mass{0}$-mani\-fold is admissible. (l.1154)

`GX.HolonomyPrinted.isAdmissible_holonomy` supposes that `reg(M)` is Cauchy-complete. If `M` is Cauchy-maximal this is
`GX.CuspCauchy.isCauchyComplete_reg_e0`. L.1154 does not say « Cauchy-maximal », which is in the notations of l.1124; and without it `reg(M)` need not be
Cauchy-complete, by hand: take the part of a Cauchy-maximal `M` below a Cauchy surface. Here `M` is any Cauchy-compact one.

**The proof.** Let `φ : M → N` be the maximal Cauchy extension (`Causal.SingularComponents.exists_cauchyMax`), Cauchy-compact too.
* `exists_retraction`: `N` retracts on each Cauchy surface along the causal flow of `Causal.SingularSmooth.exists_vecteur_isCausalFlow`, which keeps the
  singular lines. `φ(M)` is causally convex, so a point of `φ(M)` stays in it. So `reg(M) → reg(N)` is injective on `π₁` (`injective_map_regIncl`).
* `IsLoopAround.map_regIncl`: it sends the loops around a line to loops around a line. `holonomy_regIncl`: it conjugates the holonomies.
* So `isAdmissible_of_injective` for `N` gives the proposition for `M`; no bijection of the lines of `M` with those of `N` is needed.

## Hypothesis checklist (`isAdmissible_holonomy_printed`)

| paper | here |
|---|---|
| `𝔼₀`-manifold (l.261–273) | ✓ `IsSpacetime C`, `IsEManifold M {0}` |
| `M` connected | ✓ follows from `Σ` connected (l.1124); supposed |
| globally hyperbolic | ⚠ reading (DEC-358): causal with compact diamonds |
| Cauchy-compact (l.227) | ✓ `GX.CuspCauchy.IsCauchyCompact`; ⚠ weakened: nothing is asked of the surface at the singular points |
| Cauchy-maximal (l.1124) | ✓ not supposed |
| the rest: `2g − 2 + s > 0`, the marking, the holonomy, « admissible » | as in `GX/BTZ/HolonomyPrinted.lean` |

## SCOPE (disclosed)

* The marking is `GX.HolonomyPrinted.Marking`, a definition; its other sides are in `GX/BTZ/HolonomyPrinted.lean`.
* `isAdmissible_holonomy_of_isCauchyMaximal`: `M` Cauchy-maximal, and Cauchy-complete or Cauchy-compact.
* No Lean instance has a marking with `2g − 2 + s > 0`; by hand there is one, see `GX/BTZ/HolonomyPrinted.lean`. Cauchy-compact, Cauchy-maximal, with six
  BTZ lines, no marking being given: `GX.LevelFour.exists_level_four_maximal`.
* That `φ(M)` is causally convex is written here again: `Causal.IsCauchyEmbedding.rel_iff` has it, in a module that nothing here imports.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped unitInterval

namespace HolonomyPrinted

open EGeZeroBridge E0Class BTZAdm E0CBG E0Spear Causal.Flat

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr e0YStr

/-! ## 1. Continuous maps, `π₁` and the universal covers -/

section Topological

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

/-- A map with a left inverse up to homotopy is injective on `π₁`, for any base point. -/
theorem map_injective_of_homotopy (j : C(A, B)) (r : C(B, A)) {H : I × A → A} (hH : Continuous H) (h0 : ∀ a, H (0, a) = a)
    (h1 : ∀ a, H (1, a) = r (j a)) (a₀ : A) : Injective (FundamentalGroup.map j a₀) := by
  refine (injective_iff_map_eq_one _).2 fun γ hγ => ?_
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)
  have hq : Path.Homotopic.Quotient.mk (p.map j.continuous) = Path.Homotopic.Quotient.mk (Path.refl (j a₀)) := by
    have h2 : FundamentalGroup.map j a₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by rw [hp]; exact hγ
    exact h2
  have hq' : Path.Homotopic.Quotient.mk ((p.map j.continuous).map r.continuous) = Path.Homotopic.Quotient.mk (Path.refl (r (j a₀))) := by
    rw [Path.Homotopic.Quotient.mk_map, hq]; rfl
  let β : Path a₀ (r (j a₀)) := ⟨⟨fun s => H (s, a₀), by fun_prop⟩, h0 _, h1 _⟩
  have hc := isConj_cls (x₀ := a₀) (G := fun q : I × I => H (q.1, p q.2)) (by fun_prop) (fun s => by simp) (C := p)
    (C' := (p.map j.continuous).map r.continuous) (fun t => (h0 _).symm) (fun t => (h1 _).symm) (Path.refl a₀) β
  have h3 : cls β ((p.map j.continuous).map r.continuous) = 1 := by
    show Path.Homotopic.Quotient.mk (β.trans (((p.map j.continuous).map r.continuous).trans β.symm)) = Path.Homotopic.Quotient.refl a₀
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, hq', Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm]
  have h4 : cls (Path.refl a₀) p = γ := by
    show Path.Homotopic.Quotient.mk ((Path.refl a₀).trans (p.trans (Path.refl a₀).symm)) = FundamentalGroup.toPath γ
    rw [Path.refl_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl, hp]
  rw [h3, h4] at hc
  exact isConj_one_left.1 hc

/-- The map of the universal covers above `j`. -/
noncomputable def coverMap (j : C(A, B)) (a₀ : A) (c : Causal.UniversalCover A a₀) : Causal.UniversalCover B (j a₀) := ⟨j c.pt, c.cls.map j⟩

/-- It is continuous. -/
theorem continuous_coverMap (j : C(A, B)) (a₀ : A) : Continuous (coverMap j a₀) := by
  refine continuous_iff_continuousAt.2 fun c s hs => ?_
  obtain ⟨U, hU, hc, hs⟩ := Causal.UniversalCover.mem_nhds_iff.1 hs
  refine mem_map.2 (mem_of_superset (Causal.UniversalCover.basic_mem_nhds (hU.preimage j.continuous) hc) ?_)
  rintro c' ⟨δ, hδ, e⟩
  refine hs ⟨δ.map j.continuous, hδ, ?_⟩
  show c'.cls.map j = (c.cls.map j).trans _
  rw [e]
  exact Quotient.inductionOn c.cls fun q => (congrArg Path.Homotopic.Quotient.mk (Path.map_trans q δ j.continuous) :)

/-- It is equivariant for `π₁(j)`. -/
theorem coverMap_deckHom (j : C(A, B)) (a₀ : A) (γ : FundamentalGroup A a₀) (c : Causal.UniversalCover A a₀) :
    coverMap j a₀ ((Causal.UniversalCover.deckHom γ).1 c) = (Causal.UniversalCover.deckHom (FundamentalGroup.map j a₀ γ)).1 (coverMap j a₀ c) := by
  rw [Causal.UniversalCover.deckHom_apply, Causal.UniversalCover.deckHom_apply, ← map_inv]
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ⁻¹)
  obtain ⟨q', hq'⟩ := Path.Homotopic.Quotient.mk_surjective c.cls
  refine Causal.UniversalCover.ext rfl (heq_of_eq ?_)
  show ((FundamentalGroup.toPath γ⁻¹).trans c.cls).map j = ((FundamentalGroup.toPath γ⁻¹).map j).trans (c.cls.map j)
  rw [← hq, ← hq']
  exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans q q' j.continuous)

/-- The image of the class of `w · C · w⁻¹` is that of `j(w) · j(C) · j(w)⁻¹`. -/
theorem map_cls (j : C(A, B)) {a₀ c : A} (w : Path a₀ c) (C : Path c c) :
    FundamentalGroup.map j a₀ (cls w C) = cls (w.map j.continuous) (C.map j.continuous) := by
  show Path.Homotopic.Quotient.mk ((w.trans (C.trans w.symm)).map j.continuous) = _
  rw [Path.map_trans, Path.map_trans]; rfl

end Topological


/-! ## 2. The retraction on a Cauchy surface -/

section Flow

variable {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N}

/-- **A globally hyperbolic `𝔼_{≥0}`-manifold retracts on each of its Cauchy surfaces along causal curves that keep the singular lines** (l.231, in the
form of `Causal.SingularSmooth.exists_vecteur_isCausalFlow`): `H(0, y) = y`, `H(1, y) ∈ S`, and the points `H(s, y)` are between `y` and `H(1, y)`. -/
theorem exists_retraction (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) {S : Set N} (hS : D.IsCauchySurface S) :
    ∃ H : I × N → N, Continuous H ∧ (∀ y, H (0, y) = y) ∧ (∀ y, H (1, y) ∈ S) ∧ (∀ s y, y ∈ Reg 𝐆 𝐗 N → H (s, y) ∈ Reg 𝐆 𝐗 N) ∧
      ∀ s y, (D.le ⊤ (H (1, y)) (H (s, y)) ∧ D.le ⊤ (H (s, y)) y) ∨ (D.le ⊤ y (H (s, y)) ∧ D.le ⊤ (H (s, y)) (H (1, y))) := by
  haveI := hD.t2
  haveI := hD.secondCountable
  obtain ⟨-, -, φ, -, -, -, hφ, hsing⟩ := Causal.SingularSmooth.exists_vecteur_isCausalFlow (isNatural_iff.1 hD.isNatural) Causal.SingularSmooth.AxisChange.refl
  obtain ⟨ψ, hψ, -⟩ := Causal.SingularRowsSplitting.geroch_sing_split_of_isCausalFlow hD.absolutelyMinimal (isNatural_iff.1 hD.isNatural) hG.1 hφ hS
  have h1 : ∀ y, φ (ψ.symm y).2 (ψ.symm y).1 = y := fun y => by rw [← hψ]; exact ψ.apply_symm_apply y
  have h2 : ∀ (s : I) y, φ (-(s * (ψ.symm y).2)) y = φ ((1 - s) * (ψ.symm y).2) (ψ.symm y).1 := fun s y => by
    have h3 : φ (-(s * (ψ.symm y).2)) (φ (ψ.symm y).2 (ψ.symm y).1) = φ ((1 - s) * (ψ.symm y).2) (ψ.symm y).1 := by
      rw [← φ.map_add]; congr 1; ring
    rwa [h1] at h3
  refine ⟨fun q => φ (-(q.1 * (ψ.symm q.2).2)) q.2, ?_, fun y => ?_, fun y => ?_, fun s y hy => ?_, fun s y => ?_⟩
  · exact φ.continuous (by fun_prop) continuous_snd
  · simp [Flow.map_zero_apply]
  · show φ (-(((1 : I) : ℝ) * (ψ.symm y).2)) y ∈ S
    rw [h2]; simp [Flow.map_zero_apply]
  · by_contra h
    have h3 := hsing _ h (s * (ψ.symm y).2)
    rw [← φ.map_add] at h3
    simp only [add_neg_cancel, Flow.map_zero_apply] at h3
    exact h3 hy
  · have key : ∀ (a b : ℝ), a ≤ b → D.le ⊤ (φ a (ψ.symm y).1) (φ b (ψ.symm y).1) := fun a b hab => hφ.le _ hab
    have hs0 := s.2.1
    have hs1 := s.2.2
    simp only [h2]
    rcases le_total 0 (ψ.symm y).2 with ht | ht
    · refine Or.inl ⟨key _ _ (by simp; nlinarith), ?_⟩
      conv_rhs => rw [← h1 y]
      exact key _ _ (by nlinarith)
    · refine Or.inr ⟨?_, key _ _ (by simp; nlinarith)⟩
      conv_lhs => rw [← h1 y]
      exact key _ _ (by nlinarith)

end Flow

/-! ## 3. A Cauchy extension, on the regular parts -/

section Extension

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N}

/-- A Cauchy embedding of l.233–234 is one of lean-causal. -/
theorem isCauchyEmbedding (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) : Causal.IsCauchyEmbedding C D φ :=
  ⟨h.1, h.2, EGeZeroAbsMax.isEMorphism hC hD h.isAEMorphism h.isOpenEmbedding.injective, h.isOpenEmbedding.injective, h.exists_cauchy⟩

/-- `φ` between the regular parts. -/
def regIncl (h : IsCauchyEmb C D φ) : C(regOpens M, regOpens N) :=
  ⟨fun x => ⟨φ x, (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding h.isOpenEmbedding h.isAEMorphism _).2 x.2⟩,
    (h.isOpenEmbedding.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **A Cauchy embedding is injective on the `π₁` of the regular parts.** -/
theorem injective_map_regIncl (hC : IsSpacetime C) (hD : IsSpacetime D) (h : IsCauchyEmb C D φ) (x₀ : regOpens M) :
    Injective (FundamentalGroup.map (regIncl h) x₀) := by
  haveI := hD.t2
  haveI := hD.secondCountable
  have hE := isCauchyEmbedding hC hD h
  obtain ⟨S, hS⟩ := h.exists_cauchy
  obtain ⟨H, hH, h0, h1, hreg, hle⟩ := exists_retraction hD h.2 hS.2
  have hcv : D.CausallyConvexIn (range φ) ⊤ := by
    have h2 : (hE.rangeOpens : Set N) = range φ := hE.coe_rangeOpens
    rw [← h2]
    exact Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable hE.2.1 (EGeZeroCausality.singularFlatAxioms hD).causallyArcConnected
      le_top (by rw [h2]; exact image_subset_range _ _) ((hE.isEMorphism.isCauchySurface_iff hE.injective S).1 hS.1) hS.2
  have hφ := h.isOpenEmbedding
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
  refine map_injective_of_homotopy (regIncl h) r (H := fun q => ⟨e.symm ⟨H (q.1, φ q.2), hr _ _⟩, hm _ (hreg _ _ (regIncl h q.2).2)⟩) ?_ ?_ (fun _ => rfl) x₀
  · exact (e.symm.continuous.comp ((hH.comp (continuous_fst.prodMk (hφ.continuous.comp (continuous_subtype_val.comp continuous_snd)))).subtype_mk _)).subtype_mk _
  · refine fun a => Subtype.ext (hφ.injective ?_)
    exact (he _).trans (h0 _)

/-- A loop around a singular point is sent to a loop around its image. -/
theorem IsLoopAround.map_regIncl (h : IsCauchyEmb C D φ) {p : M} {x₀ : regOpens M} {γ : FundamentalGroup (regOpens M) x₀}
    (hγ : IsLoopAround (regOpens M) p γ) : IsLoopAround (regOpens N) (φ p) (FundamentalGroup.map (regIncl h) x₀ γ) := by
  obtain ⟨e, τ, r, he, hp, h0, hr, hd, c, K, w, hK, rfl⟩ := hγ
  haveI : Nonempty M := ⟨p⟩
  have hφ := h.isOpenEmbedding
  set k := hφ.toOpenPartialHomeomorph φ
  have hk := isAEChart_of_isOpenEmbedding h.isAEMorphism hφ (e := k) rfl
  have hki : ∀ x, k.symm (φ x) = x := fun x => hφ.toOpenPartialHomeomorph_left_inv
  refine ⟨k.symm.trans e, τ, r, isIsoChart_iff.2 (hk.symm.trans (isIsoChart_iff.1 he)), ⟨⟨p, trivial, rfl⟩, ?_⟩, ?_, hr, fun r' hr' θ => ⟨hd r' hr' θ, trivial⟩,
    regIncl h c, K.map (regIncl h).continuous, w.map (regIncl h).continuous, fun t => ?_, map_cls _ _ _⟩
  · show k.symm (φ p) ∈ e.source; rwa [hki]
  · show E0.toPaper (e (k.symm (φ p))) = _; rw [hki, h0]
  · show φ (K t) = φ (e.symm (circ τ r (2 * Real.pi * t))); rw [hK]

/-- `φ` is a local isometry of the flat regular parts. -/
theorem isLocalIsometry_regIncl [T2Space M] [ConnectedSpace M] [T2Space N] [ConnectedSpace N] (h : IsCauchyEmb C D φ) :
    Causal.Flat.IsLocalIsometry 2 (M := regFlat M) (N := regFlat N) (regIncl h) := by
  refine Causal.Flat.isLocalIsometry_iff_eventually.2 ⟨(regIncl h).continuous, fun x => ?_⟩
  have hφ := h.isOpenEmbedding
  haveI : Nonempty M := ⟨(show regOpens M from x).1⟩
  have hk := isAEChart_of_isOpenEmbedding h.isAEMorphism hφ (e := hφ.toOpenPartialHomeomorph φ) rfl
  have h1 := (mem_support.1 (show regOpens M from x).2).choose_spec
  have h2 := (mem_support.1 (regIncl h x).2).choose_spec
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 M).1.1.eventually_smul_eq h1.1 (hk.trans_chart_mem_aeAtlas h2.1) h1.2 ⟨trivial, h2.2⟩
  exact ⟨g, (continuous_subtype_val (p := fun x => x ∈ Reg 𝐆 𝐗 M)).continuousAt.eventually hg⟩

/-- **The holonomy of `M` is that of a Cauchy extension**, up to conjugation. -/
theorem holonomy_regIncl [T2Space M] [ConnectedSpace M] [T2Space N] [ConnectedSpace N] (h : IsCauchyEmb C D φ) {x₀ : regOpens M}
    {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ)
    {𝒟' : Causal.UniversalCover (regFlat N) (regIncl h x₀) → 𝐗} {ρ' : Causal.Deck (Causal.UniversalCover.proj (regFlat N) (regIncl h x₀)) →* 𝐆}
    (hpair' : Causal.Flat.IsDevelopingPair (M := regFlat N) (regIncl h x₀) 𝒟' ρ') :
    ∃ g : 𝐆, ∀ γ : FundamentalGroup (regOpens M) x₀,
      ρ' (Causal.UniversalCover.deckHom (FundamentalGroup.map (regIncl h) x₀ γ)) = g * ρ (Causal.UniversalCover.deckHom γ) * g⁻¹ := by
  let L : Causal.UniversalCover (regFlat M) x₀ → Causal.UniversalCover (regFlat N) (regIncl h x₀) := coverMap (regIncl h) x₀
  have hL : Continuous L := continuous_coverMap (regIncl h) x₀
  have hLd : ∀ (γ : FundamentalGroup (regOpens M) x₀) z, L ((Causal.UniversalCover.deckHom (Y := regFlat M) (y₀ := x₀) γ).1 z) =
      (Causal.UniversalCover.deckHom (Y := regFlat N) (y₀ := regIncl h x₀) (FundamentalGroup.map (regIncl h) x₀ γ)).1 (L z) :=
    coverMap_deckHom (regIncl h) x₀
  obtain ⟨g, hg, -⟩ := BTZHolInj.exists_conj_of_lift hpair hpair' (isLocalIsometry_regIncl h) hL (fun _ => rfl)
  refine ⟨g, fun γ => ?_⟩
  haveI : Nonempty (Causal.UniversalCover (regFlat M) x₀) := ⟨Causal.UniversalCover.base _⟩
  refine BTZHolInj.isom_eq_of_smul_dev (E := fun z => 𝒟' (L z)) ?_ fun z => ?_
  · simp only [hg]
    letI := flatCoverChartedSpace 2 (regFlat M) x₀
    exact (Homeomorph.smul g).isOpenMap.comp (BTZHolInj.isLocalIsometry_dev hpair).isOpenMap
  · refine (hpair'.equiv _ (L z)).symm.trans ?_
    rw [← hLd, hg, hpair.equiv, hg, mul_smul, mul_smul, inv_smul_smul]

end Extension

/-! ## 4. The proposition -/

section Any

/-- Admissibility is invariant under conjugation. -/
theorem isAdmissible_conj {g s : ℕ} {ρ ρ' : SurfaceGroup g s →* 𝐆} (hρ : IsAdmissible ρ') (a : 𝐆) (h : ∀ γ, ρ' γ = a * ρ γ * a⁻¹) : IsAdmissible ρ := by
  have hL : ∀ γ, linearPart (ρ' γ) = linearPart a * linearPart (ρ γ) * (linearPart a)⁻¹ := fun γ => by rw [h, map_mul, map_mul, map_inv]
  refine ⟨fun x y hxy => hρ.1 ?_, ?_, fun j => ?_, fun j => ?_⟩
  · show linearPart (ρ' x) = linearPart (ρ' y)
    rw [hL, hL, show linearPart (ρ x) = linearPart (ρ y) from hxy]
  · haveI := hρ.2
    let f : (linearPart.comp ρ).range → (linearPart.comp ρ').range := fun x => ⟨linearPart a * x * (linearPart a)⁻¹, by
      obtain ⟨_, γ, rfl⟩ := x
      exact ⟨γ, hL γ⟩⟩
    refine DiscreteTopology.of_continuous_injective (f := f) ?_ fun x y hxy => ?_
    · exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
    · exact Subtype.ext (mul_left_cancel (mul_right_cancel (congrArg Subtype.val hxy)))
  · have h1 := hρ.3 j
    rw [h, linOf_mul, linOf_mul, linOf_inv] at h1
    have h2 := h1.conj (linOf_mem a⁻¹)
    rw [linOf_inv, inv_inv] at h2
    convert h2 using 1
    group
  · have h1 := hρ.4 j
    rwa [h, isTangentTranslation_conj] at h1

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M] {C : Causal.Causality M}

/-- The form with the weakest hypothesis on the marking: `μ : Γ → π₁(reg(M))` is injective and sends each `cⱼ` to a loop around a singular line, in one
direction or the other. `M` is Cauchy-compact in the sense of l.227, and not supposed Cauchy-maximal. -/
theorem isAdmissible_of_isCauchyCompact (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hK : CuspCauchy.IsCauchyCompact C)
    {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) (μ : SurfaceGroup g s →* FundamentalGroup (regOpens M) x₀) (hμ : Injective μ)
    (hc : ∀ j, ∃ p, IsLoopAround (regOpens M) p (μ (SurfaceGroup.c j)) ∨ IsLoopAround (regOpens M) p (μ (SurfaceGroup.c j))⁻¹) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ) := by
  obtain ⟨N, _, st, D, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hC) hG
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm st
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb C D φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hC hD).2 h2
  haveI := hφ.connectedSpace hD
  haveI := hD.t2
  have hN := hφ.isEManifold hD hM
  have hmax : IsCauchyMaximal D {0} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hN).2 h3
  have hKN : CuspCauchy.IsCauchyCompact D := by
    obtain ⟨S, hS, hSK⟩ := hK
    refine ⟨φ '' S, ⟨(isCauchyEmbedding hC hD hφ).isCauchySurface_image hS.cauchy, ?_⟩, hSK.image hφ.isOpenEmbedding.continuous⟩
    rintro _ ⟨x, hx, rfl⟩ hr
    haveI : Nonempty M := ⟨x⟩
    have ho := hφ.isOpenEmbedding
    obtain ⟨c, hc, hxc, F, hF, hF', hSF⟩ := hS.spacelike x hx ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding ho hφ.isAEMorphism _).1 hr)
    set k := ho.toOpenPartialHomeomorph φ
    have hk := isAEChart_of_isOpenEmbedding hφ.isAEMorphism ho (e := k) rfl
    have hki : ∀ x, k.symm (φ x) = x := fun x => ho.toOpenPartialHomeomorph_left_inv
    refine ⟨k.symm.trans c, hk.symm.trans_chart_mem_aeAtlas hc, ⟨⟨x, trivial, rfl⟩, ?_⟩, F, ?_, ?_, ?_⟩
    · show k.symm (φ x) ∈ c.source; rwa [hki]
    · show ContDiffAt ℝ _ F (c (k.symm (φ x))); rwa [hki]
    · show ∀ w : 𝐗, w ≠ 0 → fderiv ℝ F (c (k.symm (φ x))) w = 0 → _; rwa [hki]
    · rw [← ho.map_nhds_eq, eventually_map]
      filter_upwards [hSF] with y hy
      rw [ho.injective.mem_set_image, hy]
      show _ ↔ F (c (k.symm (φ y))) = 0
      rw [hki]
  obtain ⟨k1, k2, k3⟩ := CuspCauchy.isCauchyComplete_reg_e0 hD hN hφ.2 (mem_singleton _) hmax (Or.inr hKN)
  obtain ⟨𝒟', ρ', hpair'⟩ := Causal.Flat.exists_isDevelopingPair (d := 2) (M := regFlat N) (regIncl hφ x₀)
  have hA := isAdmissible_of_injective hD hN hφ.2 (CuspCauchy.isCauchyComplete_regFlat k1 k2 k3) hgs hpair' ((FundamentalGroup.map (regIncl hφ) x₀).comp μ)
    ((injective_map_regIncl hC hD hφ x₀).comp hμ) fun j => by
      obtain ⟨p, hp⟩ := hc j
      exact ⟨φ p, hp.imp (fun h => h.map_regIncl hφ) fun h => by
        have h4 := h.map_regIncl hφ
        rw [map_inv] at h4
        exact h4⟩
  obtain ⟨a, ha⟩ := holonomy_regIncl hφ hpair hpair'
  exact isAdmissible_conj hA a fun γ => ha (μ γ)

/-- **The holonomy of a globally hyperbolic Cauchy-compact `𝔼₀`-manifold is admissible** (l.1153–1155). `M` is a connected globally hyperbolic
`𝔼₀`-manifold in the sense of l.261–273, with a compact smooth space-like Cauchy surface (l.227), `μ` a marking of `reg(M)` (l.1124–1140), and
`2g − 2 + s > 0`. For each developing pair `(𝒟, ρ)` of `reg(M)`, `ρ` read on `Γ` by `μ` is admissible. `M` is not supposed Cauchy-maximal. -/
theorem isAdmissible_holonomy_printed (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hK : CuspCauchy.IsCauchyCompact C)
    {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) (μ : Marking M g s x₀) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) :=
  isAdmissible_of_isCauchyCompact hC hM hG hK hgs hpair _ μ.equiv.injective fun j => (μ.peripheral j).imp fun _ h => h.2

/-- The same for `M` Cauchy-maximal among the `𝔼_A`-manifolds, for any `A` that contains `0` (l.1124), with a smooth space-like Cauchy surface that is
compact, or only metrically complete. -/
theorem isAdmissible_holonomy_of_isCauchyMaximal (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hK : CuspCauchy.IsCauchyCompact C ∨ CuspCauchy.IsCauchyComplete C) {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A)
    {g s : ℕ} (hgs : 0 < 2 * (g : ℤ) - 2 + s) {x₀ : regOpens M}
    {𝒟 : Causal.UniversalCover (regFlat M) x₀ → 𝐗} {ρ : Causal.Deck (Causal.UniversalCover.proj (regFlat M) x₀) →* 𝐆}
    (hpair : Causal.Flat.IsDevelopingPair (M := regFlat M) x₀ 𝒟 ρ) (μ : Marking M g s x₀) :
    IsAdmissible ((ρ.comp Causal.UniversalCover.deckHom).comp μ.equiv.toMonoidHom) := by
  obtain ⟨h1, h2, h3⟩ := CuspCauchy.isCauchyComplete_reg_e0 hC hM hG hA hmax hK.symm
  exact isAdmissible_holonomy hC hM hG (CuspCauchy.isCauchyComplete_regFlat h1 h2 h3) hgs hpair μ

end Any

end HolonomyPrinted

end GX
