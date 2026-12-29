import GX.BTZ.EGeZeroAbsMax
import GX.BTZ.EGeZeroPgcdPpcm
import Causal.Remarks.SingularClosure.Manifolds
import Causal.Flat.Nonlox.NullFrame

/-!
# btz § 5, l.1274: the regular part determines a Cauchy-maximal Cauchy-compact manifold, for every `𝔼_{≥0}`-manifold

Target `T-btz-common-reg-printed` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. 0 `sorry`, standard axioms, no hypothesis stands for a
theorem.

* **`btzcor:common_reg`** — l.1274–1276 — `btzcor_common_reg`, `btzcor_common_reg_tfae`; « globally hyperbolic » as in DEC-358.

> Let $M,N$ be globally hyperbolic Cauchy-maximal Cauchy-compact $\mass{0}$-manifolds:
> $$\reg(M)\simeq \reg(N) \quad \Rightarrow{} \quad M\simeq N.$$ (l.1274–1276)

`btzcor_common_reg` is this for all `𝔼_{≥0}`-manifolds, connected or not, massive particles and BTZ lines, and `reg` the regular part itself, without the
massive lines. It gives more than `M ≃ N`: the isomorphism `reg(M) → reg(N)` that is given is the restriction of one isomorphism `M → N`.

## « `≃` »: these readings agree

`btzcor_common_reg_tfae`: under the hypotheses of the corollary these are equivalent.

1. `reg(M)` and `reg(N)` are isomorphic by a bijective a.e. morphism.
2. By an isomorphism of `𝕄`-manifolds: in any charts, locally the action of an element of `Isom₀(𝕄)` (`IsGXIso`).
3. By an isometry of flat Lorentzian manifolds that keeps the orientation and the time orientation: in any charts, of class `C^n`, `2 ≤ n ≤ ω`, with its
   differential in `SO₀(1, 2)` (`IsOrientedIsometry`).
4. `reg_{>0}(M)` and `reg_{>0}(N)`, which are `reg(M)` and `reg(N)` for `𝔼₀`-manifolds (`regPos_eq_regO`), are isomorphic.
5. `M` and `N` are isomorphic: a homeomorphism, a.e. morphism in the two directions.

1, 2 and 3 are the same maps (`isIso_tfae`), by `exists_isom_of_fderiv`: a `C²` map with its differentials in `SO₀(1, 2)` is locally affine. For `M` and
`N` connected they are also the `Causal.Flat.IsIsometricEmbedding` of the flat spacetimes `GX.E0Class.regFlat M`, `regFlat N` that are onto
(`isIsometricEmbedding_iff`).

## The proof

* `M` and `N` are BTZ-maximal (`GX.EGeZeroAbsMax.isBTZMaximal_of_isCauchyMaximal`), as l.1278 says. The hypotheses on Cauchy surfaces serve only here:
  `existsUnique_iso_of_reg` and `existsUnique_iso_of_regPos` are for `M`, `N` globally hyperbolic and BTZ-maximal.
* The massive lines (not in the text, where there is none). `exists_tendsto`: `φ : reg(M) → reg(N)` has a limit in `N` at each massive point `p` of `M`.
  A time-like curve can be moved off the singular lines, so `φ` keeps `≪` of `M` (`lt_of_lt`); near `p` its values are in a compact diamond of `N`, and two
  cluster points have the same chronological future, so they are equal. So `N` is a BTZ-extension of `reg_{>0}(M)` (`exists_isBTZEmbedding`).
* `M` and `N` are two BTZ-maximal extensions of `reg_{>0}(M)`: `exists_iso_of_isBTZMax`, by the common over-extension of
  `GX.EGeZeroExtensions.PgcdPpcm.exists_commonOver`. This is « `M ≃ BTZext(reg M)` ».

## Hypothesis checklist

| paper | here |
|---|---|
| `M`, `N` `𝔼₀`-manifolds: Hausdorff, second countable (l.261), points of type 0 (l.273) | ⚠ weakened: `IsSpacetime`, types in `A`, in `B`, any sets of angles `≥ 0`; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| connected (l.1056, in a proof) | ✓ not asked |
| globally hyperbolic (l.224) | ⚠ reading: `GloballyHyperbolic`, causal with compact diamonds (DEC-358) |
| Cauchy-compact (l.227) | ✓ weakened: there is a compact Cauchy surface (`IsCauchyCompact`); l.227 implies it, whatever « smooth » and « spacelike » mean at a singular point |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal`; that one Cauchy surface is sent to one, or each, is the same (`GX.E0Class.IsCauchyEmb.image`) |
| `reg(M) ≃ reg(N)` | ✓ each sense above |
| `M ≃ N` | ✓ and more: the given isomorphism extends, in one way |

## SCOPE (disclosed)

* The hypothesis is an isomorphism, not only a homeomorphism; and for an isometry that reverses an orientation nothing is said.
* `M` and `N` are in `Type`, as in `IsCauchyMaximal`; `existsUnique_iso_of_reg` is for any universes.
* `exists_instance_e0`: the hypotheses of l.1274 hold for an `𝔼₀`-manifold, without singular point: there `reg(M) = M`, and the corollary says nothing
  new. For a massive one, `𝔼_π`:
  `GX.EGeZeroAbsMax.exists_instance_true`, and `exists_instance_components`, not connected. The library has no Cauchy-compact manifold with a BTZ line, the case that
  l.1274 is for; that there are some is `btzprop:surjective` (l.1250), not proved here.
* `exists_instance`: `M` globally hyperbolic, BTZ-maximal, with massive points and BTZ points, not Cauchy-compact. It shows that the maximality is needed:
  `R = reg_{>0}(M)` has an isomorphic regular part, and is not isomorphic to `M`.
* By hand, no hypothesis on the Cauchy surfaces can be left out. Cauchy-compact: let `M` be the Cauchy-maximal extension of `𝔼₀`; it is Cauchy-complete, by
  `{τ = 0}`, so `reg(M)` is Cauchy-maximal too (l.1566), with the same regular part. Cauchy-maximal: `M` as in l.1274 with a BTZ point `p` before a
  compact Cauchy surface; `M ∖ J⁻(p)` is globally hyperbolic, with the same Cauchy surface and the same regular part.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace EGeZeroExtensions.CommonReg

open PgcdPpcm SingSubmanifold

attribute [local instance] EGeZeroBridge.causalStr

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w z

/-! ## 1. Two BTZ-maximal BTZ-extensions of one manifold are isomorphic -/

section Uniqueness

variable {M₀ : EGeZeroMfd.{u}} {E₁ : BTZExtension.{u, v} M₀} {E₂ : BTZExtension.{u, w} M₀}

/-- **BTZ-maximal** (l.1273), for a globally hyperbolic `M`: every BTZ-embedding of `M` in a globally hyperbolic `𝔼_{≥0}`-manifold is onto. -/
def IsBTZMax (M : EGeZeroMfd.{u}) : Prop := ∀ (N : EGeZeroMfd.{w}) (ι : M → N), IsGH N → IsBTZEmbedding ι → Surjective ι

/-- The universe of the targets has no effect. -/
theorem IsBTZMax.of_universe {M : EGeZeroMfd.{u}} (h : IsBTZMax.{u, w} M) : IsBTZMax.{u, z} M := by
  intro N ι hN hι q
  obtain ⟨N', f, hf, hb⟩ := exists_copy.{z, w} N
  obtain ⟨m, hm⟩ := h N' (f ∘ ι) ((isGH_iff_of_bijective hf hb).1 hN) ((isBTZEmbedding_of_bijective hf hb).comp hι) (f q)
  exact ⟨m, hb.1 hm⟩

/-- It is `GX.EGeZeroBridge.IsBTZMaximal`. -/
theorem isBTZMax_iff {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} (hC : EGeZeroBridge.IsSpacetime C)
    (hG : C.GloballyHyperbolic) : IsBTZMax.{u, w} (.ofSpacetime hC) ↔ EGeZeroBridge.IsBTZMaximal.{u, w} C := by
  rw [bridge_isBTZMaximal_iff hC hG]
  exact ⟨fun h E D hD hDG => h E.N E.ι ((isGH_iff hD).2 hDG) E.isBTZ,
    fun h N ι hN hι => h ⟨N, ι, hι⟩ (causality N) (isSpacetime_causality N) hN⟩

/-- **Uniqueness of the maximal BTZ-extension** (l.1269–1271): two globally hyperbolic BTZ-extensions of `M₀` that are BTZ-maximal are isomorphic
over `M₀`. `M₀` is not asked globally hyperbolic. -/
theorem exists_iso_of_isBTZMax (h₁ : IsGH E₁.N) (h₂ : IsGH E₂.N) (hm₁ : IsBTZMax.{v, u} E₁.N) (hm₂ : IsBTZMax.{w, u} E₂.N) :
    ∃ a : E₁.N ≃ₜ E₂.N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ a ∘ E₁.ι = E₂.ι := by
  obtain ⟨Z, hZ⟩ := exists_commonOver h₁ h₂
  have ha : Bijective Z.a := ⟨Z.ha.injective, hm₁ Z.N Z.a hZ Z.ha⟩
  have hb : Bijective Z.b := ⟨Z.hb.injective, hm₂ Z.N Z.b hZ Z.hb⟩
  obtain ⟨g, hg, hgb, h1, h2⟩ := exists_inverse Z.hb.2 hb
  have hf : IsAEMorphism 𝐆 𝐗 (g ∘ Z.a) := hg.comp Z.ha.2
  have hfb : Bijective (g ∘ Z.a) := hgb.comp ha
  let a : E₁.N ≃ₜ E₂.N := (isBTZEmbedding_of_bijective hf hfb).1.toHomeomorphOfSurjective hfb.2
  have ha' : IsAEMorphism 𝐆 𝐗 a := hf
  refine ⟨a, ha', ha'.symm_of_homeomorph, funext fun m => ?_⟩
  show g (Z.a (E₁.ι m)) = E₂.ι m
  rw [show Z.a (E₁.ι m) = Z.b (E₂.ι m) from congrFun Z.comm m]
  exact congrFun h1 _

end Uniqueness

/-! ## 2. An isomorphism of the regular parts extends to the massive lines -/

section Massive

variable {M : EGeZeroMfd.{u}} {N : EGeZeroMfd.{v}}

/-- **`reg(M)`**, as an open set: `GX.E0Class.regOpens`, which is for `M : Type`, in any universe. -/
def regO (M : Type u) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] : Opens M := ⟨Reg 𝐆 𝐗 M, isOpen_reg 𝐆 𝐗 M⟩

/-- `reg(M)` has no singular point. -/
theorem mem_reg_regO {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] (x : regO M) : x ∈ Reg 𝐆 𝐗 (regO M) := by
  rw [reg_opensSingular]; exact x.2

/-- `reg(M)` is dense. -/
theorem dense_regO (M : Type u) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] : Dense (regO M : Set M) := (isPortly_reg 𝐆 𝐗 M).dense

/-- An injective a.e. morphism `ψ : reg(M) → N`: chronologically related regular points of `M` have chronologically related images. A time-like
curve can be moved off the singular lines. -/
theorem lt_of_lt {ψ : M.opens (regO M) → N} (hψ : IsAEMorphism 𝐆 𝐗 ψ) (hi : Injective ψ) {x y : regO M} (h : (causality M).lt ⊤ (x : M) y) :
    (causality N).lt ⊤ (ψ x) (ψ y) := by
  have hv : IsAEMorphism 𝐆 𝐗 (Subtype.val : M.opens (regO M) → M) := isAEMorphism_opensSingular_val _
  have hrel : ∀ a b : regO M, ((causality M).le (regO M) (a : M) b ↔ (causality (M.opens (regO M))).le ⊤ a b) ∧
      ((causality M).lt (regO M) (a : M) b ↔ (causality (M.opens (regO M))).lt ⊤ a b) :=
    Causal.SingularCBG.rel_range_iff (isMassManifold (M.opens (regO M))).covered (isMassManifold M).covered
      (isMassManifold (M.opens (regO M))).causality_eq (isMassManifold M).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hv)
      Subtype.val_injective Subtype.range_coe.symm
  have hS := singularFlatAxioms (M.opens (regO M))
  have hcov := (EGeZeroBridge.isSpacetime_iff.1 (isSpacetime_causality M)).2.2.2.2
  -- a regular point `z` just before `y`, for the causality of `reg(M)`
  have hy : y ∈ (causality (M.opens (regO M))).Zminus := (hS.mem_Zminus_iff y).2 fun h0 => h0.1 (mem_reg_regO y)
  obtain ⟨z, hz, hxz⟩ := hy {z | (causality M).lt ⊤ (x : M) z} (((causality M).isOpen_lt_right ⊤ (x : M)).preimage continuous_subtype_val |>.mem_nhds h)
  have hzy : (causality (M.opens (regO M))).lt ⊤ z y := Causal.Precausality.mem_Iminus_singleton.1 hz
  have h1 := (Causal.SingularClosure.avoidsChronally_sing hcov).le_away Causal.SingularClosure.dense_reg (fun h => h x.2) (fun h => h z.2) hxz
  have hle : Causal.Causality.away (Causal.SingularClosure.isClosed_sing' (M := M)) ⊤ ≤ regO M := fun p hp =>
    not_not.1 (show ¬ p ∉ Reg 𝐆 𝐗 M from hp.2)
  have h2 : (causality (M.opens (regO M))).le ⊤ x z := (hrel x z).1.1 ((causality M).le_mono hle h1)
  have h3 := ((Causal.Causality.pushUp_iff.1 hS.pushUp) ⊤).2 h2 hzy
  exact (causality N).lt_mono le_top ((Causal.SingularCBG.rel_range_iff (V := ⟨range ψ, ((isEmbedding_iff_injective
    (M.opens (regO M)).isEManifold N.isEManifold hψ).2.2 hi).isOpen_range⟩) (isMassManifold (M.opens (regO M))).covered (isMassManifold N).covered
    (isMassManifold (M.opens (regO M))).causality_eq (isMassManifold N).causality_eq (EGeZeroBridge.isAEMorphism_iff_causal.1 hψ) hi rfl x y).2.2 h3)

/-- **The limit at a point that is not a BTZ point.** `φ : reg(M) → reg(N)` a bijective a.e. morphism, `M` and `N` globally hyperbolic: `φ` has a limit
in `N` at each massive point `p` of `M`. Near `p` its values are in a compact diamond, and the limit is given by its chronological future. -/
theorem exists_tendsto (hM : IsGH M) (hN : IsGH N) {φ : M.opens (regO M) → N.opens (regO N)} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) {p : M}
    (hp : p ∉ singType M 0) : ∃ c : N, Tendsto (fun x : regO M => ((φ x : regO N) : N)) (comap (Subtype.val : regO M → M) (𝓝 p)) (𝓝 c) := by
  classical
  obtain ⟨g, hg, hgb, hgφ, hφg⟩ := exists_inverse hφ hb
  set C := causality M
  set D := causality N
  have hSM := singularFlatAxioms M
  have hSN := singularFlatAxioms N
  have hvM : IsAEMorphism 𝐆 𝐗 (Subtype.val : M.opens (regO M) → M) := isAEMorphism_opensSingular_val _
  have hvN : IsAEMorphism 𝐆 𝐗 (Subtype.val : N.opens (regO N) → N) := isAEMorphism_opensSingular_val _
  -- `φ` and its inverse keep `≪`
  have hlt : ∀ x y : regO M, C.lt ⊤ (x : M) y → D.lt ⊤ ((φ x : regO N) : N) (φ y : regO N) := fun x y h =>
    lt_of_lt (ψ := fun x => ((φ x : regO N) : N)) (hvN.comp hφ) (Subtype.val_injective.comp hb.1) h
  have hlt' : ∀ x y : regO N, D.lt ⊤ (x : N) y → C.lt ⊤ ((g x : regO M) : M) (g y : regO M) := fun x y h =>
    lt_of_lt (ψ := fun x => ((g x : regO M) : M)) (hvM.comp hg) (Subtype.val_injective.comp hgb.1) h
  have hgφ' : ∀ x, g (φ x) = x := congrFun hgφ
  have hpM := (Causal.Causality.pushUp_iff.1 hSM.pushUp) ⊤
  have hpN := (Causal.Causality.pushUp_iff.1 hSN.pushUp) ⊤
  -- two regular points around `p`
  obtain ⟨a, ha⟩ : ∃ a : regO M, C.lt ⊤ (a : M) p := by
    obtain ⟨a, ha, -⟩ := (hSM.mem_Zminus_iff p).2 hp univ univ_mem
    obtain ⟨a', ha', har⟩ := (dense_regO M).inter_open_nonempty _ (C.isOpen_lt_left ⊤ p) ⟨a, Causal.Precausality.mem_Iminus_singleton.1 ha⟩
    exact ⟨⟨a', har⟩, ha'⟩
  obtain ⟨b, hpb⟩ : ∃ b : regO M, C.lt ⊤ p b := by
    obtain ⟨b, hb, -⟩ := hSM.mem_Zplus p univ univ_mem
    obtain ⟨b', hb', hbr⟩ := (dense_regO M).inter_open_nonempty _ (C.isOpen_lt_right ⊤ p) ⟨b, Causal.Precausality.mem_Iplus_singleton.1 hb⟩
    exact ⟨⟨b', hbr⟩, hb'⟩
  set F := comap (Subtype.val : regO M → M) (𝓝 p)
  haveI : F.NeBot := (dense_regO M).isDenseInducing_val.comap_nhds_neBot p
  have hF : Tendsto (Subtype.val : regO M → M) F (𝓝 p) := tendsto_comap
  set ψ : regO M → N := fun x => ((φ x : regO N) : N)
  have hK : ∀ᶠ x in F, ψ x ∈ D.diamond ⊤ (ψ a) (ψ b) := by
    filter_upwards [hF ((C.isOpen_lt_right ⊤ (a : M)).mem_nhds ha), hF ((C.isOpen_lt_left ⊤ (b : M)).mem_nhds hpb)] with x h1 h2
    exact Causal.Causality.mem_diamond.2 ⟨D.le_of_lt (hlt _ _ h1), D.le_of_lt (hlt _ _ h2)⟩
  have hKc := hN.2 (ψ a) (ψ b)
  -- the chronological future of a cluster point contains that of the other one
  have key : ∀ c c' : N, MapClusterPt c F ψ → MapClusterPt c' F ψ → D.Iplus ⊤ {c} ⊆ D.Iplus ⊤ {c'} := by
    intro c c' hc hc' y hy
    have hy : D.lt ⊤ c y := Causal.Precausality.mem_Iplus_singleton.1 hy
    have hcl : ∀ y : N, IsClosed {x | D.le ⊤ x y} := fun y => by
      have h := hN.isClosed_Jminus_singleton hSN.tarentin y
      rwa [show D.Jminus ⊤ {y} = {x | D.le ⊤ x y} from Set.ext fun x => Causal.Precausality.mem_Jminus_singleton] at h
    have hclM : ∀ y : M, IsClosed {x | C.le ⊤ x y} := fun y => by
      have h := hM.isClosed_Jminus_singleton hSM.tarentin y
      rwa [show C.Jminus ⊤ {y} = {x | C.le ⊤ x y} from Set.ext fun x => Causal.Precausality.mem_Jminus_singleton] at h
    -- regular points between `c` and `y`
    have hbet : ∀ y : N, D.lt ⊤ c y → ∃ z : regO N, D.lt ⊤ c z ∧ D.lt ⊤ (z : N) y := fun y hy => by
      obtain ⟨z, hz, hz'⟩ := hSN.mem_Zplus c {z | D.lt ⊤ z y} ((D.isOpen_lt_left ⊤ y).mem_nhds hy)
      obtain ⟨w, hw, hwr⟩ := (dense_regO N).inter_open_nonempty _ ((D.isOpen_lt_right ⊤ c).inter (D.isOpen_lt_left ⊤ y))
        ⟨z, Causal.Precausality.mem_Iplus_singleton.1 hz, hz'⟩
      exact ⟨⟨w, hwr⟩, hw.1, hw.2⟩
    obtain ⟨y₂, hy₂, hy₂y⟩ := hbet y hy
    obtain ⟨y₁, hy₁, hy₁y⟩ := hbet y₂ hy₂
    -- `p ≤ g y₁ ≪ g y₂`
    have h1 : C.le ⊤ p (g y₁ : regO M) := by
      have hfr : ∃ᶠ x in F, D.lt ⊤ (ψ x) y₁ := hc.frequently ((D.isOpen_lt_left ⊤ (y₁ : N)).mem_nhds hy₁)
      refine (hclM _).mem_of_frequently_of_tendsto (hfr.mono fun x hx => ?_) hF
      have h2 := C.le_of_lt (hlt' _ _ hx)
      rwa [hgφ'] at h2
    have h2 : C.lt ⊤ p (g y₂ : regO M) := hpM.2 h1 (hlt' _ _ hy₁y)
    have h3 : ∀ᶠ x in F, D.le ⊤ (ψ x) y₂ := by
      filter_upwards [hF ((C.isOpen_lt_left ⊤ ((g y₂ : regO M) : M)).mem_nhds h2)] with x hx
      have h4 := D.le_of_lt (hlt _ _ hx)
      rwa [show φ (g y₂) = y₂ from congrFun hφg y₂] at h4
    have h4 : D.le ⊤ c' y₂ := by
      by_contra hne
      obtain ⟨x, hx, hx'⟩ := ((hc'.frequently ((hcl y₂).isOpen_compl.mem_nhds hne)).and_eventually h3).exists
      exact hx hx'
    exact Causal.Precausality.mem_Iplus_singleton.2 (hpN.2 h4 hy₂y)
  obtain ⟨c, -, hc⟩ := hKc.exists_mapClusterPt (f := F) (u := ψ) (le_principal_iff.2 hK)
  refine ⟨c, hKc.tendsto_nhds_of_unique_mapClusterPt hK fun c' _ hc' => ?_⟩
  exact (EGeZeroCausality.btzprop_FZenon_injectif (isSpacetime_causality N) (hN.stronglyCausal hSN.tarentin)).1 ((key c' c hc' hc).antisymm (key c c' hc hc'))

/-- **Extension by continuity**: an injective a.e. morphism `ψ : R → N` that has a limit at each point of `P ⊇ R`, `R` containing `reg(P)`, extends to an
a.e. morphism `P → N`, which is an open embedding. -/
theorem exists_extend_of_tendsto {R : EGeZeroMfd.{u}} {P : EGeZeroMfd.{w}} {N : EGeZeroMfd.{v}} {k : R → P} {ψ : R → N} (hka : IsAEMorphism 𝐆 𝐗 k)
    (hko : IsOpenEmbedding k) (hkr : Reg 𝐆 𝐗 P ⊆ range k) (hψ : IsAEMorphism 𝐆 𝐗 ψ) (hψi : Injective ψ)
    (hlim : ∀ q : P, ∃ c, Tendsto ψ (comap k (𝓝 q)) (𝓝 c)) : ∃ e : P → N, IsAEMorphism 𝐆 𝐗 e ∧ IsOpenEmbedding e ∧ e ∘ k = ψ := by
  have hd : IsDenseInducing k := ⟨hko.isInducing, (isPortly_reg 𝐆 𝐗 P).dense.mono hkr⟩
  have hψo : IsOpenEmbedding ψ := (isEmbedding_iff_injective R.isEManifold N.isEManifold hψ).2.2 hψi
  haveI := (singularFlatAxioms N).locallyCompact
  have hc : Continuous (hd.extend ψ) := hd.continuous_extend hlim
  have hfk : hd.extend ψ ∘ k = ψ := funext fun x => hd.extend_eq hψ.continuous x
  have hf : IsAEMorphism 𝐆 𝐗 (hd.extend ψ) := isAEMorphism_of_comp hka hko hkr hψ hψo hc hfk
  refine ⟨_, hf, isOpenEmbedding_of_injOn_reg P.isEManifold N.isEManifold hf fun x hx y hy h => ?_, hfk⟩
  obtain ⟨x, rfl⟩ := hkr hx
  obtain ⟨y, rfl⟩ := hkr hy
  exact congrArg k (hψi ((congrFun hfk x).symm.trans (h.trans (congrFun hfk y))))

/-- The continuous extension of `φ : reg(M) → reg(N)` to `reg_{>0}(M)`; it is an a.e. morphism, injective, with values in `reg_{>0}(N)`. -/
theorem exists_extend (hM : IsGH M) (hN : IsGH N) {φ : M.opens (regO M) → N.opens (regO N)} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) :
    ∃ f : M.opens (regPos M) → N, IsAEMorphism 𝐆 𝐗 f ∧ Injective f ∧ range f ⊆ regPos N ∧
      ∀ (x : regO M) (hx : (x : M) ∈ regPos M), f ⟨x, hx⟩ = (φ x : regO N) := by
  have hle : regO M ≤ regPos M := fun x hx h0 => h0.1 hx
  let k : M.opens (regO M) → M.opens (regPos M) := fun x => ⟨x, hle x.2⟩
  have hkr : Reg 𝐆 𝐗 (M.opens (regPos M)) ⊆ range k := fun x hx => by
    rw [reg_opensSingular] at hx
    exact ⟨⟨x, hx⟩, rfl⟩
  have hvN : IsAEMorphism 𝐆 𝐗 (Subtype.val : N.opens (regO N) → N) := isAEMorphism_opensSingular_val _
  obtain ⟨e, he, heo, hek⟩ := exists_extend_of_tendsto (R := M.opens (regO M)) (P := M.opens (regPos M)) (N := N) (k := k) (ψ := Subtype.val ∘ φ)
    (isAEMorphism_opensInclusion hle) (isOpenEmbedding_opensInclusion hle) hkr (hvN.comp hφ) (Subtype.val_injective.comp hb.1) fun q => by
      have h := exists_tendsto hM hN hφ hb (p := q) q.2
      rwa [show comap (Subtype.val : regO M → M) (𝓝 (q : M)) = comap k (𝓝 q) by
        rw [nhds_subtype_eq_comap, comap_comap]; rfl] at h
  refine ⟨e, he, heo.injective, ?_, fun x hx => congrFun hek x⟩
  rintro _ ⟨q, rfl⟩ h0
  have h1 := (mem_singType_iff_of_isOpenEmbedding he heo).1 h0
  exact q.2 ((mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (regPos M)) (regPos M).isOpen.isOpenEmbedding_subtypeVal).2 h1)

/-- **An isomorphism `reg(M) → reg(N)` makes `N` a BTZ-extension of `reg_{>0}(M)`**, `M` and `N` globally hyperbolic: the massive lines are determined
by the regular part. -/
theorem exists_isBTZEmbedding (hM : IsGH M) (hN : IsGH N) {φ : M.opens (regO M) → N.opens (regO N)} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) :
    ∃ f : M.opens (regPos M) → N, IsBTZEmbedding f ∧ ∀ (x : regO M) (hx : (x : M) ∈ regPos M), f ⟨x, hx⟩ = (φ x : regO N) := by
  obtain ⟨g, hg, hgb, hgφ, hφg⟩ := exists_inverse hφ hb
  obtain ⟨f, hf, hfi, -, hfφ⟩ := exists_extend hM hN hφ hb
  obtain ⟨f', hf', -, hfr', hfg⟩ := exists_extend hN hM hg hgb
  refine ⟨f, isBTZEmbedding_iff_injective.2 ⟨hfi, hf, fun q hq => by_contra fun h0 => hq ?_⟩, hfφ⟩
  let r : regPos N → M.opens (regPos M) := fun y => ⟨f' y, hfr' ⟨y, rfl⟩⟩
  have hr : Continuous r := hf'.continuous.subtype_mk _
  have hdr : Dense {y : regPos N | (y : N) ∈ Reg 𝐆 𝐗 N} := by
    have h := (isPortly_reg 𝐆 𝐗 (N.opens (regPos N))).dense
    rwa [reg_opensSingular] at h
  have h1 : f ∘ r = (Subtype.val : regPos N → N) := by
    refine Continuous.ext_on hdr (hf.continuous.comp hr) continuous_subtype_val fun y hy => ?_
    have h2 : (r y : M) = (g ⟨y, hy⟩ : regO M) := hfg ⟨y, hy⟩ y.2
    have h3 : r y = ⟨(g ⟨y, hy⟩ : regO M), fun h => h.1 (g ⟨y, hy⟩ : regO M).2⟩ := Subtype.ext h2
    show f (r y) = y
    rw [h3, hfφ, show φ (g ⟨y, hy⟩) = ⟨y, hy⟩ from congrFun hφg _]
  exact ⟨r ⟨q, h0⟩, congrFun h1 ⟨q, h0⟩⟩

/-- A BTZ-embedding `f : reg_{>0}(M) → N`, `M` and `N` globally hyperbolic and BTZ-maximal, is the restriction of one isomorphism `M → N`. -/
theorem existsUnique_iso_of_isBTZEmbedding (hM : IsGH M) (hN : IsGH N) (hmM : IsBTZMax.{u, u} M) (hmN : IsBTZMax.{v, u} N)
    {f : M.opens (regPos M) → N} (hf : IsBTZEmbedding f) :
    ∃! a : M ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ ∀ x : regPos M, a x = f x := by
  let E₁ : BTZExtension.{u, u} (M.opens (regPos M)) := ⟨M, Subtype.val, isBTZEmbedding_regPos⟩
  let E₂ : BTZExtension.{u, v} (M.opens (regPos M)) := ⟨N, f, hf⟩
  obtain ⟨a, ha, ha', hc⟩ := exists_iso_of_isBTZMax (E₁ := E₁) (E₂ := E₂) hM hN hmM hmN
  refine ⟨a, ⟨ha, ha', congrFun hc⟩, fun a' h => Homeomorph.ext (congrFun ?_)⟩
  exact IsBTZEmbedding.ext (M := M.opens (regPos M)) isBTZEmbedding_regPos a'.continuous a.continuous
    (funext fun x => (h.2.2 x).trans (congrFun hc x).symm)

/-- **The part `reg_{>0}` determines a BTZ-maximal manifold**, and an isomorphism `reg_{>0}(M) → reg_{>0}(N)` has one extension. -/
theorem existsUnique_iso_of_regPos (hM : IsGH M) (hN : IsGH N) (hmM : IsBTZMax.{u, u} M) (hmN : IsBTZMax.{v, u} N)
    {φ : M.opens (regPos M) → N.opens (regPos N)} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) :
    ∃! a : M ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ ∀ x : regPos M, a x = (φ x : regPos N) :=
  existsUnique_iso_of_isBTZEmbedding hM hN hmM hmN (f := Subtype.val ∘ φ)
    (IsBTZEmbedding.comp (N := N.opens (regPos N)) isBTZEmbedding_regPos (isBTZEmbedding_of_bijective hφ hb))

/-- **The regular part determines a BTZ-maximal manifold**, and an isomorphism `reg(M) → reg(N)` has one extension, `M` and `N` globally hyperbolic
`𝔼_{≥0}`-manifolds, connected or not. No Cauchy surface. -/
theorem existsUnique_iso_of_reg (hM : IsGH M) (hN : IsGH N) (hmM : IsBTZMax.{u, u} M) (hmN : IsBTZMax.{v, u} N)
    {φ : M.opens (regO M) → N.opens (regO N)} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) :
    ∃! a : M ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ ∀ x : regO M, a x = (φ x : regO N) := by
  obtain ⟨f, hf, hfφ⟩ := exists_isBTZEmbedding hM hN hφ hb
  obtain ⟨a, ⟨ha, ha', hc⟩, -⟩ := existsUnique_iso_of_isBTZEmbedding hM hN hmM hmN hf
  have h1 : ∀ x : regO M, a x = (φ x : regO N) := fun x => by
    have hx : (x : M) ∈ regPos M := fun h => h.1 x.2
    exact (hc ⟨x, hx⟩).trans (hfφ x hx)
  refine ⟨a, ⟨ha, ha', h1⟩, fun a' h => Homeomorph.ext fun x => ?_⟩
  exact congrFun (Continuous.ext_on (dense_regO M) a'.continuous a.continuous fun y hy => (h.2.2 ⟨y, hy⟩).trans (h1 ⟨y, hy⟩).symm) x

end Massive

/-! ## 3. « Isomorphic », for the regular parts: every reading is the same -/

section Rigidity

open Causal.Flat

/-- The Minkowski form is not degenerate. -/
theorem eq_zero_of_minkB {d : ℕ} {e : Causal.Minkowski d} (h : ∀ z, minkB z e = 0) : e = 0 := by
  have h1 := h (-e.1, e.2)
  simp only [minkB, real_inner_self_eq_norm_sq] at h1
  have h2 : e.1 = 0 := by nlinarith [sq_nonneg e.1, sq_nonneg ‖e.2‖]
  have h3 : ‖e.2‖ = 0 := by nlinarith [sq_nonneg e.1, sq_nonneg ‖e.2‖]
  exact Prod.ext h2 (norm_eq_zero.1 h3)

/-- **A local isometry of `𝕄` is affine**: if `F` is `C²` near `p` and its differential at each point near `p` is in `SO₀(1, 2)`, then `F` is near `p` the
action of an element of `Isom₀(𝕄)`. -/
theorem exists_isom_of_fderiv {d : ℕ} {F : Causal.Minkowski d → Causal.Minkowski d} {p : Causal.Minkowski d}
    (h : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 F q ∧ ∃ L ∈ lorentz d, ∀ v, fderiv ℝ F q v = L v) : ∃ g : isom d, ∀ᶠ q in 𝓝 p, F q = g • q := by
  obtain ⟨ε, hε, hB⟩ := Metric.eventually_nhds_iff_ball.1 h
  have hBo : IsOpen (Metric.ball p ε) := Metric.isOpen_ball
  have hBc : IsPreconnected (Metric.ball p ε) := (convex_ball p ε).isPreconnected
  have hpB := Metric.mem_ball_self (x := p) hε
  have hDd : ∀ q ∈ Metric.ball p ε, DifferentiableAt ℝ (fderiv ℝ F) q := fun q hq =>
    ((hB q hq).1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the second derivative is zero
  have hT : EqOn (fderiv ℝ (fderiv ℝ F)) 0 (Metric.ball p ε) := by
    intro q hq
    set T := fderiv ℝ (fderiv ℝ F) q with hTdef
    obtain ⟨L, hL, hLF⟩ := (hB q hq).2
    have hsymm : ∀ v w, T v w = T w v := (hB q hq).1.isSymmSndFDerivAt (by simp)
    have hanti : ∀ u v w, minkB (T w u) (fderiv ℝ F q v) + minkB (fderiv ℝ F q u) (T w v) = 0 := by
      intro u v w
      have hline : HasDerivAt (fun t : ℝ => q + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
      have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ F (q + t • w)) (T w) 0 := by
        have h2 : HasFDerivAt (fderiv ℝ F) T (q + (0 : ℝ) • w) := by simpa using (hDd q hq).hasFDerivAt
        exact h2.comp_hasDerivAt (0 : ℝ) hline
      have hu : ∀ u, HasDerivAt (fun t : ℝ => fderiv ℝ F (q + t • w) u) (T w u) 0 := fun u => by
        simpa using h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
      have h3 : HasDerivAt (fun t : ℝ => minkB (fderiv ℝ F (q + t • w) u) (fderiv ℝ F (q + t • w) v))
          (minkB (T w u) (fderiv ℝ F q v) + minkB (fderiv ℝ F q u) (T w v)) 0 := by
        have hf : ∀ u, HasDerivAt (fun t : ℝ => (fderiv ℝ F (q + t • w) u).1) (T w u).1 0 := fun u =>
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hu u)
        have hs : ∀ u, HasDerivAt (fun t : ℝ => (fderiv ℝ F (q + t • w) u).2) (T w u).2 0 := fun u =>
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hu u)
        have h4 := ((hf u).mul (hf v)).neg.add ((hs u).inner ℝ (hs v))
        refine HasDerivAt.congr_deriv (f' := _) h4 ?_
        simp only [minkB, zero_smul, add_zero]
        ring
      have h5 : (fun t : ℝ => minkB (fderiv ℝ F (q + t • w) u) (fderiv ℝ F (q + t • w) v)) =ᶠ[𝓝 0] fun _ => minkB u v := by
        have h6 : Tendsto (fun t : ℝ => q + t • w) (𝓝 0) (𝓝 q) := by simpa using hline.continuousAt.tendsto
        filter_upwards [h6 (hBo.mem_nhds hq)] with t ht
        obtain ⟨L', hL', hLF'⟩ := (hB _ ht).2
        rw [hLF', hLF']
        exact minkB_map_of_minkQ (A := (L' : Causal.Minkowski d →ₗ[ℝ] Causal.Minkowski d)) hL'.1 u v
      exact h3.unique ((hasDerivAt_const (0 : ℝ) (minkB u v)).congr_of_eventuallyEq h5)
    refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun u => ?_
    refine eq_zero_of_minkB fun z => ?_
    obtain ⟨v, rfl⟩ : ∃ v, fderiv ℝ F q v = z := ⟨L.symm z, by rw [hLF, LinearEquiv.apply_symm_apply]⟩
    have e : ∀ u v w, minkB (T w u) (fderiv ℝ F q v) = - minkB (T w v) (fderiv ℝ F q u) := fun u v w => by
      rw [minkB_comm (T w v)]; linarith [hanti u v w]
    have h1 : minkB (T w u) (fderiv ℝ F q v) = 0 := by
      have h2 : minkB (T w u) (fderiv ℝ F q v) = - minkB (T w u) (fderiv ℝ F q v) := by
        conv_lhs => rw [hsymm w u, e w v u, hsymm u v, e u w v, hsymm v w, e v u w]
        ring
      linarith
    rw [minkB_comm]; exact h1
  -- the differential is constant
  obtain ⟨L, hL, hLF⟩ := (hB p hpB).2
  have hconst : ∀ q ∈ Metric.ball p ε, fderiv ℝ F q = fderiv ℝ F p := fun q hq =>
    hBo.is_const_of_fderiv_eq_zero hBc (fun x hx => (hDd x hx).differentiableWithinAt) hT hq hpB
  have hdiff : ∀ q ∈ Metric.ball p ε, HasFDerivAt (fun q => F q - fderiv ℝ F p q) (0 : Causal.Minkowski d →L[ℝ] Causal.Minkowski d) q := fun q hq => by
    have h1 := (((hB q hq).1.differentiableAt (by norm_num)).hasFDerivAt).sub (fderiv ℝ F p).hasFDerivAt
    rwa [hconst q hq, sub_self] at h1
  refine ⟨isomTrans (F p - L p) * Nonlox.nfIsom L hL, ?_⟩
  filter_upwards [hBo.mem_nhds hpB] with q hq
  have h1 : F q - fderiv ℝ F p q = F p - fderiv ℝ F p p :=
    hBo.is_const_of_fderiv_eq_zero (f := fun q => F q - fderiv ℝ F p q) hBc (fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hdiff x hx).fderiv) hq hpB
  rw [hLF, hLF] at h1
  rw [mul_smul]
  show F q = (F p - L p) + L q
  rw [← h1, sub_add_cancel]

end Rigidity

section Readings

variable {P : Type u} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {Q : Type v} [TopologicalSpace Q] [SingularGXStructure 𝐆 𝐗 Q]

/-- **An isomorphism of `𝕄`-manifolds**: a continuous bijection which, read in any charts, is near each point the action of an element of `Isom₀(𝕄)`. -/
structure IsGXIso (φ : P → Q) : Prop where
  bijective : Bijective φ
  continuous : Continuous φ
  exists_smul : ∀ (x : P), ∀ c ∈ aeAtlas 𝐆 𝐗 P, ∀ d ∈ aeAtlas 𝐆 𝐗 Q, x ∈ c.source → φ x ∈ d.source → ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, d (φ y) = g • c y

/-- **An isometry of flat Lorentzian manifolds that keeps the orientation and the time orientation**: a continuous bijection which, read in any charts, is
of class `C^n` with its differential in `SO₀(1, 2)` at each point. -/
structure IsOrientedIsometry (n : WithTop ℕ∞) (φ : P → Q) : Prop where
  bijective : Bijective φ
  continuous : Continuous φ
  fderiv_mem : ∀ (x : P), ∀ c ∈ aeAtlas 𝐆 𝐗 P, ∀ d ∈ aeAtlas 𝐆 𝐗 Q, x ∈ c.source → φ x ∈ d.source →
    ContDiffAt ℝ n (d ∘ φ ∘ c.symm) (c x) ∧ ∃ L ∈ Causal.Flat.lorentz 2, ∀ v, fderiv ℝ (d ∘ φ ∘ c.symm) (c x) v = L v

/-- An a.e. morphism read in charts at a regular point whose image is regular. -/
theorem exists_smul_eq {f : P → Q} (hf : IsAEMorphism 𝐆 𝐗 f) {x : P} {c : OpenPartialHomeomorph P 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 P)
    {d : OpenPartialHomeomorph Q 𝐗} (hd : d ∈ aeAtlas 𝐆 𝐗 Q) (hx : x ∈ c.source) (hfx : f x ∈ d.source) : ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, d (f y) = g • c y := by
  refine (isRegularOn_regLocusOf (G := 𝐆) (aeAtlas 𝐆 𝐗 P) (aeAtlas 𝐆 𝐗 Q) f).exists_smul_eq x ?_ c hc d hd hx hfx
  show x ∈ regLocus 𝐆 𝐗 f
  rw [hf.regLocus_eq]
  exact ⟨mem_support.2 ⟨c, hc, hx⟩, mem_support.2 ⟨d, hd, hfx⟩⟩

/-- **The three readings of « isomorphic » agree** for `𝕄`-manifolds with no singular point: bijective a.e. morphism; isomorphism of `𝕄`-manifolds;
isometry that keeps the orientations, of class `C^n`, `2 ≤ n ≤ ω`. -/
theorem isIso_tfae (hQ : Reg 𝐆 𝐗 Q = univ) {n : WithTop ℕ∞} (hn : 2 ≤ n) (φ : P → Q) :
    List.TFAE [IsAEMorphism 𝐆 𝐗 φ ∧ Bijective φ, IsGXIso φ, IsOrientedIsometry n φ] := by
  tfae_have 1 → 2 := fun ⟨h, hb⟩ => ⟨hb, h.continuous, fun x c hc d hd hx hfx => exists_smul_eq h hc hd hx hfx⟩
  tfae_have 2 → 1 := fun h => by
    refine ⟨EGeZeroBridge.isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 P).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Q).1 h.continuous
      (isPortly_reg 𝐆 𝐗 P) fun x hx => ?_, h.bijective⟩
    obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
    obtain ⟨d, hd, hxd⟩ := mem_support.1 (show φ x ∈ Reg 𝐆 𝐗 Q by rw [hQ]; trivial)
    exact ⟨c, hc, d, hd, hxc, hxd, h.exists_smul x c hc d hd hxc hxd⟩
  tfae_have 2 → 3 := fun h => by
    refine ⟨h.bijective, h.continuous, fun x c hc d hd hx hfx => ?_⟩
    obtain ⟨g, hg⟩ := h.exists_smul x c hc d hd hx hfx
    have h1 : d ∘ φ ∘ c.symm =ᶠ[𝓝 (c x)] fun p => (Causal.Flat.linOf g).toContinuousLinearEquiv p + Causal.Flat.trOf g := by
      have h2 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
        have h3 := c.continuousAt_symm (c.map_source hx)
        rwa [ContinuousAt, c.left_inv hx] at h3
      filter_upwards [h2.eventually hg, c.open_target.mem_nhds (c.map_source hx)] with p h3 h4
      show d (φ (c.symm p)) = _
      rw [h3, c.right_inv h4, Causal.Flat.smul_eq_lin_add]
      rfl
    have h4 : HasFDerivAt (fun p => (Causal.Flat.linOf g).toContinuousLinearEquiv p + Causal.Flat.trOf g)
        ((Causal.Flat.linOf g).toContinuousLinearEquiv : 𝐗 →L[ℝ] 𝐗) (c x) :=
      (Causal.Flat.linOf g).toContinuousLinearEquiv.hasFDerivAt.add_const _
    refine ⟨((Causal.Flat.linOf g).toContinuousLinearEquiv.contDiff.add contDiff_const).contDiffAt.congr_of_eventuallyEq h1, Causal.Flat.linOf g,
      Causal.Flat.linOf_mem g, fun v => ?_⟩
    rw [(h4.congr_of_eventuallyEq h1).fderiv]
    rfl
  tfae_have 3 → 2 := fun h => by
    refine ⟨h.bijective, h.continuous, fun x c hc d hd hx hfx => ?_⟩
    have h2 : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
      have h3 := c.continuousAt_symm (c.map_source hx)
      rwa [ContinuousAt, c.left_inv hx] at h3
    obtain ⟨g, hg⟩ := exists_isom_of_fderiv (F := d ∘ φ ∘ c.symm) (p := c x) (by
      filter_upwards [h2.eventually (h.continuous.continuousAt (d.open_source.mem_nhds hfx)), c.open_target.mem_nhds (c.map_source hx)] with p h3 h4
      have h5 := h.fderiv_mem (c.symm p) c hc d hd (c.map_target h4) h3
      rw [c.right_inv h4] at h5
      exact ⟨h5.1.of_le hn, h5.2⟩)
    refine ⟨g, ?_⟩
    filter_upwards [(c.continuousAt hx).eventually hg, c.open_source.mem_nhds hx] with y h3 h4
    have h5 : d (φ (c.symm (c y))) = g • c y := h3
    rwa [c.left_inv h4] at h5
  tfae_finish

/-- `reg(M)` has no singular point. -/
theorem reg_regO (M : Type u) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] : Reg 𝐆 𝐗 (regO M) = univ := eq_univ_of_forall mem_reg_regO

/-- **The isometries of `Causal.Flat`**: for `M` and `N` connected, the bijective a.e. morphisms `reg(M) → reg(N)` are the isometric embeddings of the
flat spacetimes `reg(M)`, `reg(N)` that are onto. -/
theorem isIsometricEmbedding_iff {M N : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] [T2Space M] [ConnectedSpace M] [TopologicalSpace N]
    [SingularGXStructure 𝐆 𝐗 N] [T2Space N] [ConnectedSpace N] (φ : E0Class.regFlat M → E0Class.regFlat N) :
    Causal.Flat.IsIsometricEmbedding 2 φ ∧ Surjective φ ↔ IsAEMorphism 𝐆 𝐗 (show regO M → regO N from φ) ∧ Bijective φ := by
  haveI : LocallyConnectedSpace (regO M) := (BTZType.isEManifold_of_sing_eq_empty (M := regO M) (by
    rw [Sing, reg_regO, compl_univ]) ∅).locallyConnectedSpace
  have hvM : IsAEMorphism 𝐆 𝐗 (Subtype.val : regO M → M) := isAEMorphism_opensSingular_val _
  have hvN : IsAEMorphism 𝐆 𝐗 (Subtype.val : regO N → N) := isAEMorphism_opensSingular_val _
  -- the charts of `regFlat`
  let vM : E0Class.regFlat M → M := (Subtype.val : regO M → M)
  let vN : E0Class.regFlat N → N := (Subtype.val : regO N → N)
  have hchM : ∀ x : E0Class.regFlat M, ∃ c ∈ aeAtlas 𝐆 𝐗 M, vM x ∈ c.source ∧ ∀ y : E0Class.regFlat M, chartAt 𝐗 x y = c (vM y) := fun x =>
    ⟨_, (mem_support.1 (Subtype.property (p := (· ∈ regO M)) x)).choose_spec.1,
      (mem_support.1 (Subtype.property (p := (· ∈ regO M)) x)).choose_spec.2, fun _ => rfl⟩
  have hchN : ∀ x : E0Class.regFlat N, ∃ c ∈ aeAtlas 𝐆 𝐗 N, vN x ∈ c.source ∧ ∀ y : E0Class.regFlat N, chartAt 𝐗 x y = c (vN y) := fun x =>
    ⟨_, (mem_support.1 (Subtype.property (p := (· ∈ regO N)) x)).choose_spec.1,
      (mem_support.1 (Subtype.property (p := (· ∈ regO N)) x)).choose_spec.2, fun _ => rfl⟩
  constructor
  · rintro ⟨⟨hl, hi⟩, hs⟩
    obtain ⟨hc, hl⟩ := Causal.Flat.isLocalIsometry_iff_eventually.1 hl
    refine ⟨isAEMorphism_of_val_comp (regO N) (EGeZeroBridge.isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (regO M)).1
      (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1 (continuous_subtype_val.comp hc) (isPortly_reg 𝐆 𝐗 (regO M)) fun x hx => ?_), hi, hs⟩
    obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    obtain ⟨c, hc, hxc, hcM⟩ := hchM x
    obtain ⟨d, hd, hxd, hdN⟩ := hchN (φ x)
    obtain ⟨g, hg⟩ := hl x
    obtain ⟨a, ha⟩ := exists_smul_eq hvM he hc hxe hxc
    refine ⟨e, he, d, hd, hxe, hxd, g * a, ?_⟩
    filter_upwards [hg, ha] with y h1 h2
    have h3 : d (vN (φ y)) = g • c (vM y) := by rw [← hcM, ← hdN]; exact h1
    have h4 : c (vM y) = a • e y := h2
    rw [mul_smul, ← h4]
    exact h3
  · rintro ⟨h, hb⟩
    refine ⟨⟨Causal.Flat.isLocalIsometry_iff_eventually.2 ⟨h.continuous, fun x => ?_⟩, hb.1⟩, hb.2⟩
    obtain ⟨e, he, hxe⟩ := mem_support.1 (mem_reg_regO (M := M) x)
    obtain ⟨c, hc, hxc, hcM⟩ := hchM x
    obtain ⟨d, hd, hxd, hdN⟩ := hchN (φ x)
    obtain ⟨a, ha⟩ := exists_smul_eq hvM he hc hxe hxc
    obtain ⟨b, hb'⟩ := exists_smul_eq (hvN.comp h) he hd hxe hxd
    refine ⟨b * a⁻¹, ?_⟩
    filter_upwards [ha, hb'] with y h1 h2
    have h3 : c (vM y) = a • e y := h1
    have h4 : d (vN (φ y)) = b • e y := h2
    rw [hcM, hdN, h3, h4, mul_smul, inv_smul_smul]

end Readings

/-! ## 4. The corollary -/

section Corollary

open EGeZeroBridge E0Class EGeZeroAbsMax

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M} {D : Causal.Causality N} {A B : Set ℝ}

/-- Cauchy-compact and Cauchy-maximal give BTZ-maximal. -/
theorem isBTZMax_of_isCauchyMaximal (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (hc : IsCauchyCompact C)
    (hm : IsCauchyMaximal C A) : IsBTZMax.{0, w} (.ofSpacetime hC) :=
  (isBTZMax_iff hC hG).2 (isBTZMaximal_of_isCauchyMaximal hC hM hG hc hm)

/-- `btzcor:common_reg` (`BTZ_1.tex:1274–1276`), for all `𝔼_{≥0}`-manifolds, connected or not: `M` and `N` globally hyperbolic, Cauchy-compact and
Cauchy-maximal; an isomorphism `φ : reg(M) → reg(N)` is the restriction of one isomorphism `M → N`. The angles of `M` are in `A`, those of `N` in
`B`; in the text `A = B = {0}`. -/
theorem btzcor_common_reg (hC : IsSpacetime C) (hD : IsSpacetime D) (hM : BTZType.IsEManifold M A) (hN : BTZType.IsEManifold N B)
    (hG : C.GloballyHyperbolic) (hG' : D.GloballyHyperbolic) (hc : IsCauchyCompact C) (hc' : IsCauchyCompact D)
    (hm : IsCauchyMaximal C A) (hm' : IsCauchyMaximal D B) {φ : regO M → regO N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hb : Bijective φ) :
    ∃! a : M ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ ∀ x : regO M, a x = φ x :=
  existsUnique_iso_of_reg (M := .ofSpacetime hC) (N := .ofSpacetime hD) ((isGH_iff hC).2 hG) ((isGH_iff hD).2 hG')
    (isBTZMax_of_isCauchyMaximal hC hM hG hc hm) (isBTZMax_of_isCauchyMaximal hD hN hG' hc' hm') hφ hb

/-- The restriction of an isomorphism `M → N` to `reg(M)` and `reg(N)`. -/
theorem exists_restrict (hC : IsSpacetime C) {a : M ≃ₜ N} (ha : IsAEMorphism 𝐆 𝐗 a) :
    ∃ φ : regO M → regO N, IsAEMorphism 𝐆 𝐗 φ ∧ Bijective φ ∧ ∀ x : regO M, a x = φ x := by
  haveI := hC.isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace (regO M) := (regO M).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  have h1 : ∀ x, a x ∈ Reg 𝐆 𝐗 N ↔ x ∈ Reg 𝐆 𝐗 M := mem_reg_iff_of_isOpenEmbedding a.isOpenEmbedding ha
  let φ : regO M → regO N := fun x => ⟨a x, (h1 x).2 x.2⟩
  refine ⟨φ, isAEMorphism_of_val_comp (regO N) (ha.comp (isAEMorphism_opensSingular_val (regO M))),
    ⟨fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h)), fun y => ⟨⟨a.symm y, (h1 _).1 (by rw [a.apply_symm_apply]; exact y.2)⟩, ?_⟩⟩,
    fun _ => rfl⟩
  exact Subtype.ext (a.apply_symm_apply _)

/-- **These readings agree.** Under the hypotheses of the corollary the following are equivalent: `reg(M)` and `reg(N)` are isomorphic by a bijective
a.e. morphism; by an isomorphism of `𝕄`-manifolds; by an isometry of class `C^n`, `2 ≤ n ≤ ω`, that keeps the orientations; `reg_{>0}(M)` and
`reg_{>0}(N)` are isomorphic; `M` and `N` are. -/
theorem btzcor_common_reg_tfae (hC : IsSpacetime C) (hD : IsSpacetime D) (hM : BTZType.IsEManifold M A) (hN : BTZType.IsEManifold N B)
    (hG : C.GloballyHyperbolic) (hG' : D.GloballyHyperbolic) (hc : IsCauchyCompact C) (hc' : IsCauchyCompact D)
    (hm : IsCauchyMaximal C A) (hm' : IsCauchyMaximal D B) {n : WithTop ℕ∞} (hn : 2 ≤ n) :
    List.TFAE [∃ φ : regO M → regO N, IsAEMorphism 𝐆 𝐗 φ ∧ Bijective φ, ∃ φ : regO M → regO N, IsGXIso φ,
      ∃ φ : regO M → regO N, IsOrientedIsometry n φ,
      ∃ φ : regPos (.ofSpacetime hC) → regPos (.ofSpacetime hD), IsAEMorphism 𝐆 𝐗 φ ∧ Bijective φ,
      ∃ a : M ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm] := by
  tfae_have 1 ↔ 2 := exists_congr fun φ => (isIso_tfae (reg_regO N) hn φ).out 0 1
  tfae_have 1 ↔ 3 := exists_congr fun φ => (isIso_tfae (reg_regO N) hn φ).out 0 2
  tfae_have 1 → 5 := fun ⟨φ, hφ, hb⟩ => (btzcor_common_reg hC hD hM hN hG hG' hc hc' hm hm' hφ hb).exists.imp fun _ h => ⟨h.1, h.2.1⟩
  tfae_have 5 → 1 := fun ⟨a, ha, _⟩ => (exists_restrict hC ha).imp fun _ h => ⟨h.1, h.2.1⟩
  tfae_have 4 → 5 := fun ⟨φ, hφ, hb⟩ => (existsUnique_iso_of_regPos (M := .ofSpacetime hC) (N := .ofSpacetime hD) ((isGH_iff hC).2 hG)
    ((isGH_iff hD).2 hG') (isBTZMax_of_isCauchyMaximal hC hM hG hc hm) (isBTZMax_of_isCauchyMaximal hD hN hG' hc' hm') hφ hb).exists.imp
      fun _ h => ⟨h.1, h.2.1⟩
  tfae_have 5 → 4 := fun ⟨a, ha, _⟩ => by
    haveI := hC.isEManifold.locallyConnectedSpace
    haveI : LocallyConnectedSpace (regPos (.ofSpacetime hC)) := (regPos (.ofSpacetime hC)).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
    have h1 : ∀ x, a x ∈ singType N 0 ↔ x ∈ singType M 0 := fun x => mem_singType_iff_of_isOpenEmbedding ha a.isOpenEmbedding
    let φ : regPos (.ofSpacetime hC) → regPos (.ofSpacetime hD) := fun x => ⟨a x, fun h => x.2 ((h1 x).1 h)⟩
    refine ⟨φ, isAEMorphism_of_val_comp (regPos (.ofSpacetime hD)) (ha.comp (isAEMorphism_opensSingular_val (regPos (.ofSpacetime hC)))),
      fun x y h => Subtype.ext (a.injective (congrArg Subtype.val h)),
      fun y => ⟨⟨a.symm y, fun h => y.2 (by rw [← a.apply_symm_apply (y : N)]; exact (h1 _).2 h)⟩, ?_⟩⟩
    exact Subtype.ext (a.apply_symm_apply _)
  tfae_finish

/-- For an `𝔼₀`-manifold `reg(M) = reg_{>0}(M)`. -/
theorem regPos_eq_regO (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) : regPos (.ofSpacetime hC) = regO M := by
  ext x
  refine ⟨fun hx => by_contra fun h => hx ?_, fun hx h => h.1 hx⟩
  obtain ⟨α, rfl, h1⟩ := hM x h
  exact ⟨h, h1⟩

end Corollary

/-! ## 5. Instances -/

section Instances

open EGeZeroBridge E0Class EGeZeroAbsMax

/-- **An instance of the hypotheses of l.1274 as printed**: an `𝔼₀`-manifold which is globally hyperbolic, Cauchy-compact and Cauchy-maximal, not empty and
connected; it is a maximal Cauchy extension of the flat `ℝ × (ℝ/ℤ)²`, and has no singular point. -/
theorem exists_instance_e0 : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ConnectedSpace M ∧ C.GloballyHyperbolic ∧ IsCauchyCompact C ∧ BTZType.IsEManifold M {0} ∧ IsCauchyMaximal C {0} := by
  let P := Causal.Flat.torusSpace 2
  letI := E0Bridge.e0SingularGXStructure (E0AbsMax.FlatE0 P)
  have hS := isSame_e0SingularGXStructure (E0AbsMax.FlatE0 P)
  haveI : SecondCountableTopology P := by infer_instance
  have hce : (E0CBG.CE (E0AbsMax.FlatE0 P) : Causal.Causality P) = Causal.Flat.flatCausality 2 P := Causal.Causality.ext
    (funext fun V => funext fun x => funext fun y => propext (E0AbsMax.flatE0_rel_iff P V x y).1)
    (funext fun V => funext fun x => funext fun y => propext (E0AbsMax.flatE0_rel_iff P V x y).2)
  have hD : IsSpacetime (E0CBG.CE (E0AbsMax.FlatE0 P)) := hS.isSpacetime_iff.2 ⟨inferInstance, inferInstance, rfl⟩
  have hG : (E0CBG.CE (E0AbsMax.FlatE0 P)).GloballyHyperbolic := by
    have h : (Causal.Flat.flatCausality 2 P).GloballyHyperbolic := Causal.Flat.gh_torusSpace
    rw [← hce] at h; exact h
  obtain ⟨S, hS1, hS2, -⟩ := Causal.Flat.cauchyCompact_torusSpace (d := 2)
  have hS1' : (E0CBG.CE (E0AbsMax.FlatE0 P)).IsCauchySurface S := by
    have h := hS1
    rw [← hce] at h; exact h
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hD) hG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb (E0CBG.CE (E0AbsMax.FlatE0 P)) C φ := (isCauchyEmb_iff_isMassCauchyEmbedding hD hC).2 h2
  have hMc := hφ.connectedSpace hC
  have hMA := hφ.isEManifold hC hS.isEManifold
  exact ⟨M, _, _, C, hC, hMc, hφ.2, ⟨_, isCauchySurface_image hD hC hG hφ.2 hφ.3 hφ.4.injective hS1' hS2, hS2.image hφ.4.continuous⟩, hMA,
    (isCauchyMaximal_iff_isCauchyMax hC hMA).2 h3⟩

/-- **An instance with a BTZ line and massive points, without a compact Cauchy surface, and the need of the maximality.** For `α > 0`, `α ≠ 2π` there is a
globally hyperbolic BTZ-maximal `M` with points of type `α` and of type `0`; and with `R = reg_{>0}(M)`, globally hyperbolic too, `reg(M)` and `reg(R)`
are isomorphic, `M` and `R` are not. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ M : EGeZeroMfd.{0}, IsGH M ∧ IsBTZMax.{0, w} M ∧ (singType M α).Nonempty ∧
    (singType M 0).Nonempty ∧ IsGH (M.opens (regPos M)) ∧
    (∃ φ : M.opens (regO M) → (M.opens (regPos M)).opens (regO (M.opens (regPos M))), IsAEMorphism 𝐆 𝐗 φ ∧ Bijective φ) ∧
    ¬ ∃ a : M ≃ₜ M.opens (regPos M), IsAEMorphism 𝐆 𝐗 a := by
  obtain ⟨_, N, _, tN, _, sN, _, D, _, -, hD, hφ, -, -, ⟨x, hx⟩, ⟨y, hy⟩, -⟩ := EGeZeroBridge.exists_instance h0 h2
  obtain ⟨M, _, _, C, ι, hC, hι, hm, -⟩ := btz_ext_nonneg.{0, 0, 0} hD hφ.globallyHyperbolic_target
  have hι' := (bridge_isBTZEmbedding_iff hD hC).1 hι
  have hG : IsGH (.ofSpacetime hC) := (isGH_iff hC).2 hι'.2.1
  have hty : ∀ {β z}, z ∈ singType N β → ι z ∈ singType M β := fun hz =>
    (IsBTZEmbedding.mem_singType_iff (M := .ofSpacetime hD) (N := .ofSpacetime hC) hι'.2.2).2 hz
  refine ⟨.ofSpacetime hC, hG, IsBTZMax.of_universe ((isBTZMax_iff hC hι'.2.1).2 hm), ⟨_, hty hx⟩, ⟨_, hty hy⟩, isGH_regPos isBTZEmbedding_id hG, ?_, ?_⟩
  · generalize EGeZeroMfd.ofSpacetime hC = M
    have hle : regO M ≤ regPos M := fun x hx h0 => h0.1 hx
    have hreg : ∀ y : M.opens (regPos M), (y : M) ∈ Reg 𝐆 𝐗 M ↔ y ∈ Reg 𝐆 𝐗 (M.opens (regPos M)) := fun y => by rw [reg_opensSingular]; rfl
    let φ : M.opens (regO M) → (M.opens (regPos M)).opens (regO (M.opens (regPos M))) := fun x => ⟨⟨x, hle x.2⟩, (hreg _).1 x.2⟩
    exact ⟨φ, isAEMorphism_of_val_comp _ (isAEMorphism_opensInclusion hle), fun x y h => Subtype.ext (congrArg (fun z => ((z.1 : regPos M) : M)) h),
      fun y => ⟨⟨(y.1 : M), (hreg _).2 y.2⟩, rfl⟩⟩
  · rintro ⟨a, ha⟩
    have h1 := (mem_singType_iff_of_isOpenEmbedding ha a.isOpenEmbedding).2 (hty hy)
    exact (a (ι y)).2 ((mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (regPos (.ofSpacetime hC)))
      (regPos (.ofSpacetime hC)).isOpen.isOpenEmbedding_subtypeVal).2 h1)

end Instances

end EGeZeroExtensions.CommonReg
end GX
