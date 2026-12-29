import GX.BTZ.EGeZeroBridge
import Causal.Remarks.SingularComponents

/-!
# btz § 5.3: the maximal BTZ-extension of every globally hyperbolic `𝔼_{≥0}`-manifold

`papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, no hypothesis stands for a theorem. The paper states the theorem three times:

* **`btzthm:BTZ_ext`** (l.1528–1531), **`btzthm:maximal_btz_extension`** (l.1269–1271), **`btzthm:globally_hyperbolic_manifolds_exists`**
  (l.331–334): `btz_ext_nonneg`.

> Let $M$ be globally hyperbolic $\mass{\geq 0}$-manifolds, there exists a globally hyperbolic BTZ-extension
> $M\xrightarrow{\iota} N$ which is maximal among such extensions. Moreover, $M\xrightarrow{\iota}N$ is unique up to equivalence.

The proof is lean-causal's `Causal.SingularComponents.exists_btzMax`, carried to lean-gx's definitions by `GX/BTZ/EGeZeroBridge.lean`. It is
not the printed proof: the points added are given by their futures, and second countability comes from the causal order, without the
theorem of Richards. By the printed route, for `𝔼_0` and `M` connected: `GX.BTZMax.btz_ext_of_globallyHyperbolic`.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold: Hausdorff, second countable (l.261), a type `α ≥ 0` at each singular point (l.273) | ✓ `IsSpacetime`; not asked connected, as there; ⚠ reading: « embeds » (l.271) is « embeds as an open subset » (DEC-350) |
| globally hyperbolic (l.224) | ⚠ reading: `Causal.Causality.GloballyHyperbolic`, causal with compact diamonds (DEC-358), as l.1539 uses it |
| BTZ-extension (l.325), globally hyperbolic | ✓ `IsSpacetime D`, `IsBTZEmbedding C D φ` |
| maximal among such extensions | ✓ `IsBTZMaximal`, as l.1273; the same as maximal among the extensions of `M`, by composition |
| unique up to equivalence (l.331, l.1528), up to isomorphism (l.1269) | ✓ and more: over `M`, and by one isomorphism only |

## SCOPE (disclosed)

* l.224 defines « globally hyperbolic » by a Cauchy surface. Compact diamonds give one, in the strict library of lean-causal
  (`Causal.SingularRowsGeroch.geroch_sing_i_imp_iii`). The converse, and the theorem in the words of l.224
  (`btz_ext_paper` of `CausalScaffold.SingularBTZMaximalPaper`), are in its scaffold, with no `sorry`.
* `C` and `D` are the natural causalities (`GX.EGeZeroBridge.IsNatural`): each manifold has one, and one only.
* Instance: `GX.EGeZeroBridge.exists_instance`, a globally hyperbolic `M` with massive points which is not BTZ-maximal.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace

namespace EGeZeroBridge

universe u v w z

local notation "𝐆" => Causal.Flat.isom 2
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] causalStr

section

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]

/-- `IsSpacetime` is lean-causal's `IsMassManifold`. -/
theorem isSpacetime_iff_isMassManifold {C : Causal.Causality M} : IsSpacetime C ↔ Causal.SingularComponents.IsMassManifold C := by
  rw [isSpacetime_iff]
  constructor
  · rintro ⟨h1, h2, h3, -, h5⟩
    have hc := Causal.SingularGeneral.massCovered_Ici.2 h3
    exact ⟨h1, h2, hc, (Causal.SingularGeneral.eq_atlasCausality_iff_isoChartsCover hc).2 h5⟩
  · exact fun h => ⟨h.t2, h.secondCountable, Causal.SingularGeneral.massCovered_Ici.1 h.covered, C.absolutelyMinimal, h.isoChartsCover⟩

/-- `IsBTZEmbedding` is lean-causal's `IsMassBTZEmbedding`. -/
theorem isBTZEmbedding_iff_isMassBTZEmbedding {C : Causal.Causality M} {D : Causal.Causality N} {φ : M → N} :
    IsBTZEmbedding C D φ ↔ Causal.SingularCBG.IsMassBTZEmbedding C D φ := by
  rw [isBTZEmbedding_iff]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩⟩

/-- `IsBTZMaximal` is lean-causal's `IsBTZMax`. -/
theorem isBTZMaximal_iff_isBTZMax {C : Causal.Causality M} : IsBTZMaximal.{u, w} C ↔ Causal.SingularComponents.IsBTZMax.{u, w} C := by
  refine forall₂_congr fun N _ => ?_
  rw [← forall_str_iff]
  simp only [isSpacetime_iff_isMassManifold, isBTZEmbedding_iff_isMassBTZEmbedding]

end

/-- **The maximal BTZ-extension** (`BTZ_1.tex:331`, `:1269`, `:1528`): a globally hyperbolic `𝔼_{≥0}`-manifold `M` has a globally hyperbolic
BTZ-extension `φ : M → N` which is maximal; any other maximal one is isomorphic to it over `M`, by a unique isomorphism. -/
theorem btz_ext_nonneg {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
    (h : IsSpacetime C) (hG : C.GloballyHyperbolic) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (φ : M → N),
      IsSpacetime D ∧ IsBTZEmbedding C D φ ∧ IsBTZMaximal.{u, z} D ∧
        ∀ (N' : Type v) [TopologicalSpace N'] [SingularGXStructure 𝐆 𝐗 N'] (D' : Causal.Causality N') (φ' : M → N'),
          IsSpacetime D' → IsBTZEmbedding C D' φ' → IsBTZMaximal.{v, u} D' →
            ∃! a : N' ≃ₜ N, IsAEMorphism 𝐆 𝐗 a ∧ IsAEMorphism 𝐆 𝐗 a.symm ∧ a ∘ φ' = φ := by
  obtain ⟨N, t, s, D, φ, h1, h2, h3, h4⟩ := Causal.SingularComponents.exists_btzMax.{u, v, z} (isSpacetime_iff_isMassManifold.1 h) hG
  letI : SingularGXStructure 𝐆 𝐗 N := (strEquiv 𝐆 𝐗 N).symm s
  refine ⟨N, t, inferInstance, D, φ, isSpacetime_iff_isMassManifold.2 h1, isBTZEmbedding_iff_isMassBTZEmbedding.2 h2,
    isBTZMaximal_iff_isBTZMax.2 h3, fun N' _ _ D' φ' g1 g2 g3 => ?_⟩
  simp only [isAEMorphism_iff_causal]
  exact h4 N' D' φ' (isSpacetime_iff_isMassManifold.1 g1) (isBTZEmbedding_iff_isMassBTZEmbedding.1 g2) (isBTZMaximal_iff_isBTZMax.1 g3)
end EGeZeroBridge

end GX
