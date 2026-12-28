import Causal.Remarks.SingularBTZMaximal
import Causal.Remarks.SingularCauchyCausal
import Causal.Remarks.SingularLocallyClosed
import CausalScaffold.CauchyClosedOrder

/-!
# « Globally hyperbolic » read as « has a Cauchy surface », for the sentence of `BTZ_HAL_1.tex:1455`

Programme target `T-loc-singular-btz-cauchy-maximal` (layer 3). No label is marked. No `sorry`. In the scaffold because it rests on
`CausalScaffold.GerochClosedOnly` and `CausalScaffold.CauchyClosedOrder`, which wait on OQ-202.

> If a `E_A`-manifold has a Cauchy-surface, it is globally hyperbolic. (`BTZ_HAL_1.tex:869`)

* **`gh_iff`**: for a Hausdorff, second countable `E_{≥0}`-manifold, « causal, with compact diamonds » is « has a Cauchy surface ».
* `PaperGH`, `PaperCauchy`, `PaperBTZ`, `PaperCauchyMax`, `PaperBTZMax`: the words of the paper (l.742, 869, 937, 946, 1252, 1301), with
  « globally hyperbolic » in the sense of l.869 everywhere.
* **`cauchy_btz_cauchy_paper`**: the sentence of l.1455 in these words, for every set `A` of angles.

## Hypothesis checklist

| `BTZ_HAL_1.tex` | here |
|---|---|
| `E_A`-manifold, Hausdorff, second countable (l.742) | ✓ `PaperGH`; the causality is that of `def:singular_spacetime` |
| globally hyperbolic: has a Cauchy surface (l.869) | ✓ no causal, nor strongly causal, hypothesis |
| Cauchy-embedding (l.937), Cauchy-maximal (l.946) | ✓; the competitors connected |
| BTZ-embedding (l.1252), BTZ-maximal (l.1301) | ⚠ reading: the complement is a set of BTZ points (`Causal.Remarks.SingularBTZMaximal.Extension`) |
| `M₂` the maximal BTZ-extension of `M₁` (l.1297) | ✓ given; its existence is not claimed |

## SCOPE (disclosed)

* `M₀`, `M₁`, `M₃` are asked connected; `M₂` is then connected.
* All competitors are in one universe `w`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal
open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG Causality
namespace SingularBTZMaximalPaper
universe u v v₁ v₂ v₃ w

/-- A Cauchy surface makes an `E_{≥0}`-manifold causal, with compact diamonds. -/
theorem gh_of_cauchy {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
    [T2Space M] [SecondCountableTopology M] (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    {S : Set M} (hS : C.IsCauchySurface S) : C.GloballyHyperbolic := by
  have h := SFAManifolds.singularFlatAxioms C.absolutelyMinimal hC
  haveI := h.metrizable
  haveI := h.locallyCompact
  have hL : C.LocalLimitsLe := localLimitsLe_of_forall_exists_closedOn fun p =>
    let ⟨U, hp, _, hU⟩ := SingularLocallyClosed.exists_opens_closure_le hC p Filter.univ_mem
    ⟨U, hp, hU⟩
  exact hS.globallyHyperbolic_of_localLimitsLe h.tarentin h.causallyArcConnected (SingularCauchyCausal.isCausal_of_isCauchySurface hC hS) hL

/-- **The two definitions of « globally hyperbolic » agree** for singular flat spacetimes. -/
theorem gh_iff {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
    [T2Space M] [SecondCountableTopology M] (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    C.GloballyHyperbolic ↔ ∃ S : Set M, C.IsCauchySurface S :=
  ⟨SingularRowsGeroch.geroch_sing_i_imp_iii C.absolutelyMinimal hC, fun ⟨_, h⟩ ↦ gh_of_cauchy hC h⟩

/-- A globally hyperbolic `E_A`-manifold in the words of the paper: l.742 and l.869. -/
structure PaperGH (A : Set ℝ) {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (C : Causality M) : Prop where
  t2 : T2Space M
  sc : SecondCountableTopology M
  covA : MassCovered M A
  cov : MassCovered M (Ici 0)
  eq : C = atlasCausality cov
  cauchy : ∃ S : Set M, C.IsCauchySurface S

/-- A Cauchy embedding (l.937): injective, some Cauchy surface sent onto one. -/
structure PaperCauchy {M : Type u} {N : Type v} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (C : Causality M) (D : Causality N) (φ : M → N) : Prop where
  mor : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ
  inj : Injective φ
  cauchy : ∃ S : Set M, C.IsCauchySurface S ∧ D.IsCauchySurface (φ '' S)

/-- A BTZ-embedding (l.1252): injective, the complement of the image made of BTZ points. -/
structure PaperBTZ {M : Type u} {N : Type v} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] [TopologicalSpace N]
    [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (φ : M → N) : Prop where
  mor : IsAEMorphism (Flat.isom 2) (Minkowski 2) φ
  inj : Injective φ
  compl : (range φ)ᶜ ⊆ SFALocal.sing N 0

/-- Cauchy-maximal among the `E_A`-manifolds (l.946). -/
def PaperCauchyMax (A : Set ℝ) {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [ConnectedSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    PaperGH A D → PaperCauchy C D φ → Surjective φ

/-- BTZ-maximal among the `E_A`-manifolds (l.1301). -/
def PaperBTZMax (A : Set ℝ) {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (_C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    PaperGH A D → PaperBTZ φ → Surjective φ

section
variable {A : Set ℝ} {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}

theorem PaperGH.gh (h : PaperGH A C) : C.GloballyHyperbolic := by
  haveI := h.t2; haveI := h.sc
  obtain ⟨S, hS⟩ := h.cauchy
  exact gh_of_cauchy ((eq_atlasCausality_iff_isoChartsCover h.cov).1 h.eq) hS

theorem PaperGH.space [hc : ConnectedSpace M] (h : PaperGH A C) : IsMassSpacetime (Ici 0) C := ⟨hc, h.t2, h.sc, h.cov, h.eq⟩

theorem cauchyMax_in (hM : PaperGH A C) [ConnectedSpace M] (h : PaperCauchyMax.{u, w} A C) : IsCauchyMaximalIn.{u, w} A C := fun F hF ↦
  h F.carrier F.causality F.emb ⟨F.t2, F.secondCountable hM.space, hF, F.covered, F.causality_eq,
    let ⟨_, _, h⟩ := F.isCauchy.5; ⟨_, h⟩⟩ ⟨F.isCauchy.3, F.isCauchy.4, F.isCauchy.5⟩

theorem btzMax_in (h : PaperBTZMax.{u, w} A C) : IsBTZMaximalIn.{u, w} A C := fun F hF ↦
  h F.carrier F.causality F.emb ⟨F.t2, F.sc, hF, F.covered, F.causality_eq,
    SingularRowsGeroch.geroch_sing_i_imp_iii F.causality.absolutelyMinimal F.isoChartsCover F.isBTZ.2⟩ ⟨F.isBTZ.3, F.isBTZ.4, F.isBTZ.5⟩
end

/-- The sentence of `BTZ_HAL_1.tex:1455` in the words of the paper, `M₂` given, « globally hyperbolic » being « has a Cauchy surface » throughout. -/
theorem cauchy_btz_cauchy_paper {A : Set ℝ}
    {M₀ : Type u} [TopologicalSpace M₀] [ConnectedSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}
    {M₁ : Type v₁} [TopologicalSpace M₁] [ConnectedSpace M₁] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁] {C₁ : Causality M₁}
    {M₂ : Type v₂} [TopologicalSpace M₂] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂] {C₂ : Causality M₂}
    {M₃ : Type v₃} [TopologicalSpace M₃] [ConnectedSpace M₃] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃] {C₃ : Causality M₃}
    (g₀ : PaperGH A C₀) (g₁ : PaperGH A C₁) (g₂ : PaperGH A C₂) (g₃ : PaperGH A C₃)
    {φ₁ : M₀ → M₁} {φ₂ : M₁ → M₂} {φ₃ : M₂ → M₃}
    (e₁ : PaperCauchy C₀ C₁ φ₁) (e₂ : PaperBTZ φ₂) (e₃ : PaperCauchy C₂ C₃ φ₃)
    (m₁ : PaperCauchyMax.{v₁, w} A C₁) (m₂ : PaperBTZMax.{v₂, w} A C₂) (m₃ : PaperCauchyMax.{v₃, w} A C₃) :
    PaperCauchyMax.{v₃, w} A C₃ ∧ PaperBTZMax.{v₃, w} A C₃ := by
  refine ⟨m₃, fun N _ _ D φ hN hφ ↦ ?_⟩
  haveI := g₁.t2; haveI := g₂.t2; haveI := g₂.sc; haveI := g₃.t2; haveI := hN.t2; haveI := hN.sc
  let E₁ : CauchyExtension C₀ := { carrier := M₁, covered := g₁.cov, causality := C₁, causality_eq := g₁.eq, emb := φ₁
                                   isCauchy := ⟨g₀.gh, g₁.gh, e₁.1, e₁.2, e₁.3⟩ }
  let E₂ : BTZExtension E₁.causality := { carrier := M₂, covered := g₂.cov, causality := C₂, causality_eq := g₂.eq, emb := φ₂
                                          isBTZ := ⟨g₁.gh, g₂.gh, e₂.1, e₂.2, e₂.3⟩ }
  haveI : ConnectedSpace M₂ := E₂.connected g₁.space
  let E₃ : CauchyExtension E₂.causality := { carrier := M₃, covered := g₃.cov, causality := C₃, causality_eq := g₃.eq, emb := φ₃
                                             isCauchy := ⟨g₂.gh, g₃.gh, e₃.1, e₃.2, e₃.3⟩ }
  have hA : IsMassSpacetime A C₀ := isMassSpacetime_iff_sing.2 ⟨g₀.space, (massCovered_iff.1 g₀.covA).2⟩
  let F : BTZExtension E₃.causality := { carrier := N, covered := hN.cov, causality := D, causality_eq := hN.eq, emb := φ
                                         isBTZ := ⟨g₃.gh, hN.gh, hφ.1, hφ.2, hφ.3⟩ }
  exact (cauchy_btz_cauchy_in hA E₁ (cauchyMax_in g₁ m₁) E₂ (btzMax_in m₂) E₃ (cauchyMax_in g₃ m₃)).2 F hN.covA

end SingularBTZMaximalPaper
end Causal
