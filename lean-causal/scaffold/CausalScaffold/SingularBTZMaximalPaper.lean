import Causal.Remarks.SingularComponents.Angles
import Causal.Remarks.SingularCauchyCausal
import Causal.Remarks.SingularLocallyClosed
import Causal.Remarks.SingularSmoothTime
import CausalScaffold.CauchyClosedOrder

/-!
# « Globally hyperbolic » read as « has a Cauchy surface », for the sentence of `BTZ_HAL_1.tex:1455`

Programme targets `T-loc-singular-btz-cauchy-maximal`, `T-loc-singular-btz-components` (layer 3). No label is marked. No `sorry`. In the scaffold because it rests on
`CausalScaffold.GerochClosedOnly` and `CausalScaffold.CauchyClosedOrder`, which wait on OQ-202.

> If a `E_A`-manifold has a Cauchy-surface, it is globally hyperbolic. (`BTZ_HAL_1.tex:869`)

* **`gh_iff`**: for a Hausdorff, second countable `E_{≥0}`-manifold, « causal, with compact diamonds » is « has a Cauchy surface ».
* `PaperGH`, `PaperCauchy`, `PaperBTZ`, `PaperCauchyMax`, `PaperBTZMax`: the words of the paper (l.742, 869, 937, 946, 1252, 1301), with
  « globally hyperbolic » in the sense of l.869 everywhere.
* **`cauchy_btz_cauchy_paper`**: the sentence of l.1455 in these words, for every set `A` of angles and every choice of the three extensions.
* **`exists_cauchy_btz_cauchy_paper`**: the three extensions exist, so there is no hypothesis on `M₂`.
* **`cauchy_ext_paper`**, **`btz_ext_paper`**: the maximal Cauchy-extension theorem (l.959) and the maximal BTZ-extension theorem (l.1297) in these words, existence and uniqueness.
* No spacetime is asked connected, nor any competitor: the paper does not write it.

## Hypothesis checklist

| `BTZ_HAL_1.tex` | here |
|---|---|
| `E_A`-manifold, Hausdorff, second countable (l.742) | ✓ `PaperGH`; the causality is that of `def:singular_spacetime` |
| globally hyperbolic: has a Cauchy surface (l.869) | ✓ no causal, nor strongly causal, hypothesis |
| Cauchy-embedding (l.937), Cauchy-maximal (l.946) | ✓ |
| BTZ-embedding (l.1252), BTZ-maximal (l.1301) | ⚠ reading: the complement is a set of BTZ points (`Causal.Remarks.SingularBTZMaximal.Extension`) |
| `M₂` the maximal BTZ-extension of `M₁` (l.1297) | ✓ exists: `btz_ext_paper` |

## SCOPE (disclosed)

* The competitors of a maximality are in one universe, any one.
* If `0 ∉ A` no `E_A`-manifold has a BTZ point: `PaperBTZMax` always holds, `M₂` is `M₁` up to isomorphism, and the sentence says nothing. The paper takes `0 ∈ A` (l.1250).
* If `A` is empty, `PaperGH` still allows the flat manifolds, which have no singular point; the paper's `E_A` charts would allow none. For `A` not empty the classes are the same: a regular point has a chart
  in the regular part of any model.
* « A Cauchy surface » is here a set met exactly once by every inextensible causal curve. The paper asks a `C⁰`-surface (l.864). It is the same: such a set gives a Cauchy surface that is a closed surface
  (`PaperGH.exists_surface`), and a Cauchy embedding sends every Cauchy surface onto one (`PaperCauchy.image`).
* « A union of BTZ lines » (l.1254) is read as « of BTZ points ». With whole lines only the theorem of l.1297 would be false: `Reg(E₀)` would have two BTZ-maximal BTZ-extensions, `E₀` and `E₀` without `{r = 0, τ ≤ 0}` (by hand).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal
open Set Topology Filter Function TopologicalSpace SingularRigid SingularGeneral SingularCBG SingularComponents Causality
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
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    PaperGH A D → PaperCauchy C D φ → Surjective φ

/-- BTZ-maximal among the `E_A`-manifolds (l.1301). -/
def PaperBTZMax (A : Set ℝ) {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] (_C : Causality M) : Prop :=
  ∀ (N : Type w) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N),
    PaperGH A D → PaperBTZ φ → Surjective φ

/-! ### The words of the paper and those of the library -/

section Words
variable {A : Set ℝ} {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] {D : Causality N} {φ : M → N}

theorem PaperGH.manifold (h : PaperGH A C) : IsMassManifold C := ⟨h.t2, h.sc, h.cov, h.eq⟩

theorem PaperGH.gh (h : PaperGH A C) : C.GloballyHyperbolic := by
  haveI := h.t2; haveI := h.sc
  obtain ⟨S, hS⟩ := h.cauchy
  exact gh_of_cauchy h.manifold.isoChartsCover hS

theorem paperGH_iff : PaperGH A C ↔ IsMassManifold C ∧ MassCovered M A ∧ C.GloballyHyperbolic := by
  refine ⟨fun h ↦ ⟨h.manifold, h.covA, h.gh⟩, fun ⟨h, hA, hG⟩ ↦ ?_⟩
  haveI := h.t2; haveI := h.secondCountable
  exact ⟨h.t2, h.secondCountable, hA, h.covered, h.causality_eq, (gh_iff h.isoChartsCover).1 hG⟩

theorem paperCauchy_iff (g : PaperGH A C) (g' : PaperGH A D) : PaperCauchy C D φ ↔ IsMassCauchyEmbedding C D φ :=
  ⟨fun h ↦ ⟨g.gh, g'.gh, h.1, h.2, h.3⟩, fun h ↦ ⟨h.3, h.4, h.5⟩⟩

theorem paperBTZ_iff (g : PaperGH A C) (g' : PaperGH A D) : PaperBTZ φ ↔ IsMassBTZEmbedding C D φ :=
  ⟨fun h ↦ ⟨g.gh, g'.gh, h.1, h.2, h.3⟩, fun h ↦ ⟨h.3, h.4, h.5⟩⟩

theorem paperCauchyMax_iff (g : PaperGH A C) : PaperCauchyMax.{u, w} A C ↔ IsCauchyMaxIn.{u, w} A C :=
  ⟨fun h N _ _ D φ hN hA hφ ↦ have g' := paperGH_iff.2 ⟨hN, hA, hφ.2⟩; h N D φ g' ((paperCauchy_iff g g').2 hφ),
    fun h N _ _ D φ g' hφ ↦ h N D φ g'.manifold g'.covA ((paperCauchy_iff g g').1 hφ)⟩

theorem paperBTZMax_iff (g : PaperGH A C) : PaperBTZMax.{u, w} A C ↔ IsBTZMaxIn.{u, w} A C :=
  ⟨fun h N _ _ D φ hN hA hφ ↦ have g' := paperGH_iff.2 ⟨hN, hA, hφ.2⟩; h N D φ g' ((paperBTZ_iff g g').2 hφ),
    fun h N _ _ D φ g' hφ ↦ h N D φ g'.manifold g'.covA ((paperBTZ_iff g g').1 hφ)⟩

/-- **The Cauchy surface can be taken a closed surface**, as l.864 asks, of class `C^∞` for the cylindrical structure. -/
theorem PaperGH.exists_surface (h : PaperGH A C) :
    ∃ S : Set M, C.IsCauchySurface S ∧ SingularSmoothTime.IsClosedSurface (SingularSmooth.smoothStructure (massCovered_Ici.1 h.cov) .refl) (⊤ : ℕ∞) S := by
  haveI := h.t2; haveI := h.sc
  letI := SingularSmooth.smoothStructure (massCovered_Ici.1 h.cov) .refl
  obtain ⟨T, h1, h2, -, -, h3, h4⟩ := SingularSmoothTime.exists_smooth_cauchyTimeFunction h.manifold.isoChartsCover h.gh
  refine ⟨T ⁻¹' {0}, h4 0, isClosed_singleton.preimage h3.1.continuous, fun x hx ↦ ?_⟩
  obtain ⟨b, hb, hxb, h5, -⟩ := SingularSmoothTime.exists_chart_fst_eq_time (massCovered_Ici.1 h.cov) T h1 h2 0 x
  exact ⟨b, hb, hxb, fun y hy ↦ by rw [h5 y hy]; simp⟩

/-- **A Cauchy embedding sends every Cauchy surface onto one**, those that are surfaces included. -/
theorem PaperCauchy.image (h : PaperGH A C) (h' : PaperGH A D) (e : PaperCauchy C D φ) {S : Set M} (hS : C.IsCauchySurface S) : D.IsCauchySurface (φ '' S) := by
  haveI := h.t2; haveI := h.sc; haveI := h'.t2; haveI := h'.sc
  exact (SingularRowsCauchy.cauchy_plongement_toutes_manifolds C.absolutelyMinimal h.manifold.isoChartsCover h.gh D.absolutelyMinimal h'.manifold.isoChartsCover h'.gh
    (isEMorphism_of_injective h.cov h'.cov h.eq h'.eq e.1 e.2) e.2).1 e.3 S hS
end Words

/-! ### The theorems -/

/-- **The maximal Cauchy-extension theorem of the paper** (`BTZ_HAL_1.tex:959`), « globally hyperbolic » being « has a Cauchy surface ». -/
theorem cauchy_ext_paper {A : Set ℝ} {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} (g : PaperGH A C) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) X) (B : Causality X) (ι : M → X),
      PaperGH A B ∧ PaperCauchy C B ι ∧ PaperCauchyMax.{u, w} A B ∧
        ∀ (N : Type v) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N), PaperGH A D → PaperCauchy C D φ →
          PaperCauchyMax.{v, u} A D → ∃! e : N ≃ₜ X, IsAEMorphism (Flat.isom 2) (Minkowski 2) e ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) e.symm ∧ e ∘ φ = ι := by
  obtain ⟨X, _, _, B, ι, h, hA, e, m, hu⟩ := exists_cauchyMax_in.{u, v, w} g.manifold g.covA g.gh
  have gX : PaperGH A B := paperGH_iff.2 ⟨h, hA, e.2⟩
  exact ⟨X, _, _, B, ι, gX, (paperCauchy_iff g gX).2 e, (paperCauchyMax_iff gX).2 m, fun N _ _ D φ g' hφ hm ↦
    hu N D φ g'.manifold g'.covA ((paperCauchy_iff g g').1 hφ) ((paperCauchyMax_iff g').1 hm)⟩

/-- **The maximal BTZ-extension theorem of the paper** (`BTZ_HAL_1.tex:1297`), « globally hyperbolic » being « has a Cauchy surface »: existence, and uniqueness up to one
isomorphism over `M`. -/
theorem btz_ext_paper {A : Set ℝ} {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M} (g : PaperGH A C) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) X) (B : Causality X) (ι : M → X),
      PaperGH A B ∧ PaperBTZ ι ∧ PaperBTZMax.{u, w} A B ∧
        ∀ (N : Type v) [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] (D : Causality N) (φ : M → N), PaperGH A D → PaperBTZ φ →
          PaperBTZMax.{v, u} A D → ∃! e : N ≃ₜ X, IsAEMorphism (Flat.isom 2) (Minkowski 2) e ∧ IsAEMorphism (Flat.isom 2) (Minkowski 2) e.symm ∧ e ∘ φ = ι := by
  obtain ⟨X, _, _, B, ι, h, hA, e, m, hu⟩ := exists_btzMax_in.{u, v, w} g.manifold g.covA g.gh
  have gX : PaperGH A B := paperGH_iff.2 ⟨h, hA, e.2⟩
  exact ⟨X, _, _, B, ι, gX, (paperBTZ_iff g gX).2 e, (paperBTZMax_iff gX).2 m, fun N _ _ D φ g' hφ hm ↦
    hu N D φ g'.manifold g'.covA ((paperBTZ_iff g g').1 hφ) ((paperBTZMax_iff g').1 hm)⟩

/-- **The sentence of `BTZ_HAL_1.tex:1455` in the words of the paper**, for every choice of the three extensions, « globally hyperbolic » being « has a Cauchy surface ». -/
theorem cauchy_btz_cauchy_paper {A : Set ℝ}
    {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀] {C₀ : Causality M₀}
    {M₁ : Type v₁} [TopologicalSpace M₁] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁] {C₁ : Causality M₁}
    {M₂ : Type v₂} [TopologicalSpace M₂] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂] {C₂ : Causality M₂}
    {M₃ : Type v₃} [TopologicalSpace M₃] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃] {C₃ : Causality M₃}
    (_g₀ : PaperGH A C₀) (g₁ : PaperGH A C₁) (g₂ : PaperGH A C₂) (g₃ : PaperGH A C₃)
    {φ₁ : M₀ → M₁} {φ₂ : M₁ → M₂} {φ₃ : M₂ → M₃}
    (_e₁ : PaperCauchy C₀ C₁ φ₁) (e₂ : PaperBTZ φ₂) (e₃ : PaperCauchy C₂ C₃ φ₃)
    (m₁ : PaperCauchyMax.{v₁, w} A C₁) (m₂ : PaperBTZMax.{v₂, w} A C₂) (m₃ : PaperCauchyMax.{v₃, w} A C₃) :
    PaperCauchyMax.{v₃, w} A C₃ ∧ PaperBTZMax.{v₃, w} A C₃ :=
  ⟨m₃, (paperBTZMax_iff g₃).2 (cauchy_btz_cauchy_manifold_in g₁.manifold g₁.covA g₂.manifold g₃.manifold ((paperCauchyMax_iff g₁).1 m₁)
    ((paperBTZ_iff g₁ g₂).1 e₂) ((paperBTZMax_iff g₂).1 m₂) ((paperCauchy_iff g₂ g₃).1 e₃))⟩

/-- **The sentence of `BTZ_HAL_1.tex:1455` in the words of the paper, with existence**: an `E_A`-manifold `M₀` with a Cauchy surface has a maximal Cauchy-extension `M₁`, which
has a maximal BTZ-extension `M₂`, which has a maximal Cauchy-extension `M₃`; and `M₃` is Cauchy-maximal and BTZ-maximal. -/
theorem exists_cauchy_btz_cauchy_paper {A : Set ℝ} {M₀ : Type u} [TopologicalSpace M₀] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M₀]
    {C₀ : Causality M₀} (g₀ : PaperGH A C₀) :
    ∃ (M₁ : Type u) (_ : TopologicalSpace M₁) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₁) (C₁ : Causality M₁) (φ₁ : M₀ → M₁)
      (M₂ : Type u) (_ : TopologicalSpace M₂) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₂) (C₂ : Causality M₂) (φ₂ : M₁ → M₂)
      (M₃ : Type u) (_ : TopologicalSpace M₃) (_ : SingularGXStructure (Flat.isom 2) (Minkowski 2) M₃) (C₃ : Causality M₃) (φ₃ : M₂ → M₃),
      (PaperGH A C₁ ∧ PaperCauchy C₀ C₁ φ₁ ∧ PaperCauchyMax.{u, w} A C₁) ∧ (PaperGH A C₂ ∧ PaperBTZ φ₂ ∧ PaperBTZMax.{u, w} A C₂) ∧
        (PaperGH A C₃ ∧ PaperCauchy C₂ C₃ φ₃) ∧ PaperCauchyMax.{u, w} A C₃ ∧ PaperBTZMax.{u, w} A C₃ := by
  obtain ⟨M₁, t₁, s₁, C₁, φ₁, g₁, e₁, m₁, -⟩ := cauchy_ext_paper.{u, u, w} g₀
  obtain ⟨M₂, t₂, s₂, C₂, φ₂, g₂, e₂, m₂, -⟩ := btz_ext_paper.{u, u, w} g₁
  obtain ⟨M₃, t₃, s₃, C₃, φ₃, g₃, e₃, m₃, -⟩ := cauchy_ext_paper.{u, u, w} g₂
  exact ⟨M₁, t₁, s₁, C₁, φ₁, M₂, t₂, s₂, C₂, φ₂, M₃, t₃, s₃, C₃, φ₃, ⟨g₁, e₁, m₁⟩, ⟨g₂, e₂, m₂⟩, ⟨g₃, e₃⟩,
    cauchy_btz_cauchy_paper g₀ g₁ g₂ g₃ e₁ e₂ e₃ m₁ m₂ m₃⟩

end SingularBTZMaximalPaper
end Causal
