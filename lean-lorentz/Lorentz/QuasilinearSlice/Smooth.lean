import Lorentz.WaveUniqueness.Linear
import Lorentz.QuasilinearSlice.Examples

/-!
# ERS, Theorem 4.64 and its corollaries, for smooth `g` and `F`: Proposition 4.63 is what is left

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:850`, `:858–928`, `:959–963`,
`:988–991`, `:1001–1022`, `:1055–1074`, `:1100`.

The theorems of `Developments` with `UniqueNear g F` proved: `Lorentz.Quasilinear.smoothUniqueNear` (`Lorentz.WaveUniqueness`), for `g` and
`F` smooth.

* `WaveData.ers_theorem_4_64_of_prop_4_63`, `ers_theorem_4_64_component_of_prop_4_63`, `ers_remark_4_67_`, `ers_corollary_4_68_`, `_4_69_`,
  `_4_71_`, `_4_73_of_prop_4_63`: **one hypothesis is added to the paper's, `hlocal`, which is Proposition 4.63 as printed** (`:836`) for the two
  developments at hand. In 4.73 `S` is moreover acausal where the paper prints achronal.
* `WaveData.ers_theorem_4_79_of_prop_4_63`, `ers_theorem_4_80_of_prop_4_63`: left `hex`, `hDm`, `hG`, `hlocal`.
  `WaveData.ers_theorem_4_82_of_prop_4_63`: left `hcau`, `honesided`, `hG`, `hlocal`, `hstep`; `hlocal` is here Prop 4.63 in ETT's notions and in the
  component of `U₁ ∩ U₂` that contains `S`, a consequence of it.
* `ers_theorem_4_75_eqOn_of_prop_4_63`: the agreement of given local developments. In spite of the name `hlocal` is here not Prop 4.63 but
  `Causal.Causality.LocalUniqueness` in a component `L`: every point of `S ∩ L` has a neighbourhood on which the solutions agree and of which `S` is a Cauchy
  surface, what the proof of Prop 4.63 gives (`:843`). `S` need not lie in `L`.
* Instances: `wave_eq_of_eqOn_band_of_finiteDimensional`, the wave equation in any dimension, no hypothesis left;
  `exU_eqOn_of_eqOn_band`, Theorem 4.64 for the metric `-dt² + (1 + u² + (∂₀u)²) |dx|²`, which depends on `u` and `du`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g`, `F` smooth | ✓ carried; `g` Lorentzian along the solutions only; `F(0, 0) = 0` not asked |
| Prop 4.63 (`:836`) | ⚠ named: `hlocal`, literally its conclusion for the two developments, `v` being `u₁`; another form in 4.75 and 4.82, see above |
| the other rows | as in `Developments` |

## SCOPE (disclosed)

* `hlocal` is a consequence of `smoothUniqueNear` and of the geometry near `S`; it is not proved here. It is Proposition 4.63,
  `WaveData.ers_prop_4_63_printed` in `Lorentz.QuasilinearLocal`; the theorems without it are in `Lorentz.QuasilinearUniqueness`.
* In `exU_eqOn_of_eqOn_band` the second development is any one, and `hlocal` is given by the hypothesis: the two agree on a thinner band.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

namespace WaveData

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **ERS Theorem 4.64, with Remark 4.67, first part**, from Prop 4.63 (`hlocal`). -/
theorem ers_theorem_4_64_of_prop_4_63 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) ∧
      IsGreatest {O | O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O} (U₁ ⊓ U₂) :=
  ers_theorem_4_64_printed hg (smoothUniqueNear V g F hg hF) h₁ h₂ hconn hlocal

/-- **The MCGHD is the component of `U₁ ∩ U₂` that contains `S`** (`:850`), from Prop 4.63. -/
theorem ers_theorem_4_64_component_of_prop_4_63 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) {s₀ : V} (hs₀ : s₀ ∈ D.surface)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    IsGreatest {O | O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O} (Causal.componentOpens (U₁ ⊓ U₂) s₀) :=
  ers_theorem_4_64_component_printed hg (smoothUniqueNear V g F hg hF) h₁ h₂ hs₀ hlocal

/-- **ERS Remark 4.67, second part**, from Prop 4.63. -/
theorem ers_remark_4_67_of_prop_4_63 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) {k₁ : IsHyperbolicOn g u₁ U₁}
    {k₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric k₁)) (σ₂ : TimeOrientation (metric k₂))
    (hσ : σ₁.SameFutureOn σ₂ D.surface) (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ D.surface → x ∈ σ₂.ambientCausality.Jplus U₂ D.surface) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ D.surface → x ∈ σ₂.ambientCausality.Jminus U₂ D.surface) :=
  ers_remark_4_67_printed hg (smoothUniqueNear V g F hg hF) h₁ h₂ σ₁ σ₂ hσ hconn hlocal

/-- **ERS Corollary 4.68**, from Prop 4.63. -/
theorem ers_corollary_4_68_of_prop_4_63 (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) :
    ¬ IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) :=
  ers_corollary_4_68_printed hg (smoothUniqueNear V g F hg hF) h₁ h₂ hlocal hx

/-- **ERS Corollary 4.69**, from Prop 4.63. -/
theorem ers_corollary_4_69_of_prop_4_63 (h₁ : D.IsGHD F ⊤ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hlocal : ∃ O ≤ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) : EqOn u₁ u₂ U₂ :=
  ers_corollary_4_69_printed hg (smoothUniqueNear V g F hg hF) h₂ h₁ hlocal

/-- **ERS Corollary 4.71**, from Prop 4.63. -/
theorem ers_corollary_4_71_of_prop_4_63 [Nonempty Sig] (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂) {T : V → V}
    (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ D.surface).Subsingleton)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) :=
  ers_corollary_4_71_printed hg (smoothUniqueNear V g F hg hF) h₁ h₂ hT hgT honce hlocal

/-- **ERS Theorem 4.82**, `ers_theorem_4_82_of_uniqueNear` for `F` smooth. -/
theorem ers_theorem_4_82_of_prop_4_63 {cau : (V → ℝ) → Causal.Causality V}
    (hcau : ∀ U u, D.Solves F U u → IsCausalityOf g (cau u) u U)
    {s₀ : V} (hs₀ : s₀ ∈ D.surface) (hmax : Causal.IsMaximalDevelopment (D.Solves F) cau D.surface U₁ u₁)
    (honesided : Causal.Causality.OneSidedBoundary U₁ (closure D.surface))
    (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) cau D.surface U u → (cau u).GloballyHyperbolicOn U)
    (hlocal : ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ →
      ∃ O, (cau u₁).IsCommonDevelopment D.surface U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ →
      (cau u₂).SliceRestart U₂ D.surface (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀) U₂
        (Causal.GluedRestartAt cau D.surface U₁ U₂ u₁ u₂ (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀))) :
    ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ → U₂ ≤ U₁ ∧ EqOn u₁ u₂ U₂ :=
  ers_theorem_4_82_of_uniqueNear hg (smoothUniqueNear V g F hg hF) hcau hs₀ hmax honesided hG hlocal hstep

end General

section Subluminal

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2))
  (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
include hsub hg hF hmacausal

/-- **ERS Corollary 4.73**, `S` acausal for Minkowski, from Prop 4.63. -/
theorem ers_corollary_4_73_of_prop_4_63 {u₁ u₂ : ℝ × X → ℝ} {U₁ U₂ : Opens (ℝ × X)} (h₁ : D.IsMGHD F U₁ u₁)
    (h₂ : D.IsGHD F U₂ u₂) (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × X)) :=
  ers_corollary_4_73_printed hsub hg (smoothUniqueNear _ g F hg hF) hmacausal h₁ h₂ hlocal

variable (hex : ∃ U u, D.IsGHD F U u)
  (hDm : ∀ U u, D.IsGHD F U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface)
  (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O)
include hex hDm hG hlocal

/-- **ERS Theorem 4.79**, from Prop 4.63, `hex`, `hDm` and `hG`. -/
theorem ers_theorem_4_79_of_prop_4_63 : ∃ U u, D.IsMUGHD F U u :=
  ers_theorem_4_79_printed_of_uniqueNear hsub hg (smoothUniqueNear _ g F hg hF) hmacausal hex hDm hG hlocal

/-- **ERS Theorem 4.80**, from Prop 4.63, `hex`, `hDm` and `hG`. -/
theorem ers_theorem_4_80_of_prop_4_63 : ∃ U u, D.IsMaximalMGHD F U u :=
  ers_theorem_4_80_printed_of_uniqueNear hsub hg (smoothUniqueNear _ g F hg hF) hmacausal hex hDm hG hlocal

end Subluminal

end WaveData

/-- **ERS Theorem 4.75, the agreement of the local developments**, for `F` smooth: left `hmeet`, `hσ` and `hlocal`. -/
theorem ers_theorem_4_75_eqOn_of_prop_4_63 {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {S : Set V} {ι : Type*} {D : ι → Opens V}
    {w : ι → V → ℝ} {h : ∀ i, IsHyperbolicOn g (w i) (D i)} (σ : ∀ i, TimeOrientation (metric (h i)))
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
    (hw : ∀ i, IsSolution g F (D i) (w i)) (hG : ∀ i, (σ i).causality.GloballyHyperbolic)
    (hS : ∀ i, (σ i).causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hσ : ∀ i j, (σ i).SameFutureOn (σ j) S)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (S ∩ Causal.componentOpens (D i ⊓ D j) x).Nonempty)
    (hlocal : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (σ i).ambientCausality.LocalUniqueness
      (S ∩ Causal.componentOpens (D i ⊓ D j) x) (Causal.componentOpens (D i ⊓ D j) x)
      (fun O : Opens V ↦ EqOn (w i) (w j) O)) (i j : ι) :
    EqOn (w i) (w j) (D i ⊓ D j : Opens V) ∧ (σ i).ambientCausality.IsCauchySurfaceOn (D i ⊓ D j) S :=
  ers_theorem_4_75_eqOn_of_uniqueNear σ (smoothUniqueNear V g F hg hF) hg hw hG hS hσ hmeet hlocal i j

/-! ### Instances -/

section Instances

variable (X : Type u) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- **The wave equation in any dimension, no hypothesis left**: two solutions on `ℝ × X` equal for `a < t < b`, `a < 0 < b`, are equal. -/
theorem wave_eq_of_eqOn_band_of_finiteDimensional {u₁ u₂ : ℝ × X → ℝ} (h₁ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₁)
    (h₂ : IsSolution (waveG X) (fun _ _ ↦ 0) ⊤ u₂) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (he : EqOn u₁ u₂ (band X a b)) :
    u₁ = u₂ :=
  wave_eq_of_eqOn_band X (smoothUniqueNear _ _ _ (contDiff_waveG X ∞) contDiff_const) h₁ h₂ ha hb he

/-- **Theorem 4.64 for a metric that depends on `u` and `du`**, `g(u, du) = -dt² + (1 + u² + (∂₀u)²) |dx|²`, `F = 0`: a GHD `(U₂, u₂)` of the
data of `u = t` that agrees with `t` on some band around `{t = 0}` agrees with it on `{a < t < b} ∩ U₂`, if this is connected. -/
theorem exU_eqOn_of_eqOn_band {a b a' b' : ℝ} (ha : a < 0) (hb : 0 < b) (ha' : a' < 0) (hb' : 0 < b') {U₂ : Opens (ℝ × X)}
    {u₂ : ℝ × X → ℝ} (h₂ : (exData X).IsGHD (fun _ _ ↦ 0) U₂ u₂) (hle : band X a' b' ≤ band X a b ⊓ U₂)
    (he : EqOn (exU X) u₂ (band X a' b')) (hconn : IsPreconnected ((band X a b ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X))) :
    EqOn (exU X) u₂ (band X a b ⊓ U₂ : Opens (ℝ × X)) :=
  haveI : PreconnectedSpace X := inferInstance
  (WaveData.ers_theorem_4_64_of_prop_4_63 (contDiff_exG X ∞) contDiff_const (exData_isGHD X ha hb) h₂ hconn
    ⟨band X a' b', hle, exData_isGHD X ha' hb', he⟩).1

end Instances

end Quasilinear

end Lorentz
