import Causal.Ers464WithoutArc
import Causal.Ers482Solution
import Lorentz.TimelikeLines.Lemma470
import Lorentz.AmbientReading.Metric

/-!
# The ERS uniqueness theorems for `g(u, du)`: what the ambient reading discharges

Consumer test of target T-loc-quasilinear-reading (`programme/roadmap.toml`). **No label is marked**: every theorem
keeps the edge hypotheses. Source: Eperon–Reall–Sbierski 1802.03020 (`papers/ers-predictability`), § 4.

The second countable theorems of lean-causal (`Causal.Ers464SecondCountable`, `Causal.Ers464WithoutArc`,
`Causal.Ers475CauchyForm`, `Causal.ErsSecondCountable`, `Causal.Ers482Solution`) are applied to the causality of
`g(u, du)` read in `V`, finite-dimensional, for `g` of class C¹ and `uᵢ` of class C² on `Uᵢ`. A development is given as the paper gives it: the
spacetime `(U, g(u, du))` globally hyperbolic with Cauchy surface `S`.

* **Discharged**: `GloballyHyperbolicOn`, `TarentinOn`, `CompactSlabs`, `IsCauchySurfaceOn`,
  `CausallyArcConnectedOn`, `closure S ∩ U ⊆ S`,
  hence `IsAcausalOn`, `SplitBy`, `InextensibleThrough`; in 4.71 and 4.73 the connectedness of `U₁ ∩ U₂`, by
  `ers_lemma_4_70`, `ers_lemma_4_72` of the package; in 4.79, 4.80 `CurveNestedOn` and `IsCausal` of Minkowski.
* **Kept**: `hlocal` (local uniqueness, Prop 4.63; proved for solutions in
  `Lorentz.QuasilinearLocal`), `hstay` (`FrontierStaysIn`; proved in `Lorentz.QuasilinearFrontier.Ers`, whose
  theorems `…_of_restart` do not ask it), `hstep` (`SliceRestart`; proved for
  solutions in `Lorentz.QuasilinearSlice`), in 4.75 inside
  `RestartsIn`; in 4.67's second part `FollowsSolution`; in 4.79 and 4.80 also `hcau`, `hfollow`, `hinext`, `hloc`,
  `hglue`, `hG`, `hex` (Theorem 4.75) and `hDm` (the domain of dependence of `S` in `U` for Minkowski); in 4.82 `hcau`, `hloc`, `hglue`, `hres`, `hG` and the
  restart `GluedRestartAt`. The other hypotheses are the paper's, but for the classes of `g` and `u`, « Cauchy surface »
  in ETT's sense, and `S` acausal for Minkowski in 4.73, where the paper prints achronal (OQ-41 (c), DEC-161).

1. `ers_theorem_4_64`: 4.64 with the first part of Remark 4.67, and `U₁ ∩ U₂` globally hyperbolic.
   `ers_remark_4_67_orientation`, `ers_corollary_4_68`, `ers_corollary_4_69`, `ers_corollary_4_71`,
   `ers_corollary_4_73`, `ers_theorem_4_75_eqOn`.
2. `IsCausalityOf g D u U`: the causality `D` of `V` is on `U` that of `g(u, du)`. It is what the theorems quantified
   over all solutions, with `cau : (V → ℝ) → Causality V`, need to know of `cau`; `IsCausalityOf.isCauchyLocalDevelopment`.
   `ers_theorem_4_79`, `ers_theorem_4_80`, `ers_theorem_4_82`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued; `u` a smooth solution | ⚠ weakened: `g` C¹; `u` C² and `g(u, du)` Lorentzian on `U`; the equation only through the edge hypotheses and `sol` |
| `u₁` a GHD with Cauchy hypersurface `S` | ⚠ strengthened: `S` is a Cauchy surface in ETT's sense (DEC-14, DEC-162), all inextensible causal curves |
| `u₂` a GHD | ⚠ weakened: `S` a Cauchy surface of `(U₂, g(u₂, du₂))` in 4.69, 4.71, 4.73; in 4.64, 4.67, 4.68 nothing is asked of `u₂` but the edge hypotheses, where the paper's proof uses it |
| `U₁ ∩ U₂` connected (4.64, 4.67); `S` connected, `S ⊆ Uᵢ` | ✓ carried where used; ⚠ weakened: preconnected, and `S` is not used in 4.64, 4.67, 4.68 |
| local uniqueness, Steps 2–5 | ⚠ named: `hlocal`, `hstay`, `hstep` |

## SCOPE (disclosed)

* 4.79, 4.80, 4.82 ask of `cau` what a causality of `V` is outside the domain of `u` too (`CausalityFollows`,
  `GluedRestartAt`): kept as hypotheses. No `cau` is constructed here.
* Lean-causal's `IsDevelopment` does not contain global hyperbolicity, a part of the paper's GHD (DEC-162): 4.79, 4.80,
  4.82 keep it as the hypothesis `hG`. So the conclusion of 4.79 does not say that the MUGHD is globally hyperbolic; in
  4.80 it follows from `hG`.
* `g` has covariant components and is C¹ for all values of `(u, du)`, as at `ghd_02_19.tex:812` (`g` Lorentz metric
  valued). An equation that is Lorentzian for some values only (`:100`, and the footnote at `:812`) is covered only if
  its `g_{μν}` extends to a C¹ function of all values.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u

/-! ## 1. Two developments -/

section Two

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V} {S : Set V}
  {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
  (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 2 u₁ U₁)
  (hG : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
include hg hu₁ hG hS₁

/-- **ERS Theorem 4.64 and Remark 4.67 for `g(u, du)`**, the edge hypotheses kept: `u₁ = u₂` on a connected
`U₁ ∩ U₂`, which is the greatest common development, globally hyperbolic and causally convex in `U₁`. -/
theorem ers_theorem_4_64 (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) ∧
      IsGreatest {O | σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O}
        (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.CausallyConvexIn ((U₁ ⊓ U₂ : Opens V) : Set V) U₁ := by
  haveI := FiniteDimensional.proper ℝ V
  have hD := ((ambient_facts_of_contDiffOn σ₁ hg hu₁).2.2 S).2 ⟨hG, hS₁⟩
  have key := Causal.Causality.ers_remark_4_67_of_isCauchySurfaceOn_secondCountable_noArc
    (Causal.agreementGlues_eqOn u₁ u₂) hD.gh hD.tarentin hD.cauchy hD.slabs hconn hlocal hstay hstep
  exact ⟨key.1.agree, key, key.1.globallyHyperbolicOn_secondCountable hD.gh hD.cauchy
    (σ₁.ambientCausality_causallyArcConnectedOn U₁)⟩

/-- **ERS Remark 4.67, second part**: the time orientations agree with respect to `S` on `U₁ ∩ U₂`. `D` is any
causality of `V`, the one of `g(u₂, du₂)` in the paper. -/
theorem ers_remark_4_67_orientation {D : Causal.Causality V}
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
    (hfollow : Causal.Causality.FollowsSolution σ₁.ambientCausality D (fun O : Opens V ↦ EqOn u₁ u₂ O)
      (U₁ ⊓ U₂)) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ S → x ∈ D.Jplus U₂ S) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ S → x ∈ D.Jminus U₂ S) := by
  haveI := FiniteDimensional.proper ℝ V
  have hD := ((ambient_facts_of_contDiffOn σ₁ hg hu₁).2.2 S).2 ⟨hG, hS₁⟩
  exact fun x hx ↦ ⟨Causal.Causality.ers_remark_4_67_future_of_isCauchySurfaceOn_secondCountable
      (Causal.agreementGlues_eqOn u₁ u₂) hD.gh hD.tarentin hD.cauchy
      (σ₁.ambientCausality_causallyArcConnectedOn U₁) hD.slabs hconn hlocal hstay hstep hfollow x hx,
    Causal.Causality.ers_remark_4_67_past_of_isCauchySurfaceOn_secondCountable
      (Causal.agreementGlues_eqOn u₁ u₂) hD.gh hD.tarentin hD.cauchy
      (σ₁.ambientCausality_causallyArcConnectedOn U₁) hD.slabs hconn hlocal hstay hstep hfollow x hx⟩

/-- **ERS Corollary 4.68**: developments that disagree somewhere on `U₁ ∩ U₂` have a disconnected overlap. -/
theorem ers_corollary_4_68
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
    (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) : ¬ IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) := fun hconn ↦ by
  obtain ⟨x, hx, hne⟩ := hx
  exact hne ((ers_theorem_4_64 σ₁ hg hu₁ hG hS₁ hconn hlocal hstay hstep).1 hx)

/-- **ERS Corollary 4.71 for `g(u, du)`** ((4.62), superluminal included): `T` a C¹ field timelike for all values of
`g`, whose maximal integral curves meet the connected `S` at most once. The connectedness of `U₁ ∩ U₂` is
`ers_lemma_4_70`. -/
theorem ers_corollary_4_71 {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂)) {T : V → V}
    (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T) (hS : IsConnected S) (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂)
    (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) := by
  haveI := FiniteDimensional.proper ℝ V
  exact (ers_theorem_4_64 σ₁ hg hu₁ hG hS₁ (ers_lemma_4_70 σ₁ σ₂ hT hgT hS hSU₁ hSU₂
    (σ₁.ambientCausality_isCauchySurfaceOn_iff.2 hS₁) (σ₂.ambientCausality_isCauchySurfaceOn_iff.2 hS₂)
    honce).isPreconnected hlocal hstay hstep).1

end Two

/-- **ERS Corollary 4.69 for `g(u, du)`**: `u₁` a globally hyperbolic development defined on all of `V`; `u₂` agrees
with it on `U₂`. Of `u₂` one uses that `S` is a Cauchy surface of `(U₂, g(u₂, du₂))`. -/
theorem ers_corollary_4_69 {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₂ : Opens V} {S : Set V}
    {h₁ : IsHyperbolicOn g u₁ ⊤} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂))
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiff ℝ 2 u₁)
    (hG : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hS : IsPreconnected S) (hSU₂ : S ⊆ U₂)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn ⊤ S O U₂)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart ⊤ S O U₂ (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ U₂ := by
  haveI := FiniteDimensional.proper ℝ V
  have hconn := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable hS hSU₂
    (σ₂.ambientCausality_isCauchySurfaceOn_iff.2 hS₂)
  have e : (⊤ ⊓ U₂ : Opens V) = U₂ := top_inf_eq _
  have := (ers_theorem_4_64 (U₂ := U₂) σ₁ hg hu₁.contDiffOn hG hS₁ (by rwa [e]) hlocal (by rwa [e])
    (by rwa [e])).1
  rwa [e] at this

/-- **ERS Theorem 4.75, the agreement of the local developments, for `g(u, du)`**: developments `(Dᵢ, uᵢ)`, each
globally hyperbolic with Cauchy surface `S ∩ Dᵢ`. The local uniqueness and the edge hypotheses in the components of
the overlaps are kept (`RestartsIn`). -/
theorem ers_theorem_4_75_eqOn {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {S : Set V} {ι : Type*} {D : ι → Opens V} {w : ι → V → ℝ}
    {h : ∀ i, IsHyperbolicOn g (w i) (D i)} (σ : ∀ i, TimeOrientation (metric (h i)))
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hw : ∀ i, ContDiffOn ℝ 2 (w i) (D i))
    (hG : ∀ i, (σ i).causality.GloballyHyperbolic)
    (hS : ∀ i, (σ i).causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hcomp : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (σ i).ambientCausality.RestartsIn (D i)
      (Causal.componentOpens (D i ⊓ D j) x) S (fun O : Opens V ↦ EqOn (w i) (w j) O)) (i j : ι) :
    EqOn (w i) (w j) (D i ⊓ D j : Opens V) ∧ (σ i).ambientCausality.IsCauchySurfaceOn (D i ⊓ D j) S := by
  haveI := FiniteDimensional.proper ℝ V
  exact Causal.Causality.ers_theorem_4_75_eqOn_secondCountable (fun i ↦ (σ i).ambientCausality) D w
    (fun i ↦ ((ambient_facts_of_contDiffOn (σ i) hg (hw i)).2.2 S).2 ⟨hG i, hS i⟩) hcomp i j

section Subluminal

set_option maxSynthPendingDepth 3

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {S : Set (ℝ × F)}

/-- **ERS Corollary 4.73 for a subluminal `g(u, du)`**: `S` a connected Cauchy surface of `U₁` for Minkowski too,
acausal for it. The connectedness of `U₁ ∩ U₂` is `ers_lemma_4_72`. -/
theorem ers_corollary_4_73 {u₁ u₂ : ℝ × F → ℝ} {U₁ U₂ : Opens (ℝ × F)}
    {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂)) (hs₂ : IsSubluminalOn g u₂ U₂)
    (hg : ContDiff ℝ 1 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 2 u₁ U₁)
    (hG : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hS : IsPreconnected S) (hSU₁ : S ⊆ U₁)
    (hSU₂ : S ⊆ U₂) (hacausal : (minkowskiTime F).causality.IsAcausal S)
    (hmU₁ : (minkowskiTime F).causality.IsCauchySurfaceOn U₁ S)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens _) : Set (ℝ × F)))
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens _) : Set (ℝ × F)) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × F)) := by
  haveI := FiniteDimensional.proper ℝ F
  exact (ers_theorem_4_64 σ₁ hg hu₁ hG hS₁ (ers_lemma_4_72 hs₂ σ₂ hS hSU₁ hSU₂ hacausal hmU₁
    (σ₂.ambientCausality_isCauchySurfaceOn_iff.2 hS₂)) hlocal hstay hstep).1

end Subluminal

/-! ## 2. All the solutions at once -/

section Family

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **`D` is on `U` the causality of `g(u, du)`**, for some time orientation: `g(u, du)` is a continuous Lorentzian
metric on `U`, and the spacetime `U` with the relations of `D` is that of the metric. By
`Causal.LocalCausality.restrict_toSubtype_eq_iff_extend`: `D` has the relations of `σ.ambientCausality` on the open
subsets of `U`. -/
def IsCausalityOf (g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ) (D : Causal.Causality V) (u : V → ℝ)
    (U : Opens V) : Prop :=
  ∃ (h : IsHyperbolicOn g u U) (σ : TimeOrientation (metric h)), (D.restrict U).toSubtype = σ.causality

variable {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {D : Causal.Causality V} {u : V → ℝ} {U : Opens V}
  {S : Set V}

theorem isCausalityOf_ambientCausality {h : IsHyperbolicOn g u U} (σ : TimeOrientation (metric h)) :
    IsCausalityOf g σ.ambientCausality u U :=
  ⟨h, σ, σ.ambientCausality_restrict_toSubtype⟩

theorem IsCausalityOf.causallyArcConnectedOn (hD : IsCausalityOf g D u U) : D.CausallyArcConnectedOn U := by
  obtain ⟨h, σ, e⟩ := hD
  rw [Causal.Causality.causallyArcConnectedOn_iff_toSubtype, e]
  exact σ.causality_causallyArcConnected

theorem IsCausalityOf.tarentinOn (hD : IsCausalityOf g D u U) : D.TarentinOn U := by
  obtain ⟨h, σ, e⟩ := hD
  rw [Causal.Causality.tarentinOn_iff_toSubtype, e]
  exact σ.causality_tarentin

theorem IsCausalityOf.chronalNeighboursOn (hD : IsCausalityOf g D u U) : D.ChronalNeighboursOn U := by
  obtain ⟨h, σ, e⟩ := hD
  rw [Causal.Causality.chronalNeighboursOn_iff_toSubtype, e]
  exact σ.causality_chronalNeighbours

/-- **A development**: tarentin and the compact slabs come from the metric. -/
theorem IsCausalityOf.isCauchyLocalDevelopment [FiniteDimensional ℝ V] (hD : IsCausalityOf g D u U)
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 2 u U)
    (hG : D.GloballyHyperbolicOn U) (hS : D.IsCauchySurfaceOn U S) : D.IsCauchyLocalDevelopment U S := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨h, σ, e⟩ := hD
  rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype] at hG
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype] at hS
  refine (Causal.Causality.isCauchyLocalDevelopment_iff_toSubtype ?_ ?_ ?_).2 ⟨hG, hS⟩ <;> rw [e]
  exacts [σ.causality_causallyArcConnected, σ.causality_pushUp (metric_isLocallyLipschitz h hg hu),
    σ.causality_chronalNeighbours]

variable {sol : Opens V → (V → ℝ) → Prop} {cau : (V → ℝ) → Causal.Causality V}

/-- **ERS Theorem 4.82 for `g(u, du)`** (`Causal.ers_theorem_4_82_solution_secondCountable`): tarentin, the slabs and
`closure S ∩ U ⊆ S` of every development are discharged. -/
theorem ers_theorem_4_82 [FiniteDimensional ℝ V]
    (hg : ContDiff ℝ 1 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hcau : ∀ U u, sol U u → ContDiffOn ℝ 2 u U ∧ IsCausalityOf g (cau u) u U)
    (hloc : Causal.SolutionLocal sol) (hglue : Causal.SolutionsGlue sol) (hres : Causal.SolutionRestricts sol)
    {s₀ : V} (hs₀ : s₀ ∈ S) (hS : IsPreconnected S) {U₁ : Opens V} {u₁ : V → ℝ}
    (hmax : Causal.IsMaximalDevelopment sol cau S U₁ u₁)
    (honesided : Causal.Causality.OneSidedBoundary U₁ (closure S))
    (hG : ∀ U u, Causal.IsDevelopment sol cau S U u → (cau u).GloballyHyperbolicOn U)
    (hlocal : ∀ U₂ u₂, Causal.IsDevelopment sol cau S U₂ u₂ →
      ∃ O, (cau u₁).IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstay : ∀ U₂ u₂, Causal.IsDevelopment sol cau S U₂ u₂ → ∀ O,
      (cau u₁).IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      (cau u₁).FrontierStaysIn U₁ S O
        ((U₁ ⊓ Causal.componentOpens (U₁ ⊓ U₂) s₀ : Opens V) : Set V))
    (hstep₄₆₄ : ∀ U₂ u₂, Causal.IsDevelopment sol cau S U₂ u₂ → ∀ O,
      (cau u₁).IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      (cau u₁).SliceRestart U₁ S O ((U₁ ⊓ Causal.componentOpens (U₁ ⊓ U₂) s₀ : Opens V) : Set V)
        (fun _ ↦ ∃ O', (cau u₁).IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
          (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
    (hstep : ∀ U₂ u₂, Causal.IsDevelopment sol cau S U₂ u₂ →
      (cau u₂).SliceRestart U₂ S (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀) U₂
        (Causal.GluedRestartAt cau S U₁ U₂ u₁ u₂ (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀))) :
    ∀ U₂ u₂, Causal.IsDevelopment sol cau S U₂ u₂ → U₂ ≤ U₁ ∧ EqOn u₁ u₂ U₂ := by
  haveI := FiniteDimensional.proper ℝ V
  have hD : ∀ U u, Causal.IsDevelopment sol cau S U u → (cau u).IsCauchyLocalDevelopment U S :=
    fun U u h ↦ (hcau U u h.solves).2.isCauchyLocalDevelopment hg (hcau U u h.solves).1 (hG U u h) h.cauchy
  exact Causal.ers_theorem_4_82_solution_secondCountable hloc hglue hres hs₀ hS hmax honesided hG
    (fun U u h ↦ (hD U u h).tarentin) (fun U u h ↦ (hD U u h).slabs)
    (fun U u h ↦ h.cauchy.closure_inter_subset (hG U u h) (hcau U u h.solves).2.causallyArcConnectedOn
      (hcau U u h.solves).2.chronalNeighboursOn) hlocal hstay hstep₄₆₄ hstep

/-! ### The metric depends on `u` on `U` only -/

theorem field_eqOn {v : V → ℝ} (huv : EqOn u v U) : EqOn (field g u) (field g v) U := fun x hx ↦ by
  have h : u =ᶠ[𝓝 x] v := Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx) huv
  rw [field, field, huv hx, h.fderiv_eq]

theorem IsHyperbolicOn.congr {v : V → ℝ} (h : IsHyperbolicOn g u U) (huv : EqOn u v U) :
    IsHyperbolicOn g v U :=
  ⟨fun x hx ↦ by rw [← field_eqOn huv hx]; exact h.lorentz x hx,
    h.continuousOn.congr (field_eqOn huv).symm⟩

theorem metric_congr {v : V → ℝ} (h : IsHyperbolicOn g u U) (h' : IsHyperbolicOn g v U)
    (huv : EqOn u v U) : metric h = metric h' := by
  unfold metric Metric.ofFormOn Metric.ofForm
  simp only [Metric.mk.injEq]
  funext x
  exact field_eqOn huv x.2

end Family

section SubluminalFamily

set_option maxSynthPendingDepth 3

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {S : Set (ℝ × F)}
  {sol : Opens (ℝ × F) → (ℝ × F → ℝ) → Prop} {cau : (ℝ × F → ℝ) → Causal.Causality (ℝ × F)}

/-- **`D` is on `U` the causality of `g(u, du)`, time-oriented to increasing `x⁰`.** -/
def IsForwardCausalityOf (g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ)
    (D : Causal.Causality (ℝ × F)) (u : ℝ × F → ℝ) (U : Opens (ℝ × F)) : Prop :=
  ∃ (h : IsHyperbolicOn g u U) (σ : TimeOrientation (metric h)),
    (∀ x : U, 0 < (σ.field x : ℝ × F).1) ∧ (D.restrict U).toSubtype = σ.causality

omit [FiniteDimensional ℝ F] in
theorem IsForwardCausalityOf.isCausalityOf {D : Causal.Causality (ℝ × F)} {u : ℝ × F → ℝ}
    {U : Opens (ℝ × F)} (h : IsForwardCausalityOf g D u U) : IsCausalityOf g D u U :=
  let ⟨h, σ, _, e⟩ := h; ⟨h, σ, e⟩

omit [FiniteDimensional ℝ F] in
theorem IsForwardCausalityOf.congr {D : Causal.Causality (ℝ × F)} {u v : ℝ × F → ℝ}
    {U : Opens (ℝ × F)} (h : IsForwardCausalityOf g D u U) (huv : EqOn u v U) :
    IsForwardCausalityOf g D v U := by
  obtain ⟨h, hσ⟩ := h
  refine ⟨h.congr huv, ?_⟩
  rwa [← metric_congr h (h.congr huv) huv]

omit [FiniteDimensional ℝ F] in
/-- Subluminal: `D` is curve-nested in Minkowski's causality on `U`. -/
theorem IsForwardCausalityOf.curveNestedOn {D : Causal.Causality (ℝ × F)} {u : ℝ × F → ℝ}
    {U : Opens (ℝ × F)} (h : IsForwardCausalityOf g D u U) (hs : IsSubluminalOn g u U) :
    Causal.Causality.CurveNestedOn D (minkowskiTime F).causality U := by
  obtain ⟨h, σ, hσ, e⟩ := h
  have e' := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e
  intro c a b hc
  refine curveNestedOn_minkowski hs hσ ⟨hc.mem, fun t ht N hN htN ↦ ?_⟩
  obtain ⟨l, r, hl, hr, H⟩ := hc.rel t ht N hN htN
  exact ⟨l, r, hl, hr, fun s hs s' hs' h1 h2 h3 ↦ (e' N hN _ _).1.1 (H s hs s' hs' h1 h2 h3)⟩

omit [FiniteDimensional ℝ F] in
/-- **Remark 4.78's hypotheses on the causalities**, for the solutions of a subluminal equation. -/
theorem subluminal_family_facts (hsub : IsSubluminal g)
    (hcau : ∀ U u, sol U u → IsForwardCausalityOf g (cau u) u U) :
    (∀ U u, sol U u → Causal.Causality.CurveNestedOn (cau u) (minkowskiTime F).causality U) ∧
      (∀ U u, sol U u → (cau u).CausallyArcConnectedOn U) ∧ (minkowskiTime F).causality.IsCausal :=
  ⟨fun U u h ↦ (hcau U u h).curveNestedOn (hsub.isSubluminalOn (hcau U u h).choose),
    fun U u h ↦ (hcau U u h).isCausalityOf.causallyArcConnectedOn, minkowskiTime_isCausal F⟩

variable (hg : ContDiff ℝ 1 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hsub : IsSubluminal g)
  (hcau : ∀ U u, sol U u → ContDiffOn ℝ 2 u U ∧ IsForwardCausalityOf g (cau u) u U)
  (hloc : Causal.SolutionLocal sol) (hglue : Causal.SolutionsGlue sol) (hfollow : Causal.CausalityFollows cau)
  (hinext : ∀ U u, sol U u →
    Causal.Causality.InextensibleNestedOn (cau u) (minkowskiTime F).causality U)
  (hmacausal : (minkowskiTime F).causality.IsAcausal S) (hS : IsPreconnected S)
  (hex : ∃ U u, Causal.IsDevelopment sol cau S U u)
  (hDm : ∀ U u, Causal.IsDevelopment sol cau S U u → ∃ W : Opens (ℝ × F), W ≤ U ∧ S ⊆ W ∧
    (minkowskiTime F).causality.IsCauchySurfaceOn W S ∧ sol W u)
  (hG : ∀ U u, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U u →
    (cau u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U₁ u₁ →
    Causal.IsDevelopment sol cau S U₂ u₂ →
      ∃ O, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) O)
  (hstay : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U₁ u₁ →
    Causal.IsDevelopment sol cau S U₂ u₂ →
      ∀ O, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) O →
        (cau u₁).FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens (ℝ × F)) : Set (ℝ × F)))
  (hstep : ∀ U₁ u₁ U₂ u₂, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U₁ u₁ →
    Causal.IsDevelopment sol cau S U₂ u₂ →
      ∀ O, (cau u₁).IsCommonDevelopment S U₁ U₂ (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) O →
        (cau u₁).SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens (ℝ × F)) : Set (ℝ × F)) (fun _ ↦ ∃ O',
          (cau u₁).IsCommonDevelopment S U₁ U₂ (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
include hg hsub hcau hloc hglue hfollow hinext hmacausal hS hex hDm hG hlocal hstay hstep

/-- **ERS Theorem 4.79 for a subluminal `g(u, du)`**, the MUGHD. -/
theorem ers_theorem_4_79 : ∃ U u, Causal.IsMaximalUniqueDevelopment sol cau S U u := by
  haveI := FiniteDimensional.proper ℝ F
  obtain ⟨h1, h2, h3⟩ := subluminal_family_facts hsub fun U u h ↦ (hcau U u h).2
  have hD : ∀ U u, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U u →
      (cau u).IsCauchyLocalDevelopment U S := fun U u h ↦
    (hcau U u h.1.solves).2.isCausalityOf.isCauchyLocalDevelopment hg (hcau U u h.1.solves).1 (hG U u h)
      h.1.cauchy
  exact Causal.ers_theorem_4_79_secondCountable hloc hglue hfollow h1 h2 hinext h3 hmacausal hS hex hDm hG
    (fun U u h ↦ (hD U u h).tarentin) (fun U u h ↦ (hD U u h).slabs) hlocal hstay hstep

/-- **ERS Theorem 4.80 for a subluminal `g(u, du)`**, the m-MGHD. -/
theorem ers_theorem_4_80 :
    ∃ U u, Causal.IsMaximalMDevelopment sol cau (minkowskiTime F).causality S U u := by
  haveI := FiniteDimensional.proper ℝ F
  obtain ⟨h1, h2, h3⟩ := subluminal_family_facts hsub fun U u h ↦ (hcau U u h).2
  have hD : ∀ U u, Causal.IsMDevelopment sol cau (minkowskiTime F).causality S U u →
      (cau u).IsCauchyLocalDevelopment U S := fun U u h ↦
    (hcau U u h.1.solves).2.isCausalityOf.isCauchyLocalDevelopment hg (hcau U u h.1.solves).1 (hG U u h)
      h.1.cauchy
  exact Causal.ers_theorem_4_80_secondCountable hloc hglue hfollow h1 h2 hinext h3 hmacausal hS hex hDm hG
    (fun U u h ↦ (hD U u h).tarentin) (fun U u h ↦ (hD U u h).slabs) hlocal hstay hstep

end SubluminalFamily

end Quasilinear

end Lorentz
