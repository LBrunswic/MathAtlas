import Lorentz.QuasilinearSlice.Ers

/-!
# ERS, Theorem 4.64 and its corollaries, in the paper's words

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:814`, `:836`, `:850`, `:858–928`,
`:959–963`, `:988–991`, `:1055–1074`, `:1100`.

`D : WaveData g K Sig` are initial data on a hypersurface `S = D.surface`, and `D.IsGHD F U u` is the paper's globally hyperbolic development
(`:814`): some time orientation, `S` met in exactly one point by every inextendible timelike curve, piecewise smooth.

* `isGHD_iff_ambient`, `IsGHD.ambient`, `isGHD_of_isCauchySurfaceOn`: **the GHDs inside a development `(U₁, u₁)`, for any `g`**, by the causality of
  `g(u₁, du₁)` with any of its time orientations and by ETT's Cauchy surfaces. `IsGHD.isCommonDevelopment_iff`: common GHDs.
* `IsGHD.sliceRestart`: the restart (Theorem 4.64, Steps 3 to 5); `sliceRestart_of_isGHD`: for `waveCausality`.
* `ers_theorem_4_64_printed`, `ers_remark_4_67_printed`, `ers_corollary_4_68_printed`, `_4_69_`, `_4_71_`, `_4_73_`: **the paper's statements, with two hypotheses added**,
  `UniqueNear g F` and `hlocal`, which is Prop 4.63 as printed. `ers_theorem_4_64_component_printed`: the sentence of `:850` on a
  disconnected `U₁ ∩ U₂`.
* `ers_theorem_4_79_printed_of_uniqueNear`, `ers_theorem_4_80_printed_of_uniqueNear`: with four hypotheses, `hstep` gone.
  `ers_theorem_4_82_of_uniqueNear`: Theorem 4.82 for the solutions with data, `hstay` and `hstep₄₆₄` gone.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, Lorentz metric valued | ✓ smooth; ⚠ weakened: Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ⚠ not asked; `F` smooth is what makes `UniqueNear g F` true |
| two GHDs of the same data on a connected `S` | ✓ `IsGHD`; `[PreconnectedSpace Sig]`; `S ≠ ∅` in 4.71 only |
| `U₁ ∩ U₂` connected | ✓ carried in 4.64, 4.67; nowhere else |
| one normal of `S` future-directed in `U₁` and `U₂` (`:915`) | ✓ two time orientations that agree at the points of `S` |
| Prop 4.63 (`:836`) | ⚠ named: `hlocal` |
| « standard literature methods » (`:843`) | ⚠ named: `UniqueNear g F`, uniqueness near one point of a spacelike hypersurface; proved for `g` and `F` smooth, see `Smooth` |
| `S` achronal for Minkowski (4.73) | ⚠ strengthened: acausal (OQ-41 (c), DEC-161) |
| 4.79, 4.80 | ⚠ named: `hex`, `hDm`, `hG`, `hlocal`, as in `Lorentz.QuasilinearEquation.Theorems` |
| 4.82 | ⚠ named: `honesided`, `hG`, `hlocal`, `hstep`; `hcau`, a causality for each solution. As printed, nothing named: `Lorentz.GluedRestart` |

## SCOPE (disclosed)

* `UniqueNear` and `hlocal` are two hypotheses, though the second follows from the first and the geometry near `S`: that is Prop 4.63's proof
  (`Lorentz.QuasilinearLocal`).
* In 4.82 « Cauchy surface » is ETT's, and `cau` is given: for a subluminal `g`, `waveCausality`; for another `g` no `cau` is built here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace WaveData

universe u v w

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

section General

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}
  {u₁ u₂ : V → ℝ} {U₁ U₂ O : Opens V}
  (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
include hg

/-! ### Developments inside a development, for any `g` -/

/-- An open `O ⊆ U₁`, globally hyperbolic for `g(u₁, du₁)` with Cauchy surface `S` in ETT's sense, is a GHD. -/
theorem isGHD_of_isCauchySurfaceOn {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs : D.Solves F U₁ u₁) (hO : O ≤ U₁) (hS : D.surface ⊆ O) (hG : σ₁.ambientCausality.GloballyHyperbolicOn O)
    (hC : σ₁.ambientCausality.IsCauchySurfaceOn O D.surface) : D.IsGHD F O u₁ := by
  have h : IsHyperbolicOn g u₁ O := ⟨fun x hx ↦ h₁.lorentz x (hO hx), h₁.continuousOn.mono hO⟩
  let σ : TimeOrientation (metric h) := σ₁.restrictOfLE hO
  have hGσ : σ.causality.GloballyHyperbolic := (σ₁.restrictOfLE_globallyHyperbolic_iff hO).2 hG
  have hs' := D.solves_solutionRestricts hO hs
  exact ⟨hs', hS, h, σ, hGσ, (D.isTimelikeCauchyOn_iff hg hs' hS σ hGσ).2
    ((σ₁.restrictOfLE_isCauchySurfaceOn_iff hO le_rfl).2 hC)⟩

/-- Conversely, `S` connected: a GHD `(O, u₁)`, `O ⊆ U₁`, is globally hyperbolic with Cauchy surface `S`, ETT's, for every time
orientation of `g(u₁, du₁)` on `U₁`. The time orientation that `IsGHD` hides is that one or its reverse. -/
theorem IsGHD.ambient [PreconnectedSpace Sig] (hD : D.IsGHD F O u₁) {h₁ : IsHyperbolicOn g u₁ U₁}
    (σ₁ : TimeOrientation (metric h₁)) (hO : O ≤ U₁) :
    σ₁.ambientCausality.GloballyHyperbolicOn O ∧ σ₁.ambientCausality.IsCauchySurfaceOn O D.surface := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨hsol, hS, h, σ, hG, hC⟩ := hD
  have hC' := (D.isTimelikeCauchyOn_iff hg hsol hS σ hG).1 hC
  have hOc := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface hS hC'
  have hk : (metric h₁).AgreeOn (metric h) O := agreeOn_metric fun _ _ ↦ rfl
  have key : ∀ τ : TimeOrientation (metric h), σ₁.SameFutureOn τ O → τ.ambientCausality.GloballyHyperbolicOn O →
      τ.ambientCausality.IsCauchySurfaceOn O D.surface → σ₁.ambientCausality.GloballyHyperbolicOn O ∧
        σ₁.ambientCausality.IsCauchySurfaceOn O D.surface := fun τ hτ a b ↦ by
    have e : ∀ N ≤ O, ∀ x y, τ.ambientCausality.le N x y ↔ σ₁.ambientCausality.le N x y := fun N hN x y ↦
      (ambientCausality_iff_of_eqOn σ₁ τ hO le_rfl (fun _ _ ↦ rfl) (fun z hz ↦ ⟨z, mem_connectedComponentIn hz,
        (sameOrientationAt_iff_sameFutureOn σ₁ τ (hO hz) hz rfl).2 fun x a b hx ↦ hτ x a b (hx ▸ hz)⟩) hN x y).1.symm
    exact ⟨Causal.Causality.globallyHyperbolicOn_of_agree (e O le_rfl) a, Causal.Causality.isCauchySurfaceOn_of_agree e b⟩
  have hG' := σ.ambientCausality_globallyHyperbolicOn_iff.2 hG
  rcases TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ₁) (σ₂ := σ) hOc subset_rfl (le_inf hO le_rfl) hk with H | H
  · exact key σ H hG' hC'
  · refine key σ.reverse H ?_ ?_ <;> rw [σ.reverse_ambientCausality]
    exacts [Causal.Causality.dual_globallyHyperbolicOn.2 hG', Causal.Causality.dual_isCauchySurfaceOn.2 hC']

/-- **The GHDs `(O, u₁)` with `O ⊆ U₁`, read in `U₁`**, for `u₁` a solution on `U₁` with connected data and any time orientation of
`g(u₁, du₁)` there: for any `g`, subluminal or not (for a subluminal one, `isGHD_iff`). -/
theorem isGHD_iff_ambient [PreconnectedSpace Sig] {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    (hs : D.Solves F U₁ u₁) (hO : O ≤ U₁) : D.IsGHD F O u₁ ↔ D.surface ⊆ O ∧
      σ₁.ambientCausality.GloballyHyperbolicOn O ∧ σ₁.ambientCausality.IsCauchySurfaceOn O D.surface :=
  ⟨fun h ↦ ⟨h.2.1, h.ambient hg σ₁ hO⟩, fun h ↦ isGHD_of_isCauchySurfaceOn hg σ₁ hs hO h.1 h.2.1 h.2.2⟩

/-! ### Theorem 4.64 in the paper's words -/

section Two

variable [PreconnectedSpace Sig]

/-- Common GHDs and `Causal.Causality.IsCommonDevelopment`. -/
theorem IsGHD.isCommonDevelopment_iff (h₁ : D.IsGHD F U₁ u₁) {h : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h)) :
    σ₁.ambientCausality.IsCommonDevelopment D.surface U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O ↔
      O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O := by
  haveI := FiniteDimensional.proper ℝ V
  constructor
  · intro hO
    have hC := σ₁.ambientCausality_causallyArcConnectedOn U₁
    obtain ⟨a, b⟩ := h₁.ambient hg σ₁ le_rfl
    refine ⟨hO.le, (isGHD_iff_ambient hg σ₁ h₁.1 (hO.le.trans inf_le_left)).2 ⟨hO.subset, ?_, hO.cauchy⟩, hO.agree⟩
    exact .of_causallyConvexIn hC a (Causal.Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable a.1 hC
      (hO.le.trans inf_le_left) hO.subset hO.cauchy b)
  · rintro ⟨a, b, c⟩
    exact ⟨a, b.2.1, c, (b.ambient hg σ₁ (a.trans inf_le_left)).2⟩

variable (hU : UniqueNear g F) (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
include hU h₁

/-- **The restart of Theorem 4.64, Steps 3 to 5, for GHDs**: for every time orientation of `(U₁, g(u₁, du₁))`, at a point `p` of
`∂O ∩ U₁ ∩ U₂` with (4.65), the common GHD `O` has a strictly larger one. -/
theorem IsGHD.sliceRestart (hs₂ : IsSolution g F U₂ u₂) {h : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h))
    (hO : O ≤ U₁ ⊓ U₂) (hD : D.IsGHD F O u₁) (hu : EqOn u₁ u₂ O) :
    σ₁.ambientCausality.SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦
      ∃ O' ≤ U₁ ⊓ U₂, D.IsGHD F O' u₁ ∧ EqOn u₁ u₂ O' ∧ O < O') := by
  intro p hp h465
  obtain ⟨a, b⟩ := h₁.ambient hg σ₁ le_rfl
  obtain ⟨O', h1, h2⟩ := sliceRestart_isCommonDevelopment hU hg h₁.1.1 hs₂ σ₁
    (σ₁.ambientCausality_globallyHyperbolicOn_iff.1 a) (σ₁.ambientCausality_isCauchySurfaceOn_iff.1 b)
    ((h₁.isCommonDevelopment_iff hg σ₁).2 ⟨hO, hD, hu⟩) p hp h465
  obtain ⟨c, d, e⟩ := (h₁.isCommonDevelopment_iff hg σ₁).1 h1
  exact ⟨O', c, d, e, h2⟩

include h₂

/-- **ERS Theorem 4.64 in the paper's words, with Remark 4.67, first part**: two GHDs of the same data on a connected `S`, with
`U₁ ∩ U₂` connected, agree on `U₁ ∩ U₂`, which is the maximal common GHD: a GHD that contains every common one. Any `g`, subluminal or not.
Two hypotheses are left: `UniqueNear g F`, a theorem for `g` and `F` smooth (`smoothUniqueNear`); and `hlocal`, Prop 4.63 as printed (`:836`). For
`g` and `F` smooth: `ers_theorem_4_64_of_prop_4_63`. -/
theorem ers_theorem_4_64_printed (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) ∧
      IsGreatest {O | O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O} (U₁ ⊓ U₂) := by
  obtain ⟨-, -, k₁, σ₁, G₁, -⟩ := id h₁
  obtain ⟨-, -, k₂, σ₂, G₂, -⟩ := id h₂
  have b₁ := σ₁.ambientCausality_isCauchySurfaceOn_iff.1 (h₁.ambient hg σ₁ le_rfl).2
  have b₂ := σ₂.ambientCausality_isCauchySurfaceOn_iff.1 (h₂.ambient hg σ₂ le_rfl).2
  have key := ers_theorem_4_64_of_uniqueNear hU hg h₁.1.1 h₂.1.1 σ₁ σ₂ G₁ b₁ G₂ b₂ D.isPreconnected_surface hconn
    (hlocal.imp fun O hO ↦ (h₁.isCommonDevelopment_iff hg σ₁).2 hO)
  exact ⟨key.1, (h₁.isCommonDevelopment_iff hg σ₁).1 key.2.1.1, fun O hO ↦ hO.1⟩

/-- **ERS Remark 4.67, second part, in the paper's words** (`:915`): `σ₁`, `σ₂` are time orientations of the two GHDs that agree at the points of
`S`, as when one normal of `S` is future-directed for both; `U₁ ∩ U₂` is connected. A point of `U₁ ∩ U₂` in the future of `S` in `U₁` is in the future of
`S` in `U₂`; similarly for the past. -/
theorem ers_remark_4_67_printed {k₁ : IsHyperbolicOn g u₁ U₁} {k₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric k₁))
    (σ₂ : TimeOrientation (metric k₂)) (hσ : σ₁.SameFutureOn σ₂ D.surface)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V)) (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ D.surface → x ∈ σ₂.ambientCausality.Jplus U₂ D.surface) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ D.surface → x ∈ σ₂.ambientCausality.Jminus U₂ D.surface) := by
  obtain ⟨a₁, b₁⟩ := h₁.ambient hg σ₁ le_rfl
  obtain ⟨a₂, b₂⟩ := h₂.ambient hg σ₂ le_rfl
  exact ers_remark_4_67_of_uniqueNear hU hg h₁.1.1 h₂.1.1 σ₁ σ₂ (σ₁.ambientCausality_globallyHyperbolicOn_iff.1 a₁)
    (σ₁.ambientCausality_isCauchySurfaceOn_iff.1 b₁) (σ₂.ambientCausality_globallyHyperbolicOn_iff.1 a₂)
    (σ₂.ambientCausality_isCauchySurfaceOn_iff.1 b₂) hσ hconn
    (hlocal.imp fun O hO ↦ (h₁.isCommonDevelopment_iff hg σ₁).2 hO)

/-- **The MCGHD is the component of `U₁ ∩ U₂` that contains `S`** (`:850`), `U₁ ∩ U₂` connected or not; `s₀` is a point of `S`. -/
theorem ers_theorem_4_64_component_printed {s₀ : V} (hs₀ : s₀ ∈ D.surface)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    IsGreatest {O | O ≤ U₁ ⊓ U₂ ∧ D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O} (Causal.componentOpens (U₁ ⊓ U₂) s₀) := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k₁, σ₁, G₁, -⟩ := id h₁
  obtain ⟨-, -, k₂, σ₂, G₂, -⟩ := id h₂
  have b₁ := σ₁.ambientCausality_isCauchySurfaceOn_iff.1 (h₁.ambient hg σ₁ le_rfl).2
  have b₂ := σ₂.ambientCausality_isCauchySurfaceOn_iff.1 (h₂.ambient hg σ₂ le_rfl).2
  have hle := Causal.componentOpens_le (U₁ ⊓ U₂) s₀
  -- a common GHD is connected and contains `s₀`
  have hA : ∀ O, O ≤ U₁ ⊓ U₂ → D.IsGHD F O u₁ → O ≤ Causal.componentOpens (U₁ ⊓ U₂) s₀ := fun O hO hD ↦
    (Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface hD.2.1
      (hD.ambient hg σ₁ (hO.trans inf_le_left)).2).subset_connectedComponentIn (hD.2.1 hs₀) hO
  obtain ⟨O, a, b, c⟩ := hlocal
  have key := ers_theorem_4_64_component_of_uniqueNear hU hg h₁.1.1 h₂.1.1 σ₁ σ₂ G₁ b₁ G₂ b₂ D.isPreconnected_surface s₀
    ⟨O, (h₁.isCommonDevelopment_iff hg σ₁).2 ⟨le_inf (a.trans inf_le_left) (hA O a b), b, c⟩⟩
  obtain ⟨-, d, e⟩ := (h₁.isCommonDevelopment_iff hg σ₁).1 key.2.1.1
  exact ⟨⟨hle, d, e⟩, fun O hO ↦ hA O hO.1 hO.2.1⟩

/-- **ERS Corollary 4.68 in the paper's words**: two GHDs of the same data on a connected `S` that differ at a point of `U₁ ∩ U₂` have a
disconnected overlap. -/
theorem ers_corollary_4_68_printed (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O)
    (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) : ¬ IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) := fun hconn ↦ by
  obtain ⟨x, hx, hne⟩ := hx
  exact hne ((ers_theorem_4_64_printed hg hU h₁ h₂ hconn hlocal).1 hx)

omit h₁ in
/-- **ERS Corollary 4.69 in the paper's words**: `u₁ : ℝ^{d+1} → ℝ` a GHD defined everywhere, `u₂` another GHD of the same data on a
connected `S`; then `u₁ = u₂` on `U₂`. -/
theorem ers_corollary_4_69_printed (h₁ : D.IsGHD F ⊤ u₁) (hlocal : ∃ O ≤ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) :
    EqOn u₁ u₂ U₂ := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k₂, σ₂, G₂, -⟩ := id h₂
  have hconn := Causal.Causality.isPreconnected_of_isCauchySurfaceOn_of_t1_secondCountable D.isPreconnected_surface h₂.2.1
    (h₂.ambient hg σ₂ le_rfl).2
  have e : (⊤ ⊓ U₂ : Opens V) = U₂ := top_inf_eq _
  have key := (ers_theorem_4_64_printed hg hU h₁ h₂ (by rwa [e]) (by rwa [e])).1
  rwa [e] at key

/-- **ERS Corollary 4.71 in the paper's words**: `T` satisfies (4.62) and its maximal integral curves meet the connected `S` at most
once; two GHDs of the same data on `S` agree on `U₁ ∩ U₂`. -/
theorem ers_corollary_4_71_printed [Nonempty Sig] {T : V → V} (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ D.surface).Subsingleton)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨-, -, k₁, σ₁, -, -⟩ := id h₁
  obtain ⟨-, -, k₂, σ₂, -, -⟩ := id h₂
  exact (ers_theorem_4_64_printed hg hU h₁ h₂ (ers_lemma_4_70 σ₁ σ₂ hT hgT ⟨range_nonempty _, D.isPreconnected_surface⟩
    h₁.2.1 h₂.2.1 (h₁.ambient hg σ₁ le_rfl).2 (h₂.ambient hg σ₂ le_rfl).2 honce).isPreconnected hlocal).1

end Two

/-! ### Theorem 4.82 -/

/-- **ERS Theorem 4.82 for the solutions of (4.61) with initial data**, `Lorentz.Quasilinear.ers_theorem_4_82` with the restart and the frontier
of Theorem 4.64 proved. `cau u` is on `U` the causality of `g(u, du)` when `u` solves on `U`. What is left: `honesided`, (4.83); `hG`, an open set with
a Cauchy surface is globally hyperbolic; `hlocal`, Prop 4.63 in the component of `U₁ ∩ U₂` that contains `S`; `hstep`, the restart in `U₂` for the
glued solution. The theorem as printed, for two developments and without `cau`, is `WaveData.ers_theorem_4_82_printed` (`Lorentz.GluedRestart`). -/
theorem ers_theorem_4_82_of_uniqueNear [PreconnectedSpace Sig] (hU : UniqueNear g F)
    {cau : (V → ℝ) → Causal.Causality V} (hcau : ∀ U u, D.Solves F U u → IsCausalityOf g (cau u) u U)
    {s₀ : V} (hs₀ : s₀ ∈ D.surface) (hmax : Causal.IsMaximalDevelopment (D.Solves F) cau D.surface U₁ u₁)
    (honesided : Causal.Causality.OneSidedBoundary U₁ (closure D.surface))
    (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) cau D.surface U u → (cau u).GloballyHyperbolicOn U)
    (hlocal : ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ →
      ∃ O, (cau u₁).IsCommonDevelopment D.surface U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ →
      (cau u₂).SliceRestart U₂ D.surface (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀) U₂
        (Causal.GluedRestartAt cau D.surface U₁ U₂ u₁ u₂ (connectedComponentIn ((U₁ : Set V) ∩ U₂) s₀))) :
    ∀ U₂ u₂, Causal.IsDevelopment (D.Solves F) cau D.surface U₂ u₂ → U₂ ≤ U₁ ∧ EqOn u₁ u₂ U₂ := by
  have h₁ : Causal.IsDevelopment (D.Solves F) cau D.surface U₁ u₁ := hmax.1
  refine ers_theorem_4_82 (hg.of_le (natCast_le_infty 1))
    (fun U u h ↦ ⟨h.1.contDiffOn.of_le (natCast_le_infty 2), hcau U u h⟩) D.solves_solutionLocal D.solves_solutionsGlue
    D.solves_solutionRestricts hs₀ D.isPreconnected_surface hmax honesided hG hlocal ?_ ?_ hstep
  · exact fun U₂ u₂ h₂ O hO ↦ (hcau U₁ u₁ h₁.solves).frontierStaysIn_component (hcau U₂ u₂ h₂.solves)
      (hg.of_le (natCast_le_infty 2)) (h₁.solves.1.contDiffOn.of_le (natCast_le_infty 3)) (hG _ _ h₁) h₁.cauchy
      (hG _ _ h₂) h₂.cauchy D.isPreconnected_surface s₀ hO
  · exact fun U₂ u₂ h₂ O hO ↦ IsCausalityOf.sliceRestart hU hg h₁.solves.1 (hcau U₁ u₁ h₁.solves)
      (h₂.solves.1.mono ((Causal.componentOpens_le _ s₀).trans inf_le_right)) (hG _ _ h₁) h₁.cauchy hO

end General

/-! ### Subluminal equations: Corollary 4.73, Theorems 4.79 and 4.80 -/

section Subluminal

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {D : WaveData g K Sig}
  (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hU : UniqueNear g F)
  (hmacausal : (minkowskiTime X).causality.IsAcausal D.surface)
include hsub hg hU hmacausal

/-- **ERS Corollary 4.73 in the paper's words**, `S` acausal for Minkowski where the paper prints achronal (OQ-41 (c)): an m-GHD and a GHD
of the same data agree on `U₁ ∩ U₂`. -/
theorem ers_corollary_4_73_printed {u₁ u₂ : ℝ × X → ℝ} {U₁ U₂ : Opens (ℝ × X)} (h₁ : D.IsMGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hlocal : ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O) : EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × X)) := by
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨-, -, k₂, σ₂, -, -⟩ := id h₂
  exact (ers_theorem_4_64_printed hg hU h₁.1 h₂ (ers_lemma_4_72 (hsub.isSubluminalOn k₂) σ₂ D.isPreconnected_surface h₁.1.2.1 h₂.2.1
    hmacausal ((D.isMGHD_iff hsub hg hmacausal).1 h₁).1.2 (h₂.ambient hg σ₂ le_rfl).2) hlocal).1

variable (hex : ∃ U u, D.IsGHD F U u)
  (hDm : ∀ U u, D.IsGHD F U u → ∃ W : Opens (ℝ × X), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime X).causality.GloballyHyperbolicOn W ∧ (minkowskiTime X).IsTimelikeCauchyOn ∞ W D.surface)
  (hG : ∀ U u, Causal.IsDevelopment (D.Solves F) (waveCausality hsub) D.surface U u →
    (waveCausality hsub u).GloballyHyperbolicOn U)
  (hlocal : ∀ U₁ u₁ U₂ u₂, D.IsMGHD F U₁ u₁ → D.IsGHD F U₂ u₂ → ∃ O ≤ U₁ ⊓ U₂, D.IsGHD F O u₁ ∧ EqOn u₁ u₂ O)

omit hmacausal in
/-- The hypothesis `hstep` of `ers_theorem_4_79_printed_of_restart` and `ers_theorem_4_80_printed_of_restart`, for two GHDs. -/
theorem sliceRestart_of_isGHD {u₁ u₂ : ℝ × X → ℝ} {U₁ U₂ O : Opens (ℝ × X)} (h₁ : D.IsGHD F U₁ u₁) (h₂ : D.IsGHD F U₂ u₂)
    (hO : O ≤ U₁ ⊓ U₂) (hD : D.IsGHD F O u₁) (hu : EqOn u₁ u₂ O) :
    (waveCausality hsub u₁).SliceRestart U₁ D.surface O ((U₁ ⊓ U₂ : Opens (ℝ × X)) : Set (ℝ × X)) (fun _ ↦
      ∃ O' ≤ U₁ ⊓ U₂, D.IsGHD F O' u₁ ∧ EqOn u₁ u₂ O' ∧ O < O') := by
  obtain ⟨d₁, g₁⟩ := (D.isGHD_iff hsub hg).1 h₁
  have hc := (waveCausality_isForwardCausalityOf hsub (Solves.isHyperbolicOn hg h₁.1)).isCausalityOf
  obtain ⟨k₁, σ₁, e₁⟩ := id hc
  have e := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₁
  intro p hp h465
  obtain ⟨O', h1, h2⟩ := IsCausalityOf.sliceRestart hU hg h₁.1.1 hc h₂.1.1 g₁ d₁.cauchy
    ⟨hO, hD.2.1, hu, ((D.isGHD_iff hsub hg).1 hD).1.cauchy⟩ p hp h465
  have h3 := (h₁.isCommonDevelopment_iff hg σ₁).1 ⟨h1.le, h1.subset, h1.agree, Causal.Causality.isCauchySurfaceOn_of_agree
    (fun N hN x y ↦ (e N (hN.trans (h1.le.trans inf_le_left)) x y).1) h1.cauchy⟩
  exact ⟨O', h3.1, h3.2.1, h3.2.2, h2⟩

include hex hDm hG hlocal

/-- **ERS Theorem 4.79 in the paper's words, Steps 2 to 5 of Theorem 4.64 proved** for an equation with `UniqueNear g F`. Left: `hex`, `hDm`,
`hG`, and `hlocal`, Prop 4.63. -/
theorem ers_theorem_4_79_printed_of_uniqueNear : ∃ U u, D.IsMUGHD F U u :=
  D.ers_theorem_4_79_printed_of_restart hsub hg hmacausal hex hDm hG hlocal
    fun _ _ _ _ h₁ h₂ _ hO hD hu ↦ sliceRestart_of_isGHD hsub hg hU h₁.1 h₂ hO hD hu

/-- **ERS Theorem 4.80 in the paper's words**, as `ers_theorem_4_79_printed_of_uniqueNear`. -/
theorem ers_theorem_4_80_printed_of_uniqueNear : ∃ U u, D.IsMaximalMGHD F U u :=
  D.ers_theorem_4_80_printed_of_restart hsub hg hmacausal hex hDm hG hlocal
    fun _ _ _ _ h₁ h₂ _ hO hD hu ↦ sliceRestart_of_isGHD hsub hg hU h₁.1 h₂ hO hD hu

end Subluminal

end WaveData

end Quasilinear

end Lorentz
