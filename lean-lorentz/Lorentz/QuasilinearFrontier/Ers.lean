import Lorentz.AmbientReading.Ers
import Lorentz.CauchyNotions
import Lorentz.QuasilinearFrontier.Metric

/-!
# ERS, Theorem 4.64, Step 2, for `g(u, du)`: `FrontierStaysIn` is proved, not assumed

Programme target T-loc-quasilinear-frontier (`programme/roadmap.toml`; layer 3, model `quasilinear`). Source:
Eperon–Reall–Sbierski 1802.03020, § 4 (`ghd_02_19.tex:858-912`). **No label is marked**: Theorem 4.64 keeps the local
uniqueness and the restart.

> « Moreover, γ([0,1]) ⊆ U₂, since γ(0) ∈ U₂ and by the smoothness of u₂, γ is also a past directed null geodesic in the
> globally hyperbolic U₂ -- hence, it cannot leave U₂ without first crossing S. » (`:880`)

* `Quasilinear.frontierStaysIn_of_isCommonDevelopment`: for two developments `(U₁, u₁)`, `(U₂, u₂)` and every common
  development `O`, `FrontierStaysIn U₁ S O (U₁ ∩ U₂)`: the hypothesis `hstay` of `Lorentz.Quasilinear.ers_theorem_4_64`.
  `frontierStaysIn_of_isCommonDevelopment_of_isPreconnected`: the same for a connected `S`, the time orientations being any.
  `frontierStaysIn_of_isDevelopmentIn`: the form in a component of `U₁ ∩ U₂`, the field `stay` of `RestartsIn`
  (Theorem 4.75). `IsCausalityOf.frontierStaysIn_component`: the hypothesis `hstay` of Theorem 4.82
  (`Lorentz.Quasilinear.ers_theorem_4_82`).
* `ers_theorem_4_64_of_restart`, `ers_remark_4_67_of_restart`, `ers_corollary_4_68_of_restart`, `_4_69_`, `_4_71_`,
  `_4_73_`, `ers_theorem_4_75_eqOn_of_restart`: the theorems of `Lorentz.AmbientReading.Ers` without `hstay`. What remains is
  the local uniqueness (Prop 4.63) and the restart (Steps 3 to 5). In Remark 4.67 the hypothesis `FollowsSolution` is
  proved too. `S` is connected, as in the paper; the time orientations are not compared, but in Remark 4.67 and Theorem 4.75.
* `ers_theorem_4_64_of_restart_timelike`: `S` a spacelike hypersurface met once by every inextendible **timelike** curve of
  `U₁` and of `U₂`, O'Neill's notion. The paper does not define « Cauchy hypersurface »; its proofs use timelike curves
  (`:945–955`, `:1038`). The other theorems of this file have `S` in ETT's sense only.
* `IsForwardCausalityOf.frontierStaysIn`: the hypothesis `hstay` of Theorems 4.79 and 4.80, for the subluminal equations.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth, `u₁` smooth | ⚠ weakened: `g` C², `u₁` C³ on `U₁` |
| `u₂` smooth | ⚠ weakened: `g(u₂, du₂)` continuous on `U₂` (`IsHyperbolicOn`); C³ in the timelike form |
| `u₁`, `u₂` globally hyperbolic developments with Cauchy hypersurface `S` | ✓ `S` in ETT's sense or, for a spacelike `S`, for the timelike curves |
| `S` connected (4.64) | ✓ preconnected. It gives the agreement of the time orientations up to reversing one |
| the normal of `S` is future-directed for both (Remark 4.67, `:915`) | ✓ `σ₁.SameFutureOn σ₂ S`: the two time orientations agree at the points of `S`; ⚠ asked in 4.75 too, where `S ∩ Dᵢ` need not be connected; there the paper's field `N`, timelike on every `Dᵢ` (`:1012`), orients them all |
| `U₁ ∩ U₂` connected | ✓ carried where it is used |
| Proposition 4.63, Steps 3 to 5 | ⚠ named: `hlocal`, `hstep` |

## SCOPE (disclosed)

* The equation is not used: the solutions enter through `u₁ = u₂` on the common developments, `hlocal` and `hstep`.
* The common developments of `hlocal` and `hstep` have `S` as Cauchy surface in ETT's sense, also in the timelike form.
* Theorems 4.79, 4.80 and 4.82 are not restated: only their hypothesis `hstay` is proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u w w'

section Two

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V} {S : Set V}
  {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}

/-- Where `u₁ = u₂`, on an open set, `g(u₁, du₁) = g(u₂, du₂)`. -/
theorem agreeOn_metric {O : Opens V} (h : EqOn u₁ u₂ O) : (metric h₁).AgreeOn (metric h₂) O :=
  fun _ _ _ hx ↦ field_eqOn h hx

variable [FiniteDimensional ℝ V] (σ₁ : TimeOrientation (metric h₁)) (σ₂ : TimeOrientation (metric h₂))
  (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 3 u₁ U₁)
  (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
  (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
include hg hu₁ hG₁ hS₁ hG₂ hS₂

/-- **ERS, Theorem 4.64, Step 2**: for two developments of the same data and a development `O` in the open `L`, a union of
components of `U₁ ∩ U₂`, the points of `∂O` between `S` and a point of `∂O ∩ L` are in `L`. `S ∩ L ⊆ O` only is asked: `S` need not be
in `L`. -/
theorem frontierStaysIn_of_isDevelopmentIn (hσ : σ₁.SameFutureOn σ₂ S) {L O : Opens V} (hLU : L ≤ U₁ ⊓ U₂)
    (hL : ∀ x ∈ L, connectedComponentIn ((U₁ ⊓ U₂ : Opens V) : Set V) x ⊆ L)
    (hO : σ₁.ambientCausality.IsDevelopmentIn S L (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    σ₁.ambientCausality.FrontierStaysIn U₁ S O L := by
  haveI := FiniteDimensional.proper ℝ V
  exact TimeOrientation.frontierStaysIn (metric_isCkMetric h₁ hg (by norm_num; exact hu₁)) hG₁ hS₁ hG₂ hS₂
    (hO.le.trans hLU) hO.cauchy (agreeOn_metric hO.agree) (fun x a b h ↦ hσ x a b h.1) hO.subset hLU hL

/-- **The hypothesis `hstay` of `ers_theorem_4_64`**: the case `L = U₁ ∩ U₂`, connected or not. -/
theorem frontierStaysIn_of_isCommonDevelopment (hσ : σ₁.SameFutureOn σ₂ S) {O : Opens V}
    (hO : σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) :=
  frontierStaysIn_of_isDevelopmentIn σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hσ le_rfl (fun _ _ ↦ connectedComponentIn_subset _ _)
    ⟨hO.le, fun _ hx ↦ hO.subset hx.1, hO.agree, hO.cauchy⟩

/-- **The same for a connected `S`, with no hypothesis on the time orientations**: they agree on `S` up to reversing the
second, and reversing it changes neither the hypotheses nor the conclusion. -/
theorem frontierStaysIn_of_isCommonDevelopment_of_isPreconnected (hS : IsPreconnected S) {O : Opens V}
    (hO : σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    σ₁.ambientCausality.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) := by
  rcases TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ₁) (σ₂ := σ₂) hS hO.subset hO.le (agreeOn_metric hO.agree)
    with h | h
  · exact frontierStaysIn_of_isCommonDevelopment σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ h hO
  · refine frontierStaysIn_of_isCommonDevelopment σ₁ σ₂.reverse hg hu₁ hG₁ hS₁ ?_ ?_ h hO
    · rw [σ₂.reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG₂
    · rw [σ₂.reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hS₂

/-- **ERS Theorem 4.64 and the first part of Remark 4.67 for `g(u, du)`, Step 2 proved.** The hypotheses that remain are the
local uniqueness `hlocal` (Prop 4.63) and the restart `hstep` (Steps 3 to 5). -/
theorem ers_theorem_4_64_of_restart (hS : IsPreconnected S) (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) ∧
      IsGreatest {O | σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O}
        (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.CausallyConvexIn ((U₁ ⊓ U₂ : Opens V) : Set V) U₁ :=
  ers_theorem_4_64 σ₁ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hconn hlocal
    (fun _ hO ↦ frontierStaysIn_of_isCommonDevelopment_of_isPreconnected σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hS hO) hstep

/-- **ERS Remark 4.67, second part**: a point of `U₁ ∩ U₂` in the future of `S` in `U₁` is in the future of `S` in `U₂`;
similarly for the past. `FollowsSolution` is proved. -/
theorem ers_remark_4_67_of_restart (hσ : σ₁.SameFutureOn σ₂ S)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ S → x ∈ σ₂.ambientCausality.Jplus U₂ S) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ S → x ∈ σ₂.ambientCausality.Jminus U₂ S) := by
  haveI := FiniteDimensional.proper ℝ V
  have hstay := fun O (hO : σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) ↦
    frontierStaysIn_of_isCommonDevelopment σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hσ hO
  have hW := (ers_theorem_4_64 σ₁ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hconn hlocal hstay
    hstep).2.1.1
  refine ers_remark_4_67_orientation σ₁ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hconn hlocal
    hstay hstep fun h x y hxy ↦ ?_
  have hk : (metric h₁).AgreeOn (metric h₂) (U₁ ⊓ U₂) := agreeOn_metric h
  exact (TimeOrientation.frontierTransfer (metric_isCkMetric h₁ hg (by norm_num; exact hu₁)) le_rfl hk
    (TimeOrientation.val_field_neg_of_isCauchySurfaceOn le_rfl hk hW.cauchy fun x a b h ↦ hσ x a b h.1)).le hxy

/-- **ERS Corollary 4.68**: developments that disagree somewhere on `U₁ ∩ U₂` have a disconnected overlap. -/
theorem ers_corollary_4_68_of_restart (hS : IsPreconnected S)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O'))
    (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) : ¬ IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) :=
  ers_corollary_4_68 σ₁ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hlocal
    (fun _ hO ↦ frontierStaysIn_of_isCommonDevelopment_of_isPreconnected σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hS hO) hstep hx

/-- **ERS Corollary 4.71** ((4.62), superluminal included), Step 2 proved. -/
theorem ers_corollary_4_71_of_restart {T : V → V} (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
    (hS : IsConnected S) (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) :=
  ers_corollary_4_71 σ₁ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ σ₂ hT hgT hS hSU₁ hSU₂ hS₂ honce
    hlocal (fun _ hO ↦ frontierStaysIn_of_isCommonDevelopment_of_isPreconnected σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hS.isPreconnected hO) hstep

end Two

/-! ### `S` a Cauchy surface of the timelike curves -/

/-- **ERS Theorem 4.64 for `g(u, du)`, `S` a spacelike hypersurface met once by every inextendible timelike curve** of
`U₁` and of `U₂` (O'Neill's Cauchy hypersurface), given by its embeddings `κ₁`, `κ₂` in the two spacetimes. The
timelike curves are piecewise C^m, for any `m` with `1 ≤ m`, `m + 1 ≤ n`, the metrics being C^n: `m = n = ∞` for smooth data. -/
theorem ers_theorem_4_64_of_restart_timelike {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V} {S : Set V}
    {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric h₁))
    (σ₂ : TimeOrientation (metric h₂)) {m : ℕ∞} (hm : m ≠ 0) {n : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n)
    (hg : ContDiff ℝ n (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ (n + 1) u₁ U₁)
    (hu₂ : ContDiffOn ℝ (n + 1) u₂ U₂) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hG₂ : σ₂.causality.GloballyHyperbolic) (hS : IsPreconnected S)
    {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace H Sig]
    [IsManifold 𝓘(ℝ, H) 1 Sig] {κ₁ : Sig → U₁} {κ₂ : Sig → U₂}
    (hs₁ : (metric h₁).IsSpacelikeHypersurface H κ₁) (hκ₁ : IsEmbedding κ₁) (hr₁ : range (fun x ↦ (κ₁ x).1) = S)
    (hs₂ : (metric h₂).IsSpacelikeHypersurface H κ₂) (hκ₂ : IsEmbedding κ₂) (hr₂ : range (fun x ↦ (κ₂ x).1) = S)
    (hS₁ : σ₁.IsTimelikeCauchyOn m ⊤ (range κ₁)) (hS₂ : σ₂.IsTimelikeCauchyOn m ⊤ (range κ₂))
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens V) : Set V) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) := by
  haveI := FiniteDimensional.proper ℝ V
  have h2 : (2 : ℕ∞ω) ≤ n := two_le_of_succ_le hm hmn
  have hpre : ∀ {U : Opens V} {κ : Sig → U}, range (fun x ↦ (κ x).1) = S → Subtype.val ⁻¹' S = range κ :=
    fun {U κ} h ↦ by
      rw [← h, show range (fun x ↦ (κ x).1) = Subtype.val '' range κ from range_comp Subtype.val κ,
        preimage_image_eq _ Subtype.val_injective]
  have key : ∀ {u : V → ℝ} {U : Opens V} {h : IsHyperbolicOn g u U} (σ : TimeOrientation (metric h)) {κ : Sig → U},
      ContDiffOn ℝ (n + 1) u U → σ.causality.GloballyHyperbolic → (metric h).IsSpacelikeHypersurface H κ →
      IsEmbedding κ → range (fun x ↦ (κ x).1) = S → σ.IsTimelikeCauchyOn m ⊤ (range κ) →
      σ.causality.IsCauchySurface (Subtype.val ⁻¹' S) := fun {u U h} σ {κ} hu hG hs hκ hr hC ↦ by
    rw [hpre hr]
    exact (hs.isTimelikeCauchyOn_iff_of_class hm hmn le_rfl hκ (metric_isCkMetric h hg hu) (W := ⊤) (subset_univ _)
      (Causal.Causality.globallyHyperbolicOn_top.2 hG)).1 hC
  exact (ers_theorem_4_64_of_restart σ₁ σ₂ (hg.of_le h2)
    (hu₁.of_le ((show (3 : ℕ∞ω) = 2 + 1 by norm_num).le.trans (add_le_add_left h2 1))) hG₁ (key σ₁ hu₁ hG₁ hs₁ hκ₁ hr₁ hS₁)
    hG₂ (key σ₂ hu₂ hG₂ hs₂ hκ₂ hr₂ hS₂) hS hconn hlocal hstep).1

/-! ### Corollary 4.69, Theorem 4.75 -/

/-- **ERS Corollary 4.69**, `u₁` defined on all of `V`, Step 2 proved. -/
theorem ers_corollary_4_69_of_restart {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₂ : Opens V} {S : Set V}
    {h₁ : IsHyperbolicOn g u₁ ⊤} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂))
    (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiff ℝ 3 u₁)
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS : IsPreconnected S) (hSU₂ : S ⊆ U₂)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart ⊤ S O U₂ (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ U₂ :=
  ers_corollary_4_69 σ₁ σ₂ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hS₂ hS hSU₂ hlocal
    (fun O hO ↦ by
      have h := frontierStaysIn_of_isCommonDevelopment_of_isPreconnected σ₁ σ₂ hg hu₁.contDiffOn hG₁ hS₁ hG₂
        hS₂ hS hO
      rwa [top_inf_eq] at h) hstep

/-- **ERS Theorem 4.75, the agreement of the local developments**, Step 2 proved in the components of the overlaps. For
`i ≠ j` and a component `A` of `Dᵢ ∩ Dⱼ` there remain: `A` meets `S`, the local uniqueness on `S ∩ A`, the restart. -/
theorem ers_theorem_4_75_eqOn_of_restart {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {S : Set V} {ι : Type*} {D : ι → Opens V} {w : ι → V → ℝ}
    {h : ∀ i, IsHyperbolicOn g (w i) (D i)} (σ : ∀ i, TimeOrientation (metric (h i)))
    (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hw : ∀ i, ContDiffOn ℝ 3 (w i) (D i))
    (hG : ∀ i, (σ i).causality.GloballyHyperbolic)
    (hS : ∀ i, (σ i).causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hσ : ∀ i j, (σ i).SameFutureOn (σ j) S)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (S ∩ Causal.componentOpens (D i ⊓ D j) x).Nonempty)
    (hlocal : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (σ i).ambientCausality.LocalUniqueness
      (S ∩ Causal.componentOpens (D i ⊓ D j) x) (Causal.componentOpens (D i ⊓ D j) x)
      (fun O : Opens V ↦ EqOn (w i) (w j) O))
    (hstep : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, ∀ O, (σ i).ambientCausality.IsDevelopmentIn S
      (Causal.componentOpens (D i ⊓ D j) x) (fun O : Opens V ↦ EqOn (w i) (w j) O) O →
      (σ i).ambientCausality.SliceRestart (D i) S O (Causal.componentOpens (D i ⊓ D j) x) (fun _ ↦ ∃ O',
        (σ i).ambientCausality.IsDevelopmentIn S (Causal.componentOpens (D i ⊓ D j) x)
          (fun O : Opens V ↦ EqOn (w i) (w j) O) O' ∧ O < O')) (i j : ι) :
    EqOn (w i) (w j) (D i ⊓ D j : Opens V) ∧ (σ i).ambientCausality.IsCauchySurfaceOn (D i ⊓ D j) S :=
  ers_theorem_4_75_eqOn σ (hg.of_le (by norm_num)) (fun i ↦ (hw i).of_le (by norm_num)) hG hS
    (fun i j hij x hx ↦ ⟨hmeet i j hij x hx, hlocal i j hij x hx,
      fun O hO ↦ frontierStaysIn_of_isDevelopmentIn (σ i) (σ j) hg (hw i) (hG i) (hS i) (hG j) (hS j) (hσ i j)
        (Causal.componentOpens_le _ _) (fun y hy ↦ Causal.Causality.connectedComponentIn_subset_componentOpens x y hy) hO,
      hstep i j hij x hx⟩) i j

/-! ### A component of the overlap: Theorem 4.82 -/

/-- **The hypothesis `hstay` of Theorem 4.82** (`Lorentz.Quasilinear.ers_theorem_4_82`), in the component `A` of
`U₁ ∩ U₂` through `s₀`, for the causalities `D₁`, `D₂` of `V` that are, on `U₁` and `U₂`, those of `g(u₁, du₁)`,
`g(u₂, du₂)`. The time orientations are any: `S` is connected. -/
theorem IsCausalityOf.frontierStaysIn_component {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V} {S : Set V}
    {D₁ D₂ : Causal.Causality V} (hD₁ : IsCausalityOf g D₁ u₁ U₁) (hD₂ : IsCausalityOf g D₂ u₂ U₂)
    (hg : ContDiff ℝ 2 (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 3 u₁ U₁)
    (hG₁ : D₁.GloballyHyperbolicOn U₁) (hS₁ : D₁.IsCauchySurfaceOn U₁ S) (hG₂ : D₂.GloballyHyperbolicOn U₂)
    (hS₂ : D₂.IsCauchySurfaceOn U₂ S) (hS : IsPreconnected S) (s₀ : V) {O : Opens V}
    (hO : D₁.IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀) (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    D₁.FrontierStaysIn U₁ S O ((U₁ ⊓ Causal.componentOpens (U₁ ⊓ U₂) s₀ : Opens V) : Set V) := by
  haveI := FiniteDimensional.proper ℝ V
  obtain ⟨h₁, σ₁, e₁⟩ := hD₁
  obtain ⟨h₂, σ₂, e₂⟩ := hD₂
  rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype] at hG₁ hG₂
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype] at hS₁ hS₂
  rw [e₁] at hG₁ hS₁
  rw [e₂] at hG₂ hS₂
  have e := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₁
  have hA : U₁ ⊓ Causal.componentOpens (U₁ ⊓ U₂) s₀ = Causal.componentOpens (U₁ ⊓ U₂) s₀ :=
    inf_eq_right.2 ((Causal.componentOpens_le _ _).trans inf_le_left)
  have hle : O ≤ U₁ ⊓ U₂ := (hO.le.trans inf_le_right).trans (Causal.componentOpens_le _ _)
  have hk : (metric h₁).AgreeOn (metric h₂) O := agreeOn_metric hO.agree
  have hC := Causal.Causality.isCauchySurfaceOn_of_agree
    (fun N hN x y ↦ (e N (hN.trans (hle.trans inf_le_left)) x y).1) hO.cauchy
  have key : σ₁.ambientCausality.FrontierStaysIn U₁ S O (Causal.componentOpens (U₁ ⊓ U₂) s₀) := by
    have main := fun (τ : TimeOrientation (metric h₂)) (a : τ.causality.GloballyHyperbolic)
        (b : τ.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (h : σ₁.SameFutureOn τ S) ↦
      TimeOrientation.frontierStaysIn (σ₁ := σ₁) (σ₂ := τ) (L := (Causal.componentOpens (U₁ ⊓ U₂) s₀ : Set V))
        (metric_isCkMetric h₁ hg (by norm_num; exact hu₁)) hG₁ hS₁ a b hle hC hk (fun x p q hx ↦ h x p q hx.1)
        (fun _ hx ↦ hO.subset hx.1) (Causal.componentOpens_le _ _)
        fun y hy ↦ Causal.Causality.connectedComponentIn_subset_componentOpens s₀ y hy
    rcases TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ₁) (σ₂ := σ₂) hS hO.subset hle hk with h | h
    · exact main σ₂ hG₂ hS₂ h
    · refine main σ₂.reverse ?_ ?_ h
      · rw [σ₂.reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG₂
      · rw [σ₂.reverse_causality]; exact Causal.Causality.dual_isCauchySurfaceOn.2 hS₂
  have hJ : ∀ A : Set V, D₁.Jplus U₁ A = σ₁.ambientCausality.Jplus U₁ A ∧
      D₁.Jminus U₁ A = σ₁.ambientCausality.Jminus U₁ A := fun A ↦
    ⟨by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl x z).1,
      by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl z x).1⟩
  rw [hA]
  intro q hq
  rw [(hJ _).1, (hJ _).2, (hJ _).1, (hJ _).2]
  exact key q hq

/-! ### Subluminal equations -/

section Subluminal

set_option maxSynthPendingDepth 3

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {S : Set (ℝ × F)} {u₁ u₂ : ℝ × F → ℝ}
  {U₁ U₂ : Opens (ℝ × F)}

/-- **Two orientations to increasing `x⁰` of a subluminal `g(u, du)` agree wherever the metrics do.** -/
theorem sameFutureOn_of_fst_pos {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
    {σ₁ : TimeOrientation (metric h₁)} {σ₂ : TimeOrientation (metric h₂)} (hs : IsSubluminalOn g u₁ U₁)
    (hσ₁ : ∀ x : U₁, 0 < (σ₁.field x : ℝ × F).1) (hσ₂ : ∀ x : U₂, 0 < (σ₂.field x : ℝ × F).1) {O : Opens (ℝ × F)}
    (hk : (metric h₁).AgreeOn (metric h₂) O) : σ₁.SameFutureOn σ₂ O := by
  intro x a b hx
  have h3 : (metric h₁).IsTimelike (x := ⟨x, a⟩) (σ₂.field ⟨x, b⟩ : ℝ × F) := by
    change (metric h₁).form ⟨x, a⟩ (σ₂.field ⟨x, b⟩ : ℝ × F) (σ₂.field ⟨x, b⟩ : ℝ × F) < 0
    rw [hk x a b hx]; exact σ₂.timelike ⟨x, b⟩
  have hneg : ∀ (B : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ) (w v : ℝ × F), B (-w) (-w) = B w w ∧
      B v (-w) = -B v w := fun B w v ↦ by simp
  by_contra hn
  -- otherwise `-σ₂` is future causal for `σ₁`, so its time component is positive
  have hne := σ₁.val_field_ne_zero h3.isCausalVector
  have h4 : σ₁.IsFutureCausal (x := ⟨x, a⟩) (-(σ₂.field ⟨x, b⟩ : ℝ × F) : ℝ × F) := by
    refine ⟨⟨neg_ne_zero.2 h3.isCausalVector.1, ?_⟩, ?_⟩
    · change (metric h₁).form ⟨x, a⟩ (-(σ₂.field ⟨x, b⟩ : ℝ × F)) (-(σ₂.field ⟨x, b⟩ : ℝ × F)) ≤ 0
      exact (hneg _ _ 0).1.trans_le h3.isCausalVector.2
    · change (metric h₁).form ⟨x, a⟩ (σ₁.field ⟨x, a⟩ : ℝ × F) (-(σ₂.field ⟨x, b⟩ : ℝ × F)) < 0
      exact (hneg _ _ _).2.trans_lt (neg_lt_zero.2 (lt_of_le_of_ne (not_lt.1 hn) (Ne.symm hne)))
  have h5 := (isFutureCausal_minkowski hs hσ₁ ⟨x, a⟩ _ h4).2
  change minkowskiForm F (1, 0) (-(σ₂.field ⟨x, b⟩ : ℝ × F)) < 0 at h5
  have h6 := hσ₂ ⟨x, b⟩
  have h7 : ∀ w : ℝ × F, minkowskiForm F (1, 0) (-w) = w.1 := fun w ↦ by simp
  exact absurd ((h7 _).symm.trans_lt h5) (not_lt.2 h6.le)

variable [FiniteDimensional ℝ F]

/-- **ERS Corollary 4.73 for a subluminal `g(u, du)`**, Step 2 proved. -/
theorem ers_corollary_4_73_of_restart {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂)) (hs₂ : IsSubluminalOn g u₂ U₂)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 3 u₁ U₁)
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS : IsPreconnected S) (hSU₁ : S ⊆ U₁)
    (hSU₂ : S ⊆ U₂) (hacausal : (minkowskiTime F).causality.IsAcausal S)
    (hmU₁ : (minkowskiTime F).causality.IsCauchySurfaceOn U₁ S)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O)
    (hstep : ∀ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O →
      σ₁.ambientCausality.SliceRestart U₁ S O ((U₁ ⊓ U₂ : Opens _) : Set (ℝ × F)) (fun _ ↦ ∃ O',
        σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O' ∧ O < O')) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × F)) :=
  ers_corollary_4_73 σ₁ σ₂ hs₂ (hg.of_le (by norm_num)) (hu₁.of_le (by norm_num)) hG₁ hS₁ hS₂ hS hSU₁ hSU₂ hacausal
    hmU₁ hlocal (fun _ hO ↦ frontierStaysIn_of_isCommonDevelopment_of_isPreconnected σ₁ σ₂ hg hu₁ hG₁ hS₁ hG₂ hS₂ hS hO) hstep

/-- **The hypothesis `hstay` of Theorems 4.79 and 4.80** (`Lorentz.Quasilinear.ers_theorem_4_79`), for the causalities
`D₁`, `D₂` of `ℝ × F` that are, on `U₁` and `U₂`, those of `g(u₁, du₁)`, `g(u₂, du₂)` oriented to increasing `x⁰`. The two
orientations agree with no hypothesis. The second development is asked to be globally hyperbolic, as the first; Theorem 4.79 there asks it only
of the m-developments. -/
theorem IsForwardCausalityOf.frontierStaysIn {D₁ D₂ : Causal.Causality (ℝ × F)} (hsub : IsSubluminal g)
    (hD₁ : IsForwardCausalityOf g D₁ u₁ U₁) (hD₂ : IsForwardCausalityOf g D₂ u₂ U₂)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu₁ : ContDiffOn ℝ 3 u₁ U₁)
    (hG₁ : D₁.GloballyHyperbolicOn U₁) (hS₁ : D₁.IsCauchySurfaceOn U₁ S) (hG₂ : D₂.GloballyHyperbolicOn U₂)
    (hS₂ : D₂.IsCauchySurfaceOn U₂ S) {O : Opens (ℝ × F)}
    (hO : D₁.IsCommonDevelopment S U₁ U₂ (fun O : Opens (ℝ × F) ↦ EqOn u₁ u₂ O) O) :
    D₁.FrontierStaysIn U₁ S O ((U₁ ⊓ U₂ : Opens (ℝ × F)) : Set (ℝ × F)) := by
  haveI := FiniteDimensional.proper ℝ F
  obtain ⟨h₁, σ₁, hσ₁, e₁⟩ := hD₁
  obtain ⟨h₂, σ₂, hσ₂, e₂⟩ := hD₂
  rw [Causal.Causality.globallyHyperbolicOn_iff_toSubtype] at hG₁ hG₂
  rw [Causal.Causality.isCauchySurfaceOn_iff_toSubtype] at hS₁ hS₂
  rw [e₁] at hG₁ hS₁
  rw [e₂] at hG₂ hS₂
  have e := (Causal.LocalCausality.restrict_toSubtype_eq_iff_extend _).1 e₁
  have hk : (metric h₁).AgreeOn (metric h₂) O := agreeOn_metric hO.agree
  have key := TimeOrientation.frontierStaysIn (σ₁ := σ₁) (σ₂ := σ₂) (L := ((U₁ ⊓ U₂ : Opens (ℝ × F)) : Set (ℝ × F)))
    (metric_isCkMetric h₁ hg (by norm_num; exact hu₁)) hG₁ hS₁ hG₂ hS₂ hO.le
    (Causal.Causality.isCauchySurfaceOn_of_agree (fun N hN x y ↦ (e N (hN.trans (hO.le.trans inf_le_left)) x y).1)
      hO.cauchy) hk
    (fun x a b hx ↦ sameFutureOn_of_fst_pos (hsub.isSubluminalOn h₁) hσ₁ hσ₂ hk x a b hx.2) (fun _ hx ↦ hO.subset hx.1)
    le_rfl fun _ _ ↦ connectedComponentIn_subset _ _
  have hJ : ∀ A : Set (ℝ × F), D₁.Jplus U₁ A = σ₁.ambientCausality.Jplus U₁ A ∧
      D₁.Jminus U₁ A = σ₁.ambientCausality.Jminus U₁ A := fun A ↦
    ⟨by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl x z).1,
      by ext z; exact exists_congr fun x ↦ and_congr_right fun _ ↦ (e U₁ le_rfl z x).1⟩
  intro q hq
  rw [(hJ _).1, (hJ _).2, (hJ _).1, (hJ _).2]
  exact key q hq

end Subluminal

end Quasilinear

end Lorentz
