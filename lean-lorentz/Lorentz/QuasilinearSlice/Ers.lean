import Lorentz.QuasilinearSlice.Restart

/-!
# ERS, Theorem 4.64 and its corollaries, for the solutions of an equation with local uniqueness

Programme target T-loc-quasilinear-slice (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:850`, `:858–912`, `:914–928`,
`:959–963`, `:988–991`, `:1001–1022`.

> Let $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two globally hyperbolic developments of (4.61) arising from the same
> initial data given on a connected hypersurface $S \subseteq \R^{d+1}$. Assume that $U_1 \cap U_2$ is connected. Then $u_1$ and
> $u_2$ agree on $U_1 \cap U_2$. (Theorem 4.64)

The theorems `…_of_restart` of `Lorentz.QuasilinearFrontier.Ers`, with `hstep` proved by `Restart`: `hstay` and `hstep` are both gone.

* `ers_theorem_4_64_of_uniqueNear` (with the first part of Remark 4.67), `ers_remark_4_67_of_uniqueNear`,
  `ers_corollary_4_68_of_uniqueNear`, `_4_69_`, `_4_71_`, `_4_73_`, `ers_theorem_4_75_eqOn_of_uniqueNear`: `S` a Cauchy surface in ETT's sense.
* `ers_theorem_4_64_component_of_uniqueNear`: a component of `U₁ ∩ U₂` in place of `U₁ ∩ U₂`, which need not be connected (`:850`).
* `ers_theorem_4_64_timelike_of_uniqueNear`: `S` a spacelike hypersurface, Cauchy for the inextendible timelike curves.
* The same theorems for the developments of initial data, in the paper's words: `Developments`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g` smooth | ✓ carried; Lorentzian along the solutions only |
| `F` smooth, `F(0, 0) = 0` | ⚠ not asked; through `UniqueNear` only |
| two globally hyperbolic developments | ✓ solutions on `U₁`, `U₂`, globally hyperbolic for `g(uᵢ, duᵢ)` with Cauchy surface `S`. The data enter through `hlocal` only |
| `S` connected | ✓ preconnected; connected in 4.71, not used in 4.67 |
| `U₁ ∩ U₂` connected | ✓ carried in 4.64, 4.67; proved in 4.71, 4.73 (`Lorentz.Quasilinear.ers_lemma_4_70`, `ers_lemma_4_72`) |
| Prop 4.63 | ⚠ named: `hlocal`, a common development exists |
| the uniqueness theorem that Prop 4.63 cites, on the slice | ⚠ named: `UniqueNear g F`; proved for `g` and `F` smooth, see `Smooth` |
| `S` achronal for Minkowski (4.73) | ⚠ strengthened: acausal (OQ-41 (c), DEC-161) |
| 4.75: the integral curves of `N` | ⚠ named: `hmeet`, a component of `Dᵢ ∩ Dⱼ` meets `S`; `hσ`, the time orientations agree on `S` |

## SCOPE (disclosed)

* Theorem 4.75 is here the agreement of given local developments only; the existence of a development, from local existence, is in `Lorentz.QuasilinearExistence`.
* In 4.75 each `Dᵢ` has `S` as Cauchy surface: the trace of `S` on `Dᵢ`, the paper's `S_p`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u w w'

private theorem natCast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top

section Two

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ : Opens V} {S : Set V}
  {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂}
  (hU : UniqueNear g F) (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
  (hs₁ : IsSolution g F U₁ u₁) (hs₂ : IsSolution g F U₂ u₂)
  (σ₁ : TimeOrientation (metric h₁)) (σ₂ : TimeOrientation (metric h₂))
  (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
  (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
include hU hg hs₁ hs₂ hG₁ hS₁ hG₂ hS₂

/-- **ERS Theorem 4.64 and the first part of Remark 4.67 for the solutions of (4.61)**, `S` a Cauchy surface in ETT's sense. Steps 2 to 5
of the proof are proved, for an equation with local uniqueness `UniqueNear g F`. What is left is `hlocal`, Prop 4.63. -/
theorem ers_theorem_4_64_of_uniqueNear (hS : IsPreconnected S) (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) ∧
      IsGreatest {O | σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O}
        (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn (U₁ ⊓ U₂) ∧
      σ₁.ambientCausality.CausallyConvexIn ((U₁ ⊓ U₂ : Opens V) : Set V) U₁ :=
  ers_theorem_4_64_of_restart σ₁ σ₂ (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
    hG₁ hS₁ hG₂ hS₂ hS hconn hlocal fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO

/-- **ERS Remark 4.67, second part**: the points of `U₁ ∩ U₂` in the future of `S` in `U₁` are in the future of `S` in `U₂`; similarly for
the past. The time orientations agree at the points of `S`. -/
theorem ers_remark_4_67_of_uniqueNear (hσ : σ₁.SameFutureOn σ₂ S)
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    ∀ x ∈ U₁ ⊓ U₂, (x ∈ σ₁.ambientCausality.Jplus U₁ S → x ∈ σ₂.ambientCausality.Jplus U₂ S) ∧
      (x ∈ σ₁.ambientCausality.Jminus U₁ S → x ∈ σ₂.ambientCausality.Jminus U₂ S) :=
  ers_remark_4_67_of_restart σ₁ σ₂ (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
    hG₁ hS₁ hG₂ hS₂ hσ hconn hlocal fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO

/-- **ERS Corollary 4.68**: developments that disagree somewhere on `U₁ ∩ U₂` have a disconnected overlap. -/
theorem ers_corollary_4_68_of_uniqueNear (hS : IsPreconnected S)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O)
    (hx : ∃ x ∈ U₁ ⊓ U₂, u₁ x ≠ u₂ x) : ¬ IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V) :=
  ers_corollary_4_68_of_restart σ₁ σ₂ (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
    hG₁ hS₁ hG₂ hS₂ hS hlocal (fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO) hx

/-- **ERS Corollary 4.71** ((4.62), superluminal included). -/
theorem ers_corollary_4_71_of_uniqueNear {T : V → V} (hT : ContDiff ℝ 1 T) (hgT : IsTimelikeField g T)
    (hS : IsConnected S) (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂)
    (honce : ∀ I γ, IsMaximalIntegralCurve T I γ → (γ '' I ∩ S).Subsingleton)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) :=
  ers_corollary_4_71_of_restart σ₁ σ₂ (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
    hG₁ hS₁ hG₂ hS₂ hT hgT hS hSU₁ hSU₂ honce hlocal
    fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO

/-- **The component of `U₁ ∩ U₂` that contains `S` is the maximal common development** (`ghd_02_19.tex:850`: « if `U₁ ∩ U₂` is
disconnected, the same argument shows that the domain `W` of the MCGHD equals the connected component of `U₁ ∩ U₂` that contains `S` »), and
the solutions agree on it. It is the variation of Remark 4.67 that the proof of Theorem 4.82 uses. -/
theorem ers_theorem_4_64_component_of_uniqueNear (hS : IsPreconnected S) (s₀ : V)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
      (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ (Causal.componentOpens (U₁ ⊓ U₂) s₀) ∧
      IsGreatest {O | σ₁.ambientCausality.IsCommonDevelopment S U₁ (Causal.componentOpens (U₁ ⊓ U₂) s₀)
        (fun O : Opens V ↦ EqOn u₁ u₂ O) O} (Causal.componentOpens (U₁ ⊓ U₂) s₀) ∧
      σ₁.ambientCausality.GloballyHyperbolicOn (Causal.componentOpens (U₁ ⊓ U₂) s₀) ∧
      σ₁.ambientCausality.CausallyConvexIn (Causal.componentOpens (U₁ ⊓ U₂) s₀ : Set V) U₁ := by
  have hle := Causal.componentOpens_le (U₁ ⊓ U₂) s₀
  have hA : U₁ ⊓ Causal.componentOpens (U₁ ⊓ U₂) s₀ = Causal.componentOpens (U₁ ⊓ U₂) s₀ :=
    inf_eq_right.2 (hle.trans inf_le_left)
  have key := ers_theorem_4_64 (U₂ := Causal.componentOpens (U₁ ⊓ U₂) s₀) (u₂ := u₂) σ₁
    (hg.of_le (natCast_le_infty 1)) (hs₁.contDiffOn.of_le (natCast_le_infty 2)) hG₁ hS₁
    (by rw [hA]; exact isPreconnected_connectedComponentIn) hlocal
    (fun _ hO ↦ IsCausalityOf.frontierStaysIn_component (isCausalityOf_ambientCausality σ₁)
      (isCausalityOf_ambientCausality σ₂) (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
      (σ₁.ambientCausality_globallyHyperbolicOn_iff.2 hG₁) (σ₁.ambientCausality_isCauchySurfaceOn_iff.2 hS₁)
      (σ₂.ambientCausality_globallyHyperbolicOn_iff.2 hG₂) (σ₂.ambientCausality_isCauchySurfaceOn_iff.2 hS₂) hS s₀ hO)
    (fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ (hs₂.mono (hle.trans inf_le_right)) σ₁ hG₁ hS₁ hO)
  rwa [hA] at key

end Two

/-! ### `S` a Cauchy surface of the timelike curves -/

/-- **ERS Theorem 4.64 for the solutions of (4.61), `S` a spacelike hypersurface met once by every inextendible timelike curve** of
`U₁` and of `U₂` (O'Neill's Cauchy hypersurface), given by its embeddings `κ₁`, `κ₂`. With the data, in the words of the paper:
`WaveData.ers_theorem_4_64_printed`. -/
theorem ers_theorem_4_64_timelike_of_uniqueNear {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₁ u₂ : V → ℝ}
    {U₁ U₂ : Opens V} {S : Set V}
    {h₁ : IsHyperbolicOn g u₁ U₁} {h₂ : IsHyperbolicOn g u₂ U₂} (σ₁ : TimeOrientation (metric h₁))
    (σ₂ : TimeOrientation (metric h₂)) (hU : UniqueNear g F)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hs₁ : IsSolution g F U₁ u₁) (hs₂ : IsSolution g F U₂ u₂)
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hG₂ : σ₂.causality.GloballyHyperbolic) (hS : IsPreconnected S)
    {H : Type w} [NormedAddCommGroup H] [NormedSpace ℝ H] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace H Sig]
    [IsManifold 𝓘(ℝ, H) 1 Sig] {κ₁ : Sig → U₁} {κ₂ : Sig → U₂}
    (hκs₁ : (metric h₁).IsSpacelikeHypersurface H κ₁) (hκ₁ : IsEmbedding κ₁) (hr₁ : range (fun x ↦ (κ₁ x).1) = S)
    (hκs₂ : (metric h₂).IsSpacelikeHypersurface H κ₂) (hκ₂ : IsEmbedding κ₂) (hr₂ : range (fun x ↦ (κ₂ x).1) = S)
    (hS₁ : σ₁.IsTimelikeCauchyOn ∞ ⊤ (range κ₁)) (hS₂ : σ₂.IsTimelikeCauchyOn ∞ ⊤ (range κ₂))
    (hconn : IsPreconnected ((U₁ ⊓ U₂ : Opens V) : Set V))
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens V) := by
  haveI := FiniteDimensional.proper ℝ V
  have hS₁' : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S) := by
    have e : Subtype.val ⁻¹' S = range κ₁ := by
      rw [← hr₁, show range (fun x ↦ (κ₁ x).1) = Subtype.val '' range κ₁ from range_comp Subtype.val κ₁,
        preimage_image_eq _ Subtype.val_injective]
    rw [e]
    exact (hκs₁.isTimelikeCauchyOn_iff hκ₁ (metric_isCkMetric h₁ hg (hs₁.contDiffOn.of_le (by rfl))) (W := ⊤)
      (subset_univ _) (Causal.Causality.globallyHyperbolicOn_top.2 hG₁)).1 hS₁
  exact ers_theorem_4_64_of_restart_timelike σ₁ σ₂ (m := ⊤) (by simp) (n := ∞) (by rfl) hg
    (hs₁.contDiffOn.of_le (by rfl)) (hs₂.contDiffOn.of_le (by rfl)) hG₁ hG₂ hS hκs₁ hκ₁ hr₁ hκs₂ hκ₂ hr₂ hS₁ hS₂ hconn
    hlocal fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁' hO

/-! ### Corollary 4.69, Theorem 4.75 -/

/-- **ERS Corollary 4.69**, `u₁` a solution on all of `V`. -/
theorem ers_corollary_4_69_of_uniqueNear {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₁ u₂ : V → ℝ} {U₂ : Opens V} {S : Set V}
    {h₁ : IsHyperbolicOn g u₁ ⊤} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂)) (hU : UniqueNear g F)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hs₁ : IsSolution g F ⊤ u₁) (hs₂ : IsSolution g F U₂ u₂)
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS : IsPreconnected S) (hSU₂ : S ⊆ U₂)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S ⊤ U₂ (fun O : Opens V ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ U₂ :=
  ers_corollary_4_69_of_restart σ₁ σ₂ (hg.of_le (natCast_le_infty 2))
    (contDiffOn_univ.1 (hs₁.contDiffOn.of_le (natCast_le_infty 3))) hG₁ hS₁ hG₂ hS₂ hS hSU₂ hlocal fun _ hO ↦ by
      have h := sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO
      rwa [top_inf_eq] at h

/-- **ERS Theorem 4.75, the agreement of the local developments**: `(Dᵢ, wᵢ)` solutions of (4.61), each globally hyperbolic with
Cauchy surface `S`. The restart in the components of the overlaps is proved. For a component `A` of `Dᵢ ∩ Dⱼ` there remain: `A`
meets `S`, and Prop 4.63 on `S ∩ A`. -/
theorem ers_theorem_4_75_eqOn_of_uniqueNear {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ} {S : Set V} {ι : Type*} {D : ι → Opens V}
    {w : ι → V → ℝ} {h : ∀ i, IsHyperbolicOn g (w i) (D i)} (σ : ∀ i, TimeOrientation (metric (h i)))
    (hU : UniqueNear g F) (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hw : ∀ i, IsSolution g F (D i) (w i)) (hG : ∀ i, (σ i).causality.GloballyHyperbolic)
    (hS : ∀ i, (σ i).causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hσ : ∀ i j, (σ i).SameFutureOn (σ j) S)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (S ∩ Causal.componentOpens (D i ⊓ D j) x).Nonempty)
    (hlocal : ∀ i j, i ≠ j → ∀ x ∈ D i ⊓ D j, (σ i).ambientCausality.LocalUniqueness
      (S ∩ Causal.componentOpens (D i ⊓ D j) x) (Causal.componentOpens (D i ⊓ D j) x)
      (fun O : Opens V ↦ EqOn (w i) (w j) O)) (i j : ι) :
    EqOn (w i) (w j) (D i ⊓ D j : Opens V) ∧ (σ i).ambientCausality.IsCauchySurfaceOn (D i ⊓ D j) S :=
  ers_theorem_4_75_eqOn_of_restart σ (hg.of_le (natCast_le_infty 2)) (fun i ↦ (hw i).contDiffOn.of_le (natCast_le_infty 3))
    hG hS hσ hmeet hlocal (fun i j _ x _ _ hO ↦ sliceRestart_isDevelopmentIn hU hg (hw i)
      ((hw j).mono ((Causal.componentOpens_le _ x).trans inf_le_right)) (σ i) (hG i) (hS i)
      ((Causal.componentOpens_le _ x).trans inf_le_left) hO) i j

/-! ### Corollary 4.73 -/

section Subluminal

set_option maxSynthPendingDepth 3

/-- **ERS Corollary 4.73 for the solutions of a subluminal (4.61).** -/
theorem ers_corollary_4_73_of_uniqueNear {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ} {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ} {S : Set (ℝ × X)}
    {u₁ u₂ : ℝ × X → ℝ} {U₁ U₂ : Opens (ℝ × X)} {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁))
    {h₂ : IsHyperbolicOn g u₂ U₂} (σ₂ : TimeOrientation (metric h₂)) (hU : UniqueNear g F) (hs : IsSubluminalOn g u₂ U₂)
    (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hs₁ : IsSolution g F U₁ u₁)
    (hs₂ : IsSolution g F U₂ u₂)
    (hG₁ : σ₁.causality.GloballyHyperbolic) (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hG₂ : σ₂.causality.GloballyHyperbolic) (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S))
    (hS : IsPreconnected S) (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂) (hacausal : (minkowskiTime X).causality.IsAcausal S)
    (hmU₁ : (minkowskiTime X).causality.IsCauchySurfaceOn U₁ S)
    (hlocal : ∃ O, σ₁.ambientCausality.IsCommonDevelopment S U₁ U₂ (fun O : Opens _ ↦ EqOn u₁ u₂ O) O) :
    EqOn u₁ u₂ (U₁ ⊓ U₂ : Opens (ℝ × X)) :=
  ers_corollary_4_73_of_restart σ₁ σ₂ hs (hg.of_le (natCast_le_infty 2)) (hs₁.contDiffOn.of_le (natCast_le_infty 3))
    hG₁ hS₁ hG₂ hS₂ hS hSU₁ hSU₂ hacausal hmU₁ hlocal
    fun _ hO ↦ sliceRestart_isCommonDevelopment hU hg hs₁ hs₂ σ₁ hG₁ hS₁ hO

end Subluminal

end Quasilinear

end Lorentz
