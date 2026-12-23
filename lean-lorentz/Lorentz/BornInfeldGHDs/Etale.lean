import Lorentz.BornInfeldGHDs.Theorems
import Lorentz.QuasilinearLocal
import Causal.ErsEtaleMghd

/-!
# Two developments that differ, glued: the example of ERS 1802.03020, Theorem 3.45, on the development over the plane

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `ghd_02_19.tex:560` (Theorem 3.45), `:850–852` (the development over the background).

`Causal.ers_theorem_3_45_etale` (lean-causal) takes two developments of the same data and a common development `A`, and glues them along `A`. Its hypotheses are proved here:

* `WaveData.ers_theorem_3_45_etale`: for the equation (4.61) with `g`, `F` smooth and `g` subluminal, and two globally hyperbolic developments that differ at `x`; `A` is the
  component of `U₁ ∩ U₂` that contains `S`.
* `BornInfeld.instance_ers_theorem_3_45_etale`: for the two developments of Theorem 3.45. The glued space is Hausdorff, causal, with Cauchy surface `S`; its projection to the plane is not
  injective, and the glued solution is not a function on the plane.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

universe u v w

section General

variable {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {g : ℝ → ((ℝ × X) →L[ℝ] ℝ) → (ℝ × X) →L[ℝ] (ℝ × X) →L[ℝ] ℝ}

/-- The chronological relation follows the solution too, for a subluminal `g`. -/
theorem waveCausality_causalityFollowsLt (hsub : IsSubluminal g) : Causal.CausalityFollowsLt (waveCausality hsub) := by
  have key : ∀ ⦃u v : ℝ × X → ℝ⦄ ⦃W : Opens (ℝ × X)⦄, EqOn u v W → ∀ O ≤ W, ∀ x y,
      (waveCausality hsub u).lt O x y → (waveCausality hsub v).lt O x y := by
    intro u v W huv O hO x y hxy
    set H := sSup {U | IsHyperbolicOn g u U}
    have hxy' : (waveCausality hsub u).lt (O ⊓ H) x y := Causal.LocalCausality.extend_lt_inf hxy
    have h1 : IsHyperbolicOn g u (O ⊓ H) :=
      ⟨fun x hx ↦ (isHyperbolicOn_sSup g u).lorentz x hx.2, (isHyperbolicOn_sSup g u).continuousOn.mono fun _ hx ↦ hx.2⟩
    have huv' : EqOn u v (O ⊓ H : Opens (ℝ × X)) := fun x hx ↦ huv (hO hx.1)
    exact (waveCausality hsub v).lt_mono inf_le_left
      (((waveCausality_isForwardCausalityOf hsub h1).agree hsub (waveCausality_isForwardCausalityOf hsub (h1.congr huv'))
        le_rfl le_rfl huv' le_rfl x y).2.1 hxy')
  exact fun u v W huv O hO x y ↦ ⟨key huv O hO x y, key huv.symm O hO x y⟩

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig] [PreconnectedSpace Sig] {F : ℝ → ((ℝ × X) →L[ℝ] ℝ) → ℝ} {D : WaveData g K Sig} {U₁ U₂ : Opens (ℝ × X)}
  {u₁ u₂ : ℝ × X → ℝ}

open Causal Causal.EtaleGluing in
/-- **Two globally hyperbolic developments of the same data that differ at `x`, glued along the component `A` of `U₁ ∩ U₂` that contains `S`**, for a subluminal
equation (4.61), `g` and `F` smooth: `u₁ = u₂` on `A`; the glued space `E` is Hausdorff, causal, of two pieces, with Cauchy surface `S`; `x ∉ A`; the projection
`E → ℝ × X` is not injective, and the glued solution does not descend to a function on `ℝ × X`. The hypotheses of `Causal.ers_theorem_3_45_etale` are proved. -/
theorem WaveData.ers_theorem_3_45_etale (hsub : IsSubluminal g) (hg : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ g p.1 p.2))
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ((ℝ × X) →L[ℝ] ℝ) ↦ F p.1 p.2)) (hd₁ : D.IsGHD F U₁ u₁) (hd₂ : D.IsGHD F U₂ u₂) {s₀ : ℝ × X}
    (hs₀ : s₀ ∈ D.surface) {x : ℝ × X} (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) (hne : u₁ x ≠ u₂ x) :
    let h₁ := componentOpens_inf_subset_left U₁ U₂ s₀
    let h₂ := componentOpens_inf_subset_right U₁ U₂ s₀
    let C := gluedCausality h₁ h₂ (waveCausality hsub u₁) (waveCausality hsub u₂)
    ∃ hu : EqOn u₁ u₂ (componentOpens (U₁ ⊓ U₂) s₀), T2Space (EtaleGluing h₁ h₂) ∧ C.TwoPiece (sheet₁ h₁ h₂) (sheet₂ h₁ h₂) ∧ C.IsCausal ∧
      C.IsCauchySurface (lift h₁ h₂ D.surface) ∧ x ∉ componentOpens (U₁ ⊓ U₂) s₀ ∧ ¬ Function.Injective (proj h₁ h₂) ∧
      ¬ ∃ v : ℝ × X → ℝ, glue h₁ h₂ u₁ u₂ hu = v ∘ proj h₁ h₂ := by
  intro h₁ h₂ C
  haveI := FiniteDimensional.proper ℝ X
  obtain ⟨⟨hle, hA, hu⟩, -⟩ := ers_theorem_4_64_component_smooth hg hF hd₁ hd₂ hs₀
  obtain ⟨e₁, g₁⟩ := (D.isGHD_iff hsub hg).1 hd₁
  obtain ⟨e₂, g₂⟩ := (D.isGHD_iff hsub hg).1 hd₂
  have hT2 : T2Space (EtaleGluing h₁ h₂) :=
    t2Space_connectedComponentIn U₁.isOpen U₂.isOpen (show s₀ ∈ (U₁ : Set (ℝ × X)) ∩ U₂ from ⟨hd₁.2.1 hs₀, hd₂.2.1 hs₀⟩)
  have harc : ∀ {U u}, D.IsGHD F U u → (waveCausality hsub u).CausallyArcConnectedOn U := fun h ↦
    (waveCausality_isForwardCausalityOf hsub (WaveData.Solves.isHyperbolicOn hg h.1)).isCausalityOf.causallyArcConnectedOn
  obtain ⟨k1, k2, k3, k4, k5, -, k6, k7⟩ := Causal.ers_theorem_3_45_etale e₁ e₂ (waveCausality_causalityFollows hsub)
    (waveCausality_causalityFollowsLt hsub) h₁ h₂ ⟨hle, hA.2.1, hu, ((D.isGHD_iff hsub hg).1 hA).1.cauchy⟩
    ((t2Space_iff (componentOpens (U₁ ⊓ U₂) s₀).isOpen).1 hT2) (fun _ _ h h' ↦ g₁.1 h h') (fun _ _ h h' ↦ g₂.1 h h') (harc hd₁) (harc hd₂) hx₁ hx₂ hne
  exact ⟨hu, k1, k2, k3, k4, k5, k6, k7⟩

end General

namespace BornInfeld

open Causal Causal.EtaleGluing in
/-- **The two developments of Theorem 3.45, glued along the component of `U_a ∩ U_b` that contains `{x⁰ = 0}`**: every hypothesis of
`Causal.ers_theorem_3_45_etale` is proved. -/
theorem instance_ers_theorem_3_45_etale : ∃ (D : WaveData (biForm 1) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)) (Φa Φb : ℝ × ℝ → ℝ),
    D.surface = {x | x.1 = 0} ∧ D.IsGHD (fun _ _ ↦ 0) Ua Φa ∧ D.IsGHD (fun _ _ ↦ 0) Ub Φb ∧
    let h₁ := componentOpens_inf_subset_left Ua Ub ((0, 0) : ℝ × ℝ)
    let h₂ := componentOpens_inf_subset_right Ua Ub ((0, 0) : ℝ × ℝ)
    let C := gluedCausality h₁ h₂ (waveCausality (biForm_isSubluminal one_pos) Φa) (waveCausality (biForm_isSubluminal one_pos) Φb)
    ∃ hu : EqOn Φa Φb (componentOpens (Ua ⊓ Ub) ((0, 0) : ℝ × ℝ)), T2Space (EtaleGluing h₁ h₂) ∧ C.TwoPiece (sheet₁ h₁ h₂) (sheet₂ h₁ h₂) ∧
      C.IsCausal ∧ C.IsCauchySurface (lift h₁ h₂ D.surface) ∧ ¬ Function.Injective (proj h₁ h₂) ∧
      ¬ ∃ v : ℝ × ℝ → ℝ, glue h₁ h₂ Φa Φb hu = v ∘ proj h₁ h₂ := by
  obtain ⟨D, Ua, Ub, Φa, Φb, hS, -, -, ha, hb, x, hx, hne⟩ := ers_theorem_3_45
  obtain ⟨hu, k1, k2, k3, k4, -, k5⟩ := WaveData.ers_theorem_3_45_etale (biForm_isSubluminal one_pos) (contDiff_biForm 1 ∞) contDiff_const ha hb
    (s₀ := (0, 0)) (by rw [hS]; rfl) hx.1 hx.2 hne
  exact ⟨D, Ua, Ub, Φa, Φb, hS, ha, hb, hu, k1, k2, k3, k4, k5⟩

end BornInfeld

end Quasilinear

end Lorentz
