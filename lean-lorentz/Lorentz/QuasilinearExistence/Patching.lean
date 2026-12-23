import Lorentz.SubluminalMughd
import Lorentz.QuasilinearLocal
import Lorentz.TimelikeLines

/-!
# Local solutions patch to a globally hyperbolic development

Programme target T-loc-quasilinear-existence (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:1011–1022`, the proof of Theorem 4.75.

* `WaveData.HasLocalSolutions F D`: near each point of `S` there is a solution that takes the data `D`.
* `WaveData.exists_isGHD_of_hasLocalSolutions`: **then `D` has a GHD**, if `g(u, du)` is time-orientable for each smooth `u`, on each open set where it is Lorentzian.
* `Causal.Causality.surface_inter_component_nonempty`: `A₁, A₂ ⊆ B` with the Cauchy surface `S`, all three: every component of `A₁ ∩ A₂` meets `S`.

## The proof, and the paper's

Here: `W p` is a globally hyperbolic neighbourhood of `p` with a solution `u p`, and contains the ball of radius `3 r p`; `O p`, in the ball of radius `r p`, is one on which
every solution with the data is `u p` (`WaveData.exists_localDevelopment_forall`). If `O p` meets `O q` and `r q ≤ r p`, then `O q ⊆ W p`; so `u p` is a solution on
`O q`, and `u p = u q` there. In `W p` the component of a point `x` of `O p ∩ O q` meets `S`: a causal curve of `O p` between `S` and `x` stays in `O q`. So `S` is a Cauchy
surface of `O p ∩ O q`, and the union is globally hyperbolic (`Causal.Causality.globallyHyperbolicOn_iSup`).

The paper extends a normal field `N` of `S`, takes a tubular neighbourhood, and patches on it any local developments on which `N` is timelike; the integral curves of `N` show that
a component of an overlap meets `S`, and Theorem 4.64 and the domains of dependence give `u_p = u_q` there (`:1014–1021`). That the union is globally hyperbolic is not argued at
`:1021`. Here the local developments are first made small, and neither `N` nor a tubular neighbourhood is used.

## Hypothesis checklist

| paper | here |
|---|---|
| `g`, `F` smooth | ✓ |
| `S` a hypersurface | ✓ embedded, without boundary; connected, closed ⚠ not asked |
| a GHD of the data on a small `S_p` (`:1012`) | ⚠ weakened: a solution near `p` with the data; no global hyperbolicity |
| time orientation: not mentioned | ⚠ named: `hor`; proved in `Orientation` for `g` Lorentz metric valued |

## SCOPE (disclosed)

* The union is a GHD for one time orientation, as `IsGHD` asks.
* `ambient_of_eqOn` is `WaveData.IsGHD.ambient` for two functions that are equal on the open set, and with no data.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz.Quasilinear

universe u v w

section Transfer

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₁ u₂ : V → ℝ} {U₁ U₂ O : Opens V}

omit [FiniteDimensional ℝ V] in
/-- On a connected open set where two solutions are equal, global hyperbolicity and the Cauchy surfaces do not depend on the solution, nor on the time
orientation. -/
theorem ambient_of_eqOn {h₁ : IsHyperbolicOn g u₁ U₁} (σ₁ : TimeOrientation (metric h₁)) {h₂ : IsHyperbolicOn g u₂ U₂}
    (σ₂ : TimeOrientation (metric h₂)) (hO₁ : O ≤ U₁) (hO₂ : O ≤ U₂) (hu : EqOn u₁ u₂ O) (hO : IsPreconnected (O : Set V)) {S : Set V}
    (hG : σ₂.ambientCausality.GloballyHyperbolicOn O) (hC : σ₂.ambientCausality.IsCauchySurfaceOn O S) :
    σ₁.ambientCausality.GloballyHyperbolicOn O ∧ σ₁.ambientCausality.IsCauchySurfaceOn O S := by
  have hk : (metric h₁).AgreeOn (metric h₂) O := agreeOn_metric hu
  have key : ∀ τ : TimeOrientation (metric h₂), σ₁.SameFutureOn τ O → τ.ambientCausality.GloballyHyperbolicOn O →
      τ.ambientCausality.IsCauchySurfaceOn O S → σ₁.ambientCausality.GloballyHyperbolicOn O ∧
        σ₁.ambientCausality.IsCauchySurfaceOn O S := fun τ hτ a b ↦ by
    have e : ∀ N ≤ O, ∀ x y, τ.ambientCausality.le N x y ↔ σ₁.ambientCausality.le N x y := fun N hN x y ↦
      (ambientCausality_iff_of_eqOn σ₁ τ hO₁ hO₂ hu (fun z hz ↦ ⟨z, mem_connectedComponentIn hz,
        (sameOrientationAt_iff_sameFutureOn σ₁ τ (hO₁ hz) (hO₂ hz) (field_eqOn hu hz)).2 fun x a b hx ↦ hτ x a b (hx ▸ hz)⟩) hN x y).1.symm
    exact ⟨Causal.Causality.globallyHyperbolicOn_of_agree (e O le_rfl) a, Causal.Causality.isCauchySurfaceOn_of_agree e b⟩
  rcases TimeOrientation.sameFutureOn_or_reverse (σ₁ := σ₁) (σ₂ := σ₂) hO subset_rfl (le_inf hO₁ hO₂) hk with H | H
  · exact key σ₂ H hG hC
  · refine key σ₂.reverse H ?_ ?_ <;> rw [σ₂.reverse_ambientCausality]
    exacts [Causal.Causality.dual_globallyHyperbolicOn.2 hG, Causal.Causality.dual_isCauchySurfaceOn.2 hC]

end Transfer

/-- **Two open sets `A₁`, `A₂` with Cauchy surface `S` in an open `B` with Cauchy surface `S`: every component of `A₁ ∩ A₂` meets `S`.** -/
theorem _root_.Causal.Causality.surface_inter_component_nonempty {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    {C : Causal.Causality M} {A₁ A₂ B : Opens M} {S : Set M} (hanti : ∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y)
    (hB : C.JoinedByCurvesOn B) (h₁B : A₁ ≤ B) (h₂B : A₂ ≤ B) (hJ₁ : C.JoinedByCurvesOn A₁) (h₁ : C.IsCauchySurfaceOn A₁ S)
    (h₂ : C.IsCauchySurfaceOn A₂ S) (hS : C.IsCauchySurfaceOn B S) {x : M} (hx : x ∈ A₁ ⊓ A₂) :
    (S ∩ connectedComponentIn (A₁ ⊓ A₂ : Opens M) x).Nonempty := by
  -- the future case, for any causality
  have key : ∀ C : Causal.Causality M, (∀ ⦃x y : M⦄, C.le B x y → C.le B y x → x = y) → C.JoinedByCurvesOn B → C.JoinedByCurvesOn A₁ →
      C.IsCauchySurfaceOn A₂ S → C.IsCauchySurfaceOn B S → x ∈ C.Jplus A₁ S →
      (S ∩ connectedComponentIn (A₁ ⊓ A₂ : Opens M) x).Nonempty := by
    rintro C hanti hB hJ₁ h₂ hS ⟨s, hs, hsx⟩
    obtain ⟨γ, hγ, rfl, rfl⟩ := hJ₁ hsx
    have hγ' : C.CausalCurveIn A₁ (Icc 0 1) γ := hγ.causalCurveIn_Icc zero_le_one
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ A₁ ⊓ A₂ := fun t ht ↦ by
      have a : C.le A₁ (γ 0) (γ t) := hγ.le_of_le le_rfl ht.1 ht.2
      have b : C.le A₁ (γ t) (γ 1) := hγ.le_of_le ht.1 ht.2 le_rfl
      exact ⟨C.le_mem_right a, C.le_mem_left (Causal.Causality.le_of_le_of_mem_Jplus hanti hB h₂B h₂ hS
        ⟨γ 0, hs, C.le_mono h₁B a⟩ hx.2 (C.le_mono h₁B b))⟩
    have hcont : ContinuousOn γ (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hγ
    refine ⟨γ 0, hs, (isPreconnected_Icc.image γ hcont).subset_connectedComponentIn ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩ ?_
      ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hmem t ht
  rcases h₁.mem_Jplus_union_Jminus hx.1 with h | h
  · exact key C hanti hB hJ₁ h₂ hS h
  · exact key C.dual (fun _ _ a b ↦ hanti b a) (Causal.Causality.dual_joinedByCurvesOn.2 hB) (Causal.Causality.dual_joinedByCurvesOn.2 hJ₁)
      (Causal.Causality.dual_isCauchySurfaceOn.2 h₂) (Causal.Causality.dual_isCauchySurfaceOn.2 hS) h

namespace WaveData

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {F : ℝ → (V →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {D : WaveData g K Sig}

variable (F) in
/-- **Local solutions of the data `D`**: near each point of `S` there is a solution that takes the data. -/
def HasLocalSolutions (D : WaveData g K Sig) : Prop := ∀ p, ∃ (W : Opens V) (u : V → ℝ), D.emb p ∈ W ∧ D.Solves F W u

variable (hg : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ g p.1 p.2)) (hF : ContDiff ℝ ∞ (fun p : ℝ × (V →L[ℝ] ℝ) ↦ F p.1 p.2))
include hg hF

/-- **ERS Theorem 4.75 from local solutions**, when `g(u, du)` is time-orientable on every open set where it is Lorentzian. -/
theorem exists_isGHD_of_hasLocalSolutions
    (hor : ∀ (U : Opens V) (u : V → ℝ) (h : IsHyperbolicOn g u U), ContDiffOn ℝ ∞ u U → Nonempty (TimeOrientation (metric h)))
    (hloc : D.HasLocalSolutions F) : ∃ U u, D.IsGHD F U u := by
  haveI := FiniteDimensional.proper ℝ V
  have hU := smoothUniqueNear V g F hg hF
  have hhyp : ∀ {U : Opens V} {u : V → ℝ}, D.Solves F U u → IsHyperbolicOn g u U := fun h ↦ h.1.isHyperbolicOn hg.continuous
  -- the patches: `W p` large, `O p` small
  have patch : ∀ p : Sig, ∃ (W O : Opens V) (u : V → ℝ) (r : ℝ) (k : IsHyperbolicOn g u W) (σ : TimeOrientation (metric k)),
      0 < r ∧ Metric.ball (D.emb p) (3 * r) ⊆ W ∧ (O : Set V) ⊆ Metric.ball (D.emb p) r ∧ D.emb p ∈ O ∧ D.Solves F W u ∧
      σ.ambientCausality.GloballyHyperbolicOn W ∧ σ.ambientCausality.IsCauchySurfaceOn W D.surface ∧ IsPreconnected (O : Set V) ∧
      σ.ambientCausality.GloballyHyperbolicOn O ∧ σ.ambientCausality.IsCauchySurfaceOn O D.surface ∧
      ∀ v, D.Solves F O v → EqOn u v O := by
    intro p
    obtain ⟨W₀, u, hp₀, hs₀⟩ := hloc p
    obtain ⟨σ₀⟩ := hor W₀ u (hhyp hs₀) hs₀.1.contDiffOn
    obtain ⟨W, hpW, hWW₀, hWc, hWG, hWC, -⟩ := exists_localDevelopment_forall hU hg σ₀ hs₀ hp₀
    have hs := D.solves_solutionRestricts hWW₀ hs₀
    obtain ⟨σ⟩ := hor W u (hhyp hs) hs.1.contDiffOn
    obtain ⟨a, b⟩ := ambient_of_eqOn σ σ₀ le_rfl hWW₀ (fun _ _ ↦ rfl) hWc hWG hWC
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 W.isOpen _ hpW
    let B : Opens V := W ⊓ ⟨Metric.ball (D.emb p) (ε / 3), Metric.isOpen_ball⟩
    have hsB := D.solves_solutionRestricts (inf_le_left : B ≤ W) hs
    obtain ⟨σB⟩ := hor B u (hhyp hsB) hsB.1.contDiffOn
    obtain ⟨O, hpO, hOB, hOc, hOG, hOC, hO⟩ := exists_localDevelopment_forall hU hg σB hsB (p := p)
      ⟨hpW, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨c, d⟩ := ambient_of_eqOn σ σB (hOB.trans inf_le_left) hOB (fun _ _ ↦ rfl) hOc hOG hOC
    have e : ∀ {N : Opens V}, σ.ambientCausality.IsCauchySurfaceOn N (D.surface ∩ N) → σ.ambientCausality.IsCauchySurfaceOn N D.surface :=
      fun {N} h I c hc ↦ by
        obtain ⟨x, hx, hx'⟩ := h I c hc
        refine ⟨x, ⟨hx.1, hx.2.1⟩, fun y hy ↦ hx' y ⟨hy.1, hy.2, ?_⟩⟩
        obtain ⟨t, ht, rfl⟩ := hy.1
        exact hc.1.mem ht
    exact ⟨W, O, u, ε / 3, hhyp hs, σ, by positivity, by rwa [mul_div_cancel₀ ε three_ne_zero], fun x hx ↦ (hOB hx).2, hpO, hs, a, e b, hOc, c, e d, hO⟩
  choose W O u r k σ hr hball hOr hpO hs hWG hWC hOc hOG hOC hO using patch
  have hOW : ∀ p, O p ≤ W p := fun p x hx ↦ hball p (Metric.ball_subset_ball (by linarith [hr p]) (hOr p hx))
  -- if `O p` and `O q` meet and `r q ≤ r p`, then `O q ⊆ W p`, so `u p = u q` on `O q`
  have near : ∀ p q, r q ≤ r p → ∀ x ∈ O p ⊓ O q, O q ≤ W p := fun p q hpq x hx y hy ↦ by
    refine hball p ?_
    have h1 := Metric.mem_ball.1 (hOr p hx.1)
    have h2 := Metric.mem_ball.1 (hOr q hx.2)
    have h3 := Metric.mem_ball.1 (hOr q hy)
    have h4 := dist_triangle4 y (D.emb q) x (D.emb p)
    rw [dist_comm (D.emb q) x] at h4
    exact Metric.mem_ball.2 (by linarith)
  have agree : ∀ p q, r q ≤ r p → ∀ x ∈ O p ⊓ O q, EqOn (u p) (u q) (O q) := fun p q hpq x hx ↦
    (hO q _ (D.solves_solutionRestricts (near p q hpq x hx) (hs p))).symm
  have agree' : ∀ p q, EqOn (u p) (u q) (O p ⊓ O q : Opens V) := fun p q x hx ↦ by
    rcases le_total (r q) (r p) with h | h
    exacts [agree p q h x hx hx.2, (agree q p h x ⟨hx.2, hx.1⟩ hx.1).symm]
  -- one function
  classical
  let v : V → ℝ := fun x ↦ if hx : ∃ p, x ∈ O p then u hx.choose x else 0
  have hv : ∀ p, EqOn (u p) v (O p) := fun p x hx ↦ by
    have hx' : ∃ p, x ∈ O p := ⟨p, hx⟩
    simp only [v, dif_pos hx']
    exact agree' p _ ⟨hx, hx'.choose_spec⟩
  have hsO : ∀ p, D.Solves F (O p) v := fun p ↦ D.solves_solutionLocal (hv p) (D.solves_solutionRestricts (hOW p) (hs p))
  have hsol : D.Solves F (⨆ p, O p) v := by
    have := D.solves_solutionsGlue (F := F) (range O) v
    rcases isEmpty_or_nonempty Sig with h | h
    · refine ⟨⟨?_, ?_, ?_⟩, fun p ↦ h.elim p⟩
      · intro x hx; obtain ⟨p, -⟩ := Opens.mem_iSup.1 hx; exact h.elim p
      · intro x hx; obtain ⟨p, -⟩ := Opens.mem_iSup.1 hx; exact h.elim p
      · intro x hx; obtain ⟨p, -⟩ := Opens.mem_iSup.1 hx; exact h.elim p
    · have := this (range_nonempty O) (by rintro _ ⟨i, rfl⟩; exact hsO i)
      rwa [sSup_range] at this
  have kU := hhyp hsol
  obtain ⟨ρ⟩ := hor _ v kU hsol.1.contDiffOn
  have H := fun p ↦ ambient_of_eqOn ρ (σ p) (le_iSup O p) (hOW p) (hv p).symm (hOc p) (hOG p) (hOC p)
  -- every component of an overlap meets `S`
  have hmeet' : ∀ p q, r q ≤ r p → ∀ x ∈ O p ⊓ O q, (D.surface ∩ connectedComponentIn (O p ⊓ O q : Opens V) x).Nonempty := fun p q hpq x hx ↦ by
    have hq := near p q hpq x hx
    exact Causal.Causality.surface_inter_component_nonempty (hWG p).1 ((σ p).ambientCausality_causallyArcConnectedOn _).joinedByCurvesOn
      (hOW p) hq ((σ p).ambientCausality_causallyArcConnectedOn _).joinedByCurvesOn (hOC p)
      (ambient_of_eqOn (σ p) (σ q) hq (hOW q) (agree p q hpq x hx) (hOc q) (hOG q) (hOC q)).2 (hWC p) hx
  have hmeet : ∀ p q, p ≠ q → ∀ x ∈ O p ⊓ O q, (D.surface ∩ Causal.componentOpens (O p ⊓ O q) x).Nonempty := fun p q _ x hx ↦ by
    rcases le_total (r q) (r p) with h | h
    · exact hmeet' p q h x hx
    · have := hmeet' q p h x ⟨hx.2, hx.1⟩
      rwa [inf_comm] at this
  have kO : ∀ p, IsHyperbolicOn g v (O p) := fun p ↦ hhyp (hsO p)
  let τ : ∀ p, TimeOrientation (metric (kO p)) := fun p ↦ ρ.restrictOfLE (le_iSup O p)
  have pair := ers_theorem_4_75_eqOn_of_data hg hF D τ hsO
    (fun p ↦ (ρ.restrictOfLE_globallyHyperbolic_iff (le_iSup O p)).2 (H p).1)
    (fun p ↦ (τ p).ambientCausality_isCauchySurfaceOn_iff.1 ((ρ.restrictOfLE_isCauchySurfaceOn_iff (le_iSup O p) le_rfl).2 (H p).2))
    (fun p q x a b _ ↦ ρ.timelike ⟨x, le_iSup O p a⟩) hmeet
  have hlip := (metric_isCkMetric kU hg (hsol.1.contDiffOn.of_le (by rfl))).isLocallyLipschitz_of_one_le
    (show ((1 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top)
  obtain ⟨-, c, d⟩ := Causal.Causality.globallyHyperbolicOn_iSup O (ρ.ambientCausality_absolutelyMinimalOn _) (fun p ↦ (H p).1)
    (fun _ ↦ ρ.ambientCausality_causallyArcConnectedOn _) (fun _ ↦ ρ.ambientCausality_pushUpOn hlip _)
    (fun p O' hO' ↦ ρ.ambientCausality_chronalNeighboursOn O' (hO'.trans (le_iSup O p))) (fun p ↦ (H p).2)
    fun p q ↦ (ρ.restrictOfLE_isCauchySurfaceOn_iff (le_iSup O p) inf_le_left).1 (pair p q).2
  refine ⟨_, v, isGHD_of_isCauchySurfaceOn hg ρ hsol le_rfl ?_ d c⟩
  rintro _ ⟨p, rfl⟩
  exact le_iSup O p (hpO p)

end WaveData

end Lorentz.Quasilinear
