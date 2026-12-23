import Lorentz.SchwarzschildDivergence.Theorem

/-!
# Curves of the Schwarzschild exterior to which Proposition 4.14 applies, one for each case

Programme target T-loc-schw-exterior-divergence (`programme/roadmap.toml`; layer 3, model `schwarzschild`). No label: instances of the hypotheses of `schwprop:LengthToInfty`
(Sbierski, arXiv 1507.00601, Proposition 4.14, `InexSchwarzschild2.tex:1000–1074`), for every `d ≥ 3`, `m > 0` and every angle `θ`.

* `ext_rest_divergence`: the observer at rest at any radius `r > r₊`, `s ↦ (s, r, θ)` over `[0, ∞)`: Case 2.
* `ext_outgoing_divergence`: `s ↦ (2 r^*(ρ(s)), ρ(s), θ)`, `ρ(s) = r₊ + e^s`, over `[0, ∞)`: here `r → ∞`, Case 1.
* `ext_rest_divergence_Ico`: the observer at rest over `[-1, 0)`, `s ↦ (-1/s, r, θ)`: the form of Theorem 4.10.

Each states that the curve is future-directed timelike, that `v^* → ∞` along it, and the conclusion.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `γ` future-directed timelike with `v^* → ∞` | proved of the curves |

## SCOPE (disclosed)

* The curves are of fixed angle.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable {d : ℕ} {m : ℝ} [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {c r : ℝ}

theorem nontrivial_Ici_zero : (Ici (0 : ℝ)).Nontrivial := ⟨0, by simp, 1, by simp, zero_ne_one⟩

/-- **An instance of Case 2**: the observer at rest, `s ↦ (s, r, θ)`. -/
theorem ext_rest_divergence (hc : 0 ≤ c) (hr : rPlus d m < r) (θ : Sph d) :
    (extTime d m).IsFutureDirectedCurve ∞ (Ici 0) (fun s ↦ ((⟨(s, r), hr⟩, θ) : Exterior d m)) ∧ Tendsto (fun s ↦ vStar d m c (s, r)) atTop atTop ∧
      Tendsto (fun s ↦ (extTime d m).lorentzDist ∞ (⟨(0, r), hr⟩, θ) (⟨(s, r), hr⟩, θ)) atTop (𝓝 ⊤) := by
  have h1 := ext_rest_isFutureDirectedCurve (n := ∞) (by simp) ordConnected_Ici nontrivial_Ici_zero θ hr
  have h2 : Tendsto (fun s ↦ vStar d m c (s, r)) atTop atTop := by
    change Tendsto (fun s ↦ s + rStar d m c r) atTop atTop
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  exact ⟨h1, h2, tendsto_lorentzDist_exterior (by simp) hc h1 h2⟩

omit hd hm in
theorem rPlus_lt_add_exp (s : ℝ) : rPlus d m < rPlus d m + Real.exp s := lt_add_of_pos_right _ (Real.exp_pos s)

/-- **An instance of Case 1**: `s ↦ (2 r^*(ρ), ρ, θ)` with `ρ = r₊ + e^s`; `r → ∞` along it. -/
theorem ext_outgoing_divergence (hc : 0 ≤ c) (θ : Sph d) :
    let γ : ℝ → Exterior d m := fun s ↦ (⟨(2 * rStar d m c (rPlus d m + Real.exp s), rPlus d m + Real.exp s), rPlus_lt_add_exp s⟩, θ)
    (extTime d m).IsFutureDirectedCurve ∞ (Ici 0) γ ∧ Tendsto (fun s ↦ (γ s).1.1.2) atTop atTop ∧ Tendsto (fun s ↦ vStar d m c (γ s).1.1) atTop atTop ∧
      Tendsto (fun s ↦ (extTime d m).lorentzDist ∞ (γ 0) (γ s)) atTop (𝓝 ⊤) := by
  intro γ
  have hρ : ∀ s, HasDerivAt (fun s ↦ rPlus d m + Real.exp s) (Real.exp s) s := fun s ↦ (Real.hasDerivAt_exp s).const_add _
  have hα : ∀ s, HasDerivAt (fun s ↦ 2 * rStar d m c (rPlus d m + Real.exp s)) (2 * ((D d m (rPlus d m + Real.exp s))⁻¹ * Real.exp s)) s := fun s ↦
    (HasDerivAt.comp (h₂ := rStar d m c) s (hasDerivAt_rStar hc (rPlus_pos.trans (rPlus_lt_add_exp s)) (rPlus_lt_add_exp s).ne') (hρ s)).const_mul 2
  have hρs : ContDiffOn ℝ ∞ (fun s ↦ rPlus d m + Real.exp s) (Ici 0) := (contDiff_const.add Real.contDiff_exp).contDiffOn
  have h1 : (extTime d m).IsFutureDirectedCurve ∞ (Ici 0) γ := by
    refine ext_isFutureDirectedCurve_of_hasDerivAt (by simp) ordConnected_Ici nontrivial_Ici_zero θ rPlus_lt_add_exp
      (contDiffOn_const.mul ((contDiffOn_rStar hc).comp hρs fun s _ ↦ ⟨rPlus_pos.trans (rPlus_lt_add_exp s), (rPlus_lt_add_exp s).ne'⟩)) hρs (fun s _ ↦ hα s) (fun s _ ↦ hρ s) (fun s _ ↦ ?_) fun s _ ↦ ?_
    · have := D_pos (rPlus_lt_add_exp (d := d) (m := m) s); positivity
    · have h2 := D_pos (rPlus_lt_add_exp (d := d) (m := m) s)
      have h3 := Real.exp_pos s
      generalize D d m (rPlus d m + Real.exp s) = D' at h2
      have h4 : D' * (2 * (D'⁻¹ * Real.exp s)) ^ 2 = 4 * (D'⁻¹ * Real.exp s ^ 2) := by field_simp; ring
      rw [h4]
      have : 0 < D'⁻¹ * Real.exp s ^ 2 := by positivity
      linarith
  have h2 : Tendsto (fun s ↦ rPlus d m + Real.exp s) atTop atTop := tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop
  have h3 : Tendsto (fun s ↦ vStar d m c (γ s).1.1) atTop atTop :=
    (((tendsto_rStar_atTop hc).comp h2).const_mul_atTop (show (0 : ℝ) < 3 by norm_num)).congr fun s ↦ by
      change 3 * rStar d m c (rPlus d m + Real.exp s) = 2 * rStar d m c (rPlus d m + Real.exp s) + rStar d m c (rPlus d m + Real.exp s); ring
  exact ⟨h1, h2, h3, tendsto_lorentzDist_exterior (by simp) hc h1 h3⟩

/-- **An instance over `[-1, 0)`**: the observer at rest, `s ↦ (-1/s, r, θ)`. -/
theorem ext_rest_divergence_Ico (hc : 0 ≤ c) (hr : rPlus d m < r) (θ : Sph d) :
    let γ : ℝ → Exterior d m := fun s ↦ (⟨(-s⁻¹, r), hr⟩, θ)
    (extTime d m).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ ∧ Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop ∧
      ∀ s₀ ∈ Ico (-1 : ℝ) 0, Tendsto (fun s ↦ (extTime d m).lorentzDist ∞ (γ s₀) (γ s)) (𝓝[<] 0) (𝓝 ⊤) := by
  intro γ
  have h1 : (extTime d m).IsFutureDirectedCurve ∞ (Ico (-1) 0) γ := by
    refine ext_isFutureDirectedCurve_of_hasDerivAt (α' := fun s ↦ (s ^ 2)⁻¹) (ρ' := fun _ ↦ 0) (by simp) ordConnected_Ico ⟨-1, by simp, -1 / 2, by norm_num, by norm_num⟩ θ (fun _ ↦ hr)
      (contDiffOn_id.inv fun s hs ↦ hs.2.ne).neg contDiffOn_const (fun s hs ↦ ?_) (fun s _ ↦ hasDerivAt_const s r) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · simpa using (hasDerivAt_inv hs.2.ne).fun_neg
    · have := hs.2.ne; positivity
    · have := hs.2.ne
      have h2 := D_pos hr
      have : 0 < D d m r * (s ^ 2)⁻¹ ^ 2 := by positivity
      simpa using this
  have h2 : Tendsto (fun s ↦ vStar d m c (γ s).1.1) (𝓝[<] 0) atTop := by
    change Tendsto (fun s : ℝ ↦ -s⁻¹ + rStar d m c r) (𝓝[<] 0) atTop
    exact tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero)
  exact ⟨h1, h2, tendsto_lorentzDist_exterior_Ico (by simp) hc h1 h2⟩

end Schwarzschild
end Lorentz
