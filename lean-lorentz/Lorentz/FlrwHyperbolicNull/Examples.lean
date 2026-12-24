import Lorentz.FlrwHyperbolicNull.Geodesic

/-!
# An instance for `a(t) = t`: a null corner that goes round a missing point

Programme target T-loc-flrw-hyperbolic-null (`programme/roadmap.toml`; layer 3, model `flrw`), part 3. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

**`milne_null_instance`**: `x = (1, 0)`, `z = (e, sinh(1) e₁)`, `y = (e², 0)`, `U` the spacetime without the point `(e, 0)` of the line from `x` to `y`. `x ≤_U z ≤_U y` along null rays, neither step is `≪`, and `x ≪_U y`.
There is a null geodesic from `x` to `z`, and none of its points is in `I⁺(x)`: the hypotheses of `flrw_hyp_hasLocalNullCones` and of `flrw_hyp_null_not_lt` are satisfied together with their conclusions.

## Hypothesis checklist

| hypothesis tested | here |
|---|---|
| `x ≤_U y`, `x ≪ y`, `U ≠ ⊤` | ✓ |
| a null geodesic from `x` | ✓ |

## SCOPE (disclosed)

* The open set is not that of a boundary chart.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Module Function
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe w

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The conformal time of `a(t) = t` is `log`. -/
theorem conformalTime_id {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : flrwConformalTime id s t = Real.log (t / s) := by
  simp only [flrwConformalTime, id]; exact integral_inv_of_pos hs ht

/-- The time `exp s`. -/
def expTime (s : ℝ) : posLine := ⟨Real.exp s, Real.exp_pos s⟩

theorem conformalTime_expTime (s t : ℝ) : flrwConformalTime id (expTime s) (expTime t) = t - s := by
  refine (conformalTime_id (Real.exp_pos s) (Real.exp_pos t)).trans ?_
  rw [← Real.exp_sub, Real.log_exp]

theorem hypW_sinh {e : V} (he : ‖e‖ = 1) (r : ℝ) : hypW (Real.sinh r • e) = Real.cosh r := by
  rw [hypW, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, add_comm, ← Real.cosh_sq, Real.sqrt_sq (Real.cosh_pos r).le]

/-- **An instance**, `a(t) = t`, `d ≥ 1`. The points are `x = (1, 0)`, `z = (e, sinh(1) e₁)`, `y = (e², 0)`, and `U` is the spacetime without the point `m = (e, 0)`, which is on the line `t ↦ (t, 0)` from `x` to `y`.
In `U`, `x ≤_U z ≤_U y`, along two null rays: neither `x ≪ z` nor `z ≪ y`. As `x ≪ y`, also `x ≪_U y`. Besides, a null geodesic goes from `x` to `z`, and none of its points is in `I⁺(x)`. -/
theorem milne_null_instance [FiniteDimensional ℝ V] {e₁ : V} (he : ‖e₁‖ = 1) :
    let τ := flrwHyp V (a := id) continuousOn_id fun _ ht ↦ ht
    let x : posLine × V := (expTime 0, 0)
    let m : posLine × V := (expTime 1, 0)
    let z : posLine × V := (expTime 1, Real.sinh 1 • e₁)
    let y : posLine × V := (expTime 2, 0)
    let U : Opens (posLine × V) := ⟨{m}ᶜ, isOpen_compl_singleton⟩
    τ.causality.lt ⊤ x m ∧ τ.causality.lt ⊤ m y ∧ τ.causality.le U x z ∧ τ.causality.le U z y ∧ ¬ τ.causality.lt ⊤ x z ∧ ¬ τ.causality.lt ⊤ z y ∧ τ.causality.lt U x y ∧
      ∃ γ, τ.IsNullGeodesicOn γ (Icc 0 1) ∧ γ 0 = x ∧ γ 1 = z ∧ ∀ t ∈ Icc (0 : ℝ) 1, ¬ τ.causality.lt ⊤ x (γ t) := by
  intro τ x m z y U
  have hW : hypW (Real.sinh 1 • e₁) = Real.cosh 1 := hypW_sinh he 1
  have hexp : ∀ {s t : ℝ}, s < t → expTime s < expTime t := fun h ↦ Real.exp_lt_exp.2 h
  have hle := fun x y ↦ flrw_hyp_le_iff (V := V) ordConnected_posLine (ha := (continuousOn_id : ContinuousOn (id : ℝ → ℝ) posLine)) (ha0 := fun _ ht ↦ ht) x y
  have hlt := fun x y ↦ flrw_hyp_lt_iff (V := V) ordConnected_posLine (ha := (continuousOn_id : ContinuousOn (id : ℝ → ℝ) posLine)) (ha0 := fun _ ht ↦ ht) x y
  have hxz : τ.causality.le ⊤ x z := (hle x z).2 ⟨(hexp one_pos).le, by
    rw [conformalTime_expTime, hypCosh_zero_left, hW, sub_zero]⟩
  have hzy : τ.causality.le ⊤ z y := (hle z y).2 ⟨(hexp one_lt_two).le, by
    rw [conformalTime_expTime, hypCosh_comm, hypCosh_zero_left, hW]; norm_num⟩
  have hnxz : ¬ τ.causality.lt ⊤ x z := fun h ↦ by
    have := ((hlt x z).1 h).2
    rw [conformalTime_expTime, hypCosh_zero_left, hW, sub_zero] at this; exact lt_irrefl _ this
  have hnzy : ¬ τ.causality.lt ⊤ z y := fun h ↦ by
    have := ((hlt z y).1 h).2
    rw [conformalTime_expTime, hypCosh_comm, hypCosh_zero_left, hW] at this; norm_num at this
  have hrest : ∀ {s t : ℝ}, s < t → τ.causality.lt ⊤ (expTime s, (0 : V)) (expTime t, 0) := fun h ↦ (hlt _ _).2 ⟨hexp h, by
    rw [conformalTime_expTime, hypCosh_self]; exact Real.one_lt_cosh.2 (sub_pos.2 h).ne'⟩
  have hz0 : Real.sinh 1 • e₁ ≠ 0 := smul_ne_zero (Real.sinh_pos_iff.2 one_pos).ne' fun h ↦ by rw [h, norm_zero] at he; exact zero_ne_one he
  have hxzU : τ.causality.le U x z := causality_le_of_forall_mem τ.causality_causallyArcConnected hxz fun p _ h2 (h3 : p = m) ↦ by
    rw [h3] at h2; exact hz0 (flrwTime_eq_of_le h2).symm
  have hzyU : τ.causality.le U z y := causality_le_of_forall_mem τ.causality_causallyArcConnected hzy fun p h2 _ (h3 : p = m) ↦ by
    rw [h3] at h2; exact hz0 (flrwTime_eq_of_le h2)
  refine ⟨hrest one_pos, hrest one_lt_two, hxzU, hzyU, hnxz, hnzy, flrw_hyp_hasLocalNullCones ordConnected_posLine U x y (τ.causality.le_trans hxzU hzyU) (hrest two_pos), ?_⟩
  have hg : (flrwMetric posLine (hypMetric V) (a := id) continuousOn_id fun _ ht ↦ ht).IsCkMetric 2 := flrwMetric_isCkMetric _ _ (isCkForm_hypMetric 2) contDiffOn_id
  obtain ⟨γ, hγ, -, h0, h1⟩ := TimeOrientation.exists_isNullGeodesicOn_of_le_of_not_lt (τ := τ) hg hxz (fun h ↦ hz0 (congrArg Prod.snd h).symm) hnxz
  exact ⟨γ, hγ, h0, h1, fun t ht ↦ h0 ▸ flrw_hyp_null_not_lt ordConnected_posLine contDiffOn_id hγ ht⟩

end WarpedProduct

end Lorentz
