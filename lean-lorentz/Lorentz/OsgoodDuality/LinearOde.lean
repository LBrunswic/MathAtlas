import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Order.Interval.Set.ProjIcc

/-!
# Linear differential equations with continuous coefficients have global solutions

Programme target `T-lor-osgood-duality`, step 3. `OsgoodDuality.exists_linearOde`: for `L` and `b` continuous on `ℝ`, in finite dimension, with
`b = 0` on `]-∞, 0]`, the equation `z' = L z + b` has a solution on `ℝ` which is `0` on `]-∞, 0]`.

mathlib has Picard-Lindelöf for a bounded field on a ball only. Here the field is truncated on a large cube, where it is bounded and Lipschitz, and the
lemma of Grönwall shows that the solution does not leave the cube.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped NNReal

noncomputable section

namespace Lorentz.OsgoodDuality

/-- The truncation of a vector on a cube. -/
private def trunc {m : ℕ} (R : ℝ) (hR : -R ≤ R) (x : Fin m → ℝ) : Fin m → ℝ := fun i ↦ projIcc (-R) R hR (x i)

private theorem trunc_lipschitz {m : ℕ} (R : ℝ) (hR : -R ≤ R) : LipschitzWith 1 (trunc (m := m) R hR) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  exact (abs_projIcc_sub_projIcc hR).trans ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist x y i))

private theorem trunc_of_norm_le {m : ℕ} {R : ℝ} (hR : -R ≤ R) {x : Fin m → ℝ} (h : ‖x‖ ≤ R) : trunc R hR x = x := by
  funext i
  have h1 := abs_le.1 ((norm_le_pi_norm x i).trans h)
  simp [trunc, projIcc_of_mem hR h1]

private theorem norm_trunc_le {m : ℕ} {R : ℝ} (hR : -R ≤ R) (h0 : 0 ≤ R) (x : Fin m → ℝ) : ‖trunc R hR x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg h0).2 fun i ↦ abs_le.2 (projIcc (-R) R hR (x i)).2

private theorem norm_trunc_le_norm {m : ℕ} {R : ℝ} (hR : -R ≤ R) (h0 : 0 ≤ R) (x : Fin m → ℝ) : ‖trunc R hR x‖ ≤ ‖x‖ := by
  have h1 := (trunc_lipschitz (m := m) R hR).dist_le_mul x 0
  rwa [trunc_of_norm_le hR (x := 0) (by simpa using h0), dist_zero_right, dist_zero_right, NNReal.coe_one, one_mul] at h1

private theorem exists_Icc_aux {m : ℕ} {L : ℝ → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {b : ℝ → Fin m → ℝ} (hL : Continuous L) (hb : Continuous b)
    {α β : ℝ} (hαβ : α ≤ β) :
    ∃ z : ℝ → Fin m → ℝ, z α = 0 ∧ ∀ t ∈ Icc α β, HasDerivWithinAt z (L t (z t) + b t) (Icc α β) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn hL.continuousOn
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn hb.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM α ⟨le_rfl, hαβ⟩)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB α ⟨le_rfl, hαβ⟩)
  -- the radius of the cube, from the lemma of Grönwall
  obtain ⟨R, hR0, hR⟩ : ∃ R, 0 ≤ R ∧ ∀ t ∈ Icc α β, gronwallBound 0 M B (t - α) ≤ R := by
    refine ⟨max 0 (gronwallBound 0 M B (β - α)), le_max_left _ _, fun t ht ↦ le_max_of_le_right ?_⟩
    exact gronwallBound_mono le_rfl hB0 hM0 (by linarith [ht.2])
  have hRR : -R ≤ R := by linarith
  let f : ℝ → (Fin m → ℝ) → Fin m → ℝ := fun t x ↦ L t (trunc R hRR x) + b t
  have hP : IsPicardLindelof f (⟨α, le_rfl, hαβ⟩ : Icc α β) 0 ⟨(M * R + B) * (β - α), by have := sub_nonneg.2 hαβ; positivity⟩ 0
      ⟨M * R + B, by positivity⟩ ⟨M, hM0⟩ := by
    refine ⟨fun t ht ↦ ?_, fun x _ ↦ ?_, fun t ht x _ ↦ ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
      simp only [f, dist_add_right]
      rw [dist_eq_norm, ← map_sub]
      refine ((L t).le_opNorm _).trans (mul_le_mul (hM t ht) ?_ (norm_nonneg _) hM0)
      simpa [dist_eq_norm] using (trunc_lipschitz (m := m) R hRR).dist_le_mul x y
    · exact ((hL.clm_apply continuous_const).add hb).continuousOn
    · refine (norm_add_le _ _).trans (add_le_add ?_ (hB t ht))
      exact ((L t).le_opNorm _).trans (mul_le_mul (hM t ht) (norm_trunc_le hRR hR0 x) (norm_nonneg _) hM0)
    · simp [max_eq_left (sub_nonneg.2 hαβ)]
      exact le_rfl
  obtain ⟨z, hz0, hz⟩ := hP.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨z, hz0, fun t ht ↦ ?_⟩
  have hbd : ‖z t‖ ≤ R := by
    refine (norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := fun t ↦ f t (z t)) (δ := 0) (K := M) (ε := B)
      (fun t ht ↦ (hz t ht).continuousWithinAt) (fun t ht ↦ ?_) (by simp [show z α = 0 from hz0]) (fun t ht ↦ ?_) t ht).trans (hR t ht)
    · exact (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    · have ht' := Ico_subset_Icc_self ht
      refine (norm_add_le _ _).trans (add_le_add ?_ (hB t ht'))
      exact ((L t).le_opNorm _).trans (mul_le_mul (hM t ht') (norm_trunc_le_norm hRR hR0 _) (norm_nonneg _) hM0)
  have := hz t ht
  simpa only [f, trunc_of_norm_le hRR hbd] using this

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniqueness, from the left end. -/
private theorem unique_aux {L : ℝ → E →L[ℝ] E} {b : ℝ → E} (hL : Continuous L) {α β : ℝ} {z z' : ℝ → E}
    (hz : ∀ t ∈ Icc α β, HasDerivWithinAt z (L t (z t) + b t) (Icc α β) t)
    (hz' : ∀ t ∈ Icc α β, HasDerivWithinAt z' (L t (z' t) + b t) (Icc α β) t) (h0 : z α = z' α) : EqOn z z' (Icc α β) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn hL.continuousOn
  refine ODE_solution_unique_of_mem_Icc_right (v := fun t x ↦ L t x + b t) (s := fun _ ↦ univ) (K := M.toNNReal) (fun t ht ↦ ?_)
    (fun t ht ↦ (hz t ht).continuousWithinAt) (fun t ht ↦ ?_) (fun _ _ ↦ trivial)
    (fun t ht ↦ (hz' t ht).continuousWithinAt) (fun t ht ↦ ?_) (fun _ _ ↦ trivial) h0
  · refine (LipschitzWith.of_dist_le_mul fun x y ↦ ?_).lipschitzOnWith
    have h1 := hM t (Ico_subset_Icc_self ht)
    rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub, Real.coe_toNNReal _ ((norm_nonneg _).trans h1)]
    exact ((L t).le_opNorm _).trans (by gcongr)
  · exact (hz t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  · exact (hz' t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

private theorem exists_Icc [FiniteDimensional ℝ E] {L : ℝ → E →L[ℝ] E} {b : ℝ → E} (hL : Continuous L) (hb : Continuous b)
    {α β : ℝ} (hαβ : α ≤ β) :
    ∃ z : ℝ → E, z α = 0 ∧ ∀ t ∈ Icc α β, HasDerivWithinAt z (L t (z t) + b t) (Icc α β) t := by
  let Φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  obtain ⟨z, hz0, hz⟩ := exists_Icc_aux (L := fun t ↦ (Φ : E →L[ℝ] _) ∘L L t ∘L (Φ.symm : _ →L[ℝ] E)) (b := fun t ↦ Φ (b t))
    (by fun_prop) (Φ.continuous.comp hb) hαβ
  refine ⟨fun t ↦ Φ.symm (z t), by simp [hz0], fun t ht ↦ ?_⟩
  have := (Φ.symm : _ →L[ℝ] E).hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
  simpa [Function.comp_def] using this

/-- **The global solution of a linear equation**, `0` in the past when the second member is. -/
theorem exists_linearOde [FiniteDimensional ℝ E] {L : ℝ → E →L[ℝ] E} {b : ℝ → E} (hL : Continuous L) (hb : Continuous b)
    (hb0 : ∀ t ≤ 0, b t = 0) :
    ∃ z : ℝ → E, (∀ t ≤ 0, z t = 0) ∧ ∀ t, HasDerivAt z (L t (z t) + b t) t := by
  choose y hy0 hy using fun n : ℕ ↦ exists_Icc hL hb (show (-1 : ℝ) ≤ n by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hyn : ∀ n, ∀ t ∈ Icc (-1 : ℝ) 0, y n t = 0 := by
    intro n
    have hs : Icc (-1 : ℝ) 0 ⊆ Icc (-1) n := Icc_subset_Icc_right n.cast_nonneg
    refine unique_aux (z' := fun _ ↦ 0) hL (fun t ht ↦ (hy n t (hs ht)).mono hs) (fun t ht ↦ ?_) (hy0 n)
    simpa [hb0 t ht.2] using hasDerivWithinAt_const t (Icc (-1 : ℝ) 0) (0 : E)
  have hnm : ∀ n m : ℕ, n ≤ m → EqOn (y m) (y n) (Icc (-1) n) := by
    intro n m hnm
    have hs : Icc (-1 : ℝ) n ⊆ Icc (-1) m := Icc_subset_Icc_right (by exact_mod_cast hnm)
    exact unique_aux hL (fun t ht ↦ (hy m t (hs ht)).mono hs) (hy n) ((hy0 m).trans (hy0 n).symm)
  have hnm' : ∀ n m : ℕ, ∀ t : ℝ, -1 ≤ t → t ≤ n → t ≤ m → y n t = y m t := by
    intro n m t h1 h2 h3
    rcases le_total n m with h | h
    · exact (hnm n m h ⟨h1, h2⟩).symm
    · exact hnm m n h ⟨h1, h3⟩
  let z : ℝ → E := fun t ↦ if t ≤ 0 then 0 else y ⌈t⌉₊ t
  have hz0 : ∀ t ≤ 0, z t = 0 := fun t ht ↦ if_pos ht
  have hzn : ∀ n : ℕ, ∀ t : ℝ, -1 ≤ t → t ≤ n → z t = y n t := by
    intro n t h1 h2
    rcases le_or_gt t 0 with h | h
    · rw [hz0 t h, hyn n t ⟨h1, h⟩]
    · simp only [z, if_neg (not_le.2 h)]
      exact hnm' _ _ t h1 (Nat.le_ceil t) h2
  refine ⟨z, hz0, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with h | h
  · rw [hz0 t h.le, hb0 t h.le, map_zero, add_zero]
    refine (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs using hz0 s (mem_Iio.1 hs).le
  · obtain ⟨n, hn⟩ := exists_nat_gt t
    have h1 := (hy n t ⟨by linarith, hn.le⟩).hasDerivAt (Icc_mem_nhds (by linarith) hn)
    rw [hzn n t (by linarith) hn.le]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < t by linarith) hn] with s hs using hzn n s hs.1.le hs.2.le

/-- The same, backward: a solution which is `0` on `[T, ∞[` when the second member is. -/
theorem exists_linearOde_backward [FiniteDimensional ℝ E] {L : ℝ → E →L[ℝ] E} {b : ℝ → E} {T : ℝ} (hL : Continuous L) (hb : Continuous b)
    (hb0 : ∀ t, T ≤ t → b t = 0) :
    ∃ y : ℝ → E, (∀ t, T ≤ t → y t = 0) ∧ ∀ t, HasDerivAt y (L t (y t) + b t) t := by
  have hc : Continuous fun s : ℝ ↦ T - s := by fun_prop
  obtain ⟨z, hz0, hz⟩ := exists_linearOde (L := fun s ↦ -L (T - s)) (b := fun s ↦ -b (T - s)) (hL.comp hc).neg (hb.comp hc).neg
    (fun s hs ↦ by rw [hb0 _ (by linarith), neg_zero])
  refine ⟨fun t ↦ z (T - t), fun t ht ↦ hz0 _ (by linarith), fun t ↦ ?_⟩
  refine ((hz (T - t)).scomp t ((hasDerivAt_id t).const_sub T)).congr_deriv ?_
  rw [sub_sub_cancel, neg_apply, ← neg_add, smul_neg, neg_smul, one_smul, neg_neg]

/-- A system of two linear equations, backward. -/
theorem exists_linearSystem_backward [FiniteDimensional ℝ E] {L₁ L₂ : ℝ → (E × E) →L[ℝ] E} {b : ℝ → E} {T : ℝ} (h₁ : Continuous L₁)
    (h₂ : Continuous L₂) (hb : Continuous b) (hb0 : ∀ t, T ≤ t → b t = 0) :
    ∃ x y : ℝ → E, (∀ t, T ≤ t → x t = 0) ∧ (∀ t, HasDerivAt x (L₁ t (x t, y t)) t) ∧ ∀ t, HasDerivAt y (L₂ t (x t, y t) + b t) t := by
  obtain ⟨z, hz0, hz⟩ := exists_linearOde_backward (E := E × E)
    (L := fun t ↦ ContinuousLinearMap.inl ℝ E E ∘L L₁ t + ContinuousLinearMap.inr ℝ E E ∘L L₂ t) (b := fun t ↦ (0, b t)) (T := T)
    ((continuous_const.clm_comp h₁).add (continuous_const.clm_comp h₂)) (continuous_const.prodMk hb) (fun t ht ↦ by rw [hb0 t ht]; rfl)
  refine ⟨fun t ↦ (z t).1, fun t ↦ (z t).2, fun t ht ↦ by simp [hz0 t ht], fun t ↦ ?_, fun t ↦ ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv (by simp)
  · exact ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t (hz t)).congr_deriv (by simp)

end Lorentz.OsgoodDuality
