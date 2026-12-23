import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Extending a curve of class C^n beyond the end of its interval

Pure analysis for T-loc-c0-cone-sandwich (`programme/roadmap.toml`). No label is marked. The footnote of the proof of
Sbierski 1507.00601, Lemma 2.4 (`InexSchwarzschild2.tex:286`), straightens a curve that is smooth on `(-ε, 0]`, near
its end `0`; its map `F` needs the curve on both sides of `0`. Here is the extension.

* `exists_contDiff_iteratedDeriv_eq`: **Borel's lemma** on the line: a smooth function with given derivatives of every
  order at a point.
* `exists_contDiffOn_extension`: a function of class C^n on `(a, b]`, one-sided at `b`, `n ≤ ∞`, is on `(a, b]` the
  restriction of a function of class C^n on `(a, ∞)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| values in `ℝ^{d+1}` | ⚠ weakened: a complete normed space |
| the curve smooth up to the end | ✓ carried, for C^n, `n ≤ ∞` |

## SCOPE (disclosed)

* One variable. The extension is not a linear operator and no bound on it is stated. `n = ω` is not treated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace Lorentz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of a smooth function of compact support are bounded. -/
private theorem exists_bound {h : ℝ → F} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (k : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ x, ‖iteratedDeriv k h x‖ ≤ B := by
  have h1 : Continuous (iteratedFDeriv ℝ k h) := hh.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := h1.bounded_above_of_compact_support (hc.iteratedFDeriv k)
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hB x).trans (le_max_left _ _)

/-- **Borel's lemma** on the line, at `0`: any sequence is the sequence of the derivatives of a smooth function. -/
theorem exists_contDiff_iteratedDeriv_eq [CompleteSpace F] (a : ℕ → F) :
    ∃ f : ℝ → F, ContDiff ℝ ∞ f ∧ ∀ k, iteratedDeriv k f 0 = a k := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  -- the unscaled terms
  let h : ℕ → ℝ → F := fun n s ↦ (χ s * s ^ n) • ((n.factorial : ℝ)⁻¹ • a n)
  have hh : ∀ n, ContDiff ℝ ∞ (h n) := fun n ↦
    (χ.contDiff.mul (contDiff_id.pow n)).smul contDiff_const
  have hc : ∀ n, HasCompactSupport (h n) := fun n ↦ (χ.hasCompactSupport.mul_right).smul_right
  choose B hB0 hB using fun n k ↦ exists_bound (hh n) (hc n) k
  -- the scales
  let l : ℕ → ℝ := fun n ↦ 2 ^ n * (1 + ∑ k ∈ Finset.range n, B n k)
  have hS : ∀ n, 0 ≤ ∑ k ∈ Finset.range n, B n k := fun n ↦ Finset.sum_nonneg fun k _ ↦ hB0 n k
  have hl1 : ∀ n, 1 ≤ l n := fun n ↦
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (by linarith [hS n])
  have hl0 : ∀ n, 0 < l n := fun n ↦ zero_lt_one.trans_le (hl1 n)
  have hl2 : ∀ n, l n * (1 / 2) ^ n = 1 + ∑ j ∈ Finset.range n, B n j := fun n ↦ by
    simp only [l]
    rw [mul_right_comm, ← mul_pow]
    norm_num
  clear_value l
  let g : ℕ → ℝ → F := fun n t ↦ ((l n) ^ n)⁻¹ • h n (l n * t)
  have hg : ∀ n, ContDiff ℝ ∞ (g n) := fun n ↦
    ((hh n).comp (contDiff_const.mul contDiff_id)).const_smul _
  have hgk : ∀ n k t, iteratedDeriv k (g n) t = ((l n) ^ n)⁻¹ • (l n) ^ k • iteratedDeriv k (h n) (l n * t) := by
    intro n k t
    have hk : ((k : ℕ∞) : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
    have h1 := iteratedDeriv_const_smul (x := t) (n := k) (f := fun t ↦ h n (l n * t)) (R := ℝ)
      (((hh n).comp (contDiff_const.mul contDiff_id)).contDiffAt.of_le hk) ((l n ^ n)⁻¹)
    refine h1.trans ?_
    congr 1
    exact congrFun (iteratedDeriv_comp_const_smul ((hh n).of_le hk) (l n)) t
  -- the bounds
  let v : ℕ → ℕ → ℝ := fun k n ↦ if n ≤ k then ((l n) ^ n)⁻¹ * ((l n) ^ k * B n k) else (1 / 2) ^ n
  have hv : ∀ k, Summable (v k) := fun k ↦ by
    refine (summable_nat_add_iff (k + 1)).1 (((summable_nat_add_iff (k + 1)).2
      summable_geometric_two).congr fun n ↦ ?_)
    simp only [v]
    rw [if_neg (by omega)]
  have hbd : ∀ (k n : ℕ) (x : ℝ), ‖iteratedFDeriv ℝ k (g n) x‖ ≤ v k n := by
    intro k n x
    have h1 : ‖iteratedFDeriv ℝ k (g n) x‖ ≤ ((l n) ^ n)⁻¹ * ((l n) ^ k * B n k) := by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hgk, norm_smul, norm_smul, norm_inv, norm_pow, norm_pow,
        Real.norm_of_nonneg (hl0 n).le]
      have := hl0 n
      gcongr
      exact hB n k _
    simp only [v]
    split_ifs with hkn
    · exact h1
    · refine h1.trans ?_
      have hkn : k < n := not_le.1 hkn
      have h2 : B n k ≤ 1 + ∑ j ∈ Finset.range n, B n j := by
        have := Finset.single_le_sum (f := B n) (fun j _ ↦ hB0 n j) (Finset.mem_range.2 hkn)
        linarith
      have h3 : (l n) ^ (k + 1) ≤ (l n) ^ n := pow_le_pow_right₀ (hl1 n) hkn
      have h4 : 0 < (l n) ^ k := pow_pos (hl0 n) k
      rw [inv_mul_le_iff₀ (pow_pos (hl0 n) n)]
      calc (l n) ^ k * B n k ≤ (l n) ^ k * (l n * (1 / 2) ^ n) := by rw [hl2]; gcongr
        _ = (l n) ^ (k + 1) * (1 / 2) ^ n := by ring
        _ ≤ (l n) ^ n * (1 / 2) ^ n := by gcongr
  refine ⟨fun t ↦ ∑' n, g n t, contDiff_tsum (N := ⊤) (v := v) hg (fun k _ ↦ hv k)
    (fun k n x _ ↦ hbd k n x), fun k ↦ ?_⟩
  -- the derivatives of the terms at `0`
  have hz : ∀ n, iteratedDeriv k (g n) 0 = if n = k then a k else 0 := by
    intro n
    have h1 : g n =ᶠ[𝓝 0] fun t ↦ t ^ n • ((n.factorial : ℝ)⁻¹ • a n) := by
      have h2 : ∀ᶠ t : ℝ in 𝓝 0, l n * t ∈ Metric.closedBall (0 : ℝ) 1 := by
        have h3 : Tendsto (fun t : ℝ ↦ l n * t) (𝓝 0) (𝓝 0) := by
          have h4 : Continuous fun t : ℝ ↦ l n * t := by fun_prop
          have h5 := h4.tendsto 0
          rwa [mul_zero] at h5
        exact h3 (Metric.closedBall_mem_nhds _ one_pos)
      filter_upwards [h2] with t ht
      have h4 : χ (l n * t) = 1 := χ.one_of_mem_closedBall ht
      simp only [g, h, h4, one_mul]
      rw [smul_smul, mul_pow, inv_mul_cancel_left₀ (pow_pos (hl0 n) n).ne']
    rw [h1.iteratedDeriv_eq]
    have h5 : ContDiffAt ℝ k (fun t : ℝ ↦ t ^ n) 0 := (contDiff_id.pow n).contDiffAt
    rw [iteratedDeriv_smul_const h5, iteratedDeriv_fun_pow_zero]
    split_ifs with h6 h7 h7
    · subst h6
      rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    · exact absurd h6.symm h7
    · exact absurd h7.symm h6
    · simp
  have h1 : iteratedFDeriv ℝ k (fun t ↦ ∑' n, g n t) 0 = ∑' n, iteratedFDeriv ℝ k (g n) 0 :=
    iteratedFDeriv_tsum_apply (N := ⊤) (v := v) hg (fun k _ ↦ hv k) (fun k n x _ ↦ hbd k n x) le_top 0
  have h2 : Summable fun n ↦ iteratedFDeriv ℝ k (g n) 0 :=
    .of_norm_bounded (hv k) fun n ↦ hbd k n 0
  rw [iteratedDeriv_eq_iteratedFDeriv, h1, ContinuousMultilinearMap.tsum_eval h2]
  simp only [← iteratedDeriv_eq_iteratedFDeriv, hz]
  exact tsum_ite_eq k (fun _ ↦ a k)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private theorem glue_eq {f P : ℝ → F} {b t : ℝ} (hb : f b = P b) (ht : b ≤ t) :
    (if t ≤ b then f t else P t) = P t := by
  split_ifs with h
  · rw [le_antisymm h ht, hb]
  · rfl

/-- **Gluing at a point**: `f` of class C^m on `(a, b]` and `P` smooth, with the same derivatives at `b` up to the
order `m`, make a function of class C^m on `(a, ∞)`. -/
private theorem contDiffOn_glue {a b : ℝ} (hab : a < b) (m : ℕ) : ∀ {f P : ℝ → F}, ContDiffOn ℝ m f (Ioc a b) →
    ContDiff ℝ ∞ P → (∀ k ≤ m, iteratedDerivWithin k f (Ioc a b) b = iteratedDeriv k P b) →
    ContDiffOn ℝ m (fun t ↦ if t ≤ b then f t else P t) (Ioi a) := by
  have hbm : b ∈ Ioc a b := right_mem_Ioc.2 hab
  induction m with
  | zero =>
    intro f P hf hP h
    have hb : f b = P b := by simpa using h 0 le_rfl
    have hf' : ContinuousOn f (Ioc a b) := hf.continuousOn
    refine contDiffOn_zero.2 fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousWithinAt (fun t ↦ if t ≤ b then f t else P t) (Ioc a b ∪ Ici b) t := by
      refine ContinuousWithinAt.union ?_ ?_
      · by_cases htb : t ≤ b
        · exact (hf' t ⟨ht, htb⟩).congr (fun x hx ↦ if_pos hx.2) (if_pos htb)
        · exact continuousWithinAt_of_notMem_closure fun h2 ↦ htb
            ((closure_minimal Ioc_subset_Iic_self isClosed_Iic h2 : t ∈ Iic b))
      · by_cases htb : b ≤ t
        · refine (hP.continuous.continuousWithinAt (x := t)).congr (fun x hx ↦ ?_) ?_
          · exact glue_eq hb hx
          · exact glue_eq hb htb
        · exact continuousWithinAt_of_notMem_closure fun h2 ↦ htb (by rwa [closure_Ici] at h2)
    rw [Ioc_union_Ici_eq_Ioi hab] at h1
    exact h1.continuousAt (Ioi_mem_nhds ht)
  | succ m ih =>
    intro f P hf hP h
    have hb : f b = P b := by simpa using h 0 (Nat.zero_le _)
    have hu : UniqueDiffOn ℝ (Ioc a b) := uniqueDiffOn_Ioc a b
    have hfd : DifferentiableOn ℝ f (Ioc a b) := hf.differentiableOn (by simp)
    have hb' : derivWithin f (Ioc a b) b = deriv P b := by
      have := h 1 (by omega)
      rwa [iteratedDerivWithin_one, iteratedDeriv_one] at this
    have hP1 : ContDiff ℝ ∞ (deriv P) := (contDiff_infty_iff_deriv.1 hP).2
    have key : ∀ t ∈ Ioi a, HasDerivAt (fun t ↦ if t ≤ b then f t else P t)
        (if t ≤ b then derivWithin f (Ioc a b) t else deriv P t) t := by
      intro t ht
      have h1 : HasDerivWithinAt (fun t ↦ if t ≤ b then f t else P t)
          (if t ≤ b then derivWithin f (Ioc a b) t else deriv P t) (Ioc a b ∪ Ici b) t := by
        refine HasDerivWithinAt.union ?_ ?_
        · by_cases htb : t ≤ b
          · rw [if_pos htb]
            exact (hfd t ⟨ht, htb⟩).hasDerivWithinAt.congr (fun x hx ↦ if_pos hx.2) (if_pos htb)
          · exact HasFDerivWithinAt.of_notMem_closure fun h2 ↦ htb
              ((closure_minimal Ioc_subset_Iic_self isClosed_Iic h2 : t ∈ Iic b))
        · by_cases htb : b ≤ t
          · rw [show (if t ≤ b then derivWithin f (Ioc a b) t else deriv P t) = deriv P t from
              glue_eq (f := derivWithin f (Ioc a b)) (P := deriv P) hb' htb]
            refine ((hP.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
            · exact glue_eq hb hx
            · exact glue_eq hb htb
          · exact HasFDerivWithinAt.of_notMem_closure fun h2 ↦ htb (by rwa [closure_Ici] at h2)
      rw [Ioc_union_Ici_eq_Ioi hab] at h1
      exact h1.hasDerivAt (Ioi_mem_nhds ht)
    have h2 : ContDiffOn ℝ m (derivWithin f (Ioc a b)) (Ioc a b) :=
      ((contDiffOn_succ_iff_derivWithin hu).1 (by exact_mod_cast hf)).2.2
    have h3 := ih h2 hP1 fun k hk ↦ by
      rw [← iteratedDerivWithin_succ', ← iteratedDeriv_succ']
      exact h (k + 1) (by omega)
    have h4 : ContDiffOn ℝ (m + 1) (fun t ↦ if t ≤ b then f t else P t) (Ioi a) := by
      refine (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).2
        ⟨fun t ht ↦ (key t ht).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
          h3.congr fun t ht ↦ (key t ht).deriv⟩
    exact_mod_cast h4

/-- **Extension beyond an end**: a function of class C^n on `(a, b]`, one-sided at `b`, is on `(a, b]` equal to a
function of class C^n on `(a, ∞)`. -/
theorem exists_contDiffOn_extension [CompleteSpace F] {n : ℕ∞} {f : ℝ → F} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Ioc a b)) : ∃ G : ℝ → F, ContDiffOn ℝ n G (Ioi a) ∧ EqOn G f (Iic b) := by
  obtain ⟨P, hP, hP'⟩ := exists_contDiff_iteratedDeriv_eq fun k ↦ iteratedDerivWithin k f (Ioc a b) b
  have hQ : ContDiff ℝ ∞ fun t ↦ P (t - b) := hP.comp (contDiff_id.sub contDiff_const)
  refine ⟨fun t ↦ if t ≤ b then f t else P (t - b), ?_, fun t ht ↦ if_pos ht⟩
  rw [contDiffOn_iff_forall_nat_le]
  intro m hm
  refine contDiffOn_glue hab m (hf.of_le (by exact_mod_cast hm)) hQ fun k _ ↦ ?_
  rw [iteratedDeriv_comp_sub_const]
  simp [hP']

end Lorentz
