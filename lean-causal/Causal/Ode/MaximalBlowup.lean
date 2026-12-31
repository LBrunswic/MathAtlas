import Causal.Ode.Examples
import Causal.Ode.Maximal

/-!
# A maximal solution which stops: `x' = x²`

Target `T-loc-ode-maximal`, the witness for the hypotheses of `Ode.Maximal` and of its end (kb/0011). No label of `ETT.tex` is marked. In
`lectures/ett/14-ode.tex` it is a part of Example `ex:ode-square`: the solution of `x' = x²` with the value `1` at the time `0` is
`1 / (1 - t)`, on `]-∞, 1[`.

* `Ode.maximal_blowup`, for the equation `Ode.squareField` of `Ode.Examples`; `Ode.blowup_isLUB`: the end is `1`; `Ode.blowup_not_bounded`: the speed is not bounded near `1`, by
  `Ode.Maximal.exists_tendsto_of_bounded`, since the domain is the whole of `ℝ × ℝ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set Topology Filter TopologicalSpace

theorem blowup_isSolution : squareField.IsSolution (Iio 1) (fun t => (1 - t)⁻¹) := by
  intro t ht
  refine ⟨trivial, HasDerivAt.hasDerivWithinAt ?_⟩
  have h : (1 : ℝ) - t ≠ 0 := (sub_pos.2 ht).ne'
  have h1 : HasDerivAt (fun t : ℝ => (1 - t)⁻¹) (- -1 / (1 - t) ^ 2) t := ((hasDerivAt_id t).const_sub 1).inv h
  have h2 : - -1 / (1 - t) ^ 2 = squareField (t, (1 - t)⁻¹) := by
    show _ = ((1 - t)⁻¹) ^ 2
    rw [neg_neg, one_div, inv_pow]
  exact h2 ▸ h1

/-- **The maximal solution of `x' = x²` with the value `1` at `0` is `1 / (1 - t)` on `]-∞, 1[`.** -/
theorem maximal_blowup : Maximal squareField 0 1 (Iio 1) (fun t => (1 - t)⁻¹) := by
  refine ⟨isOpen_Iio, ordConnected_Iio, by simp, blowup_isSolution, by simp, fun J ζ hJ h0 hζ hζ0 => ?_⟩
  have key : J ⊆ Iio 1 := by
    intro t ht
    by_contra hlt
    have hsub : Icc (0 : ℝ) 1 ⊆ J := (Icc_subset_Icc_right (not_lt.1 hlt)).trans (hJ.out h0 ht)
    have heq : EqOn ζ (fun t => (1 - t)⁻¹) (Ico 0 1) :=
      Solution.eqOn (F := squareField) ordConnected_Ico
        (fun s hs => ⟨trivial, (hζ s (hsub ⟨hs.1, hs.2.le⟩)).2.mono fun r hr => hsub ⟨hr.1, hr.2.le⟩⟩)
        (fun s hs => ⟨trivial, (blowup_isSolution s hs.2).2.mono fun r hr => hr.2⟩) (t₀ := 0) ⟨le_rfl, one_pos⟩ (by simpa using hζ0)
    have h1 : Tendsto ζ (𝓝[Ico 0 1] 1) (𝓝 (ζ 1)) :=
      ((hζ 1 (hsub ⟨zero_le_one, le_rfl⟩)).2.continuousWithinAt.mono fun r hr => hsub ⟨hr.1, hr.2.le⟩).tendsto
    rw [nhdsWithin_Ico_eq_nhdsLT (zero_lt_one' ℝ)] at h1
    have h2 : Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (mem_Iio.1 ht)
    refine not_tendsto_nhds_of_tendsto_atTop h2 _ (h1.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using heq ht
  exact ⟨key, Solution.eqOn hJ hζ (fun s hs => ⟨trivial, (blowup_isSolution s (key hs)).2.mono key⟩) h0 (by simpa using hζ0)⟩

theorem blowup_isLUB : IsLUB (Iio (1 : ℝ)) 1 := isLUB_Iio

/-- The speed is not bounded near the end. -/
theorem blowup_not_bounded (K : ℝ) : ¬ ∀ᶠ t in 𝓝[<] (1 : ℝ), ‖squareField (t, (1 - t)⁻¹)‖ ≤ K := fun h => by
  obtain ⟨y, -, hy⟩ := maximal_blowup.exists_tendsto_of_bounded blowup_isLUB h
  exact hy trivial

end Causal.Ode
