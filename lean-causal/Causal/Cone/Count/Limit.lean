import Causal.Cone.Count.Bound

/-!
# Limits of the curves of the enlargements in a compact set

Target `T-cone-limit-enlargements`, part (c). No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, Corollaries 5.13
and 5.14.

`C` is a hyperbolic closed cone field, `K` compact, `D n` closed cone fields decreasing to a subset of `C`, no cone of `D 0` full over `K`. For an
enlarging sequence `Ω` with regular hulls, take `D n = hull (Ω n)`.

* `StepChart.coneLe_of_joinedIn`: limits of pairs joined by at most `N` steps of `D k` are joined by a curve of `C` in `K`. `C` need not be hyperbolic.
* `ClosedConeField.isClosed_coneLe_of_joinedIn`: so, for one field `G`, « joined in `K` » is closed when at most `N` steps are enough.
* **`IsHyperbolic.coneLe_of_mem_closure`**: a limit of pairs joined in `K` by curves of `D n`, for every `n`, is joined in `K` by a causal curve of `C`.
* **`IsHyperbolic.exists_no_loop`**: for `n` large every closed causal curve of `D n` in `K` is constant.
* **`IsHyperbolic.exists_J_subset`**: if `J_C(A, A) ⊆ O`, `A` compact and `O` open, then for `n` large the curves of `D n` in `K` with both ends in
  `A` stay in `O`.

## SCOPE (disclosed)

* The ranks depend on `K` (and `A`, `O`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- A space with charts in a first countable space is first countable. -/
theorem firstCountable_of_chartedSpace (H : Type*) [TopologicalSpace H] [FirstCountableTopology H] (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : FirstCountableTopology X := ⟨fun x ↦ by
  have h := (chartAt H x).symm.map_nhds_eq ((chartAt H x).map_source (mem_chart_source H x))
  rw [(chartAt H x).left_inv (mem_chart_source H x)] at h
  rw [← h]
  infer_instance⟩

variable [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] [T2Space M] {K : Set M}

section Joined

variable {ι : Type*} [Finite ι] {σ : ι → StepChart E M}

/-- **Limits of pairs joined by at most `N` steps.** -/
theorem StepChart.coneLe_of_joinedIn {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K)
    (hσ : ∀ i, (σ i).Bounds (D 0) K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {x y : ℕ → M} {a b : M}
    (hx : Tendsto x 𝒰 (𝓝 a)) (hy : Tendsto y 𝒰 (𝓝 b)) {N : ℕ} (hxK : ∀ᶠ k in 𝒰, x k ∈ K)
    (h : ∀ᶠ k in 𝒰, JoinedIn σ (D k).withZero K N (x k) (y k)) : ConeLe C.withZero K a b := by
  -- the same number of steps for almost all `k`
  obtain ⟨m, hm⟩ : ∃ m : Fin (N + 1), ∀ᶠ k in 𝒰, IsRelChain (AnyStep σ (D k).withZero K) m (x k) (y k) := by
    refine Ultrafilter.eventually_exists_iff.1 (h.mono ?_)
    rintro k ⟨m, hm, hc⟩
    exact ⟨⟨m, Nat.lt_succ_of_le hm⟩, hc⟩
  have hex : ∀ k, ∃ f : ℕ → M, IsRelChain (AnyStep σ (D k).withZero K) m (x k) (y k) →
      f 0 = x k ∧ f m = y k ∧ ∀ j < (m : ℕ), AnyStep σ (D k).withZero K (f j) (f (j + 1)) := fun k ↦ by
    by_cases hc : IsRelChain (AnyStep σ (D k).withZero K) m (x k) (y k)
    · obtain ⟨f, hf⟩ := hc; exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ x k, fun h ↦ absurd h hc⟩
  choose f hf using hex
  have hf' := hm.mono hf
  have hlim : ∀ j, ∃ z, j ≤ (m : ℕ) → z ∈ K ∧ Tendsto (fun k ↦ f k j) 𝒰 (𝓝 z) := fun j ↦ by
    by_cases hj : j ≤ (m : ℕ)
    · have h1 : ∀ᶠ k in 𝒰, f k j ∈ K := by
        filter_upwards [hf', hxK] with k hk hkK
        cases j with
        | zero => rw [hk.1]; exact hkK
        | succ j => exact (hk.2.2 j hj).coneLe.mem_right
      obtain ⟨z, hz, hz'⟩ := hK.ultrafilter_le_nhds' (𝒰.map fun k ↦ f k j) h1
      exact ⟨z, fun _ ↦ ⟨hz, hz'⟩⟩
    · exact ⟨a, fun h ↦ absurd h hj⟩
  choose z hz using hlim
  have hz0 : z 0 = a := tendsto_nhds_unique (hz 0 (Nat.zero_le _)).2 (hx.congr' (hf'.mono fun k hk ↦ hk.1.symm))
  have hzm : z m = b := tendsto_nhds_unique (hz m le_rfl).2 (hy.congr' (hf'.mono fun k hk ↦ hk.2.1.symm))
  have hchain : IsRelChain (AnyStep σ C.withZero K) m (z 0) (z m) := ⟨z, rfl, rfl, fun j hj ↦
    (StepChart.exists_step_of_tendsto hD hDC hK hσ h𝒰 (hz j hj.le).2 (hz (j + 1) hj).2).1 (hf'.mono fun k hk ↦ hk.2.2 j hj)⟩
  rw [← hz0, ← hzm]
  exact hchain.coneLe (hz 0 (Nat.zero_le _)).1

/-- **« Joined in `K` » is closed for a field whose curves in `K` are made of boundedly many steps.** -/
theorem ClosedConeField.isClosed_coneLe_of_joinedIn {G : ClosedConeField E M} (hK : IsCompact K) (hσ : ∀ i, (σ i).Bounds G K) {N : ℕ}
    (h : ∀ x y, ConeLe G.withZero K x y → JoinedIn σ G.withZero K N x y) : IsClosed {z : M × M | ConeLe G.withZero K z.1 z.2} := by
  haveI := firstCountable_of_chartedSpace E M
  refine isClosed_of_closure_subset ?_
  rintro ⟨a, b⟩ hab
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.1 hab
  have h1 := hzlim.mono_left Nat.hyperfilter_le_atTop
  exact StepChart.coneLe_of_joinedIn (D := fun _ ↦ G) (fun _ _ _ ↦ Subset.rfl) (iInter_subset _ 0) hK hσ Nat.hyperfilter_le_atTop
    ((continuous_fst.tendsto _).comp h1) ((continuous_snd.tendsto _).comp h1) (Eventually.of_forall fun k ↦ (hz k).mem_left)
    (Eventually.of_forall fun k ↦ h _ _ (hz k))

end Joined

namespace ClosedConeField.IsHyperbolic

variable [LocallyCompactSpace M] {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}

/-- Limits along the ultrafilter of `ℕ`: the common tool of the three theorems. -/
theorem coneLe_of_tendsto (hC : C.IsHyperbolic) (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier)
    (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K) (hreg : ∀ x ∈ K, IsRegularCone (coneAt (D 0).carrier x))
    {x y : ℕ → M} {a b : M} (hx : Tendsto x (hyperfilter ℕ) (𝓝 a)) (hy : Tendsto y (hyperfilter ℕ) (𝓝 b))
    (h : ∀ k, ConeLe (D k).withZero K (x k) (y k)) : ConeLe C.withZero K a b := by
  obtain ⟨m, σ, hσ, hcov⟩ := (D 0).exists_stepCharts hK hreg
  have hσK : ∀ i, (σ i).Bounds (D 0) K := fun i ↦ (hσ i).mono (fun _ hp _ ↦ hp) (subset_univ K)
  obtain ⟨N, hN⟩ := hC.exists_cut_bound hD hDC hK hσK hcov
  exact StepChart.coneLe_of_joinedIn hD hDC hK hσK Nat.hyperfilter_le_atTop hx hy (Eventually.of_forall fun k ↦ (h k).mem_left)
    (Eventually.mono (Nat.hyperfilter_le_atTop (eventually_ge_atTop N)) fun k hk ↦ hN k hk _ _ (h k))

/-- **A limit of pairs joined in `K` by curves of the enlargements is joined in `K` by a causal curve of `C`** (Bernard–Suhr, Corollary 5.14). -/
theorem coneLe_of_mem_closure (hC : C.IsHyperbolic) (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier)
    (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K) (hreg : ∀ x ∈ K, IsRegularCone (coneAt (D 0).carrier x)) {a b : M}
    (h : ∀ n, (a, b) ∈ closure {z : M × M | ConeLe (D n).withZero K z.1 z.2}) : ConeLe C.withZero K a b := by
  haveI := firstCountable_of_chartedSpace E M
  obtain ⟨V, hV⟩ := (𝓝 (a, b)).exists_antitone_basis
  have hex : ∀ n, ∃ z : M × M, z ∈ V n ∧ ConeLe (D n).withZero K z.1 z.2 := fun n ↦
    mem_closure_iff_nhds.1 (h n) _ (hV.1.mem_of_mem trivial)
  choose z hz1 hz2 using hex
  have h1 : Tendsto z (hyperfilter ℕ) (𝓝 (a, b)) := (hV.tendsto hz1).mono_left Nat.hyperfilter_le_atTop
  exact hC.coneLe_of_tendsto hD hDC hK hreg ((continuous_fst.tendsto _).comp h1) ((continuous_snd.tendsto _).comp h1) hz2

/-- A sequence of `K` converges along the ultrafilter. -/
theorem _root_.Causal.exists_tendsto_hyperfilter {X : Type*} [TopologicalSpace X] {L : Set X} (hL : IsCompact L) {x : ℕ → X}
    (hx : ∀ k, x k ∈ L) : ∃ a ∈ L, Tendsto x (hyperfilter ℕ) (𝓝 a) :=
  hL.ultrafilter_le_nhds' ((hyperfilter ℕ).map x) (Eventually.of_forall (f := ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ)) hx)

/-- **For `n` large every closed causal curve of `D n` in `K` is constant** (Bernard–Suhr, Corollary 5.13). -/
theorem exists_no_loop (hC : C.IsHyperbolic) (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier)
    (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K) (hreg : ∀ x ∈ K, IsRegularCone (coneAt (D 0).carrier x)) :
    ∃ N, ∀ n ≥ N, ∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve (D n).withZero K γ a b → γ a = γ b → ∀ t ∈ Icc a b, γ t = γ a := by
  obtain ⟨m, σ, hσ, hcov⟩ := (D 0).exists_stepCharts hK hreg
  have hσK : ∀ i, (σ i).Bounds (D 0) K := fun i ↦ (hσ i).mono (fun _ hp _ ↦ hp) (subset_univ K)
  -- a closed curve which is not constant makes a full step and comes back
  have hloop : ∀ (k : ℕ) (γ : ℝ → M) (a b : ℝ), IsLipCurve (D k).withZero K γ a b → γ a = γ b → (∃ t ∈ Icc a b, γ t ≠ γ a) →
      ∃ x z, FullStep σ (D k).withZero K x z ∧ ConeLe (D k).withZero K z x := by
    rintro k γ a b hγ hab ⟨t, ht, hne⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hγ.mem a ⟨le_rfl, hγ.le⟩))
    rcases hγ.first_step hi with h | ⟨s, hs, hstep⟩
    · exfalso
      have hb : ∀ t ∈ Icc a b, ∀ w, chartVec (σ i).y (chartAt E (σ i).y (γ t), w) ∈ (D k).withZero → (σ i).δ * ‖w‖ ≤ (σ i).p w :=
        fun t ht w hw ↦ hσK i _ ⟨hγ.mem t ht, h t ht⟩ w (union_subset_union_left _ (hD 0 k (Nat.zero_le k)) hw)
      have h1 := hγ.norm_sub_le_form (σ i).δ_pos.le (fun t ht ↦ (h t ht).1) hb ⟨le_rfl, hγ.le⟩ ht ht.1
      have h2 := hγ.norm_sub_le_form (σ i).δ_pos.le (fun t ht ↦ (h t ht).1) hb ht ⟨hγ.le, le_rfl⟩ ht.2
      rw [← hab] at h2
      have h3 : (σ i).p (chartAt E (σ i).y (γ a) - chartAt E (σ i).y (γ t)) =
          -(σ i).p (chartAt E (σ i).y (γ t) - chartAt E (σ i).y (γ a)) := by rw [← map_neg, neg_sub]
      rw [h3] at h2
      have h4 := mul_nonneg (σ i).δ_pos.le (norm_nonneg (chartAt E (σ i).y (γ a) - chartAt E (σ i).y (γ t)))
      have h5 : (σ i).δ * ‖chartAt E (σ i).y (γ t) - chartAt E (σ i).y (γ a)‖ ≤ 0 := by linarith
      have h6 := nonpos_of_mul_nonpos_right h5 (σ i).δ_pos
      exact hne ((chartAt E (σ i).y).injOn (h t ht).1 (h a ⟨le_rfl, hγ.le⟩).1 (sub_eq_zero.1 (norm_le_zero_iff.1 h6)))
    · exact ⟨_, _, hstep, γ, s, b, hγ.subarc hs.1 hs.2 le_rfl fun r hr ↦ hγ.mem r ⟨hs.1.trans hr.1, hr.2⟩, rfl, hab.symm⟩
  by_contra hcon
  push Not at hcon
  have hex : ∀ k, ∃ x z, FullStep σ (D k).withZero K x z ∧ ConeLe (D k).withZero K z x := fun k ↦ by
    obtain ⟨n, hn, γ, a, b, hγ, hab, t, ht, hne⟩ := hcon k
    exact hloop k γ a b (hγ.mono (union_subset_union_left _ (hD k n hn)) Subset.rfl) hab ⟨t, ht, hne⟩
  choose x z hxz hzx using hex
  obtain ⟨a, -, ha⟩ := exists_tendsto_hyperfilter hK fun k ↦ (hzx k).mem_right
  obtain ⟨c, -, hc⟩ := exists_tendsto_hyperfilter hK fun k ↦ (hzx k).mem_left
  obtain ⟨i, h1, h2⟩ := (StepChart.exists_step_of_tendsto hD hDC hK hσK Nat.hyperfilter_le_atTop ha hc).2 (Eventually.of_forall hxz)
  have h3 := hC.coneLe_of_tendsto hD hDC hK hreg hc ha hzx
  have h4 : a = c := hC.isCausal (h1.mono Subset.rfl (subset_univ _)) (h3.mono Subset.rfl (subset_univ _))
  rw [h4, sub_self, norm_zero] at h2
  exact absurd h2 (not_le.2 (σ i).r_pos)

/-- **`J(A, A)` is kept**: if it lies in the open `O` for `C`, then for `n` large the causal curves of `D n` in `K` with both ends in the compact `A`
stay in `O`. -/
theorem exists_J_subset (hC : C.IsHyperbolic) (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier)
    (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K) (hreg : ∀ x ∈ K, IsRegularCone (coneAt (D 0).carrier x))
    {A O : Set M} (hA : IsCompact A) (hO : IsOpen O) (hAO : C.causality.Jplus ⊤ A ∩ C.causality.Jminus ⊤ A ⊆ O) :
    ∃ N, ∀ n ≥ N, ∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve (D n).withZero K γ a b → γ a ∈ A → γ b ∈ A → ∀ t ∈ Icc a b, γ t ∈ O := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ k, ∃ x z y, x ∈ A ∧ y ∈ A ∧ z ∉ O ∧ ConeLe (D k).withZero K x z ∧ ConeLe (D k).withZero K z y := fun k ↦ by
    obtain ⟨n, hn, γ, a, b, hγ, ha, hb, t, ht, hne⟩ := hcon k
    have hγ' := hγ.mono (union_subset_union_left _ (hD k n hn)) (Subset.refl K)
    exact ⟨γ a, γ t, γ b, ha, hb, hne,
      ⟨γ, a, t, hγ'.subarc le_rfl ht.1 ht.2 fun r hr ↦ hγ.mem r ⟨hr.1, hr.2.trans ht.2⟩, rfl, rfl⟩,
      ⟨γ, t, b, hγ'.subarc ht.1 ht.2 le_rfl fun r hr ↦ hγ.mem r ⟨ht.1.trans hr.1, hr.2⟩, rfl, rfl⟩⟩
  choose x z y hxA hyA hzO hxz hzy using hex
  obtain ⟨a, haA, ha⟩ := exists_tendsto_hyperfilter hA hxA
  obtain ⟨b, hbA, hb⟩ := exists_tendsto_hyperfilter hA hyA
  obtain ⟨c, ⟨-, hcO⟩, hc⟩ := exists_tendsto_hyperfilter (hK.inter_right hO.isClosed_compl) fun k ↦ ⟨(hxz k).mem_right, hzO k⟩
  have h1 := hC.coneLe_of_tendsto hD hDC hK hreg ha hc hxz
  have h2 := hC.coneLe_of_tendsto hD hDC hK hreg hc hb hzy
  exact hcO (hAO ⟨⟨a, haA, h1.mono Subset.rfl (subset_univ _)⟩, ⟨b, hbA, h2.mono Subset.rfl (subset_univ _)⟩⟩)

end ClosedConeField.IsHyperbolic

end Causal
