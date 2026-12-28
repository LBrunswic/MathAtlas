import Causal.Cone.Count.Step
import Causal.Cone.Hyperbolic

/-!
# The curves of the enlargements in a compact set have boundedly many steps

Target `T-cone-limit-enlargements`, part (b). No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, Lemma 5.12, printed
for « a causal closed cone field »; its proof uses (GH2), and it is false for the half lines of an irrational flow of the torus.

`D n` are closed cone fields decreasing to a subset of `C`, `σ i` finitely many chart balls with bounds for `D 0` over the compact `K`.

* `IsRelChain R m x y`: a chain of `m` relations `R` from `x` to `y`. `FullStep σ S K`: a step in some chart ball whose ends are at distance at
  least `r` there.
* `IsLipCurve.exists_cut`: a causal curve of `K` starts with `k` full steps, or is made of fewer than `k` full steps and one step.
* `StepChart.exists_step_of_tendsto`: limits, along an ultrafilter, of the ends of steps of `D k`, are the ends of a step of `C` in one of
  the charts, full if the steps are.
* **`ClosedConeField.IsHyperbolic.exists_bound`**: `C` hyperbolic. There is an `N` such that, for `n ≥ N`, no chain of `N` full steps of `D n` lies in `K`.
* `ClosedConeField.IsHyperbolic.exists_cut_bound`: so every causal curve of `D n` in `K`, `n ≥ N`, is made of at most `N` steps (`JoinedIn`).

## SCOPE (disclosed)

* `C` is hyperbolic, not only causal: `≤` closed and antisymmetric is what stops an endless chain. The irrational flow is an example by hand, not in Lean.
* `N` depends on `K`, on the charts and on the sequence `D n`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

/-! ### Chains -/

/-- A chain of `m` relations `R` from `x` to `y`. -/
def IsRelChain {X : Type*} (R : X → X → Prop) (m : ℕ) (x y : X) : Prop :=
  ∃ f : ℕ → X, f 0 = x ∧ f m = y ∧ ∀ j < m, R (f j) (f (j + 1))

theorem IsRelChain.zero {X : Type*} {R : X → X → Prop} (x : X) : IsRelChain R 0 x x := ⟨fun _ ↦ x, rfl, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

theorem IsRelChain.cons {X : Type*} {R : X → X → Prop} {m : ℕ} {x y z : X} (h : R x y) (h' : IsRelChain R m y z) :
    IsRelChain R (m + 1) x z := by
  obtain ⟨f, h0, h1, h2⟩ := h'
  refine ⟨fun n ↦ Nat.casesOn n x f, rfl, h1, fun j hj ↦ ?_⟩
  cases j with
  | zero => simpa [h0] using h
  | succ j => exact h2 j (Nat.lt_of_succ_lt_succ hj)

theorem IsRelChain.snoc {X : Type*} {R : X → X → Prop} {m : ℕ} {x y z : X} (h : IsRelChain R m x y) (h' : R y z) :
    IsRelChain R (m + 1) x z := by
  obtain ⟨f, h0, h1, h2⟩ := h
  refine ⟨fun n ↦ if n ≤ m then f n else z, by simp [h0], by simp, fun j hj ↦ ?_⟩
  rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj' | rfl
  · simp only [hj'.le, if_true, Nat.succ_le_of_lt hj']
    exact h2 j hj'
  · simp only [le_refl, if_true, Nat.not_succ_le_self, if_false, h1]
    exact h'

theorem IsRelChain.mono {X : Type*} {R R' : X → X → Prop} {m : ℕ} {x y : X} (h : IsRelChain R m x y) (hR : ∀ a b, R a b → R' a b) :
    IsRelChain R' m x y := by
  obtain ⟨f, h0, h1, h2⟩ := h
  exact ⟨f, h0, h1, fun j hj ↦ hR _ _ (h2 j hj)⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Steps in finitely many chart balls -/

section Family

variable {ι : Type*} (σ : ι → StepChart E M)

/-- A step in one of the chart balls. -/
def AnyStep (S : Set (TangentBundle 𝓘(ℝ, E) M)) (K : Set M) (x y : M) : Prop := ∃ i, ConeLe S (K ∩ (σ i).big) x y

/-- A full step: its ends are at distance at least `r` in the chart. -/
def FullStep (S : Set (TangentBundle 𝓘(ℝ, E) M)) (K : Set M) (x y : M) : Prop :=
  ∃ i, ConeLe S (K ∩ (σ i).big) x y ∧ (σ i).r ≤ ‖(σ i).coord y - (σ i).coord x‖

/-- `x` and `y` are joined by a chain of at most `N` steps. -/
def JoinedIn (S : Set (TangentBundle 𝓘(ℝ, E) M)) (K : Set M) (N : ℕ) (x y : M) : Prop := ∃ m ≤ N, IsRelChain (AnyStep σ S K) m x y

variable {σ} {S S' : Set (TangentBundle 𝓘(ℝ, E) M)} {K : Set M} {x y : M}

theorem FullStep.anyStep (h : FullStep σ S K x y) : AnyStep σ S K x y := h.imp fun _ h ↦ h.1

theorem FullStep.mono (h : FullStep σ S K x y) (hS : S ⊆ S') : FullStep σ S' K x y :=
  h.imp fun _ h ↦ ⟨h.1.mono hS Subset.rfl, h.2⟩

theorem AnyStep.coneLe (h : AnyStep σ S K x y) : ConeLe S K x y := by
  obtain ⟨i, h⟩ := h
  exact h.mono Subset.rfl inter_subset_left

/-- A chain of steps is a curve. -/
theorem IsRelChain.coneLe {m : ℕ} (h : IsRelChain (AnyStep σ S K) m x y) (hx : x ∈ K) : ConeLe S K x y := by
  obtain ⟨f, rfl, rfl, h2⟩ := h
  have : ∀ j ≤ m, ConeLe S K (f 0) (f j) := fun j ↦ by
    induction j with
    | zero => exact fun _ ↦ .refl hx
    | succ j ih => exact fun hj ↦ (ih (Nat.le_of_succ_le hj)).trans (h2 j hj).coneLe
  exact this m le_rfl

variable [FiniteDimensional ℝ E] [T2Space M]

/-- **The first step.** A curve of `K` that starts in the small ball of a chart stays in the large one, or makes a full step there. -/
theorem IsLipCurve.first_step {i : ι} {γ : ℝ → M} {a b : ℝ} (hγ : IsLipCurve S K γ a b) (hi : γ a ∈ (σ i).ball (σ i).r) :
    (∀ t ∈ Icc a b, γ t ∈ (σ i).big) ∨ ∃ s ∈ Icc a b, FullStep σ S K (γ a) (γ s) := by
  have hr := (σ i).r_pos
  -- the parameters at which the curve is off the open ball of radius `2r`
  set T : Set ℝ := Icc a b ∩ γ ⁻¹' ((σ i).ball (2 * (σ i).r))ᶜ with hT
  have hTc : IsClosed T := hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc ((σ i).isOpen_ball _).isClosed_compl
  rcases T.eq_empty_or_nonempty with he | hne
  · exact Or.inl fun t ht ↦ (σ i).ball_subset_big (by_contra fun hc ↦ eq_empty_iff_forall_notMem.1 he t ⟨ht, hc⟩)
  · obtain ⟨s, ⟨hs, hsT⟩, hsmin⟩ := (isCompact_Icc.of_isClosed_subset hTc inter_subset_left).exists_isLeast hne
    have hbefore : ∀ t ∈ Ico a s, γ t ∈ (σ i).ball (2 * (σ i).r) := fun t ht ↦ by_contra fun hc ↦
      absurd (hsmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, hc⟩) (not_le.2 ht.2)
    have hstart : γ a ∈ (σ i).ball (2 * (σ i).r) := ⟨hi.1, Metric.ball_subset_ball (by linarith) hi.2⟩
    have has : a < s := hs.1.lt_of_ne fun h ↦ hsT (h ▸ hstart)
    have hsbig : γ s ∈ (σ i).big := by
      haveI : (𝓝[Ico a s] s).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico has.ne]; exact ⟨has.le, le_rfl⟩
      have h1 : Tendsto γ (𝓝[Ico a s] s) (𝓝 (γ s)) :=
        (hγ.continuousOn s hs).mono_left (nhdsWithin_mono _ fun t ht ↦ ⟨ht.1, ht.2.le.trans hs.2⟩)
      exact (σ i).isCompact_big.isClosed.mem_of_tendsto h1
        (eventually_nhdsWithin_of_forall fun t ht ↦ (σ i).ball_subset_big (hbefore t ht))
    refine Or.inr ⟨s, hs, i, ⟨γ, a, s, hγ.subarc le_rfl has.le hs.2 fun t ht ↦ ⟨hγ.mem t ⟨ht.1, ht.2.trans hs.2⟩, ?_⟩, rfl, rfl⟩, ?_⟩
    · rcases ht.2.lt_or_eq with h | h
      exacts [(σ i).ball_subset_big (hbefore t ⟨ht.1, h⟩), h ▸ hsbig]
    · have h1 : 2 * (σ i).r ≤ ‖(σ i).coord (γ s) - (σ i).coord (σ i).y‖ := by
        by_contra hc
        exact hsT ⟨hsbig.1, by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.1 hc⟩
      have h2 : ‖(σ i).coord (γ a) - (σ i).coord (σ i).y‖ < (σ i).r := by
        rw [← dist_eq_norm]; exact hi.2
      have h3 := norm_sub_le_norm_sub_add_norm_sub ((σ i).coord (γ s)) ((σ i).coord (γ a)) ((σ i).coord (σ i).y)
      linarith

/-- **Cutting a curve into steps.** For every `k`, a curve of `K` starts with `k` full steps, or is made of fewer than `k` full steps followed by
one step. -/
theorem IsLipCurve.exists_cut (hcov : K ⊆ ⋃ i, (σ i).ball (σ i).r) (k : ℕ) : ∀ {γ : ℝ → M} {a b : ℝ}, IsLipCurve S K γ a b →
    (∃ m < k, ∃ z, IsRelChain (FullStep σ S K) m (γ a) z ∧ AnyStep σ S K z (γ b)) ∨ ∃ z, IsRelChain (FullStep σ S K) k (γ a) z := by
  induction k with
  | zero => exact fun _ ↦ Or.inr ⟨_, .zero _⟩
  | succ k ih =>
    intro γ a b hγ
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (hγ.mem a ⟨le_rfl, hγ.le⟩))
    rcases hγ.first_step hi with h | ⟨s, hs, hstep⟩
    · exact Or.inl ⟨0, Nat.succ_pos k, _, .zero _, i, γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ ⟨hγ.mem t ht, h t ht⟩, rfl, rfl⟩
    · rcases ih (hγ.subarc hs.1 hs.2 le_rfl fun t ht ↦ hγ.mem t ⟨hs.1.trans ht.1, ht.2⟩) with ⟨m, hm, z, h1, h2⟩ | ⟨z, h1⟩
      · exact Or.inl ⟨m + 1, Nat.succ_lt_succ hm, z, h1.cons hstep, h2⟩
      · exact Or.inr ⟨z, h1.cons hstep⟩

/-! ### Limits of steps along an ultrafilter -/

variable [IsManifold 𝓘(ℝ, E) 1 M] [Finite ι]

/-- **Limits of the ends of steps are the ends of a step**, in one fixed chart, full if the steps are full. `𝒰` is an ultrafilter finer than `atTop`. -/
theorem StepChart.exists_step_of_tendsto {C : ClosedConeField E M} {D : ℕ → ClosedConeField E M}
    (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier) (hK : IsCompact K)
    (hσ : ∀ i, (σ i).Bounds (D 0) K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {x y : ℕ → M} {a b : M}
    (hx : Tendsto x 𝒰 (𝓝 a)) (hy : Tendsto y 𝒰 (𝓝 b)) :
    ((∀ᶠ k in 𝒰, AnyStep σ (D k).withZero K (x k) (y k)) → ∃ i, ConeLe C.withZero (K ∩ (σ i).big) a b) ∧
      ((∀ᶠ k in 𝒰, FullStep σ (D k).withZero K (x k) (y k)) →
        ∃ i, ConeLe C.withZero (K ∩ (σ i).big) a b ∧ (σ i).r ≤ ‖(σ i).coord b - (σ i).coord a‖) := by
  have key : ∀ i, (∀ᶠ k in 𝒰, ConeLe (D k).withZero (K ∩ (σ i).big) (x k) (y k)) → ConeLe C.withZero (K ∩ (σ i).big) a b := by
    intro i hi
    refine (σ i).coneLe_of_mem_closure hD hDC hK (fun n ↦ (hσ i).mono (fun p hp _ ↦ hD 0 n (Nat.zero_le n) hp) Subset.rfl) fun n ↦ ?_
    refine mem_closure_of_tendsto (hx.prodMk_nhds hy) ?_
    filter_upwards [hi, h𝒰 (eventually_ge_atTop n)] with k hk hkn
    exact hk.mono (union_subset_union_left _ (hD n k hkn)) Subset.rfl
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
    exact ⟨i, key i hi⟩
  · intro h
    obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
    have h1 := key i (hi.mono fun _ h ↦ h.1)
    refine ⟨i, h1, ge_of_tendsto ?_ (hi.mono fun _ h ↦ h.2)⟩
    exact ((((σ i).continuousAt_coord h1.mem_right.2).tendsto.comp hy).sub
      (((σ i).continuousAt_coord h1.mem_left.2).tendsto.comp hx)).norm

/-- **The bound** (Bernard–Suhr, Lemma 5.12, for a hyperbolic field): `C` hyperbolic, `D n` decreasing to a subset of `C`, `K` compact. For some
`N`, no chain of `N` full steps of `D n` lies in `K`, for all `n ≥ N`. -/
theorem ClosedConeField.IsHyperbolic.exists_bound [LocallyCompactSpace M] {C : ClosedConeField E M} (hC : C.IsHyperbolic)
    {D : ℕ → ClosedConeField E M} (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier)
    (hK : IsCompact K) (hσ : ∀ i, (σ i).Bounds (D 0) K) :
    ∃ N, ∀ n ≥ N, ∀ x y, ¬ IsRelChain (FullStep σ (D n).withZero K) N x y := by
  by_contra hcon
  push Not at hcon
  choose n hn x y hxy using hcon
  choose f hf0 hf1 hf using hxy
  -- the `k`-th chain has `k` full steps of `D k`
  have hf' : ∀ k, ∀ j < k, FullStep σ (D k).withZero K (f k j) (f k (j + 1)) := fun k j hj ↦
    (hf k j hj).mono (union_subset_union_left _ (hD k (n k) (hn k)))
  set 𝒰 : Ultrafilter ℕ := hyperfilter ℕ with h𝒰
  have h𝒰' : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the limits of the cutting points
  have hlim : ∀ j, ∃ z ∈ K, Tendsto (fun k ↦ f k j) 𝒰 (𝓝 z) := fun j ↦ by
    refine hK.ultrafilter_le_nhds' (𝒰.map fun k ↦ f k j) ?_
    have : ∀ᶠ k in (𝒰 : Filter ℕ), f k j ∈ K := by
      filter_upwards [h𝒰' (eventually_gt_atTop j)] with k hk
      exact (hf' k j hk).anyStep.coneLe.mem_left
    exact this
  choose z hzK hz using hlim
  have hstep : ∀ j, ∃ i, ConeLe C.withZero (K ∩ (σ i).big) (z j) (z (j + 1)) ∧
      (σ i).r ≤ ‖(σ i).coord (z (j + 1)) - (σ i).coord (z j)‖ := fun j ↦
    (StepChart.exists_step_of_tendsto hD hDC hK hσ h𝒰' (hz j) (hz (j + 1))).2 (by
      filter_upwards [h𝒰' (eventually_gt_atTop j)] with k hk using hf' k j hk)
  -- they form a chain of `C` in `K`, which converges
  obtain ⟨q, -, hq, -⟩ := hC.exists_tendsto_of_chain hK hzK fun j ↦ by
    obtain ⟨i, hi, -⟩ := hstep j
    exact hi.mono Subset.rfl (subset_univ _)
  -- one chart is used by almost all steps
  obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 (Eventually.of_forall (f := (𝒰 : Filter ℕ)) hstep)
  have h1 : Tendsto z 𝒰 (𝓝 q) := hq.mono_left h𝒰'
  have h2 : Tendsto (fun j ↦ z (j + 1)) 𝒰 (𝓝 q) := (hq.comp (tendsto_add_atTop_nat 1)).mono_left h𝒰'
  have hqbig : q ∈ (σ i).big := (σ i).isCompact_big.isClosed.mem_of_tendsto h1 (hi.mono fun _ h ↦ h.1.mem_left.2)
  have h3 : Tendsto (fun j ↦ ‖(σ i).coord (z (j + 1)) - (σ i).coord (z j)‖) 𝒰 (𝓝 0) := by
    have := (((σ i).continuousAt_coord hqbig).tendsto.comp h2).sub (((σ i).continuousAt_coord hqbig).tendsto.comp h1)
    rw [sub_self] at this
    simpa using this.norm
  exact absurd (ge_of_tendsto h3 (hi.mono fun _ h ↦ h.2)) (not_le.2 (σ i).r_pos)

/-- **Every causal curve of `D n` in `K` is made of at most `N` steps, for `n ≥ N`.** -/
theorem ClosedConeField.IsHyperbolic.exists_cut_bound [LocallyCompactSpace M] {C : ClosedConeField E M} (hC : C.IsHyperbolic)
    {D : ℕ → ClosedConeField E M} (hD : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier) (hDC : ⋂ n, (D n).carrier ⊆ C.carrier)
    (hK : IsCompact K) (hσ : ∀ i, (σ i).Bounds (D 0) K) (hcov : K ⊆ ⋃ i, (σ i).ball (σ i).r) :
    ∃ N, ∀ n ≥ N, ∀ x y, ConeLe (D n).withZero K x y → JoinedIn σ (D n).withZero K N x y := by
  obtain ⟨N, hN⟩ := hC.exists_bound hD hDC hK hσ
  refine ⟨N, fun n hn x y ⟨γ, a, b, hγ, hx, hy⟩ ↦ ?_⟩
  subst hx hy
  rcases hγ.exists_cut hcov N with ⟨m, hm, z, h1, h2⟩ | ⟨z, h1⟩
  · exact ⟨m + 1, hm, (h1.mono fun _ _ h ↦ h.anyStep).snoc h2⟩
  · exact absurd h1 (hN n hn _ _)

end Family

end Causal
