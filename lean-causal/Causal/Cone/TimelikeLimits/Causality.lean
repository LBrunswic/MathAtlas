import Causal.Cone.Limit

/-!
# The causality of the limits of timelike curves

Target `T-loc-timelike-limits` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. Source: `programme/pde/atlas.toml`,
result R6.

> C_lim, whose causal curves are the finite chains of uniform limits of time-like curves

For a cone pair `P`, `Ω ⊆ C`, on a `C¹` manifold:

* `IsTimePath S U γ a b`: a continuous, piecewise `C¹` curve of `U` over `[a, b]`, with velocity in `S` on each piece: a timelike curve for
  `S = Ω`. `coneLt_iff_exists_timePath`: these curves give the `≪` of `Causal.Cone.Causality`.
* **`IsTimeLimit S U γ a b`**: `γ` is a curve of `U` over `[a, b]`, `a < b`, limit of timelike curves `γ_n` over `[a, b]`, locally uniformly, the `γ_n`
  equi-Lipschitz in the charts: the convergence of `IsLipCurve.of_tendsto_of_equiLipschitz`. The limit has to stay in `U`; if `U` is open the
  `γ_n` are then in `U` from some `n` on (`IsTimeLimit.eventually_mem`), so it is the same to ask it of them.
* `LimLe S U x y`: `x ∈ U`, and a finite chain, perhaps empty, of such limits goes from `x` to `y`.
* **`ConePair.limCausality`**: `LimLe Ω` with the `≪` of the pair is a `Causality`; `limCausality_causallyArcConnected`.
* **`ConePair.limCausality_leNested`**: it is slower than the causality of the pair, in finite dimension.
* `ConePair.limCausality_reverse`: time reversal.

## The choice of `≪`

The `≪` of the pair is kept: a timelike arc is the limit of the constant sequence, so `≪ ⊆ ≤` (`LimLe.of_coneLt`), and the openness of `I^±` does
not depend on `≤`. The empty `≪` satisfies the axioms too, but it forgets the timelike cones; with the present choice the two causalities of the
pair have the same `≪`, and only `≤` changes.

## Hypothesis checklist

| the target | here |
|---|---|
| `Ω` open inside `C` closed | ✓ any `P : ConePair E M` |
| regular fibres | ⚠ weakened: not used |
| finite dimension | ✓ asked only for « slower than the causality of the pair » |

## SCOPE (disclosed)

* The timelike curves are piecewise `C¹`, those of `≪`. The locally Lipschitz curves with velocity in `Ω` almost everywhere are not used: with them the
  limits could be more; the two are not compared.
* A chain of limits is not proved to be one limit.
* `≤` is not said to be locally closed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Piecewise `C¹` curves -/

/-- **A continuous, piecewise `C¹` curve of `U` over `[a, b]` with velocity in `S`**: it is a `C¹` arc on each of finitely many intervals which
follow one another. For `S` an open cone field: a timelike curve. -/
inductive IsTimePath (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) : (ℝ → M) → ℝ → ℝ → Prop
  | arc {γ δ : ℝ → M} {a b : ℝ} : IsTimeArc S U δ a b → EqOn γ δ (Icc a b) → IsTimePath S U γ a b
  | trans {γ : ℝ → M} {a b c : ℝ} : IsTimePath S U γ a b → IsTimePath S U γ b c → IsTimePath S U γ a c

variable {S S' : Set (TangentBundle 𝓘(ℝ, E) M)} {U U' : Set M} {γ γ' : ℝ → M} {a b c a' b' : ℝ} {x y z : M}

theorem IsTimeArc.isTimePath (h : IsTimeArc S U γ a b) : IsTimePath S U γ a b := .arc h fun _ _ ↦ rfl

namespace IsTimePath

theorem lt (h : IsTimePath S U γ a b) : a < b := by
  induction h with
  | arc h _ => exact h.lt
  | trans _ _ h1 h2 => exact h1.trans h2

theorem mem (h : IsTimePath S U γ a b) : ∀ t ∈ Icc a b, γ t ∈ U := by
  induction h with
  | arc h he => exact fun t ht ↦ he ht ▸ h.mem t ht
  | @trans a b c _ _ h1 h2 =>
    intro t ht
    rcases le_total t b with h | h
    exacts [h1 t ⟨ht.1, h⟩, h2 t ⟨h, ht.2⟩]

theorem mono (h : IsTimePath S U γ a b) (hS : S ⊆ S') (hU : U ⊆ U') : IsTimePath S' U' γ a b := by
  induction h with
  | arc h he => exact .arc (h.mono hS hU) he
  | trans _ _ h1 h2 => exact h1.trans h2

theorem congr (h : IsTimePath S U γ a b) (he : EqOn γ' γ (Icc a b)) : IsTimePath S U γ' a b := by
  induction h with
  | arc h he' => exact .arc h fun t ht ↦ (he ht).trans (he' ht)
  | trans h h' h1 h2 =>
    exact (h1 (he.mono (Icc_subset_Icc_right h'.lt.le))).trans (h2 (he.mono (Icc_subset_Icc_left h.lt.le)))

/-- A piece of a timelike curve; the open set may be changed. -/
theorem subpath (h : IsTimePath S U γ a b) (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) (hU : ∀ t ∈ Icc a' b', γ t ∈ U') :
    IsTimePath S U' γ a' b' := by
  induction h generalizing a' b' with
  | arc h he =>
    have he' := he.mono (Icc_subset_Icc ha hb)
    exact .arc (h.subarc ha hab hb fun t ht ↦ he' ht ▸ hU t ht) he'
  | @trans a m c _ _ h1 h2 =>
    rcases le_or_gt b' m with hm | hm
    · exact h1 ha hab hm hU
    rcases le_or_gt m a' with hm' | hm'
    · exact h2 hm' hab hb hU
    exact (h1 ha hm' le_rfl fun t ht ↦ hU t ⟨ht.1, ht.2.trans hm.le⟩).trans
      (h2 le_rfl hm hb fun t ht ↦ hU t ⟨hm'.le.trans ht.1, ht.2⟩)

/-- Translation of the parameter. -/
theorem comp_add (h : IsTimePath S U γ a b) (m : ℝ) : IsTimePath S U (γ ∘ fun t ↦ 1 * t + m) (a - m) (b - m) := by
  induction h with
  | arc h he =>
    refine .arc (h.comp_affine (k := 1) (m := m) (by linarith [h.lt]) (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      fun p hp ↦ by rwa [one_smul]) fun t ht ↦ he ⟨?_, ?_⟩
    · simpa using sub_le_iff_le_add.1 ht.1
    · simpa using le_sub_iff_add_le.1 ht.2
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Time reversal. -/
theorem reverse (h : IsTimePath S U γ a b) : IsTimePath (negVec ⁻¹' S) U (γ ∘ fun t ↦ -1 * t + 0) (-b) (-a) := by
  induction h with
  | arc h he =>
    refine .arc (h.comp_affine (k := -1) (m := 0) (by linarith [h.lt]) (fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      fun p hp ↦ ?_) fun t ht ↦ he ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [mem_preimage, neg_one_smul]
    exact (negVec_negVec p).symm ▸ hp
  | trans _ _ h1 h2 => exact h2.trans h1

/-- The ends of a timelike curve are joined by a chain of timelike arcs. -/
theorem coneLt (h : IsTimePath S U γ a b) : ConeLt S U (γ a) (γ b) := by
  induction h with
  | arc h he => exact .single ⟨_, _, _, h, (he ⟨le_rfl, h.lt.le⟩).symm, (he ⟨h.lt.le, le_rfl⟩).symm⟩
  | trans _ _ h1 h2 => exact TransGen.trans h1 h2

/-- A timelike curve is locally Lipschitz, with velocity in `S` almost everywhere. -/
theorem isLipCurve [IsManifold 𝓘(ℝ, E) 1 M] (h : IsTimePath S U γ a b) : IsLipCurve S U γ a b := by
  induction h with
  | arc h he => exact h.isLipCurve.congr he
  | trans _ _ h1 h2 => exact (h1.concat h2 rfl).congr fun t _ ↦ by simp

end IsTimePath

/-- **The timelike curves give the relation `≪`.** -/
theorem coneLt_iff_exists_timePath : ConeLt S U x y ↔ ∃ (γ : ℝ → M) (a b : ℝ), IsTimePath S U γ a b ∧ γ a = x ∧ γ b = y := by
  constructor
  · intro h
    induction h with
    | single h =>
      obtain ⟨γ, a, b, hγ, h1, h2⟩ := h
      exact ⟨γ, a, b, hγ.isTimePath, h1, h2⟩
    | tail _ h ih =>
      obtain ⟨γ, a, b, hγ, h1, h2⟩ := ih
      obtain ⟨γ', a', b', hγ', h1', h2'⟩ := h
      have k := hγ'.isTimePath.comp_add (a' - b)
      rw [sub_sub_cancel] at k
      have hlt := k.lt
      refine ⟨fun t ↦ if t ≤ b then γ t else (γ' ∘ fun t ↦ 1 * t + (a' - b)) t, a, b' - (a' - b), .trans (b := b) (hγ.congr fun t ht ↦ if_pos ht.2)
        (k.congr fun t ht ↦ ?_), by simp [hγ.lt.le, h1], ?_⟩
      · rcases ht.1.eq_or_lt with rfl | h
        · simp [h1', h2]
        · exact if_neg (not_le.2 h)
      · simp only [not_le.2 hlt, if_false, Function.comp_apply]
        rw [← h2']; congr 1; ring
  · rintro ⟨γ, a, b, h, rfl, rfl⟩
    exact h.coneLt

/-! ### Limits of timelike curves -/

/-- **A limit of timelike curves**, `S` the timelike cones: `γ`, a curve of `U` over `[a, b]`, `a < b`, is the limit of timelike curves `γ_n` over
`[a, b]`: `γ_n(s) → γ(t)` as `n → ∞` and `s → t`, for each `t` (local uniform convergence), and near each `t` the `γ_n` have a common Lipschitz
constant, for `n` large, in the chart at `γ t`. -/
structure IsTimeLimit (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (γ : ℝ → M) (a b : ℝ) : Prop where
  lt : a < b
  mem : ∀ t ∈ Icc a b, γ t ∈ U
  continuousOn : ContinuousOn γ (Icc a b)
  exists_seq : ∃ c : ℕ → ℝ → M, (∀ n, IsTimePath S univ (c n) a b) ∧
    (∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t))) ∧
    ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t, ∀ᶠ n in atTop, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (c n σ)) N

namespace IsTimeLimit

theorem mono (h : IsTimeLimit S U γ a b) (hS : S ⊆ S') (hU : U ⊆ U') : IsTimeLimit S' U' γ a b := by
  obtain ⟨c, h1, h2, h3⟩ := h.exists_seq
  exact ⟨h.lt, fun t ht ↦ hU (h.mem t ht), h.continuousOn, c, fun n ↦ (h1 n).mono hS Subset.rfl, h2, h3⟩

theorem subarc (h : IsTimeLimit S U γ a b) (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) (hU : ∀ t ∈ Icc a' b', γ t ∈ U') :
    IsTimeLimit S U' γ a' b' := by
  obtain ⟨c, h1, h2, h3⟩ := h.exists_seq
  have hs := Icc_subset_Icc ha hb
  refine ⟨hab, hU, h.continuousOn.mono hs, c, fun n ↦ (h1 n).subpath ha hab hb fun _ _ ↦ trivial,
    fun t ht ↦ (h2 t (hs ht)).mono_left (prod_mono le_rfl (nhdsWithin_mono t hs)), fun t ht ↦ ?_⟩
  obtain ⟨K, N, hN, h⟩ := h3 t (hs ht)
  exact ⟨K, N, nhdsWithin_mono t hs hN, h⟩

/-- If `U` is open, the approximating curves are in `U` from some index on. -/
theorem eventually_mem (hU : IsOpen U) {c : ℕ → ℝ → M} (h : ∀ t ∈ Icc a b, γ t ∈ U)
    (hlim : ∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t))) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, c n t ∈ U := by
  refine (isCompact_Icc (a := a) (b := b)).induction_on (p := fun s ↦ ∀ᶠ n in atTop, ∀ t ∈ s, c n t ∈ U) (by simp)
    (fun s t hst h ↦ h.mono fun n h x hx ↦ h x (hst hx)) (fun s t h1 h2 ↦ ?_) fun t ht ↦ ?_
  · filter_upwards [h1, h2] with n h1 h2 x hx using hx.elim (h1 x) (h2 x)
  · obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 ((hlim t ht).eventually (hU.mem_nhds (h t ht)))
    exact ⟨{s | Q s}, hQ, hP.mono fun n hn s hs ↦ hPQ hn hs⟩

/-- For `U` open the approximating curves can be taken in `U`. -/
theorem exists_seq_mem (h : IsTimeLimit S U γ a b) (hU : IsOpen U) : ∃ c : ℕ → ℝ → M, (∀ n, IsTimePath S U (c n) a b) ∧
    (∀ t ∈ Icc a b, Tendsto (fun z : ℕ × ℝ ↦ c z.1 z.2) (atTop ×ˢ 𝓝[Icc a b] t) (𝓝 (γ t))) ∧
    ∀ t ∈ Icc a b, ∃ K : ℝ≥0, ∃ N ∈ 𝓝[Icc a b] t, ∀ᶠ n in atTop, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (c n σ)) N := by
  obtain ⟨c, h1, h2, h3⟩ := h.exists_seq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (eventually_mem hU h.mem h2)
  have hs : Tendsto (fun n ↦ n + n₀) atTop atTop := tendsto_add_atTop_nat n₀
  refine ⟨fun n ↦ c (n + n₀), fun n ↦ (h1 _).subpath le_rfl h.lt le_rfl (hn₀ _ (Nat.le_add_left _ _)),
    fun t ht ↦ (h2 t ht).comp (hs.prodMap tendsto_id), fun t ht ↦ ?_⟩
  obtain ⟨K, N, hN, h⟩ := h3 t ht
  exact ⟨K, N, hN, hs.eventually h⟩

theorem reverse (h : IsTimeLimit S U γ a b) : IsTimeLimit (negVec ⁻¹' S) U (γ ∘ fun t ↦ -1 * t + 0) (-b) (-a) := by
  obtain ⟨c, h1, h2, h3⟩ := h.exists_seq
  have hm : MapsTo (fun t : ℝ ↦ -1 * t + 0) (Icc (-b) (-a)) (Icc a b) := fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hc : Continuous fun t : ℝ ↦ -1 * t + 0 := by fun_prop
  have ht' : ∀ t, Tendsto (fun t : ℝ ↦ -1 * t + 0) (𝓝[Icc (-b) (-a)] t) (𝓝[Icc a b] (-1 * t + 0)) := fun t ↦
    hc.continuousWithinAt.tendsto_nhdsWithin hm
  refine ⟨neg_lt_neg h.lt, fun t ht ↦ h.mem _ (hm ht), h.continuousOn.comp hc.continuousOn hm, fun n ↦ c n ∘ fun t ↦ -1 * t + 0,
    fun n ↦ (h1 n).reverse, fun t ht ↦ (h2 _ (hm ht)).comp (tendsto_id.prodMap (ht' t)), fun t ht ↦ ?_⟩
  obtain ⟨K, N, hN, h⟩ := h3 _ (hm ht)
  refine ⟨K, (fun t : ℝ ↦ -1 * t + 0) ⁻¹' N, ht' t hN, h.mono fun n hn ↦ ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ (hn.dist_le_mul _ hx _ hy).trans (le_of_eq ?_)
  congr 1
  rw [Real.dist_eq, Real.dist_eq, show -1 * x + 0 - (-1 * y + 0) = -(x - y) by ring, abs_neg]

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- A timelike curve is a limit of timelike curves. -/
theorem of_timePath (h : IsTimePath S U γ a b) : IsTimeLimit S U γ a b := by
  have h' := h.isLipCurve
  refine ⟨h.lt, h.mem, h'.continuousOn, fun _ ↦ γ, fun _ ↦ h.mono Subset.rfl (subset_univ _), fun t ht ↦
    (h'.continuousOn t ht).tendsto.comp tendsto_snd, fun t ht ↦ ?_⟩
  obtain ⟨-, K, N, hN, hK⟩ := h'.lip t ht
  exact ⟨K, N, hN, Eventually.of_forall fun _ ↦ hK⟩

/-- **A limit of timelike curves is a causal curve of the closed cones.** -/
theorem isLipCurve [FiniteDimensional ℝ E] {C : ClosedConeField E M} (hSC : S ⊆ C.withZero) (h : IsTimeLimit S U γ a b) :
    IsLipCurve C.withZero U γ a b := by
  obtain ⟨c, h1, h2, h3⟩ := h.exists_seq
  exact .of_tendsto_of_equiLipschitz (D := fun _ ↦ C) (fun _ _ _ ↦ Subset.rfl) (iInter_subset _ 0) h.lt.le
    (fun n ↦ (h1 n).isLipCurve.mono hSC Subset.rfl) h2 h.continuousOn h3 h.mem

end IsTimeLimit

/-! ### The relation -/

/-- One limit of timelike curves of `U` goes from `x` to `y`. -/
def LimStep (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (x y : M) : Prop :=
  ∃ (γ : ℝ → M) (a b : ℝ), IsTimeLimit S U γ a b ∧ γ a = x ∧ γ b = y

/-- **`x ≤ y` in `U`, by limits of timelike curves**: `x ∈ U`, and a finite chain, perhaps empty, of limits of timelike curves of `U` goes from `x` to
`y`. -/
def LimLe (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (x y : M) : Prop := x ∈ U ∧ ReflTransGen (LimStep S U) x y

theorem LimStep.mono (h : LimStep S U x y) (hS : S ⊆ S') (hU : U ⊆ U') : LimStep S' U' x y := by
  obtain ⟨γ, a, b, h, h1, h2⟩ := h
  exact ⟨γ, a, b, h.mono hS hU, h1, h2⟩

namespace LimLe

theorem mono (h : LimLe S U x y) (hS : S ⊆ S') (hU : U ⊆ U') : LimLe S' U' x y :=
  ⟨hU h.1, ReflTransGen.mono (fun _ _ h ↦ h.mono hS hU) h.2⟩

theorem mem_right (h : LimLe S U x y) : y ∈ U := by
  rcases ReflTransGen.cases_tail_iff _ _ _ |>.1 h.2 with rfl | ⟨_, -, γ, a, b, hγ, -, rfl⟩
  exacts [h.1, hγ.mem b ⟨hγ.lt.le, le_rfl⟩]

theorem of_step (h : LimStep S U x y) : LimLe S U x y := by
  refine ⟨?_, .single h⟩
  obtain ⟨γ, a, b, h, rfl, -⟩ := h
  exact h.mem a ⟨le_rfl, h.lt.le⟩

theorem trans (h : LimLe S U x y) (h' : LimLe S U y z) : LimLe S U x z := ⟨h.1, h.2.trans h'.2⟩

theorem reverse (h : LimLe S U x y) : LimLe (negVec ⁻¹' S) U y x := by
  refine ⟨h.mem_right, reflTransGen_swap.1 (ReflTransGen.mono (fun x y h ↦ ?_) h.2)⟩
  obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := h
  exact ⟨_, -b, -a, hγ.reverse, by simp, by simp⟩

theorem reverse_iff : LimLe (negVec ⁻¹' S) U y x ↔ LimLe S U x y :=
  ⟨fun h ↦ preimage_negVec_negVec S ▸ h.reverse, reverse⟩

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- `≪ ⊆ ≤`. -/
theorem of_coneLt (h : ConeLt S U x y) : LimLe S U x y := by
  obtain ⟨γ, a, b, h, h1, h2⟩ := coneLt_iff_exists_timePath.1 h
  exact of_step ⟨γ, a, b, .of_timePath h, h1, h2⟩

/-- **A chain of limits of timelike curves gives one causal curve of the closed cones.** -/
theorem coneLe [FiniteDimensional ℝ E] {C : ClosedConeField E M} (hSC : S ⊆ C.withZero) (h : LimLe S U x y) : ConeLe C.withZero U x y := by
  obtain ⟨hx, h⟩ := h
  induction h with
  | refl => exact .refl hx
  | tail _ h ih =>
    obtain ⟨γ, a, b, h, h1, h2⟩ := h
    exact ih.trans ⟨γ, a, b, h.isLipCurve hSC, h1, h2⟩

end LimLe

/-! ### The causality -/

namespace ConePair

variable [IsManifold 𝓘(ℝ, E) 1 M] (P : ConePair E M)

/-- The precausality of the limits of timelike curves. -/
def limPrecausality : Precausality M where
  le U x y := LimLe P.timelike.carrier U x y
  lt U x y := ConeLt P.timelike.carrier U x y
  le_mem_left h := h.1
  le_mem_right h := h.mem_right
  lt_mem_left h := h.mem_left
  lt_mem_right h := h.mem_right
  le_refl h := ⟨h, .refl⟩
  le_trans h h' := h.trans h'
  lt_trans h h' := TransGen.trans h h'
  le_mono hVU _ _ h := h.mono Subset.rfl hVU
  lt_mono hVU _ _ h := h.mono Subset.rfl hVU

variable {P}

/-- A limit of timelike curves is a causal curve of this precausality. -/
theorem _root_.Causal.IsTimeLimit.curveOn {U : Opens M} (h : IsTimeLimit P.timelike.carrier (U : Set M) γ a b) :
    CurveOn P.limPrecausality.le U γ a b where
  mem := h.mem
  rel t ht N _ htN := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h.continuousOn t ht (N.isOpen.mem_nhds htN))
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    refine .of_step ⟨γ, s, s', h.subarc hs.1 h2 hs'.2 fun q hq ↦ hsub ⟨?_, hs.1.trans hq.1, hq.2.trans hs'.2⟩, rfl, rfl⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

variable (P)

theorem exists_curveOn_limLe (U : Opens M) (x y : M) (h : P.limPrecausality.le U x y) :
    ∃ c : ℝ → M, CurveOn P.limPrecausality.le U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  obtain ⟨hx, h⟩ := h
  rcases reflTransGen_iff_eq_or_transGen.1 h with rfl | h
  · exact CurveOn.exists_const (fun _ ↦ P.limPrecausality.le_refl) hx
  · refine CurveOn.exists_of_transGen P.limPrecausality.isRelFamily_le ?_ h
    rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
    exact hγ.curveOn.exists_unit hγ.lt

/-- **The causality of the limits of timelike curves**: `x ≤_U y` iff a finite chain of uniform limits of timelike curves goes from `x` to `y` in
`U`; `≪` is that of the pair. -/
def limCausality : Causality M where
  toPrecausality := P.limPrecausality
  le_of_lt h := .of_coneLt h
  isOpen_lt_right U x := isOpen_coneLt_right P.timelike.isOpen U.isOpen x
  isOpen_lt_left U x := isOpen_coneLt_left P.timelike.isOpen U.isOpen x
  glues := P.limPrecausality.glues_of_curves P.exists_curveOn_limLe P.exists_curveOn_lt

variable {P} {U : Opens M} {x y : M}

theorem limCausality_le_iff : P.limCausality.le U x y ↔ x ∈ U ∧ ReflTransGen (LimStep P.timelike.carrier (U : Set M)) x y := Iff.rfl

/-- The two causalities of the pair have the same `≪`. -/
theorem limCausality_lt_iff : P.limCausality.lt U x y ↔ P.causality.lt U x y := Iff.rfl

variable (P)

/-- **It is causally arc-connected.** -/
theorem limCausality_causallyArcConnected : P.limCausality.CausallyArcConnected :=
  Causality.causallyArcConnectedOn_iff.2 fun U _ x y ↦ ⟨P.exists_curveOn_limLe U x y, P.exists_curveOn_lt U x y⟩

/-- **It is slower than the causality of the pair.** -/
theorem limCausality_leNested [FiniteDimensional ℝ E] : Causality.LeNested P.limCausality P.causality := fun _ _ _ h ↦
  LimLe.coneLe P.timelike_subset_withZero h

/-- **Time reversal.** -/
theorem limCausality_reverse : P.reverse.limCausality = P.limCausality.dual := by
  refine causality_eq_of_toPrecausality (Precausality.ext ?_ ?_)
  · funext U x y
    exact propext LimLe.reverse_iff
  · funext U x y
    exact propext coneLt_reverse_iff

end ConePair

end Causal
