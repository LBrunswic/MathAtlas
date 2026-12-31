import Causal.Ode.Basic
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Existence, uniqueness, continuous dependence

`thm:cauchy-lipschitz` of `lectures/ett/14-ode.tex`. Owned by `T-loc-ode-events`; `T-loc-ode-maximal` uses the statements.

> (existence) Each point of $\Omega$ has a neighbourhood $N\subset\Omega$ for which there is $\varepsilon>0$ such that, for every $(b,y)\in N$, there is a
> solution $\xi$ on $[b-\varepsilon,b+\varepsilon]$ with $\xi(b)=y$. (uniqueness) Two solutions on the same interval which are equal at one point are equal.
> (continuity) Let $\xi$ be a solution on $[b,c]$, or on $[c,b]$, and $\eta>0$. There is $\delta>0$ such that, for every $y\in E$ with
> $\|y-\xi(b)\|<\delta$, there is a solution $\zeta$ on the same interval, with $\zeta(b)=y$ and $\|\zeta(t)-\xi(t)\|<\eta$ for all $t$ in it.

* `Field.exists_box`: near an event, a box on which `F` is bounded, and Lipschitz in `x`.
* `Field.rev`: the equation with the time reversed, and `Field.IsSolution.rev`, `Field.IsSolution.of_rev`.
* `Field.IsSolution.piecewise`: two solutions with the same value at the common end form one.
* `exists_solution`, `Solution.eqOn`, `exists_solution_near`: existence, uniqueness, continuous dependence.
* `exists_extension`: a solution on a segment goes on, at both ends.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: not separable; complete only for the existence and the continuous dependence |
| `I` an interval, not reduced to a point | ⚠ weakened: any order-connected set |
| `ξ` a solution on `[b, c]` or on `[c, b]`, the value given at `b` | ⚠ weakened: at any point of the segment |
| solutions of class `C¹` | ✓ the derivative is `F (t, ξ t)`, which is continuous on `I`, as `F` is on its domain and `ξ` on `I` |

## SCOPE (disclosed)

Nothing of the statement is left out. Only the continuity in the initial condition is here; that the flow of an autonomous field of class `C^n`, `n ≥ 1`,
is of class `C^n` is `Causal.OdeDependence.Flow` (namespace `Causal.ODE`), with another definition of the solutions.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] {F : Field E}

/-- Near an event, a closed box in the domain on which `F` is bounded, and Lipschitz in the second variable. -/
theorem Field.exists_box (F : Field E) {p : ℝ × E} (hp : p ∈ F.dom) :
    ∃ ρ > 0, ∃ K M : ℝ≥0, (∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), ∀ x ∈ closedBall p.2 ρ, (t, x) ∈ F.dom ∧ ‖F (t, x)‖ ≤ M) ∧
      ∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), LipschitzOnWith K (fun x => F (t, x)) (closedBall p.2 ρ) := by
  obtain ⟨V, hV, hVd, L, hL⟩ := F.lipschitz p hp
  have hc : ContinuousAt F.toFun p := F.continuousOn.continuousAt (F.dom.isOpen.mem_nhds hp)
  have hb : ∀ᶠ q in 𝓝 p, ‖F q‖ < ‖F p‖ + 1 := hc.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem hV hb)
  have key : ∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), ∀ x ∈ closedBall p.2 ρ, (t, x) ∈ closedBall p ρ := by
    intro t ht x hx
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    exact ⟨by rw [Real.dist_eq, abs_le]; constructor <;> linarith [ht.1, ht.2], hx⟩
  refine ⟨ρ, hρ, L.toNNReal, (‖F p‖ + 1).toNNReal, fun t ht x hx => ?_, fun t ht => ?_⟩
  · have := hρV (key t ht x hx)
    exact ⟨hVd this.1, le_trans (le_of_lt this.2) (Real.le_coe_toNNReal _)⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (hL t x y (hρV (key t ht x hx)).1 (hρV (key t ht y hy)).1).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

variable [NormedSpace ℝ E]

theorem Field.IsSolution.mono {I J : Set ℝ} {ξ : ℝ → E} (h : F.IsSolution I ξ) (hJ : J ⊆ I) : F.IsSolution J ξ :=
  fun t ht => ⟨(h t (hJ ht)).1, (h t (hJ ht)).2.mono hJ⟩

theorem Field.IsSolution.continuousOn {I : Set ℝ} {ξ : ℝ → E} (h : F.IsSolution I ξ) : ContinuousOn ξ I :=
  fun t ht => (h t ht).2.continuousWithinAt

theorem Field.IsSolution.congr {I : Set ℝ} {ξ ζ : ℝ → E} (h : F.IsSolution I ξ) (he : EqOn ζ ξ I) : F.IsSolution I ζ := by
  intro t ht
  rw [he ht]
  exact ⟨(h t ht).1, (h t ht).2.congr he (he ht)⟩

/-- The equation with the time reversed. -/
def Field.rev (F : Field E) : Field E where
  dom := ⟨(fun p : ℝ × E => (-p.1, p.2)) ⁻¹' F.dom, F.dom.isOpen.preimage (by fun_prop)⟩
  toFun p := -F (-p.1, p.2)
  continuousOn := (F.continuousOn.comp (f := fun p : ℝ × E => (-p.1, p.2)) (by fun_prop) (fun _ h => h)).neg
  lipschitz p hp := by
    obtain ⟨V, hV, hVd, L, hL⟩ := F.lipschitz (-p.1, p.2) hp
    have hc : Continuous fun p : ℝ × E => (-p.1, p.2) := by fun_prop
    refine ⟨_, hc.continuousAt.preimage_mem_nhds hV, fun q hq => hVd hq, L, fun t x y hx hy => ?_⟩
    have := hL (-t) x y hx hy
    rw [neg_sub_neg, norm_sub_rev]
    exact this

omit [NormedSpace ℝ E] in
theorem Field.mem_rev_dom {p : ℝ × E} : p ∈ F.rev.dom ↔ (-p.1, p.2) ∈ F.dom := Iff.rfl

omit [NormedSpace ℝ E] in
theorem Field.rev_apply (p : ℝ × E) : F.rev p = -F (-p.1, p.2) := rfl

omit [NormedSpace ℝ E] in
theorem Field.rev_rev_apply (p : ℝ × E) : F.rev.rev p = F p := by simp [Field.rev_apply]

theorem Field.IsSolution.rev {I : Set ℝ} {ξ : ℝ → E} (h : F.IsSolution I ξ) : F.rev.IsSolution (-I) (fun t => ξ (-t)) := by
  intro t ht
  have h1 := h (-t) ht
  refine ⟨h1.1, ?_⟩
  have h2 := HasDerivWithinAt.scomp (h := fun t : ℝ => -t) (h' := -1) t h1.2 (hasDerivAt_neg t).hasDerivWithinAt
    (fun s (hs : s ∈ -I) => hs)
  rw [Field.rev_apply]
  simpa [Function.comp_def] using h2

theorem Field.IsSolution.of_rev {I : Set ℝ} {ξ : ℝ → E} (h : F.rev.IsSolution I ξ) : F.IsSolution (-I) (fun t => ξ (-t)) := by
  intro t ht
  have h1 := h.rev t ht
  refine ⟨by simpa [Field.mem_rev_dom] using h1.1, ?_⟩
  simpa [Field.rev_rev_apply] using h1.2

/-- Two solutions with the same value at the common end of two segments form one solution. -/
theorem Field.IsSolution.piecewise {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {ξ ζ : ℝ → E} (h : F.IsSolution (Icc a b) ξ)
    (h' : F.IsSolution (Icc b c) ζ) (he : ξ b = ζ b) :
    F.IsSolution (Icc a c) (fun t => if t ≤ b then ξ t else ζ t) := by
  set χ : ℝ → E := fun t => if t ≤ b then ξ t else ζ t with hχ
  have h1 : EqOn χ ξ (Icc a b) := fun t ht => if_pos ht.2
  have h2 : EqOn χ ζ (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [hχ, he]
    · exact if_neg (not_le.2 hlt)
  have k1 := h.congr h1
  have k2 := h'.congr h2
  have hu : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  intro t ht
  refine ⟨?_, ?_⟩
  · rcases le_total t b with hb | hb
    · exact (k1 t ⟨ht.1, hb⟩).1
    · exact (k2 t ⟨hb, ht.2⟩).1
  · rw [hu]
    refine HasDerivWithinAt.union ?_ ?_
    · rcases le_or_gt t b with hb | hb
      · exact (k1 t ⟨ht.1, hb⟩).2
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [isClosed_Icc.closure_eq]
        exact fun hh => absurd hh.2 (not_le.2 hb)
    · rcases le_or_gt b t with hb | hb
      · exact (k2 t ⟨hb, ht.2⟩).2
      · refine HasFDerivWithinAt.of_notMem_closure ?_
        rw [isClosed_Icc.closure_eq]
        exact fun hh => absurd hh.1 (not_le.2 hb)

/-- The derivative on the right, for the lemma of Grönwall. -/
theorem Field.IsSolution.hasDerivWithinAt_Ici {a b : ℝ} {ξ : ℝ → E} (h : F.IsSolution (Icc a b) ξ) {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt ξ (F (t, ξ t)) (Ici t) t :=
  (h t ⟨ht.1, ht.2.le⟩).2.mono_of_mem_nhdsWithin
    (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))

/-- Grönwall for two solutions in a box. -/
theorem dist_le_of_box {ρ : ℝ} {K : ℝ≥0} {p : ℝ × E} (hK : ∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), LipschitzOnWith K (fun x => F (t, x)) (closedBall p.2 ρ))
    {a b : ℝ} (hI : Icc a b ⊆ Icc (p.1 - ρ) (p.1 + ρ)) {ξ ζ : ℝ → E} (h : F.IsSolution (Icc a b) ξ) (h' : F.IsSolution (Icc a b) ζ)
    (hξ : ∀ t ∈ Icc a b, ξ t ∈ closedBall p.2 ρ) (hζ : ∀ t ∈ Icc a b, ζ t ∈ closedBall p.2 ρ) :
    ∀ t ∈ Icc a b, dist (ξ t) (ζ t) ≤ dist (ξ a) (ζ a) * Real.exp (K * (t - a)) :=
  dist_le_of_trajectories_ODE_of_mem (v := fun t x => F (t, x)) (s := fun _ => closedBall p.2 ρ)
    (fun t ht => hK t (hI (Ico_subset_Icc_self ht))) h.continuousOn (fun _ ht => h.hasDerivWithinAt_Ici ht)
    (fun t ht => hξ t (Ico_subset_Icc_self ht)) h'.continuousOn (fun _ ht => h'.hasDerivWithinAt_Ici ht)
    (fun t ht => hζ t (Ico_subset_Icc_self ht)) le_rfl

omit [NormedSpace ℝ E] in
/-- A curve which is continuous on the right stays in a box for a small time. -/
theorem exists_mem_box {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} {ξ : ℝ → E} (h : ContinuousOn ξ (Icc a b)) (hab : a < b) :
    ∃ c ∈ Ioc a b, Icc a c ⊆ Icc (a - ρ) (a + ρ) ∧ ∀ t ∈ Icc a c, ξ t ∈ closedBall (ξ a) ρ := by
  have h1 : ∀ᶠ t in 𝓝[Icc a b] a, ξ t ∈ closedBall (ξ a) ρ :=
    (h a (left_mem_Icc.2 hab.le)) (closedBall_mem_nhds _ hρ)
  rw [nhdsWithin_Icc_eq_nhdsGE hab] at h1
  obtain ⟨c, hc, hc'⟩ := (mem_nhdsGE_iff_exists_Icc_subset (α := ℝ)).1 h1
  have hc : a < c := hc
  refine ⟨min (min c b) (a + ρ), ⟨by simp [hc, hab, hρ], by simp⟩, ?_, fun t ht => hc' ⟨ht.1, ht.2.trans (by simp)⟩⟩
  exact Icc_subset_Icc (by linarith) (min_le_right _ _)

theorem Solution.eqOn_right {a b : ℝ} {ξ ζ : ℝ → E} (h : F.IsSolution (Icc a b) ξ) (h' : F.IsSolution (Icc a b) ζ)
    (he : ξ a = ζ a) : EqOn ξ ζ (Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty (not_le.2 hab)]
  have hcl : IsClosed ({t | ξ t = ζ t} ∩ Icc a b) := by
    have : {t | ξ t = ζ t} ∩ Icc a b = Icc a b ∩ (fun t => ξ t - ζ t) ⁻¹' {0} := by
      ext t; simp [sub_eq_zero, and_comm]
    rw [this]
    exact (h.continuousOn.sub h'.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  refine fun t ht => hcl.Icc_subset_of_forall_exists_gt he (fun x hx y hy => ?_) ht
  have hx1 : ξ x = ζ x := hx.1
  have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx.2
  obtain ⟨ρ, hρ, K, M, -, hK⟩ := F.exists_box (h x hxI).1
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hxI.1
  obtain ⟨c, hc, hcb, hcξ⟩ := exists_mem_box hρ (h.mono hsub).continuousOn hx.2.2
  obtain ⟨d, hd, hdb, hdζ⟩ := exists_mem_box hρ (h'.mono hsub).continuousOn hx.2.2
  have hy : x < y := hy
  refine ⟨min (min c d) y, ?_, by simp [hc.1, hd.1, hy], min_le_right _ _⟩
  set e := min (min c d) y
  have hec : e ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hed : e ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hxe : x ≤ e := by simp [e, hc.1.le, hd.1.le, hy.le]
  have hse : Icc x e ⊆ Icc a b := Icc_subset_Icc hxI.1 (hec.trans hc.2)
  have := dist_le_of_box hK ((Icc_subset_Icc_right hec).trans hcb) (h.mono hse) (h'.mono hse)
    (fun t ht => hcξ t ⟨ht.1, ht.2.trans hec⟩) (fun t ht => by simpa [hx1] using hdζ t ⟨ht.1, ht.2.trans hed⟩) e ⟨hxe, le_rfl⟩
  rw [hx1, dist_self, zero_mul] at this
  exact dist_le_zero.1 this

/-- **Uniqueness** on an interval. -/
theorem Solution.eqOn {I : Set ℝ} (hI : I.OrdConnected) {ξ ζ : ℝ → E} (h : F.IsSolution I ξ) (h' : F.IsSolution I ζ)
    {t₀ : ℝ} (ht : t₀ ∈ I) (he : ξ t₀ = ζ t₀) : EqOn ξ ζ I := by
  intro t htI
  rcases le_total t₀ t with hle | hle
  · exact Solution.eqOn_right (h.mono (hI.out ht htI)) (h'.mono (hI.out ht htI)) he ⟨hle, le_rfl⟩
  · have h1 := (h.mono (hI.out htI ht)).rev
    have h2 := (h'.mono (hI.out htI ht)).rev
    rw [neg_Icc] at h1 h2
    simpa using Solution.eqOn_right h1 h2 (by simpa using he) (show -t ∈ Icc (-t₀) (-t) from ⟨neg_le_neg hle, le_rfl⟩)

variable [CompleteSpace E]

/-- Picard and Lindelöf in a box, with a solution which stays in the box. -/
theorem exists_solution_of_box {ρ : ℝ} (hρ : 0 < ρ) {K M : ℝ≥0} {p : ℝ × E}
    (hM : ∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), ∀ x ∈ closedBall p.2 ρ, (t, x) ∈ F.dom ∧ ‖F (t, x)‖ ≤ M)
    (hK : ∀ t ∈ Icc (p.1 - ρ) (p.1 + ρ), LipschitzOnWith K (fun x => F (t, x)) (closedBall p.2 ρ)) :
    ∃ ε > 0, ε ≤ ρ / 2 ∧ ∀ q ∈ closedBall p (ρ / 2), ∃ ξ : ℝ → E, ξ q.1 = q.2 ∧ F.IsSolution (Icc (q.1 - ε) (q.1 + ε)) ξ ∧
      ∀ t, ξ t ∈ closedBall p.2 ρ := by
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  refine ⟨ρ / 2 / (M + 1), by positivity, ?_, fun q hq => ?_⟩
  · exact div_le_self (by positivity) (by simp)
  set ε := ρ / 2 / ((M : ℝ) + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hερ : ε ≤ ρ / 2 := div_le_self (by positivity) (by simp)
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hq
  have hIs : Icc (q.1 - ε) (q.1 + ε) ⊆ Icc (p.1 - ρ) (p.1 + ρ) :=
    Icc_subset_Icc (by linarith [hq.1.1]) (by linarith [hq.1.2])
  have hBs : closedBall q.2 (ρ / 2) ⊆ closedBall p.2 ρ :=
    closedBall_subset_closedBall' (by linarith [hq.2])
  have hq0 : q.1 ∈ Icc (q.1 - ε) (q.1 + ε) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof (fun t x => F (t, x)) (⟨q.1, hq0⟩ : Icc (q.1 - ε) (q.1 + ε)) q.2 (ρ / 2).toNNReal 0 M K := by
    have hr : ((ρ / 2).toNNReal : ℝ) = ρ / 2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨fun t ht => ?_, fun x hx => ?_, fun t ht x hx => ?_, ?_⟩
    · rw [hr]; exact (hK t (hIs ht)).mono hBs
    · rw [hr] at hx
      exact F.continuousOn.comp (f := fun t => (t, x)) (by fun_prop) (fun t ht => (hM t (hIs ht) x (hBs hx)).1)
    · rw [hr] at hx; exact (hM t (hIs ht) x (hBs hx)).2
    · rw [hr]
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_zero, sub_zero]
      rw [hε, mul_div_assoc', div_le_iff₀ hM1]
      nlinarith [M.2, hρ]
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL (mem_closedBall_self le_rfl)
  have hmem : ∀ t, α.compProj t ∈ closedBall p.2 ρ := by
    intro t
    have := α.compProj_mem_closedBall hPL.mul_max_le (t := t)
    rw [Real.coe_toNNReal _ (by positivity)] at this
    exact hBs this
  refine ⟨α.compProj, ?_, fun t ht => ⟨(hM t (hIs ht) _ (hmem t)).1, ?_⟩, hmem⟩
  · rw [ODE.FunSpace.compProj_of_mem hq0, ← hα, ODE.FunSpace.next_apply₀]
  · apply ODE.hasDerivWithinAt_picard_Icc hq0 hPL.continuousOn_uncurry
      α.continuous_compProj.continuousOn (fun _ ht' ↦ α.compProj_mem_closedBall hPL.mul_max_le)
      q.2 ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- **Existence**, with the same `ε` near a point. -/
theorem exists_solution {p : ℝ × E} (hp : p ∈ F.dom) :
    ∃ N ∈ 𝓝 p, ∃ ε > 0, ∀ q ∈ N, ∃ ξ : ℝ → E, ξ q.1 = q.2 ∧ F.IsSolution (Icc (q.1 - ε) (q.1 + ε)) ξ := by
  obtain ⟨ρ, hρ, K, M, hM, hK⟩ := F.exists_box hp
  obtain ⟨ε, hε, -, h⟩ := exists_solution_of_box hρ hM hK
  refine ⟨_, closedBall_mem_nhds p (half_pos hρ), ε, hε, fun q hq => ?_⟩
  obtain ⟨ξ, h1, h2, -⟩ := h q hq
  exact ⟨ξ, h1, h2⟩

/-- A solution on a segment goes on, at both ends. -/
theorem exists_extension {b c : ℝ} (hbc : b ≤ c) {ξ : ℝ → E} (h : F.IsSolution (Icc b c) ξ) :
    ∃ ε > 0, ∃ ζ : ℝ → E, F.IsSolution (Icc (b - ε) (c + ε)) ζ ∧ EqOn ζ ξ (Icc b c) := by
  obtain ⟨N₁, hN₁, ε₁, hε₁, h₁⟩ := exists_solution (h c ⟨hbc, le_rfl⟩).1
  obtain ⟨N₂, hN₂, ε₂, hε₂, h₂⟩ := exists_solution (h b ⟨le_rfl, hbc⟩).1
  obtain ⟨η₁, k₁, hη₁⟩ := h₁ _ (mem_of_mem_nhds hN₁)
  obtain ⟨η₂, k₂, hη₂⟩ := h₂ _ (mem_of_mem_nhds hN₂)
  simp only at k₁ hη₁ k₂ hη₂
  have h3 := h.piecewise hbc (by linarith : c ≤ c + ε₁) (hη₁.mono (Icc_subset_Icc (by linarith) le_rfl)) k₁.symm
  set θ : ℝ → E := fun t => if t ≤ c then ξ t else η₁ t with hθ
  have hθξ : EqOn θ ξ (Icc b c) := fun t ht => if_pos ht.2
  have h4 := (hη₂.mono (Icc_subset_Icc le_rfl (by linarith : b ≤ b + ε₂))).piecewise (by linarith) (by linarith : b ≤ c + ε₁) h3
    (k₂.trans (hθξ ⟨le_rfl, hbc⟩).symm)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, _, h4.mono (Icc_subset_Icc (by linarith [min_le_right ε₁ ε₂]) (by linarith [min_le_left ε₁ ε₂])),
    fun t ht => ?_⟩
  rcases ht.1.eq_or_lt with rfl | hlt
  · simp [k₂]
  · simp only [not_le.2 hlt, if_false]; exact hθξ ht

/-- `Near F ξ a c`: the continuous dependence from `a` to `c`. -/
private def Near (F : Field E) (ξ : ℝ → E) (a c : ℝ) : Prop :=
  ∀ η > 0, ∃ δ > 0, ∀ y : E, ‖y - ξ a‖ < δ → ∃ ζ : ℝ → E, ζ a = y ∧ F.IsSolution (Icc a c) ζ ∧ ∀ t ∈ Icc a c, ‖ζ t - ξ t‖ < η

omit [CompleteSpace E] in
private theorem Near.trans {ξ : ℝ → E} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (h : Near F ξ a b) (h' : Near F ξ b c) :
    Near F ξ a c := by
  intro η hη
  obtain ⟨δ', hδ', H'⟩ := h' η hη
  obtain ⟨δ, hδ, H⟩ := h (min δ' η) (lt_min hδ' hη)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨ζ, h1, h2, h3⟩ := H y hy
  obtain ⟨χ, k1, k2, k3⟩ := H' (ζ b) ((h3 b ⟨hab, le_rfl⟩).trans_le (min_le_left _ _))
  refine ⟨_, ?_, h2.piecewise hab hbc k2 k1.symm, fun t ht => ?_⟩
  · simpa [hab] using h1
  · by_cases htb : t ≤ b
    · simpa [htb] using (h3 t ⟨ht.1, htb⟩).trans_le (min_le_right _ _)
    · simpa [htb] using k3 t ⟨(not_le.1 htb).le, ht.2⟩

private theorem near_local {ξ : ℝ → E} {a c : ℝ} (h : F.IsSolution (Icc a c) ξ) {s : ℝ} (hs : s ∈ Icc a c) :
    ∃ ε > 0, ∀ u ∈ Icc a c, ∀ v ∈ Icc a c, |u - s| < ε → |v - s| < ε → u ≤ v → Near F ξ u v := by
  obtain ⟨ρ, hρ, K, M, hM, hK⟩ := F.exists_box (h s hs).1
  obtain ⟨ε, hε, hερ, H⟩ := exists_solution_of_box hρ hM hK
  obtain ⟨ε', hε', h'⟩ := Metric.continuousOn_iff.1 h.continuousOn s hs (ρ / 4) (by positivity)
  refine ⟨min ε' (ε / 2), by positivity, fun u hu v hv hus hvs huv η hη => ?_⟩
  have hu' : |u - s| < ε / 2 := hus.trans_le (min_le_right _ _)
  have hv' : |v - s| < ε / 2 := hvs.trans_le (min_le_right _ _)
  rw [abs_lt] at hu' hv'
  set A := Real.exp (K * (v - u)) with hA
  have hA0 : 0 < A := Real.exp_pos _
  have hsub : Icc u v ⊆ Icc a c := Icc_subset_Icc hu.1 hv.2
  have hξ : ∀ t ∈ Icc u v, ξ t ∈ closedBall (ξ s) (ρ / 4) := by
    intro t ht
    refine (h' t (hsub ht) ?_).le
    have hus' := hus.trans_le (min_le_left _ _)
    have hvs' := hvs.trans_le (min_le_left _ _)
    rw [abs_lt] at hus' hvs'
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨min (ρ / 4) (η / (2 * A)), by positivity, fun y hy => ?_⟩
  have hy1 := hy.trans_le (min_le_left _ _)
  have hy2 := hy.trans_le (min_le_right _ _)
  have hq : (u, y) ∈ closedBall (s, ξ s) (ρ / 2) := by
    rw [mem_closedBall, Prod.dist_eq, max_le_iff]
    constructor
    · change dist u s ≤ _
      rw [Real.dist_eq, abs_le]; constructor <;> linarith
    · change dist y (ξ s) ≤ _
      have := dist_triangle y (ξ u) (ξ s)
      have h3 := hξ u ⟨le_rfl, huv⟩
      rw [mem_closedBall] at h3
      rw [dist_eq_norm y (ξ u)] at this
      linarith
  obtain ⟨ζ, h1, h2, h3⟩ := H _ hq
  have hI : Icc u v ⊆ Icc (u - ε) (u + ε) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨ζ, h1, h2.mono hI, fun t ht => ?_⟩
  have hbox : Icc u v ⊆ Icc (s - ρ) (s + ρ) := Icc_subset_Icc (by linarith) (by linarith)
  have := dist_le_of_box (p := (s, ξ s)) hK hbox (h2.mono hI) (h.mono hsub) (fun t _ => h3 t)
    (fun t ht => closedBall_subset_closedBall (by linarith) (hξ t ht)) t ht
  rw [← dist_eq_norm]
  have h1 : ζ u = y := h1
  rw [h1, dist_eq_norm y] at this
  calc dist (ζ t) (ξ t) ≤ ‖y - ξ u‖ * Real.exp (K * (t - u)) := this
    _ ≤ ‖y - ξ u‖ * A := by
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) K.2)) (norm_nonneg _)
    _ ≤ η / (2 * A) * A := by gcongr
    _ = η / 2 := by field_simp
    _ < η := by linarith

private theorem near_of_isSolution {ξ : ℝ → E} {a c : ℝ} (hac : a ≤ c) (h : F.IsSolution (Icc a c) ξ) : Near F ξ a c := by
  choose! ε hε H using fun (s : Icc a c) => near_local h s.2
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_Icc hac
    (c := fun s : Icc a c => ball s (ε s)) (fun s => isOpen_ball) (fun x _ => mem_iUnion.2 ⟨x, mem_ball_self (hε x)⟩)
  have key : ∀ n, Near F ξ a (t n) := by
    intro n
    induction n with
    | zero =>
      have := H (t 0) _ (t 0).2 _ (t 0).2 (by simpa using hε (t 0)) (by simpa using hε (t 0)) le_rfl
      rwa [show ((t 0 : Icc a c) : ℝ) = a by rw [ht0]] at this ⊢
    | succ n ih =>
      obtain ⟨s, hs⟩ := ht n
      refine ih.trans (t n).2.1 (htm n.le_succ) (H s _ (t n).2 _ (t (n + 1)).2 ?_ ?_ (htm n.le_succ))
      · exact hs (left_mem_Icc.2 (htm n.le_succ))
      · exact hs (right_mem_Icc.2 (htm n.le_succ))
  simpa [hm m le_rfl] using key m

/-- **Continuous dependence** on a segment, from any of its points `b`. -/
theorem exists_solution_near {a c b : ℝ} (hb : b ∈ Icc a c) {ξ : ℝ → E} (h : F.IsSolution (Icc a c) ξ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : E, ‖y - ξ b‖ < δ → ∃ ζ : ℝ → E, ζ b = y ∧ F.IsSolution (Icc a c) ζ ∧ ∀ t ∈ Icc a c, ‖ζ t - ξ t‖ < η := by
  have hr := (h.mono (Icc_subset_Icc_right hb.2)).rev
  rw [neg_Icc] at hr
  obtain ⟨δ, hδ, H⟩ := near_of_isSolution hb.2 (h.mono (Icc_subset_Icc_left hb.1)) η hη
  obtain ⟨δ', hδ', H'⟩ := near_of_isSolution (neg_le_neg hb.1) hr η hη
  refine ⟨min δ δ', lt_min hδ hδ', fun y hy => ?_⟩
  obtain ⟨ζ, h1, h2, h3⟩ := H y (hy.trans_le (min_le_left _ _))
  obtain ⟨χ, k1, k2, k3⟩ := H' y (by simpa using hy.trans_le (min_le_right _ _))
  have k2 := k2.of_rev
  rw [neg_Icc, neg_neg, neg_neg] at k2
  refine ⟨_, ?_, k2.piecewise hb.1 hb.2 h2 (k1.trans h1.symm), fun t ht => ?_⟩
  · simpa using k1
  · by_cases htb : t ≤ b
    · simpa [htb] using k3 (-t) ⟨neg_le_neg htb, neg_le_neg ht.1⟩
    · simpa [htb] using h3 t ⟨(not_le.1 htb).le, ht.2⟩

end Causal.Ode
