import Causal.Model.EulerVortex.Planar

/-!
# The equation of Euler and the sideways cones

Target `T-loc-euler-vortex` (`programme/roadmap.toml`), the instances; layer 3: a model. **No label is marked**: there is no label. The cones are
those of `programme/pde/atlas.toml`, entry `wave-constant`:

> for each unit vector e of R^n, the closed cone { s e + t d_t : |t| <= s, s > 0 } of dimension 2

* `sidewaysPair e he`: this constant closed cone field, for `e ≠ 0`, with no open cone. Its fibres are regular and not empty, and neither `dt` nor
  `-dt` is positive on them.
* **`sideways_not_determined`**: for `n ≥ 2`, neither half of the domination of the equation of Euler at the constant `c`, if `c` is not `s e` with
  `|s| ≥ 1`; `c = 0` for instance (`rest_ne`). `sideways_not_dominatesEquation`.
* **`sideways_dominates_const_iff`**: for `n = 2` they dominate at the constant solution `c` iff `c = s e` with `|s| ≥ 1`. `sideways_example`: they
  dominate at `2 e₀`, and not at `0`.
* **`sideways_dominatesEquation_one`**: for `n = 1` they dominate the equations of Euler and of Navier-Stokes, since a velocity depends on the time only
  (`velocity_one_eq`). So `n ≥ 2` is needed in `not_dominatesEquation_euler`. `determinedByPast_velocity_one`: every causality such that each point has another
  point before it on its horizontal line.

## Hypothesis checklist

| the atlas | here |
|---|---|
| `e` a unit vector | ⚠ weakened: `e ≠ 0` |
| `n ≥ 2` | ✓ carried; `n = 2` for the domination at `s e` |

## SCOPE (disclosed)

* For the domination (`n = 1`, and `n = 2` at a constant solution) the unknown is the velocity; the pair of the velocity and of the pressure is not treated.
* The computation of the domains of dependence of these cones (the atlas, `wave-constant`) is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.EulerVortex

open Set TopologicalSpace Topology Filter Causality PdeNegative
open scoped ContDiff

/-! ### The sideways cones -/

section Sideways

variable {n : ℕ} {e : Fin n → ℝ}

/-- **The sideways cone of `e`**: `{(t, s e) : |t| ≤ s, s > 0}`. -/
def sidewaysCone (e : Fin n → ℝ) : Set (ℝ × (Fin n → ℝ)) := {w | ∃ s : ℝ, 0 < s ∧ |w.1| ≤ s ∧ w.2 = s • e}

theorem sidewaysCone_isCone (e : Fin n → ℝ) : IsCone (sidewaysCone e) where
  smul k v hk := by
    rintro ⟨s, hs, h1, h2⟩
    refine ⟨k * s, mul_pos hk hs, ?_, by rw [Prod.smul_snd, h2, smul_smul]⟩
    rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_pos hk]
    exact mul_le_mul_of_nonneg_left h1 hk.le
  add v w := by
    rintro ⟨s, hs, h1, h2⟩ ⟨r, hr, h3, h4⟩
    exact ⟨s + r, add_pos hs hr, (abs_add_le _ _).trans (add_le_add h1 h3), by rw [Prod.snd_add, h2, h4, add_smul]⟩

/-- The form `w ↦ w₂ i / e i`, which is `s` at `(t, s e)`. -/
noncomputable def sideForm (e : Fin n → ℝ) (i : Fin n) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ :=
  (e i)⁻¹ • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))

theorem sideForm_apply {i : Fin n} (hi : e i ≠ 0) {w : ℝ × (Fin n → ℝ)} {s : ℝ} (h : w.2 = s • e) : sideForm e i w = s := by
  simp [sideForm, h]; field_simp

theorem sidewaysCone_isRegular (he : e ≠ 0) : IsRegularCone (sidewaysCone e) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  exact ⟨sideForm e i, fun w ⟨s, hs, _, h⟩ => by rwa [sideForm_apply hi h]⟩

theorem isClosed_sidewaysCone (he : e ≠ 0) : IsClosed (sidewaysCone e ∪ {0}) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  have h : sidewaysCone e ∪ {0} = {w | |w.1| ≤ sideForm e i w ∧ w.2 = sideForm e i w • e} := by
    ext w
    constructor
    · rintro (⟨s, hs, h1, h2⟩ | rfl)
      · rw [mem_setOf_eq, sideForm_apply hi h2]; exact ⟨h1, h2⟩
      · simp
    · rintro ⟨h1, h2⟩
      rcases ((abs_nonneg _).trans h1).eq_or_lt with h0 | h0
      · rw [← h0] at h1 h2
        exact Or.inr (Prod.ext (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))) (by rw [h2, zero_smul]; rfl))
      · exact Or.inl ⟨_, h0, h1, h2⟩
  rw [h]
  exact (_root_.isClosed_le (continuous_abs.comp continuous_fst) (sideForm e i).continuous).inter
    (isClosed_eq continuous_snd ((sideForm e i).continuous.smul continuous_const))

/-- **The sideways cones of `e ≠ 0`**, a constant closed cone field, with no open cone. -/
noncomputable def sidewaysPair (e : Fin n → ℝ) (he : e ≠ 0) : ConePair (ℝ × (Fin n → ℝ)) (ℝ × (Fin n → ℝ)) :=
  constPair ∅ (sidewaysCone e) ⟨fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩ isOpen_empty (sidewaysCone_isCone e)
    (Or.inr (sidewaysCone_isRegular he)) (isClosed_sidewaysCone he) (empty_subset _)

theorem coneAt_sidewaysPair (he : e ≠ 0) (p : ℝ × (Fin n → ℝ)) : coneAt (sidewaysPair e he).causal.carrier p = sidewaysCone e := rfl

/-- `(1, c)` or `-(1, c)` is in the sideways cone iff `c = s e` with `|s| ≥ 1`. -/
theorem mem_sidewaysCone_iff {c : Fin n → ℝ} :
    ((1 : ℝ), c) ∈ sidewaysCone e ∨ -((1 : ℝ), c) ∈ sidewaysCone e ↔ ∃ s : ℝ, 1 ≤ |s| ∧ c = s • e := by
  constructor
  · rintro (⟨s, hs, h1, h2⟩ | ⟨s, hs, h1, h2⟩)
    · exact ⟨s, by rw [abs_of_pos hs]; simpa using h1, h2⟩
    · refine ⟨-s, by rw [abs_neg, abs_of_pos hs]; simpa using h1, ?_⟩
      have h2 : -c = s • e := h2
      rw [neg_smul, ← h2, neg_neg]
  · rintro ⟨s, hs, rfl⟩
    rcases le_abs.1 hs with h | h
    · exact Or.inl ⟨s, by linarith, by simpa using h, rfl⟩
    · exact Or.inr ⟨-s, by linarith, by simpa using h, by simp⟩

/-- **The sideways cones determine no constant velocity `c` which is not `s e` with `|s| ≥ 1`**, by the past or by the future: the fluid at rest,
for instance; `n ≥ 2`. The same for the pair of the velocity and of the pressure. -/
theorem sideways_not_determined (hn : 2 ≤ n) (he : e ≠ 0) {c : Fin n → ℝ} (hc : ¬ ∃ s : ℝ, 1 ≤ |s| ∧ c = s • e) :
    (¬ (sidewaysPair e he).causality.DeterminedByPast (velocityEquation n 0) (fun _ => c) ∧
      ¬ (sidewaysPair e he).causality.DeterminedByFuture (velocityEquation n 0) fun _ => c) ∧
    ¬ (sidewaysPair e he).causality.DeterminedByPast (fluidEquation n 0) (fun _ => (c, 0)) ∧
      ¬ (sidewaysPair e he).causality.DeterminedByFuture (fluidEquation n 0) fun _ => (c, 0) := by
  rw [← mem_sidewaysCone_iff, not_or] at hc
  obtain ⟨h1, h2⟩ := not_determined_of_notMem (p := 0) hn (sidewaysPair e he) (sidewaysCone_isRegular he) hc.1 hc.2
  exact ⟨h1 _ EventuallyEq.rfl, h2 _ EventuallyEq.rfl⟩

theorem rest_ne (he : e ≠ 0) : ¬ ∃ s : ℝ, 1 ≤ |s| ∧ (0 : Fin n → ℝ) = s • e := by
  rintro ⟨s, hs, h⟩
  rcases smul_eq_zero.1 h.symm with h | h
  · rw [h, abs_zero] at hs; linarith
  · exact he h

/-- **The sideways cones do not dominate the equation of Euler**, `n ≥ 2`. -/
theorem sideways_not_dominatesEquation (hn : 2 ≤ n) (he : e ≠ 0) :
    ¬ (sidewaysPair e he).causality.DominatesEquation (eulerEquation n) ∧
      ¬ (sidewaysPair e he).causality.DominatesEquation (velocityEquation n 0) ∧
      ¬ (sidewaysPair e he).causality.DominatesEquation (fluidEquation n 0) :=
  not_dominatesEquation_euler (p := 0) hn _ (sidewaysCone_isRegular he)

/-- **In the plane, the sideways cones of `e` dominate at the constant solution `c` iff `c = s e` with `|s| ≥ 1`.** So « at every solution » is
false in `sideways_not_dominatesEquation`. -/
theorem sideways_dominates_const_iff {e c : Fin 2 → ℝ} (he : e ≠ 0) :
    (sidewaysPair e he).causality.Dominates (velocityEquation 2 0) (fun _ => c) ↔ ∃ s : ℝ, 1 ≤ |s| ∧ c = s • e := by
  rw [dominates_const_iff (sidewaysPair e he) fun p => sidewaysCone_isRegular he, ← mem_sidewaysCone_iff]
  refine ⟨fun h => (h 0).1, fun h p => ⟨h, ⟨(0, e), ?_, le_rfl⟩, (0, e), ?_, le_rfl⟩⟩ <;>
    exact ⟨1, one_pos, by simp, by simp⟩

/-- **An instance**: the sideways cones of `e₀`, in the plane, dominate at the constant solution `2 e₀` and not at the solution `0`. -/
theorem sideways_example : ∃ he : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0,
    (sidewaysPair _ he).causality.Dominates (velocityEquation 2 0) (fun _ => (2 : ℝ) • Pi.single 0 1) ∧
      ¬ (sidewaysPair _ he).causality.Dominates (velocityEquation 2 0) fun _ => 0 :=
  have he : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := by simp
  ⟨he, (sideways_dominates_const_iff he).2 ⟨2, by norm_num, rfl⟩, fun h => rest_ne he ((sideways_dominates_const_iff he).1 h)⟩

end Sideways

/-! ### One dimension of space -/

section One

variable {ν : ℝ}

/-- For `n = 1`, a velocity depends on the time only. -/
theorem velocity_one_eq {U : Opens (ℝ × (Fin 1 → ℝ))} {f : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ} (hf : ∀ z ∈ U, VelocityAt ν f z) {t : ℝ}
    {S : Set (Fin 1 → ℝ)} (hS : IsOpen S) (hc : Convex ℝ S) (hSU : ∀ x ∈ S, (t, x) ∈ U) {x y : Fin 1 → ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    f (t, x) = f (t, y) := by
  have h1 : ∀ z ∈ S, HasFDerivAt (fun x => f (t, x) 0) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) z := fun z hz => by
    obtain ⟨q, hq⟩ := hf _ (hSU z hz)
    obtain ⟨h1, -, -, h4⟩ := hq.self_of_nhds
    have hd : DifferentiableAt ℝ (fun y => f y 0) (t, z) := (contDiffAt_pi.1 h1 0).differentiableAt (by simp)
    refine (hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).congr_fderiv ?_
    ext1 w
    have h5 := fderiv_space hd w
    rw [Fin.sum_univ_one] at h4 h5
    rw [h4, mul_zero] at h5
    exact h5
  have h2 := hS.is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc.isPreconnected (fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (h1 z hz).fderiv) hx hy
  ext i
  rw [Subsingleton.elim i 0]
  exact h2

/-- **For `n = 1`, each velocity is determined by the past if each point has another point before it on its horizontal line**, in each open set,
whatever the viscosity. -/
theorem determinedByPast_velocity_one {C : Causality (ℝ × (Fin 1 → ℝ))}
    (hC : ∀ (U : Opens (ℝ × (Fin 1 → ℝ))) (p : ℝ × (Fin 1 → ℝ)), p ∈ U → ∃ y, C.le U y p ∧ y ≠ p ∧ y.1 = p.1)
    {u : ℝ × (Fin 1 → ℝ) → Fin 1 → ℝ} (hu : (velocityEquation 1 ν).IsSolution u) : C.DeterminedByPast (velocityEquation 1 ν) u := by
  rintro ⟨t₀, x₀⟩ N hN
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  set U : Opens (ℝ × (Fin 1 → ℝ)) := ⟨Metric.ball (t₀, x₀) r, Metric.isOpen_ball⟩ with hU
  have hmem : ∀ t x, (t, x) ∈ U ↔ t ∈ Metric.ball t₀ r ∧ x ∈ Metric.ball x₀ r := fun t x => by
    change (t, x) ∈ Metric.ball (t₀, x₀) r ↔ _
    rw [← ball_prod_same, mem_prod]
  have hpU : (t₀, x₀) ∈ U := Metric.mem_ball_self hr
  refine ⟨U, hpU, hrN, fun v hv h => ?_⟩
  obtain ⟨⟨t₁, x₁⟩, hy, hne, ht⟩ := hC U _ hpU
  obtain rfl : t₁ = t₀ := ht
  have hyU := C.le_mem_left hy
  have h1 : ∀ᶠ z in 𝓝 (t₁, x₁), zeroExt U v z = u z := by
    filter_upwards [h _ hy hne, U.isOpen.mem_nhds hyU] with z hz hzU
    rw [zeroExt_of_mem hzU, hz hzU]
  have h2 : ∀ᶠ t in 𝓝 t₁, zeroExt U v (t, x₁) = u (t, x₁) := (by fun_prop : Continuous fun t : ℝ => (t, x₁)).continuousAt.eventually h1
  filter_upwards [continuous_fst.continuousAt.eventually h2] with z hz hzU
  have h3 := (hmem z.1 z.2).1 hzU
  have hS : ∀ x ∈ Metric.ball x₀ r, (z.1, x) ∈ U := fun x hx => (hmem _ _).2 ⟨h3.1, hx⟩
  have hx₁ := ((hmem _ _).1 hyU).2
  have h4 := velocity_one_eq (U := U) (fun z hz => hv z hz) Metric.isOpen_ball (convex_ball x₀ r) hS h3.2 hx₁
  have h5 := velocity_one_eq (U := U) (fun z _ => localEquation_isSolution_iff.1 hu z) Metric.isOpen_ball (convex_ball x₀ r) hS h3.2 hx₁
  refine (zeroExt_of_mem hzU).symm.trans ?_
  exact h4.trans (hz.trans h5.symm)

/-- **For `n = 1`, the sideways cones dominate the equations of Euler and of Navier-Stokes**, at every solution: `n ≥ 2` is needed in
`not_dominatesEquation_euler`. -/
theorem sideways_dominatesEquation_one {e : Fin 1 → ℝ} (he : e ≠ 0) :
    (sidewaysPair e he).causality.DominatesEquation (velocityEquation 1 ν) := by
  have key : ∀ (U : Opens (ℝ × (Fin 1 → ℝ))) (p : ℝ × (Fin 1 → ℝ)), p ∈ U → ∃ k : ℝ, 0 < k ∧
      (sidewaysPair e he).causality.le U (p - k • ((0 : ℝ), e)) p ∧ (sidewaysPair e he).causality.le U p (p + k • ((0 : ℝ), e)) := by
    intro U p hp
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (U.isOpen.mem_nhds hp)
    have h1 : Tendsto (fun k : ℝ => p - k • ((0 : ℝ), e)) (𝓝[>] 0) (𝓝 p) := by
      simpa using ((by fun_prop : Continuous fun k : ℝ => p - k • ((0 : ℝ), e)).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun k : ℝ => p + k • ((0 : ℝ), e)) (𝓝[>] 0) (𝓝 p) := by
      simpa using ((by fun_prop : Continuous fun k : ℝ => p + k • ((0 : ℝ), e)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨k, ⟨hk1, hk2⟩, hk⟩ := (((h1.eventually (Metric.ball_mem_nhds p hr)).and (h2.eventually (Metric.ball_mem_nhds p hr))).and
      self_mem_nhdsWithin).exists
    have hk : 0 < k := hk
    have hke : k • ((0 : ℝ), e) ∈ sidewaysCone e ∪ {0} := Or.inl ⟨k, hk, by simpa using hk.le, by simp⟩
    set W : Opens (ℝ × (Fin 1 → ℝ)) := ⟨Metric.ball p r, Metric.isOpen_ball⟩
    have hW : Convex ℝ (W : Set (ℝ × (Fin 1 → ℝ))) := convex_ball p r
    exact ⟨k, hk, (sidewaysPair e he).causality.le_mono (show W ≤ U from hrU) ((constPair_le_iff_of_convex hW).2
        ⟨hk1, Metric.mem_ball_self hr, by rwa [sub_sub_cancel]⟩),
      (sidewaysPair e he).causality.le_mono (show W ≤ U from hrU) ((constPair_le_iff_of_convex hW).2
        ⟨Metric.mem_ball_self hr, hk2, by rwa [add_sub_cancel_left]⟩)⟩
  have hne : ∀ k : ℝ, 0 < k → k • ((0 : ℝ), e) ≠ 0 := fun k hk h =>
    (smul_eq_zero.1 h).elim hk.ne' fun h => he (congrArg Prod.snd h)
  refine fun u hu => ⟨determinedByPast_velocity_one (fun U p hp => ?_) hu,
    determinedByPast_velocity_one (C := (sidewaysPair e he).causality.dual) (fun U p hp => ?_) hu⟩
  · obtain ⟨k, hk, h, -⟩ := key U p hp
    exact ⟨_, h, fun h' => hne k hk (by simpa using h'), by simp⟩
  · obtain ⟨k, hk, -, h⟩ := key U p hp
    exact ⟨_, h, fun h' => hne k hk (by simpa using h'), by simp⟩

end One

end Causal.EulerVortex
