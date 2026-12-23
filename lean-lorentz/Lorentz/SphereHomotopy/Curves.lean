import Lorentz.SphereHomotopy.Circle

/-!
# Straightening a curve of the unit sphere, with a bound on its speed

Programme target T-lor-warped-sphere-homotopy (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 2: the spherical part of a curve, in the unit sphere of a Euclidean
space `V`, with no manifold and no Lorentzian metric. **No label is marked.** It is the argument of Sbierski 1507.00601, proof of Proposition 4.12, Steps 2.1–2.4
(`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex:892–970`), in another order and with another parameter.

The bound on the speed is a function `S`, increasing on `[a, b]`: a curve `W` is **clocked** by `S` when `|W(t) - W(s)| ≤ S(t) - S(s)` for `s ≤ t` (`IsClocked`). So its one-sided derivatives have
norm `≤ S'`, and the condition passes to two curves side by side, where a homotopy has a corner at a time that moves. `SphereHomotopic m S a b W₀ W₁`: a homotopy with fixed ends through curves of the
sphere, piecewise of class C^m and clocked by `S`.

* `angle_le_of_clocked`: the angle of `W(a)` and `W(b)` is at most `S(b) - S(a)`: the length of a curve is at least the distance of its ends.
* `exists_avoid`: in dimension `≥ 3`, there is an arbitrarily small `w` for which `t ↦ W(t) + (t - a)(b - t) w` does not meet the line `ℝ p` for `a < t < b`: the `w` to avoid are in a finite union
  of images of dimension `≤ 2` (`dimH`), the case of Sard's theorem that mathlib has.
* `exists_homotopic_avoiding`: if `W(b) ≠ -W(a)` and `W` is clocked by `S` with some room, it is homotopic to a curve that does not meet `-W(a)`. It replaces Steps 2.1, 2.2 and 2.4: there is no pause
  at the start, the base point does not move.
* `sphereHomotopic_slerp`: Step 2.3, along the shortest arcs from `W(a)`, for a curve that does not meet `-W(a)`.
* **`sphereHomotopic_arc`**: `W` is homotopic to `t ↦ cos θ(t) W(a) + sin θ(t) e`, `θ = φ (S(t) - S(a)) / (S(b) - S(a))`, `φ ∈ [0, π]`, for every unit `e ⊥ W(a)` with
  `W(b) = cos φ W(a) + sin φ e`. For antipodal ends, `φ = π` and `e` is any unit vector orthogonal to `W(a)`: `W` is cut at a time where it is orthogonal to `W(a)`, and no limit is taken.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Filter Module InnerProductGeometry
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

variable {m : ℕ∞ω} {S : ℝ → ℝ} {a b C : ℝ}

/-! ### Curves clocked by a function -/

section Clocked

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E}

variable (m S a b) in
/-- `f` is piecewise of class C^m over `[a, b]` and **clocked by `S`**: `|f(t) - f(s)| ≤ S(t) - S(s)` for `s ≤ t`. -/
structure IsClocked (f : ℝ → E) : Prop where
  piecewise : IsPiecewiseContMDiff E m (Icc a b) f
  le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖f t - f s‖ ≤ S t - S s

variable (m a b C) in
/-- `S` is a **clock** over `[a, b]`: piecewise of class C^m, strictly increasing, with the Lipschitz constant `C`. -/
structure IsClock (S : ℝ → ℝ) : Prop where
  piecewise : IsPiecewiseContMDiff ℝ m (Icc a b) S
  lt : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → S s < S t
  le : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → S t - S s ≤ C * (t - s)

theorem IsClocked.congr (h : IsClocked m S a b f) (heq : EqOn f' f (Icc a b)) : IsClocked m S a b f' :=
  ⟨h.piecewise.congr_of_ordConnected ordConnected_Icc heq, fun s hs t ht hst ↦ by rw [heq hs, heq ht]; exact h.le s hs t ht hst⟩

theorem IsClocked.mono (h : IsClocked m S a b f) {a' b' : ℝ} (hsub : Icc a' b' ⊆ Icc a b) : IsClocked m S a' b' f :=
  ⟨h.piecewise.mono hsub, fun s hs t ht hst ↦ h.le s (hsub hs) t (hsub ht) hst⟩

theorem IsClock.mono (h : IsClock m a b C S) {a' b' : ℝ} (hsub : Icc a' b' ⊆ Icc a b) : IsClock m a' b' C S :=
  ⟨h.piecewise.mono hsub, fun s hs t ht ↦ h.lt s (hsub hs) t (hsub ht), fun s hs t ht ↦ h.le s (hsub hs) t (hsub ht)⟩

theorem IsClocked.union {c : ℝ} (h : IsClocked m S a c f) (h' : IsClocked m S c b f) (hac : a ≤ c) (hcb : c ≤ b) : IsClocked m S a b f := by
  refine ⟨h.piecewise.union h'.piecewise hac hcb, fun s hs t ht hst ↦ ?_⟩
  rcases le_total t c with h1 | h1
  · exact h.le s ⟨hs.1, hst.trans h1⟩ t ⟨ht.1, h1⟩ hst
  · rcases le_total c s with h2 | h2
    · exact h'.le s ⟨h2, hs.2⟩ t ⟨h1, ht.2⟩ hst
    · have h3 := h.le s ⟨hs.1, h2⟩ c ⟨hac, le_rfl⟩ h2
      have h4 := h'.le c ⟨le_rfl, hcb⟩ t ⟨h1, ht.2⟩ h1
      have h5 := norm_add_le (f t - f c) (f c - f s)
      rw [sub_add_sub_cancel] at h5
      linarith

theorem IsClock.mono_le (h : IsClock m a b C S) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) : S s ≤ S t := by
  rcases hst.eq_or_lt with rfl | h1
  exacts [le_rfl, (h.lt s hs t ht h1).le]

theorem IsClock.norm_le (h : IsClock m a b C S) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : |S t - S s| ≤ max C 0 * |t - s| := by
  have key : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → |S t - S s| ≤ max C 0 * |t - s| := fun s hs t ht hst ↦ by
    rw [abs_of_nonneg (sub_nonneg.2 (h.mono_le hs ht hst)), abs_of_nonneg (sub_nonneg.2 hst)]
    exact (h.le s hs t ht hst).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 hst))
  rcases le_total s t with h1 | h1
  · exact key s hs t ht h1
  · rw [abs_sub_comm (S t), abs_sub_comm t]; exact key t ht s hs h1

theorem IsClock.continuousOn (h : IsClock m a b C S) : ContinuousOn S (Icc a b) :=
  (LipschitzOnWith.of_dist_le_mul (K := (max C 0).toNNReal) fun s hs t ht ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
    exact h.norm_le ht hs).continuousOn

/-- A clocked curve has the Lipschitz constant of the clock. -/
theorem IsClocked.lipschitzOnWith (h : IsClocked m S a b f) (hS : IsClock m a b C S) : LipschitzOnWith (max C 0).toNNReal f (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
  refine le_trans ?_ (hS.norm_le ht hs)
  rcases le_total s t with h1 | h1
  · rw [norm_sub_rev, abs_sub_comm]; exact (h.le s hs t ht h1).trans (le_abs_self _)
  · exact (h.le t ht s hs h1).trans (le_abs_self _)

theorem IsClocked.continuousOn (h : IsClocked m S a b f) (hS : IsClock m a b C S) : ContinuousOn f (Icc a b) := (h.lipschitzOnWith hS).continuousOn

/-- An affine function of the clock, of slope in `[0, 1]`, is clocked. -/
theorem IsClock.isClocked_affine (hS : IsClock m a b C S) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (l : ℝ) : IsClocked m S a b fun t ↦ k * S t + l := by
  refine ⟨hS.piecewise.map_contMDiffOn (U := univ) (ψ := fun x : ℝ ↦ k * x + l) (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_univ _ _), fun s hs t ht hst ↦ ?_⟩
  have h1 := hS.mono_le hs ht hst
  rw [show k * S t + l - (k * S s + l) = k * (S t - S s) by ring, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk0 (sub_nonneg.2 h1))]
  exact mul_le_of_le_one_left (sub_nonneg.2 h1) hk1

end Clocked

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W W₀ W₁ W₂ : ℝ → V} {p e : V}

/-! ### The length is at least the angle -/

/-- `φ cos(φ/2) ≤ |p - q|`, `φ` the angle of the unit vectors `p`, `q`. -/
theorem angle_mul_cos_le {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : angle p q * Real.cos (angle p q / 2) ≤ ‖p - q‖ := by
  set φ := angle p q with hφ
  have h0 : 0 ≤ φ := angle_nonneg _ _
  have h1 : φ ≤ Real.pi := angle_le_pi _ _
  have h2 : ‖p - q‖ = 2 * Real.sin (φ / 2) := by
    have h3 : 0 ≤ Real.sin (φ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    refine (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 ?_
    rw [norm_sub_sq_of_unit hp hq, ← cos_angle_of_unit hp hq, ← hφ, mul_pow, Real.sin_sq_eq_half_sub, show 2 * (φ / 2) = φ by ring]
    ring
  rw [h2]
  rcases h0.eq_or_lt with h | h
  · simp [← h]
  rcases h1.eq_or_lt with h4 | h4
  · rw [h4, Real.cos_pi_div_two, Real.sin_pi_div_two]; norm_num
  · have h5 := Real.cos_pos_of_mem_Ioo (x := φ / 2) ⟨by linarith, by linarith⟩
    have h6 := (Real.lt_tan (x := φ / 2) (by linarith) (by linarith)).le
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ h5] at h6
    linarith

/-- **The angle of the ends of a clocked curve of the unit sphere is at most the time of the clock.** -/
theorem angle_le_of_clocked (hab : a ≤ b) (hS : IsClock m a b C S) (h1 : ∀ t ∈ Icc a b, ‖W t‖ = 1) (hW : IsClocked m S a b W) : angle (W a) (W b) ≤ S b - S a := by
  have hc := hW.continuousOn hS
  have h0 : ∀ t ∈ Icc a b, W t ≠ 0 := fun t ht h ↦ by have := h1 t ht; rw [h, norm_zero] at this; exact zero_ne_one this
  have hang : ∀ x ∈ Icc a b, ContinuousOn (fun t ↦ angle (W x) (W t)) (Icc a b) := fun x hx t ht ↦
    (continuousAt_angle (x := (W x, W t)) (h0 x hx) (h0 t ht)).comp_continuousWithinAt (f := fun t ↦ (W x, W t)) (continuousWithinAt_const.prodMk (hc t ht))
  have key : ∀ ε > 0, angle (W a) (W b) ≤ (1 + ε) * (S b - S a) := by
    intro ε hε
    have hcl : IsClosed ({t | angle (W a) (W t) ≤ (1 + ε) * (S t - S a)} ∩ Icc a b) := by
      have := (hang a (left_mem_Icc.2 hab)).sub (continuousOn_const.mul (hS.continuousOn.sub continuousOn_const) : ContinuousOn (fun t ↦ (1 + ε) * (S t - S a)) (Icc a b))
      convert this.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := (0 : ℝ))) using 1
      ext t
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Iic, sub_nonpos]
      exact and_comm
    refine hcl.Icc_subset_of_forall_exists_gt (by simp [angle_self (h0 a (left_mem_Icc.2 hab))]) (fun x hx y hy ↦ ?_) (right_mem_Icc.2 hab)
    have hxI : x ∈ Icc a b := Ico_subset_Icc_self hx.2
    -- close to `x` the angle is at most `(1 + ε)` times the chord
    have h2 : ∀ᶠ t in 𝓝[Icc a b] x, 1 < (1 + ε) * Real.cos (angle (W x) (W t) / 2) := by
      have h3 : ContinuousWithinAt (fun t ↦ (1 + ε) * Real.cos (angle (W x) (W t) / 2)) (Icc a b) x :=
        continuousWithinAt_const.mul (Real.continuous_cos.continuousAt.comp_continuousWithinAt ((hang x hxI x hxI).div_const 2))
      refine h3.eventually (lt_mem_nhds ?_)
      dsimp only
      rw [angle_self (h0 x hxI), zero_div, Real.cos_zero]; linarith
    have h4 : 𝓝[>] x ≤ 𝓝[Icc a b] x := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hx.2.2]
      exact nhdsWithin_mono _ fun t ht ↦ ⟨hx.2.1.trans ht.1.le, ht.2.le⟩
    obtain ⟨t, ⟨h5, htI⟩, ht⟩ := ((h2.and self_mem_nhdsWithin).filter_mono h4 |>.and (Ioc_mem_nhdsGT hy)).exists
    refine ⟨t, ?_, ht⟩
    have h6 : angle (W x) (W t) ≤ (1 + ε) * (S t - S x) := by
      have h7 := angle_mul_cos_le (h1 x hxI) (h1 t htI)
      have h8 := hW.le x hxI t htI ht.1.le
      rw [norm_sub_rev] at h7
      have h9 := angle_nonneg (W x) (W t)
      nlinarith
    have h7 := angle_le_angle_add_angle (W a) (W x) (W t)
    have h8 : angle (W a) (W x) ≤ (1 + ε) * (S x - S a) := hx.1
    change angle (W a) (W t) ≤ (1 + ε) * (S t - S a)
    linarith
  have h2 := hS.mono_le (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h3 := key (δ / (S b - S a + 1)) (by positivity)
  have h4 : δ / (S b - S a + 1) * (S b - S a) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Homotopies through clocked curves of the sphere -/

variable (m S a b) in
/-- A curve of the unit sphere over `[a, b]`, piecewise of class C^m and clocked by `S`. -/
structure IsSphereCurve (W : ℝ → V) : Prop extends IsClocked m S a b W where
  norm_eq : ∀ t ∈ Icc a b, ‖W t‖ = 1

variable (m S a b) in
/-- `W₀` and `W₁` are **homotopic with fixed ends through curves of the unit sphere piecewise of class C^m and clocked by `S`**. Continuity is asked in the parameter `u` of the homotopy
only: joint continuity follows, the curves having one Lipschitz constant (`SphereHomotopic.exists_continuousOn`). -/
def SphereHomotopic (W₀ W₁ : ℝ → V) : Prop :=
  ∃ G : ℝ → ℝ → V, (∀ t ∈ Icc a b, ContinuousOn (fun u ↦ G u t) (Icc 0 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsSphereCurve m S a b (G u) ∧ G u a = W₀ a ∧ G u b = W₀ b) ∧ EqOn (G 0) W₀ (Icc a b) ∧ EqOn (G 1) W₁ (Icc a b)

theorem IsSphereCurve.congr (h : IsSphereCurve m S a b W) (heq : EqOn W₁ W (Icc a b)) : IsSphereCurve m S a b W₁ :=
  ⟨h.toIsClocked.congr heq, fun t ht ↦ by rw [heq ht]; exact h.norm_eq t ht⟩

theorem IsSphereCurve.mono (h : IsSphereCurve m S a b W) {a' b' : ℝ} (hsub : Icc a' b' ⊆ Icc a b) : IsSphereCurve m S a' b' W :=
  ⟨h.toIsClocked.mono hsub, fun t ht ↦ h.norm_eq t (hsub ht)⟩

theorem IsSphereCurve.union {c : ℝ} (h : IsSphereCurve m S a c W) (h' : IsSphereCurve m S c b W) (hac : a ≤ c) (hcb : c ≤ b) : IsSphereCurve m S a b W :=
  ⟨h.toIsClocked.union h'.toIsClocked hac hcb, fun t ht ↦ (le_total t c).elim (fun h1 ↦ h.norm_eq t ⟨ht.1, h1⟩) fun h1 ↦ h'.norm_eq t ⟨h1, ht.2⟩⟩

/-- A curve of a great circle, of clocked angle. -/
theorem IsClocked.isSphereCurve_greatCircle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) {θ : ℝ → ℝ} (h : IsClocked m S a b θ) :
    IsSphereCurve m S a b fun t ↦ greatCircle p e (θ t) :=
  ⟨⟨h.piecewise.map_contMDiffOn (U := univ) (contMDiffOn_iff_contDiffOn.2 contDiff_greatCircle.contDiffOn) (mapsTo_univ _ _), fun s hs t ht hst ↦
    (norm_greatCircle_sub_le hp he hpe _ _).trans (h.le s hs t ht hst)⟩, fun _ _ ↦ norm_greatCircle hp he hpe _⟩

namespace SphereHomotopic

/-- The homotopy is jointly continuous. -/
theorem exists_continuousOn (hS : IsClock m a b C S) (h : SphereHomotopic m S a b W₀ W₁) : ∃ G : ℝ → ℝ → V, ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc a b) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, IsSphereCurve m S a b (G u) ∧ G u a = W₀ a ∧ G u b = W₀ b) ∧ EqOn (G 0) W₀ (Icc a b) ∧ EqOn (G 1) W₁ (Icc a b) := by
  obtain ⟨G, h1, h2, h3⟩ := h
  exact ⟨G, continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (max C 0).toNNReal (fun u hu ↦ (h2 u hu).1.toIsClocked.lipschitzOnWith hS) h1, h2, h3⟩

theorem source_eq (h : SphereHomotopic m S a b W₀ W₁) (hab : a ≤ b) : W₁ a = W₀ a ∧ W₁ b = W₀ b := by
  obtain ⟨G, -, h2, -, h4⟩ := h
  have h5 := h2 1 (by simp)
  exact ⟨(h4 (left_mem_Icc.2 hab)).symm.trans h5.2.1, (h4 (right_mem_Icc.2 hab)).symm.trans h5.2.2⟩

theorem congr (h : SphereHomotopic m S a b W₀ W₁) (heq : EqOn W₂ W₁ (Icc a b)) : SphereHomotopic m S a b W₀ W₂ := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  exact ⟨G, h1, h2, h3, h4.trans heq.symm⟩

theorem symm (hab : a ≤ b) (h : SphereHomotopic m S a b W₀ W₁) : SphereHomotopic m S a b W₁ W₀ := by
  obtain ⟨h5, h6⟩ := h.source_eq hab
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, 1 - u ∈ Icc (0 : ℝ) 1 := fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  refine ⟨fun u ↦ G (1 - u), fun t ht ↦ (h1 t ht).comp (by fun_prop) hr, fun u hu ↦ ?_, by simpa using h4, by simpa using h3⟩
  rw [h5, h6]
  exact h2 _ (hr u hu)

theorem trans (hab : a ≤ b) (h : SphereHomotopic m S a b W₀ W₁) (h' : SphereHomotopic m S a b W₁ W₂) : SphereHomotopic m S a b W₀ W₂ := by
  obtain ⟨h5, h6⟩ := h.source_eq hab
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  obtain ⟨H, k1, k2, k3, k4⟩ := h'
  refine ⟨fun u t ↦ if u ≤ 1 / 2 then G (2 * u) t else H (2 * u - 1) t, fun t ht ↦ ?_, fun u hu ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have e1 : ContinuousOn (fun u : ℝ ↦ if u ≤ 1 / 2 then G (2 * u) t else H (2 * u - 1) t) (Icc 0 (1 / 2)) :=
      ((h1 t ht).comp (g := fun u ↦ G u t) (f := fun u : ℝ ↦ 2 * u) (by fun_prop) fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr
        fun u hu ↦ if_pos hu.2
    have e2 : ContinuousOn (fun u : ℝ ↦ if u ≤ 1 / 2 then G (2 * u) t else H (2 * u - 1) t) (Icc (1 / 2) 1) := by
      refine ((k1 t ht).comp (g := fun u ↦ H u t) (f := fun u : ℝ ↦ 2 * u - 1) (by fun_prop) fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩).congr fun u hu ↦ ?_
      rcases hu.1.eq_or_lt with h | h
      · subst h
        simp only [le_refl, if_true, Function.comp_apply]
        rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, h4 ht, k3 ht]
      · exact if_neg (not_le.2 h)
    have := e1.union_of_isClosed e2 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at this
  · dsimp only
    split_ifs with h
    · exact h2 _ ⟨by linarith [hu.1], by linarith⟩
    · push Not at h
      rw [← h5, ← h6]
      exact k2 _ ⟨by linarith, by linarith [hu.2]⟩
  · dsimp only
    rw [if_pos (by norm_num), mul_zero, h3 ht]
  · dsimp only
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num, k4 ht]

/-- Homotopies over two adjacent intervals. -/
theorem union {c : ℝ} (hac : a ≤ c) (hcb : c ≤ b) (h : SphereHomotopic m S a c W₀ W₁) (h' : SphereHomotopic m S c b W₀ W₁) : SphereHomotopic m S a b W₀ W₁ := by
  obtain ⟨G, h1, h2, h3, h4⟩ := h
  obtain ⟨H, k1, k2, k3, k4⟩ := h'
  have hL : ∀ u, EqOn (fun t ↦ if t ≤ c then G u t else H u t) (G u) (Icc a c) := fun u t ht ↦ if_pos ht.2
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, EqOn (fun t ↦ if t ≤ c then G u t else H u t) (H u) (Icc c b) := fun u hu t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · subst h; simp only [le_refl, if_true, (h2 u hu).2.2, (k2 u hu).2.1]
    · exact if_neg (not_le.2 h)
  refine ⟨fun u t ↦ if t ≤ c then G u t else H u t, fun t ht ↦ ?_, fun u hu ↦ ⟨?_, ?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases h : t ≤ c
    · simpa only [if_pos h] using h1 t ⟨ht.1, h⟩
    · simpa only [if_neg h] using k1 t ⟨(not_le.1 h).le, ht.2⟩
  · exact ((h2 u hu).1.congr (hL u)).union ((k2 u hu).1.congr (hR u hu)) hac hcb
  · exact (hL u (left_mem_Icc.2 hac)).trans (h2 u hu).2.1
  · exact (hR u hu (right_mem_Icc.2 hcb)).trans (k2 u hu).2.2
  · rcases le_total t c with h | h
    · exact (hL 0 ⟨ht.1, h⟩).trans (h3 ⟨ht.1, h⟩)
    · exact (hR 0 (by simp) ⟨h, ht.2⟩).trans (k3 ⟨h, ht.2⟩)
  · rcases le_total t c with h | h
    · exact (hL 1 ⟨ht.1, h⟩).trans (h4 ⟨ht.1, h⟩)
    · exact (hR 1 (by simp) ⟨h, ht.2⟩).trans (k4 ⟨h, ht.2⟩)

end SphereHomotopic

/-! ### Two homotopies along great circles -/

/-- Two clocked angles with the same ends, on one great circle. -/
theorem sphereHomotopic_angle (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (hpe : inner ℝ p e = 0) {θ₀ θ₁ : ℝ → ℝ} (h0 : IsClocked m S a b θ₀) (h1 : IsClocked m S a b θ₁)
    (ha : θ₀ a = θ₁ a) (hb : θ₀ b = θ₁ b) : SphereHomotopic m S a b (fun t ↦ greatCircle p e (θ₀ t)) fun t ↦ greatCircle p e (θ₁ t) := by
  refine ⟨fun u t ↦ greatCircle p e ((1 - u) * θ₀ t + u * θ₁ t), fun t _ ↦ ?_, fun u hu ↦ ⟨IsClocked.isSphereCurve_greatCircle hp he hpe ⟨?_, fun s hs t ht hst ↦ ?_⟩, ?_, ?_⟩,
    fun t _ ↦ by simp, fun t _ ↦ by simp⟩
  · exact ((contDiff_greatCircle (n := 0)).continuous.comp (by fun_prop)).continuousOn
  · exact (h0.piecewise.prodMk h1.piecewise).map_contMDiffOn (U := univ) (ψ := fun x : ℝ × ℝ ↦ (1 - u) * x.1 + u * x.2) (contMDiffOn_iff_contDiffOn.2 (by fun_prop))
      (mapsTo_univ _ _)
  · have e1 := h0.le s hs t ht hst
    have e2 := h1.le s hs t ht hst
    rw [Real.norm_eq_abs, abs_le] at e1 e2 ⊢
    constructor <;> nlinarith [hu.1, hu.2]
  · dsimp only; rw [← ha]; congr 1; ring
  · dsimp only; rw [← hb]; congr 1; ring

/-- **The homotopy of rotations** (end of Step 2.4): from the half great circle through `p` in the direction `e₀` to that in the direction `e₁`, in dimension `≥ 3`. -/
theorem sphereHomotopic_rotation [FiniteDimensional ℝ V] (hV : 3 ≤ finrank ℝ V) (hp : ‖p‖ = 1) {e₀ e₁ : V} (he₀ : ‖e₀‖ = 1) (hpe₀ : inner ℝ p e₀ = 0) (he₁ : ‖e₁‖ = 1)
    (hpe₁ : inner ℝ p e₁ = 0) {θ : ℝ → ℝ} (h : IsClocked m S a b θ) (ha : θ a = 0) (hb : θ b = Real.pi) :
    SphereHomotopic m S a b (fun t ↦ greatCircle p e₀ (θ t)) fun t ↦ greatCircle p e₁ (θ t) := by
  let K : Submodule ℝ V := (ℝ ∙ p)ᗮ
  have hK : 1 < Module.rank ℝ K := by
    have h2 := (ℝ ∙ p).finrank_add_finrank_orthogonal
    have h3 := finrank_span_le_card (R := ℝ) ({p} : Set V)
    simp only [toFinset_singleton, Finset.card_singleton] at h3
    rw [← finrank_eq_rank]
    have h4 : 1 < finrank ℝ (ℝ ∙ p)ᗮ := by omega
    exact_mod_cast h4
  obtain ⟨γ, hγ⟩ := (isPathConnected_sphere hK 0 zero_le_one).joinedIn (⟨e₀, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hpe₀⟩ : K) (by simpa using he₀)
    (⟨e₁, Submodule.mem_orthogonal_singleton_iff_inner_right.2 hpe₁⟩ : K) (by simpa using he₁)
  refine ⟨fun u t ↦ greatCircle p (γ.extend u : V) (θ t), fun t _ ↦ ?_, fun u _ ↦ ⟨h.isSphereCurve_greatCircle hp ?_ ?_, ?_, ?_⟩, fun t _ ↦ by simp, fun t _ ↦ by simp⟩
  · exact (continuous_const.add (continuous_const.smul (continuous_subtype_val.comp γ.continuous_extend))).continuousOn
  · have := hγ (projIcc 0 1 zero_le_one u)
    rw [mem_sphere_zero_iff_norm] at this
    exact this
  · exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (γ.extend u).2
  · simp [ha]
  · simp [hb]

/-! ### Step 2.3: contraction to the shortest arc -/

/-- **Step 2.3**: a curve that does not meet `-W(a)` is homotopic to the shortest arc from `W(a)` to `W(b)`, run in the time of the clock. The homotopy at the parameter `c ∈ [a, b]` is the
shortest arc from `W(a)` to `W(c)`, then `W`. -/
theorem sphereHomotopic_slerp [FiniteDimensional ℝ V] (hV : 2 ≤ finrank ℝ V) (hab : a < b) (hS : IsClock m a b C S) (hW : IsSphereCurve m S a b W)
    (hav : ∀ t ∈ Icc a b, W t ≠ -W a) : SphereHomotopic m S a b W fun t ↦ slerp (W a) (W b) ((S t - S a) / (S b - S a)) := by
  have haI := left_mem_Icc.2 hab.le
  have hbI := right_mem_Icc.2 hab.le
  have hp := hW.norm_eq a haI
  set Γ : ℝ → ℝ → V := fun c t ↦ if t ≤ c then slerp (W a) (W c) ((S t - S a) / (S c - S a)) else W t with hΓ
  have hSc := hS.continuousOn
  have hWc := hW.toIsClocked.continuousOn hS
  have hr : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc a b := fun u hu ↦ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  -- the value at the moving time
  have hself : ∀ c ∈ Icc a b, Γ c c = W c := fun c hc ↦ by
    simp only [Γ, le_refl, if_true]
    rcases hc.1.eq_or_lt with h | h
    · subst h; exact slerp_self hp _
    · rw [div_self (sub_pos.2 (hS.lt a haI c hc h)).ne', slerp_one hp (hW.norm_eq c hc) (hav c hc)]
  -- the curve at the parameter `c`
  have hcur : ∀ c ∈ Icc a b, IsSphereCurve m S a b (Γ c) ∧ Γ c a = W a ∧ Γ c b = W b := fun c hc ↦ by
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨e, he, hpe, hq⟩ := exists_eq_greatCircle hV hp (hW.norm_eq c hc)
      have hφ0 := angle_nonneg (W a) (W c)
      have hφ1 := angle_lt_pi hp (hW.norm_eq c hc) (hav c hc)
      have hsub1 : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hc.2
      have hφ2 : angle (W a) (W c) ≤ S c - S a := angle_le_of_clocked hc.1 (hS.mono hsub1) (fun t ht ↦ hW.norm_eq t (hsub1 ht)) (hW.toIsClocked.mono hsub1)
      have h1 := ((hS.mono hsub1).isClocked_affine (div_nonneg hφ0 (hφ0.trans hφ2)) (div_le_one_of_le₀ hφ2 (hφ0.trans hφ2))
        (-(angle (W a) (W c) / (S c - S a) * S a))).isSphereCurve_greatCircle hp he hpe
      refine (h1.congr fun t ht ↦ ?_).union ((hW.mono (Icc_subset_Icc hc.1 le_rfl)).congr fun t ht ↦ ?_) hc.1 hc.2
      · have h2 := slerp_greatCircle hp he hpe hφ0 hφ1 ((S t - S a) / (S c - S a))
        rw [← hq] at h2
        simp only [Γ, ht.2, if_true, h2]
        congr 1; ring
      · rcases ht.1.eq_or_lt with h | h
        · rw [← h]; exact hself c hc
        · exact if_neg (not_le.2 h)
    · simp only [Γ, hc.1, if_true, sub_self, zero_div, slerp_zero hp (hW.norm_eq _ hc) (hav _ hc)]
    · rcases hc.2.eq_or_lt with h | h
      · rw [h]; exact hself b hbI
      · exact if_neg (not_le.2 h)
  refine ⟨fun u ↦ Γ (a + u * (b - a)), fun t ht ↦ ?_, fun u hu ↦ ⟨?_, ?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · -- continuity in the parameter
    refine ContinuousOn.comp (g := fun c ↦ Γ c t) (t := Icc a b) ?_ (by fun_prop) hr
    rcases ht.1.eq_or_lt with h | h
    · subst h
      refine (continuousOn_const (c := W a)).congr fun c hc ↦ ?_
      simp only [Γ, hc.1, if_true, sub_self, zero_div, slerp_zero hp (hW.norm_eq c hc) (hav c hc)]
    · have h1 : EqOn (fun c ↦ Γ c t) (fun c ↦ slerp (W a) (W (max c t)) ((S t - S a) / (S (max c t) - S a))) (Icc a b) := fun c hc ↦ by
        rcases le_or_gt t c with h2 | h2
        · simp only [Γ, h2, if_true, max_eq_left h2]
        · have h3 := hself t ht
          simp only [Γ, le_refl, if_true] at h3
          simp only [Γ, not_le.2 h2, if_false, max_eq_right h2.le]
          exact h3.symm
      refine ContinuousOn.congr (fun c hc ↦ ?_) h1
      have hc' : max c t ∈ Icc a b := ⟨hc.1.trans (le_max_left _ _), max_le hc.2 ht.2⟩
      have hm : ContinuousWithinAt (fun c ↦ max c t) (Icc a b) c := by fun_prop
      have hmt : MapsTo (fun c ↦ max c t) (Icc a b) (Icc a b) := fun c hc ↦ ⟨hc.1.trans (le_max_left _ _), max_le hc.2 ht.2⟩
      have e1 : ContinuousWithinAt (fun c ↦ W (max c t)) (Icc a b) c := ContinuousWithinAt.comp (g := W) (f := fun c ↦ max c t) (hWc _ hc') hm hmt
      have e2 : ContinuousWithinAt (fun c ↦ S (max c t)) (Icc a b) c := ContinuousWithinAt.comp (g := S) (f := fun c ↦ max c t) (hSc _ hc') hm hmt
      have e3 : S (max c t) - S a ≠ 0 := (sub_pos.2 (hS.lt a haI _ hc' (h.trans_le (le_max_right _ _)))).ne'
      exact (continuousAt_slerp hp (hW.norm_eq _ hc') (hav _ hc') _).comp_continuousWithinAt (f := fun c ↦ (W (max c t), (S t - S a) / (S (max c t) - S a)))
        (e1.prodMk (continuousWithinAt_const.div (e2.sub continuousWithinAt_const) e3))
  · exact (hcur _ (hr u hu)).1
  · exact (hcur _ (hr u hu)).2.1
  · exact (hcur _ (hr u hu)).2.2
  · have h1 : a + 0 * (b - a) = a := by ring
    simp only [h1]
    rcases ht.1.eq_or_lt with h | h
    · rw [← h]; exact hself a haI
    · exact if_neg (not_le.2 h)
  · have h1 : a + 1 * (b - a) = b := by ring
    simp only [h1]
    exact if_pos ht.2

/-! ### Steps 2.1 and 2.2: avoiding a point -/

/-- **In dimension `≥ 3` a small `w` makes the curve `t ↦ W(t) + (t - a)(b - t) w` avoid the line `ℝ p`** at every time `a < t < b`. -/
theorem exists_avoid [FiniteDimensional ℝ V] (hV : 3 ≤ finrank ℝ V) (hm : m ≠ 0) (hab : a < b) (hW : IsPiecewiseContMDiff V m (Icc a b) W) (p : V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : V, ‖w‖ < δ ∧ ∀ t ∈ Ioo a b, ∀ s : ℝ, W t + ((t - a) * (b - t)) • w ≠ s • p := by
  let f : ℝ × ℝ → V := fun z ↦ ((z.2 - a) * (b - z.2))⁻¹ • (z.1 • p - W z.2)
  -- the set to avoid has dimension at most 2
  have hdim : dimH (f '' (univ ×ˢ (Icc a b ∩ Ioo a b))) ≤ 2 := by
    refine interval_induction (Q := fun x y ↦ dimH (f '' (univ ×ˢ (Icc x y ∩ Ioo a b))) ≤ 2) hab (fun x y z _ hxy hyz _ h1 h2 ↦ ?_) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [← Icc_union_Icc_eq_Icc hxy.le hyz.le, union_inter_distrib_right, prod_union, image_union, dimH_union]
      exact max_le h1 h2
    all_goals
      have key : ∀ x y, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, V) m W (Icc x y) → dimH (f '' (univ ×ˢ (Icc x y ∩ Ioo a b))) ≤ 2 := by
        intro x y h1
        have h2 : ContDiffOn ℝ 1 W (Icc x y) := (contMDiffOn_iff_contDiffOn.1 h1).of_le (ENat.one_le_iff_ne_zero_withTop.2 hm)
        have h3 : ContDiffOn ℝ 1 f (univ ×ˢ (Icc x y ∩ Ioo a b)) := by
          refine ContDiffOn.smul (ContDiffOn.inv (by fun_prop) fun z hz ↦ ?_) ((contDiffOn_fst.smul contDiffOn_const).sub (h2.comp contDiffOn_snd fun z hz ↦ hz.2.1))
          exact (mul_pos (sub_pos.2 hz.2.2.1) (sub_pos.2 hz.2.2.2)).ne'
        refine (h3.dimH_image_le (convex_univ.prod ((convex_Icc x y).inter (convex_Ioo a b))) Subset.rfl).trans ((dimH_mono (subset_univ _)).trans ?_)
        rw [Real.dimH_univ_eq_finrank]
        simp
    · obtain ⟨x, hx, h1⟩ := hW.left t (Ioc_subset_Icc_self ht) a (left_mem_Icc.2 hab.le) ht.1
      exact ⟨x, hx, fun y hy ↦ key _ _ (h1.mono (Icc_subset_Icc hy.1 le_rfl))⟩
    · obtain ⟨x, hx, h1⟩ := hW.right t (Ico_subset_Icc_self ht) b (right_mem_Icc.2 hab.le) ht.2
      exact ⟨x, hx, fun y hy ↦ key _ _ (h1.mono (Icc_subset_Icc le_rfl hy.2))⟩
  have h3 : (2 : ENNReal) < finrank ℝ V := by exact_mod_cast (by omega : 2 < finrank ℝ V)
  have hdense := dense_compl_of_dimH_lt_finrank (hdim.trans_lt h3)
  obtain ⟨w, hw, hwδ⟩ := hdense.exists_dist_lt 0 hδ
  refine ⟨w, by simpa using hwδ, fun t ht s hs ↦ hw ⟨(s, t), ⟨mem_univ _, Ioo_subset_Icc_self ht, ht⟩, ?_⟩⟩
  have h1 : (t - a) * (b - t) ≠ 0 := (mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2)).ne'
  simp only [f]
  rw [← hs, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]

/-- The projection to the unit sphere: `k |x/|x| - y/|y|| ≤ |x - y|` when `|x|, |y| ≥ k > 0`. -/
theorem mul_norm_normalize_sub_le {x y : V} {k : ℝ} (hk : 0 < k) (hx : k ≤ ‖x‖) (hy : k ≤ ‖y‖) : k * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := hk.trans_le hx
  have hy0 : 0 < ‖y‖ := hk.trans_le hy
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  have h1 : ‖(‖x‖⁻¹ • x : V)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hx0)
  have h2 : ‖(‖y‖⁻¹ • y : V)‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 hy0)
  have h3 : ‖x‖ * ‖y‖ * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 = 2 * (‖x‖ * ‖y‖) - 2 * inner ℝ x y := by
    rw [norm_sub_sq_of_unit h1 h2, real_inner_smul_left, real_inner_smul_right]
    field_simp
  have h4 := norm_sub_sq_real x y
  have h5 : k * k ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hk.le hx0.le
  have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖)
  rw [mul_pow]
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

/-- **Steps 2.1 and 2.2, with the base point fixed**: a curve clocked by `S` with room `ε (t - s)`, whose end is not opposite to its start, is homotopic to one that does not meet `-W(a)`. The
homotopy is the projection to the sphere of `W(t) + u (t - a)(b - t) w`, `w` small. -/
theorem exists_homotopic_avoiding [FiniteDimensional ℝ V] (hV : 3 ≤ finrank ℝ V) (hm : m ≠ 0) (hab : a < b) (hS : IsClock m a b C S) (hW : IsSphereCurve m S a b W) {ε : ℝ} (hε : 0 < ε)
    (hroom : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖W t - W s‖ ≤ S t - S s - ε * (t - s)) (hb : W b ≠ -W a) :
    ∃ W₁ : ℝ → V, SphereHomotopic m S a b W W₁ ∧ IsSphereCurve m S a b W₁ ∧ W₁ a = W a ∧ W₁ b = W b ∧ ∀ t ∈ Icc a b, W₁ t ≠ -W a := by
  have haI := left_mem_Icc.2 hab.le
  have hbI := right_mem_Icc.2 hab.le
  set L := b - a with hL
  have hL0 : 0 < L := sub_pos.2 hab
  have hC0 : 0 ≤ C := by
    have h1 := hS.le a haI b hbI hab.le
    have h2 := hS.lt a haI b hbI hab
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨w, hw, hwav⟩ := exists_avoid hV hm hab hW.piecewise (W a) (δ := min (1 / (2 * (L ^ 2 + 1))) (ε / (L ^ 2 * C + L))) (by positivity)
  have hw1 : ‖w‖ * L ^ 2 ≤ 1 / 2 := by
    have h1 := (hw.trans_le (min_le_left _ _)).le
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg w]
  have hw2 : ‖w‖ * (L ^ 2 * C + L) ≤ ε := by
    have h1 := (hw.trans_le (min_le_right _ _)).le
    rwa [le_div_iff₀ (by positivity)] at h1
  set χ : ℝ → ℝ := fun t ↦ (t - a) * (b - t) with hχ
  have hχ0 : ∀ t ∈ Icc a b, 0 ≤ χ t ∧ χ t ≤ L ^ 2 := fun t ht ↦ by
    have h1 := sub_nonneg.2 ht.1
    have h2 := sub_nonneg.2 ht.2
    simp only [χ]
    constructor
    · positivity
    · nlinarith
  set X : ℝ → ℝ → V := fun u t ↦ W t + (u * χ t) • w with hX
  have hXn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, 1 - ‖w‖ * L ^ 2 ≤ ‖X u t‖ := fun u hu t ht ↦ by
    have h1 : ‖(u * χ t) • w‖ ≤ ‖w‖ * L ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 (hχ0 t ht).1), mul_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (hχ0 t ht).1 hu.2).trans (hχ0 t ht).2) (norm_nonneg _)
    have h2 := norm_sub_le (X u t) ((u * χ t) • w)
    rw [show X u t - (u * χ t) • w = W t by simp only [X]; abel, hW.norm_eq t ht] at h2
    linarith
  have hk : 0 < 1 - ‖w‖ * L ^ 2 := by linarith
  have hX0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, X u t ≠ 0 := fun u hu t ht ↦ norm_pos_iff.1 (hk.trans_le (hXn u hu t ht))
  have hend : ∀ u, ‖X u a‖⁻¹ • X u a = W a ∧ ‖X u b‖⁻¹ • X u b = W b := fun u ↦ by
    constructor <;> simp [X, χ, hW.norm_eq a haI, hW.norm_eq b hbI]
  have hN : ContDiffOn ℝ m (fun x : V ↦ ‖x‖⁻¹ • x) {0}ᶜ := fun x hx ↦
    (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contDiffWithinAt
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, IsSphereCurve m S a b fun t ↦ ‖X u t‖⁻¹ • X u t := by
    refine fun u hu ↦ ⟨⟨?_, fun s hs t ht hst ↦ ?_⟩, fun t ht ↦ norm_smul_inv_norm (𝕜 := ℝ) (hX0 u hu t ht)⟩
    · have h1 : IsPiecewiseContMDiff ℝ m (Icc a b) fun t : ℝ ↦ t := isPiecewiseContMDiff_Icc_of_contMDiffOn (contMDiffOn_iff_contDiffOn.2 contDiffOn_id)
      have h2 : IsPiecewiseContMDiff V m (Icc a b) (X u) := (hW.piecewise.prodMk h1).map_contMDiffOn (U := univ)
        (ψ := fun z : V × ℝ ↦ z.1 + (u * ((z.2 - a) * (b - z.2))) • w) (contMDiffOn_iff_contDiffOn.2 (by fun_prop)) (mapsTo_univ _ _)
      exact h2.map_contMDiffOn (U := {0}ᶜ) (contMDiffOn_iff_contDiffOn.2 hN) fun t ht ↦ hX0 u hu t ht
    · refine le_of_mul_le_mul_left ((mul_norm_normalize_sub_le hk (hXn u hu t ht) (hXn u hu s hs)).trans ?_) hk
      have h1 : X u t - X u s = (W t - W s) + (u * (χ t - χ s)) • w := by simp only [X]; module
      have h2 : ‖(u * (χ t - χ s)) • w‖ ≤ L * (t - s) * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h3 : |χ t - χ s| ≤ L * (t - s) := by
          rw [show χ t - χ s = (a + b - t - s) * (t - s) by simp only [χ]; ring, abs_mul, abs_of_nonneg (sub_nonneg.2 hst)]
          refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (sub_nonneg.2 hst)
          · linarith [ht.2, hs.2]
          · linarith [ht.1, hs.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans h3
      have h3 := hroom s hs t ht hst
      have h4 := hS.le s hs t ht hst
      have h5 := (congrArg norm h1).trans_le (norm_add_le _ _)
      have h6 : ‖w‖ * L ^ 2 * (S t - S s) ≤ ‖w‖ * L ^ 2 * (C * (t - s)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h7 := mul_le_mul_of_nonneg_right hw2 (sub_nonneg.2 hst)
      nlinarith
  refine ⟨fun t ↦ ‖X 1 t‖⁻¹ • X 1 t, ⟨fun u t ↦ ‖X u t‖⁻¹ • X u t, fun t ht ↦ ?_, fun u hu ↦ ⟨hcurve u hu, (hend u).1, (hend u).2⟩, fun t ht ↦ ?_, fun _ _ ↦ rfl⟩,
    hcurve 1 (by simp), (hend 1).1, (hend 1).2, fun t ht h ↦ ?_⟩
  · have h1 : Continuous fun u ↦ X u t := by simp only [X]; fun_prop
    exact (h1.norm.continuousOn.inv₀ fun u hu ↦ norm_ne_zero_iff.2 (hX0 u hu t ht)).smul h1.continuousOn
  · simp [X, hW.norm_eq t ht]
  · -- `X 1 t` is not on the line of `W a`
    dsimp only at h
    have h1 : X 1 t = (-‖X 1 t‖) • W a := by
      have h2 := congrArg (fun x : V ↦ ‖X 1 t‖ • x) h
      simp only [smul_smul] at h2
      rw [mul_inv_cancel₀ (norm_ne_zero_iff.2 (hX0 1 (by simp) t ht)), one_smul] at h2
      rw [neg_smul, ← smul_neg]
      exact h2
    rcases ht.1.eq_or_lt with h3 | h3
    · subst h3
      rw [(hend 1).1] at h
      have h4 := hW.norm_eq a haI
      have h5 : W a = 0 := by
        have h6 : (2 : ℝ) • W a = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
        exact (smul_eq_zero.1 h6).resolve_left two_ne_zero
      rw [h5, norm_zero] at h4
      exact zero_ne_one h4
    rcases ht.2.eq_or_lt with h4 | h4
    · subst h4
      rw [(hend 1).2] at h
      exact hb h
    · refine hwav t ⟨h3, h4⟩ _ (Eq.trans ?_ h1)
      simp only [X, one_mul, χ]

/-! ### The conclusion -/

/-- The case of ends that are not opposite. -/
theorem sphereHomotopic_arc_of_lt [FiniteDimensional ℝ V] (hV : 3 ≤ finrank ℝ V) (hm : m ≠ 0) (hab : a < b) (hS : IsClock m a b C S) (hW : IsSphereCurve m S a b W) {ε : ℝ} (hε : 0 < ε)
    (hroom : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖W t - W s‖ ≤ S t - S s - ε * (t - s)) (he : ‖e‖ = 1) (hpe : inner ℝ (W a) e = 0) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ < Real.pi)
    (hb : W b = greatCircle (W a) e φ) : SphereHomotopic m S a b W fun t ↦ greatCircle (W a) e (φ * ((S t - S a) / (S b - S a))) := by
  have hp := hW.norm_eq a (left_mem_Icc.2 hab.le)
  have hne : W b ≠ -W a := fun h ↦ by
    have h2 := angle_greatCircle hp he hpe h0 h1.le
    rw [← hb, h, angle_self_neg_of_nonzero (by intro h; rw [h, norm_zero] at hp; exact zero_ne_one hp)] at h2
    exact h1.ne h2.symm
  obtain ⟨W₁, h2, h3, h4, h5, h6⟩ := exists_homotopic_avoiding hV hm hab hS hW hε hroom hne
  have h7 := sphereHomotopic_slerp (by omega) hab hS h3 fun t ht ↦ by rw [h4]; exact h6 t ht
  refine (h2.trans hab.le h7).congr fun t _ ↦ ?_
  dsimp only
  rw [h4, h5, hb, slerp_greatCircle hp he hpe h0 h1, mul_comm]

/-- **Straightening a curve of the sphere** (Steps 2.1–2.4). `V` is a Euclidean space of dimension `≥ 3`, `W` a curve of its unit sphere over `[a, b]`, piecewise of class C^m and clocked by `S` with
room `ε (t - s)`. For every unit vector `e ⊥ W(a)` and `φ ∈ [0, π]` with `W(b) = cos φ W(a) + sin φ e`, `W` is homotopic, with fixed ends and through curves of the sphere clocked by `S`, to the arc
`t ↦ cos θ(t) W(a) + sin θ(t) e`, `θ(t) = φ (S(t) - S(a)) / (S(b) - S(a))`. If `W(b) = -W(a)`, then `φ = π` and `e` is any unit vector orthogonal to `W(a)`. -/
theorem sphereHomotopic_arc [FiniteDimensional ℝ V] (hV : 3 ≤ finrank ℝ V) (hm : m ≠ 0) (hab : a < b) (hS : IsClock m a b C S) (hW : IsSphereCurve m S a b W) {ε : ℝ} (hε : 0 < ε)
    (hroom : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → ‖W t - W s‖ ≤ S t - S s - ε * (t - s)) (he : ‖e‖ = 1) (hpe : inner ℝ (W a) e = 0) {φ : ℝ} (hφ : φ ∈ Icc 0 Real.pi)
    (hb : W b = greatCircle (W a) e φ) : SphereHomotopic m S a b W fun t ↦ greatCircle (W a) e (φ * ((S t - S a) / (S b - S a))) := by
  rcases hφ.2.lt_or_eq with h1 | h1
  · exact sphereHomotopic_arc_of_lt hV hm hab hS hW hε hroom he hpe hφ.1 h1 hb
  subst h1
  rw [greatCircle_pi] at hb
  have haI := left_mem_Icc.2 hab.le
  have hbI := right_mem_Icc.2 hab.le
  have hp := hW.norm_eq a haI
  have hpi := Real.pi_pos
  -- a time at which `W` is orthogonal to `W a`
  have hc : ContinuousOn (fun t ↦ inner ℝ (W a) (W t)) (Icc a b) := continuousOn_const.inner (hW.toIsClocked.continuousOn hS)
  obtain ⟨c, hcI, hc0⟩ : ∃ c ∈ Icc a b, inner ℝ (W a) (W c) = 0 := by
    refine intermediate_value_Icc' hab.le hc ⟨?_, ?_⟩
    · rw [hb, inner_neg_right, real_inner_self_eq_norm_sq, hp]; norm_num
    · rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have hac : a < c := lt_of_le_of_ne hcI.1 (by rintro rfl; rw [real_inner_self_eq_norm_sq, hp] at hc0; norm_num at hc0)
  have hcb : c < b := lt_of_le_of_ne hcI.2 (by rintro rfl; rw [hb, inner_neg_right, real_inner_self_eq_norm_sq, hp] at hc0; norm_num at hc0)
  have hq := hW.norm_eq c hcI
  have hs1 : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcI.2
  have hs2 : Icc c b ⊆ Icc a b := Icc_subset_Icc hcI.1 le_rfl
  have hSac := hS.lt a haI c hcI hac
  have hScb := hS.lt c hcI b hbI hcb
  -- the two quarters
  have hq1 : W c = greatCircle (W a) (W c) (Real.pi / 2) := by simp [greatCircle]
  have hq2 : W b = greatCircle (W c) (-W a) (Real.pi / 2) := by simp [greatCircle, hb]
  have hne : ‖-W a‖ = 1 := by rw [norm_neg, hp]
  have hce : inner ℝ (W c) (-W a) = 0 := by rw [inner_neg_right, real_inner_comm, hc0, neg_zero]
  have g1 := sphereHomotopic_arc_of_lt hV hm hac (hS.mono hs1) (hW.mono hs1) hε (fun s hs t ht ↦ hroom s (hs1 hs) t (hs1 ht)) hq hc0 (by linarith) (by linarith) hq1
  have g2 := sphereHomotopic_arc_of_lt hV hm hcb (hS.mono hs2) (hW.mono hs2) hε (fun s hs t ht ↦ hroom s (hs2 hs) t (hs2 ht)) hne hce (by linarith) (by linarith) hq2
  -- the angle along the half circle through `W c`
  set θ : ℝ → ℝ := fun t ↦ if t ≤ c then Real.pi / 2 * ((S t - S a) / (S c - S a)) else Real.pi / 2 + Real.pi / 2 * ((S t - S c) / (S b - S c)) with hθ
  have hθ1 : EqOn θ (fun t ↦ Real.pi / 2 * ((S t - S a) / (S c - S a))) (Icc a c) := fun t ht ↦ if_pos ht.2
  have hθ2 : EqOn θ (fun t ↦ Real.pi / 2 + Real.pi / 2 * ((S t - S c) / (S b - S c))) (Icc c b) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with h | h
    · subst h
      simp only [θ, le_refl, if_true, sub_self, zero_div, mul_zero, add_zero]
      rw [div_self (sub_pos.2 hSac).ne', mul_one]
    · exact if_neg (not_le.2 h)
  have hang : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → angle (W x) (W y) ≤ S y - S x := fun x hx y hy hxy ↦
    angle_le_of_clocked hxy (hS.mono (Icc_subset_Icc hx.1 hy.2)) (fun t ht ↦ hW.norm_eq t (Icc_subset_Icc hx.1 hy.2 ht)) (hW.toIsClocked.mono (Icc_subset_Icc hx.1 hy.2))
  have hA1 : Real.pi / 2 ≤ S c - S a := by
    have := hang a haI c hcI hcI.1
    rwa [inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 hc0] at this
  have hA2 : Real.pi / 2 ≤ S b - S c := by
    have := hang c hcI b hbI hcI.2
    rwa [hb, inner_eq_zero_iff_angle_eq_pi_div_two _ _ |>.1 hce] at this
  have hθc : IsClocked m S a b θ := by
    refine IsClocked.union (c := c) ?_ ?_ hcI.1 hcI.2
    · refine ((hS.mono hs1).isClocked_affine (k := Real.pi / 2 / (S c - S a)) (by have := sub_pos.2 hSac; positivity) (div_le_one_of_le₀ hA1 (by linarith))
        (-(Real.pi / 2 / (S c - S a) * S a))).congr (hθ1.trans fun t _ ↦ ?_)
      dsimp only; ring
    · refine ((hS.mono hs2).isClocked_affine (k := Real.pi / 2 / (S b - S c)) (by have := sub_pos.2 hScb; positivity) (div_le_one_of_le₀ hA2 (by linarith))
        (Real.pi / 2 - Real.pi / 2 / (S b - S c) * S c)).congr (hθ2.trans fun t _ ↦ ?_)
      dsimp only; ring
  have hθa : θ a = 0 := by rw [hθ1 (left_mem_Icc.2 hac.le)]; simp
  have hθb : θ b = Real.pi := by
    rw [hθ2 (right_mem_Icc.2 hcb.le)]
    dsimp only
    rw [div_self (sub_pos.2 hScb).ne']; ring
  have g3 : SphereHomotopic m S a b W fun t ↦ greatCircle (W a) (W c) (θ t) := by
    refine SphereHomotopic.union hcI.1 hcI.2 (g1.congr fun t ht ↦ ?_) (g2.congr fun t ht ↦ ?_)
    · dsimp only; rw [hθ1 ht]
    · dsimp only
      rw [hθ2 ht]
      simp only [greatCircle, add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, smul_neg, neg_smul]
      abel
  have g4 := sphereHomotopic_rotation hV hp hq hc0 he hpe hθc hθa hθb
  have hSab := hS.lt a haI b hbI hab
  have hA : Real.pi ≤ S b - S a := by linarith
  have g5 : IsClocked m S a b fun t ↦ Real.pi * ((S t - S a) / (S b - S a)) := by
    refine (hS.isClocked_affine (k := Real.pi / (S b - S a)) (by have := sub_pos.2 hSab; positivity) (div_le_one_of_le₀ hA (by linarith)) (-(Real.pi / (S b - S a) * S a))).congr
      fun t _ ↦ ?_
    dsimp only; ring
  have g6 := sphereHomotopic_angle hp he hpe hθc g5 (by rw [hθa]; simp) (by rw [hθb, div_self (sub_pos.2 hSab).ne', mul_one])
  exact (g3.trans hab.le g4).trans hab.le g6

end Lorentz
