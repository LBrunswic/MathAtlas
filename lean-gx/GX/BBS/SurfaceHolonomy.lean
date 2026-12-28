import GX.BBS.SurfaceConvex

/-!
# The holonomy of a compact hyperbolic surface with geodesic boundary: five of the six clauses of `GX.HyperbolicHolonomyInput` (BBS § 7.3)

Target `T-bbs-s7-pp-clauses` (`roadmap/roadmap.toml`, kind `research`), step 2 of `removal_plan` in
`campaign/T-bbs-s7-pp-surface/AUDIT-2.json`. The six clauses of `GX.HyperbolicHolonomyInput` are what `bbsprop:pp` uses of textbooks
for a compact surface; five are proved here, from `GX.BBS.SurfaceConvex`, and the sixth in `GX.BBS.SurfaceCyclic`.
No ledger label is marked. 0 `sorry`, standard axioms only.

> Let $h_l,h_r:\pi_1(S)\rightarrow PSL(2,\mathbb R)$ be the corresponding holonomy representations. (l.3189–3190)

## Main declarations

`h` is a holonomy (`GX.GeodesicBoundaryStructure.IsHolonomy`) of a metric on `S`, compact and Hausdorff.

* **`discrete`**: **`IsHolonomy.finite_bounded`**; `IsHolonomy.injective`, `IsDevelopingMap.finite_dist_le`.
* **`hyperbolic`**: **`IsHolonomy.isHyperbolic`**; for any closed convex set, `GX.HypSeg.isHyperbolic_of_le_dist`.
* **`eq_of_homotopic`**: **`IsBoundaryComponent.eq_of_conj`**.
* **`side`**: **`IsHolonomy.side`**; in the frame of the line of `c`, `IsDevelopingMap.mul_pos_of_attracting`.
* **`nonelementary`**: **`IsHolonomy.exists_three`**; so `π₁(S)` is not cyclic, `IsHolonomy.exists_notMem_zpowers`.
* **`GX.hyperbolicHolonomyInput_of_cyclicOrder`**: the six clauses from the clause `cyclicOrder` alone.
* **The line of a boundary loop**: `LineFrame`, `IsDevelopingMap.exists_lineFrame`, `IsDevelopingMap.exists_eq_line`.
* **An instance**: `GX.PantsSurface.exists_side_pants`: a holonomy, a boundary loop `c` and an element off `⟨c⟩`, on a pair of pants.

## The proof

`Y` is the image of the developing map, closed and convex. *Discrete*: the points of an orbit are at mutual distance `≥ ε`.
*Hyperbolic*: `h(γ)` moves all the points of `Y` by at least `ε`. If it fixed `c ∈ ℍ`, the point of `Y` nearest to `c` would be fixed,
the balls being strictly convex. If it is `z ↦ z + σ`, the middles of `z` and `z + nσ` are in `Y`, of height `→ ∞`, and are moved less and less.
*The line of `c`*: `dev (v s) = g • i eˢ`, and `c` sends `v s` on `v (s + ℓ)`, `ℓ ≠ 0`. An isometry has one axis at most
(`GX.HypSeg.re_smul_eq_zero`: the points moved by `|ℓ|` are those of the axis). *Homotopic loops*: `h(δ)` sends the line of `c` on that
of `c'`, and `dev` is injective: the lifts have a common point. *Side*: for `z ∈ Y` the points `h(γ)ⁿ z` are in the half-plane of the
line, so their limit, the attracting point, is in the closed half-plane. If it is an end of the line, `γ` commutes with `c`, so it preserves the
line and is a power of `c`. *Nonelementary*: if no three attracting points are distinct all the `h(γ)` preserve one geodesic, and
`|Re z / Im z|`, in the frame where it is `{Re z = 0}`, is invariant, so it has a maximum on `Y`, by the compact part that meets the orbits.
The region `|Re z| ≤ κ Im z` is strictly convex for `κ > 0`, and `Y` contains a geodesic arc through each of its points; for `κ = 0` it is a
line, and `Y` contains half-balls.

## Hypothesis checklist

| clause | here |
|---|---|
| `S` compact, Hausdorff | ✓ |
| `S` connected | only for `exists_three` and what follows from it |
| any metric, base point, holonomy | ✓ |
| « negative Euler characteristic » (l.3183) | not a hypothesis; `exists_three` says what is used of it |
| the clauses word for word | ✓ `hyperbolicHolonomyInput_of_cyclicOrder` is by the five theorems, without more |

## SCOPE (disclosed)

* **(a)** The clause `cyclicOrder` is not proved here; it is the hypothesis of `hyperbolicHolonomyInput_of_cyclicOrder`, and it is
  proved in `GX.BBS.SurfaceCyclic`.
* **(b)** `S` compact: with a cusp `hyperbolic` is false. For `S` complete without cusp see `GX.BBS.SurfaceComplete`.
* **(c)** The formula of Gauss–Bonnet is not proved and not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane unitInterval

namespace GX

/-! ## 1. Elements of `PSL(2, ℝ)`, half-planes and axes -/

namespace HypSeg

/-- The coordinates of `A • z`, with the entries of the matrix. -/
theorem re_sl_smul (A : SL(2, ℝ)) (z : ℍ) : ∃ N > 0, (pslMk A • z).re * N = A 0 0 * A 1 0 * (z.re ^ 2 + z.im ^ 2) +
    (A 0 0 * A 1 1 + A 0 1 * A 1 0) * z.re + A 0 1 * A 1 1 ∧ (pslMk A • z).im * N = z.im := by
  have h1 := coe_sl_smul A z
  have h0 := Complex.normSq_pos.2 (sl_denom_ne A z)
  refine ⟨_, h0, ?_, ?_⟩
  · change ((pslMk A • z : ℍ) : ℂ).re * _ = _
    rw [pslMk_smul_uhp, h1, Complex.div_re, ← add_div, div_mul_cancel₀ _ h0.ne']
    simp; ring
  · change ((pslMk A • z : ℍ) : ℂ).im * _ = _
    rw [pslMk_smul_uhp, h1, Complex.div_im, ← sub_div, div_mul_cancel₀ _ h0.ne']
    simp
    linear_combination z.im * sl_det_entries A

theorem slDiag_smul (l : ℝˣ) (z : ℍ) : (pslMk (slDiag l) • z).re = (l : ℝ) ^ 2 * z.re ∧
    (pslMk (slDiag l) • z).im = (l : ℝ) ^ 2 * z.im := by
  obtain ⟨N, hN, h1, h2⟩ := re_sl_smul (slDiag l) z
  have hl : (l : ℝ) ≠ 0 := l.ne_zero
  have h3 := coe_sl_smul (slDiag l) z
  have h4 : ((pslMk (slDiag l) • z : ℍ) : ℂ) = ((l : ℝ) ^ 2 : ℝ) * (z : ℂ) := by
    rw [pslMk_smul_uhp, h3]
    simp [slDiag]
    ring
  constructor
  · have := congrArg Complex.re h4
    rw [Complex.re_ofReal_mul] at this; exact this
  · have := congrArg Complex.im h4
    rw [Complex.im_ofReal_mul] at this; exact this

theorem slVec_slDiag (l : ℝˣ) (ξ : Fin 2 → ℝ) : slVec (slDiag l) ξ 0 = l * ξ 0 ∧ slVec (slDiag l) ξ 1 = (l : ℝ)⁻¹ * ξ 1 := by
  constructor
  · rw [slVec_zero_eq]; simp [slDiag]
  · rw [slVec_one_eq]; simp [slDiag]

/-- An element that translates the geodesic `{Re z = 0}` by `m` is `z ↦ eᵐ z`. -/
theorem eq_slDiag {g : PSL(2, ℝ)} {m : ℝ} (h : ∀ s, g • imAxisPt s = imAxisPt (s + m)) :
    g = pslMk (slDiag (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne')) := by
  have key : ∀ s, g • imAxisPt s = pslMk (slDiag (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne')) • imAxisPt s := fun s => by
    obtain ⟨h1, h2⟩ := slDiag_smul (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne') (imAxisPt s)
    rw [h]
    refine UpperHalfPlane.ext_re_im (by rw [h1]; simp) ?_
    rw [h2, imAxisPt_im, imAxisPt_im, Units.val_mk0, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  exact psl_eq_of_two (key 0) (key 1) (fun h => by have := imAxisPt_injective h; norm_num at this)

theorem exp_smul {g : PSL(2, ℝ)} {m : ℝ} (h : ∀ s, g • imAxisPt s = imAxisPt (s + m)) (z : ℍ) :
    (g • z).re = Real.exp m * z.re ∧ (g • z).im = Real.exp m * z.im := by
  have := slDiag_smul (Units.mk0 (Real.exp (m / 2)) (Real.exp_pos _).ne') z
  rw [← eq_slDiag h, Units.val_mk0, ← Real.exp_nat_mul] at this
  rwa [show ((2 : ℕ) : ℝ) * (m / 2) = m by push_cast; ring] at this

/-- A translation moves the points of its axis, and only them, by its length. -/
theorem re_eq_zero_of_dist {g : PSL(2, ℝ)} {m : ℝ} (hm : m ≠ 0) (h : ∀ s, g • imAxisPt s = imAxisPt (s + m)) {z : ℍ}
    (hz : dist z (g • z) = |m|) : z.re = 0 := by
  obtain ⟨h1, h2⟩ := exp_smul h z
  have h3 : Real.cosh (dist z (g • z)) = Real.cosh (dist (imAxisPt 0) (g • imAxisPt 0)) := by
    rw [hz, h, dist_imAxisPt, zero_add, zero_sub, abs_neg]
  have h4 := Real.exp_pos m
  have h5 := z.im_pos
  rw [h, UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist', h1, h2] at h3
  simp only [imAxisPt_re, imAxisPt_im, zero_add, Real.exp_zero] at h3
  field_simp at h3
  have h6 : Real.exp m ≠ 1 := fun h => hm (by simpa using h)
  have h7 : z.re ^ 2 * (Real.exp m - 1) ^ 2 = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h7 with h8 | h8
  · exact pow_eq_zero_iff two_ne_zero |>.1 h8
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h8) (sub_ne_zero.2 h6)

/-- **The axis of a translation is unique**: if `k g k⁻¹` and `g` translate the geodesic `{Re z = 0}`, `k` preserves it. -/
theorem re_smul_eq_zero {g k : PSL(2, ℝ)} {ℓ m : ℝ} (hℓ : ℓ ≠ 0) (h : ∀ s, g • imAxisPt s = imAxisPt (s + ℓ))
    (h' : ∀ s, (k * g * k⁻¹) • imAxisPt s = imAxisPt (s + m)) (s : ℝ) : (k • imAxisPt s).re = 0 := by
  have tr : ∀ {g : PSL(2, ℝ)} {m : ℝ}, (∀ s, g • imAxisPt s = imAxisPt (s + m)) → PSL2.trSq g = 4 * Real.cosh (m / 2) ^ 2 := by
    intro g m h
    rw [eq_slDiag h, PSL2.trSq_pslMk_slDiag, Units.val_inv_eq_inv_val, Units.val_mk0, Real.cosh_eq, Real.exp_neg]
    ring
  have h1 : |ℓ| = |m| := by
    have h2 : 4 * Real.cosh (ℓ / 2) ^ 2 = 4 * Real.cosh (m / 2) ^ 2 := by rw [← tr h, ← tr h', PSL2.trSq_conj]
    have h3 : Real.cosh (ℓ / 2) = Real.cosh (m / 2) :=
      (sq_eq_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le).1 (by linarith)
    have h4 := (le_antisymm (Real.cosh_le_cosh.1 h3.le) (Real.cosh_le_cosh.1 h3.ge))
    rw [abs_div, abs_div, abs_two] at h4
    linarith
  refine re_eq_zero_of_dist (m := m) (fun h0 => hℓ (by simpa [h0] using h1)) h' ?_
  rw [mul_smul, mul_smul, inv_smul_smul, dist_psl_smul, h, dist_imAxisPt, ← h1, sub_add_cancel_left, abs_neg]

/-- `Im` is strictly concave along a segment, in the coordinates of Klein. -/
theorem im_segPt_gt {a b : ℍ} (hab : a ≠ b) {t : I} (h0 : 0 < (t : ℝ)) (h1 : (t : ℝ) < 1) :
    (1 - t : ℝ) * a.im + t * b.im < (segPt a b t).im := by
  refine lt_of_pow_lt_pow_left₀ 2 (segPt a b t).im_pos.le ?_
  rw [segPt_im_sq]
  have e1 : 0 < (t : ℝ) * (1 - t) := mul_pos h0 (by linarith)
  have e2 : 0 < (a.im - b.im) ^ 2 + (a.re - b.re) ^ 2 := by
    by_contra h
    have e3 : a.im = b.im := by nlinarith [sq_nonneg (a.im - b.im), sq_nonneg (a.re - b.re)]
    have e4 : a.re = b.re := by nlinarith [sq_nonneg (a.im - b.im), sq_nonneg (a.re - b.re)]
    exact hab (UpperHalfPlane.ext_re_im e4 e3)
  nlinarith [mul_pos e1 e2]

/-- **Strict convexity of the balls**: the inner points of the segment that joins two distinct points at one distance from `c` are
nearer to `c`. -/
theorem dist_segPt_lt {a b c : ℍ} {r : ℝ} (hab : a ≠ b) (ha : dist c a = r) (hb : dist c b = r) {t : I} (h0 : 0 < (t : ℝ))
    (h1 : (t : ℝ) < 1) : dist c (segPt a b t) < r := by
  have hr : 0 ≤ r := ha ▸ dist_nonneg
  have key : ∀ w : ℍ, Real.cosh (dist c w) * (2 * c.im * w.im) = (w.re ^ 2 + w.im ^ 2) + (c.re ^ 2 + c.im ^ 2) - 2 * c.re * w.re := by
    intro w
    rw [UpperHalfPlane.cosh_dist', div_mul_cancel₀ _ (by have := c.im_pos; have := w.im_pos; positivity)]
    ring
  have ka := key a
  have kb := key b
  have kw := key (segPt a b t)
  rw [ha] at ka
  rw [hb] at kb
  rw [segPt_nsq, segPt_re] at kw
  set w := segPt a b t with hw
  have h2 : (1 - t : ℝ) * a.im + t * b.im < w.im := im_segPt_gt hab h0 h1
  rw [← abs_of_nonneg hr, ← abs_of_nonneg (dist_nonneg (x := c) (y := w)), ← Real.cosh_lt_cosh]
  have hc := c.im_pos
  have hwp := w.im_pos
  have hC := Real.cosh_pos r
  refine lt_of_mul_lt_mul_right (a := 2 * c.im * w.im) ?_ (by positivity)
  calc Real.cosh (dist c w) * (2 * c.im * w.im) = Real.cosh r * (2 * c.im) * ((1 - t : ℝ) * a.im + t * b.im) := by
        rw [kw]; linear_combination (-(1 - t : ℝ)) * ka - (t : ℝ) * kb
    _ < Real.cosh r * (2 * c.im) * w.im := by gcongr
    _ = _ := by ring

/-- An element that preserves a closed convex set and moves its points by at least `ε > 0` has no fixed point in `ℍ`: the point of
the set nearest to a fixed point would be fixed. -/
theorem smul_ne_of_le_dist {Y : Set ℍ} (hY : IsClosed Y) (hc : GeodConvex Y) (hne : Y.Nonempty) {g : PSL(2, ℝ)}
    (hg : ∀ z ∈ Y, g • z ∈ Y) {ε : ℝ} (hε : 0 < ε) (h : ∀ z ∈ Y, ε ≤ dist z (g • z)) (c : ℍ) : g • c ≠ c := by
  intro hgc
  obtain ⟨p, hp, hmin⟩ := hY.exists_infDist_eq_dist hne c
  have h1 : dist c (g • p) = dist c p := by conv_lhs => rw [← hgc, dist_psl_smul]
  have h2 : p ≠ g • p := fun he => by have := h p hp; rw [← he, dist_self] at this; linarith
  have h3 := dist_segPt_lt h2 rfl h1 (t := ⟨1 / 2, by norm_num, by norm_num⟩) (by norm_num) (by norm_num)
  have h4 := Metric.infDist_le_dist_of_mem (x := c) (hc p hp _ (hg p hp) (segPt_mem p (g • p) ⟨1 / 2, by norm_num, by norm_num⟩))
  linarith

theorem GeodConvex.smul {Y : Set ℍ} (hc : GeodConvex Y) (c : PSL(2, ℝ)) : GeodConvex {z | c • z ∈ Y} := fun _ ha _ hb _ hz =>
  hc _ ha _ hb (smul_mem_seg.2 hz)

theorem slUpper_smul (s : ℝ) (z : ℍ) : (pslMk (slUpper s) • z).re = z.re + s ∧ (pslMk (slUpper s) • z).im = z.im := by
  have h3 := coe_sl_smul (slUpper s) z
  have h4 : ((pslMk (slUpper s) • z : ℍ) : ℂ) = (z : ℂ) + (s : ℝ) := by
    rw [pslMk_smul_uhp, h3]
    simp [slUpper]
  constructor
  · have := congrArg Complex.re h4
    rw [Complex.add_re, Complex.ofReal_re] at this; exact this
  · have := congrArg Complex.im h4
    rw [Complex.add_im, Complex.ofReal_im, add_zero] at this; exact this

/-- **An element of `PSL(2, ℝ)` that preserves a closed convex set and moves its points by at least `ε > 0` is hyperbolic.**
Elliptic: it would fix the point of the set nearest to its centre. Parabolic, `z ↦ z + τ`: the points in the middle of `z` and
`z + nτ` are higher and higher, and are moved less and less. -/
theorem isHyperbolic_of_le_dist {Y : Set ℍ} (hY : IsClosed Y) (hc : GeodConvex Y) (hne : Y.Nonempty) {g : PSL(2, ℝ)}
    (hg : ∀ z ∈ Y, g • z ∈ Y) {ε : ℝ} (hε : 0 < ε) (h : ∀ z ∈ Y, ε ≤ dist z (g • z)) : PSL2.IsHyperbolic g := by
  rcases PSL2.trichotomy g with h1 | h1 | h1 | h1
  · obtain ⟨z, hz⟩ := hne
    have := h z hz
    rw [h1, one_smul, dist_self] at this; linarith
  · exfalso
    obtain ⟨α, -, -, c, rfl⟩ := h1.exists_conj_slRot
    refine smul_ne_of_le_dist hY hc hne hg hε h (c • UpperHalfPlane.I) ?_
    rw [mul_smul, inv_smul_smul, mul_smul]
    congr 1
    ext1
    rw [pslMk_smul_uhp, coe_sl_smul, div_eq_iff (by simpa using sl_denom_ne (slRot α) UpperHalfPlane.I)]
    simp [slRot]
    linear_combination (-(Complex.sin α : ℂ)) * Complex.I_mul_I
  · exfalso
    obtain ⟨τ, hτ, c, rfl⟩ := h1.exists_conj_slUpper
    have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
    -- the set, moved by `c⁻¹`
    set Y' : Set ℍ := {z | c • z ∈ Y} with hY'
    have hc' : GeodConvex Y' := hc.smul c
    obtain ⟨p, hp⟩ := hne
    have hz0 : c⁻¹ • p ∈ Y' := by rw [hY', mem_setOf_eq, smul_inv_smul]; exact hp
    set z := c⁻¹ • p
    set T := pslMk (slUpper τ)
    have hT : ∀ w ∈ Y', T • w ∈ Y' := fun w hw => by
      have := hg _ hw
      rwa [mul_smul, inv_smul_smul, mul_smul] at this
    have hd : ∀ w ∈ Y', ε ≤ dist w (T • w) := fun w hw => by
      have := h _ hw
      rwa [mul_smul, inv_smul_smul, mul_smul, dist_psl_smul] at this
    have hTn : ∀ n : ℕ, ∃ w ∈ Y', w.re = z.re + n * τ ∧ w.im = z.im := fun n => by
      induction n with
      | zero => exact ⟨z, hz0, by simp, rfl⟩
      | succ n ih =>
        obtain ⟨w, hw, h2, h3⟩ := ih
        obtain ⟨h4, h5⟩ := slUpper_smul τ w
        exact ⟨T • w, hT w hw, by rw [h4, h2]; push_cast; ring, by rw [h5, h3]⟩
    have hK : 1 < Real.cosh ε := Real.one_lt_cosh.2 hε.ne'
    obtain ⟨n, hn⟩ := exists_nat_gt (4 * (1 / (2 * (Real.cosh ε - 1))))
    obtain ⟨w, hw, h2, h3⟩ := hTn n
    set m := segPt z w ⟨1 / 2, by norm_num, by norm_num⟩ with hm
    have hmY : m ∈ Y' := hc' z hz0 w hw (segPt_mem _ _ _)
    have him : (n : ℝ) ^ 2 / 4 ≤ m.im ^ 2 := by
      rw [hm, segPt_im_sq, h2, h3]
      have : (z.re - (z.re + n * τ)) ^ 2 = (n : ℝ) ^ 2 := by linear_combination (n : ℝ) ^ 2 * hτ2
      rw [this]
      have := sq_nonneg z.im
      norm_num; linarith
    obtain ⟨h4, h5⟩ := slUpper_smul τ m
    have h6 : Real.cosh ε ≤ 1 + 1 / (2 * m.im ^ 2) := by
      have h7 := hd m hmY
      have h8 : Real.cosh ε ≤ Real.cosh (dist m (T • m)) := by
        rw [Real.cosh_le_cosh, abs_of_pos hε, abs_of_nonneg dist_nonneg]; exact h7
      refine h8.trans (le_of_eq ?_)
      have := m.im_pos
      rw [UpperHalfPlane.cosh_dist', h4, h5]
      field_simp
      linear_combination hτ2
    have h9 : 0 < Real.cosh ε - 1 := by linarith
    have hn0 : (1 : ℝ) ≤ n := by
      have h10 : 0 < 4 * (1 / (2 * (Real.cosh ε - 1))) := by positivity
      have : 0 < n := by exact_mod_cast h10.trans hn
      exact_mod_cast this
    have h10 : 0 < m.im ^ 2 := by have := m.im_pos; positivity
    have h11 : (Real.cosh ε - 1) * (2 * m.im ^ 2) ≤ 1 := by
      have : Real.cosh ε - 1 ≤ 1 / (2 * m.im ^ 2) := by linarith
      rwa [le_div_iff₀ (by positivity)] at this
    have h12 : 4 < n * (2 * (Real.cosh ε - 1)) := by
      rw [mul_one_div, div_lt_iff₀ (by positivity)] at hn; exact hn
    nlinarith [mul_le_mul_of_nonneg_left him (show 0 ≤ 2 * (Real.cosh ε - 1) by linarith),
      mul_le_mul_of_nonneg_left hn0 (show (0 : ℝ) ≤ n * (Real.cosh ε - 1) by positivity)]
  · exact h1

end HypSeg

/-! ## 2. The clauses `discrete` and `hyperbolic` -/

namespace GeodesicBoundaryStructure
universe u
variable {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] {A : GeodesicBoundaryStructure S} {s₀ : S}
  {h : FundamentalGroup S s₀ →* PSL(2, ℝ)}

open HypSeg

/-- **The holonomy is injective.** -/
theorem IsHolonomy.injective (H : A.IsHolonomy s₀ h) : Function.Injective h := by
  obtain ⟨dev, hdev, hh⟩ := H
  rw [injective_iff_map_eq_one]
  intro γ hγ
  refine A.eq_one_of_deck_fix (UniversalCover.base s₀) (hdev.injective ?_)
  rw [hh, hγ, one_smul]

/-- **The orbits are discrete**: finitely many `γ` move a point of the image by at most `R`. -/
theorem IsDevelopingMap.finite_dist_le {dev : UniversalCover S s₀ → ℍ} (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    (x : UniversalCover S s₀) (R : ℝ) : {γ | dist (dev x) (h γ • dev x) ≤ R}.Finite := by
  obtain ⟨ε, hε, H⟩ := hdev.exists_le_dist hh
  obtain ⟨t, ht⟩ := Metric.totallyBounded_iff.1 (isCompact_closedBall (dev x) R).totallyBounded (ε / 2) (half_pos hε)
  have h1 : ∀ γ ∈ {γ | dist (dev x) (h γ • dev x) ≤ R}, ∃ y ∈ t, dist (h γ • dev x) y < ε / 2 := fun γ hγ => by
    obtain ⟨y, hy, hd⟩ := mem_iUnion₂.1 (ht.2 (Metric.mem_closedBall'.2 hγ))
    exact ⟨y, hy, hd⟩
  choose! f hf hfd using h1
  refine Finite.of_injOn (f := f) (t := t) hf (fun γ hγ γ' hγ' he => ?_) ht.1
  by_contra hne
  have h2 := H (γ⁻¹ * γ') (fun h => hne (inv_mul_eq_one.1 h)) x
  rw [← dist_psl_smul (h γ), ← mul_smul, ← map_mul, mul_inv_cancel_left] at h2
  have h3 := hfd γ hγ
  have h4 := hfd γ' hγ'
  rw [he] at h3
  linarith [dist_triangle_right (h γ • dev x) (h γ' • dev x) (f γ')]

/-- **The clause `discrete`** of `GX.HyperbolicHolonomyInput`: finitely many `γ` have a matrix with entries `≤ C`. -/
theorem IsHolonomy.finite_bounded (H : A.IsHolonomy s₀ h) (C : ℝ) :
    {γ | ∃ M : SL(2, ℝ), pslMk M = h γ ∧ ∀ m n, |(M : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite := by
  obtain ⟨dev, hdev, hh⟩ := H
  set p := dev (UniversalCover.base s₀) with hp
  -- the matrices with entries `≤ C` are a compact set
  have hK : IsCompact {M : SL(2, ℝ) | ∀ m n, |(M : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C} := by
    have h1 : IsCompact {M : Matrix (Fin 2) (Fin 2) ℝ | ∀ m n, M m n ∈ Icc (-C) C} := by
      have := isCompact_univ_pi fun _ : Fin 2 => isCompact_univ_pi fun _ : Fin 2 => isCompact_Icc (a := -C) (b := C)
      refine this.of_isClosed_subset ?_ fun M hM i _ j _ => hM i j
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply_apply i j)
    have h2 : IsClosedEmbedding ((↑) : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) := Matrix.SpecialLinearGroup.isClosedEmbedding_val
    refine (h2.isCompact_preimage h1).of_isClosed_subset ?_ fun M hM m n => abs_le.1 (hM m n)
    simp only [setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le
      (((continuous_apply_apply i j).comp h2.continuous).abs) continuous_const
  have h3 : Continuous fun M : SL(2, ℝ) => dist p (M • p) := continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨R, hR⟩ := (hK.image h3).bddAbove
  refine (hdev.finite_dist_le hh (UniversalCover.base s₀) R).subset ?_
  rintro γ ⟨M, hM, hMC⟩
  rw [mem_setOf_eq, ← hM, pslMk_smul_uhp]
  exact hR ⟨M, hMC, rfl⟩

/-- **The clause `hyperbolic`** of `GX.HyperbolicHolonomyInput`: the holonomy of `γ ≠ 1` is hyperbolic. -/
theorem IsHolonomy.isHyperbolic (H : A.IsHolonomy s₀ h) {γ : FundamentalGroup S s₀} (hγ : γ ≠ 1) : PSL2.IsHyperbolic (h γ) := by
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨ε, hε, H⟩ := hdev.exists_le_dist hh
  refine isHyperbolic_of_le_dist hdev.isClosedEmbedding.isClosed_range hdev.geodConvex ⟨_, mem_range_self (UniversalCover.base s₀)⟩
    ?_ hε ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, hh γ x⟩
  · rintro _ ⟨x, rfl⟩
    exact H γ hγ x

/-! ## 3. The line over a boundary component; the clause `eq_of_homotopic` -/

/-- **The line of a boundary loop `c` of `C`**, by its arc length: `dev (v s) = g • i eˢ`, the image being on the side
`Re (g⁻¹ z) ≥ 0`. The deck transformation of `c` is the translation by `ℓ ≠ 0`, the points `v s` are over `C`, and two points of the line are over
one point of `C` only if they differ by a multiple of `ℓ`. -/
structure LineFrame (dev : UniversalCover S s₀ → ℍ) (C : Set S) (c : FundamentalGroup S s₀) (g : PSL(2, ℝ)) (ℓ : ℝ)
    (v : ℝ → UniversalCover S s₀) : Prop where
  ne_zero : ℓ ≠ 0
  dev_eq : ∀ s, dev (v s) = g • imAxisPt s
  deck : ∀ s, (UniversalCover.deckHom c).1 (v s) = v (s + ℓ)
  mem : ∀ s, (v s).pt ∈ C
  eq_of_pt : ∀ s s', (v s).pt = (v s').pt → ∃ n : ℤ, s' = s + n * ℓ
  side : ∀ y, 0 ≤ (g⁻¹ • dev y).re

theorem IsDevelopingMap.exists_lineFrame {dev : UniversalCover S s₀ → ℍ} (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    {C : Set S} (hC : C ⊆ A.bdry) {c : FundamentalGroup S s₀} (hc : IsBoundaryLoop s₀ C c) : ∃ g ℓ v, LineFrame dev C c g ℓ v := by
  haveI := A.locPathConnectedSpace
  obtain ⟨u, hu, hper, p, hinj, hr, hγ⟩ := hc
  obtain ⟨w, hw, hwu, hw1⟩ := exists_lift A.semilocallySimplyConnected hu hper p hγ
  have hwu' : (fun t => (w t).pt) = u := funext hwu
  obtain ⟨g, f, hf, hfi, hgf, hside⟩ := hdev.exists_boundary_side hw (fun t => by rw [hwu]; exact hC (hr ▸ mem_range_self t))
    (by rw [hwu']; exact locInj_of_loop one_pos hper hinj)
  set k : PSL(2, ℝ) := g⁻¹ * (h c)⁻¹ * g with hk
  have hkf : ∀ t, k • imAxisPt (f t) = imAxisPt (f (t + 1)) := fun t => by
    rw [hk, mul_smul, mul_smul, ← hgf, inv_smul_eq_iff, ← hgf, hw1, hh, map_inv]
  obtain ⟨K, hK⟩ : ∃ K, ∀ t, f (t + 1) = f t + K := by
    obtain ⟨K, hK⟩ := psl_axis k (a := f 0) (b := f (1 / 2)) (fun h => by have := hfi h; norm_num at this)
      (by rw [hkf]; rfl) (by rw [hkf]; rfl)
    rcases hK with hK | hK
    · exact ⟨K, fun t => imAxisPt_injective (by rw [← hkf, hK.1])⟩
    · exfalso
      have a : ∀ t, f (t + 1) = -f t + K := fun t => imAxisPt_injective (by rw [← hkf, hK])
      have a0 := a 0
      have a1 := a 1
      rw [zero_add] at a0
      have : f 0 = f (1 + 1) := by rw [a1, a0]; ring
      have := hfi this; norm_num at this
  have hK0 : K ≠ 0 := fun h0 => by
    have := hK 0
    rw [h0, add_zero] at this
    have := hfi this; norm_num at this
  have hn : ∀ (n : ℤ) t, f (t + n) = f t + n * K := fun n t => by
    have hP : Function.Periodic (fun t => f t - K * t) 1 := fun t => by simp only [hK]; ring
    have := hP.int_mul n t
    simp only [mul_one] at this
    linear_combination this
  have hs : Function.Surjective f := by
    intro y
    have h1 : ∃ a b, f a ≤ y ∧ y ≤ f b := by
      obtain ⟨n, hn1⟩ := exists_int_gt ((y - f 0) / K)
      obtain ⟨m, hm1⟩ := exists_int_lt ((y - f 0) / K)
      have a := hn n 0
      have b := hn m 0
      rcases lt_or_gt_of_ne hK0 with h0 | h0
      · rw [div_lt_iff_of_neg h0] at hn1
        rw [lt_div_iff_of_neg h0] at hm1
        exact ⟨_, _, by rw [a]; linarith, by rw [b]; linarith⟩
      · rw [div_lt_iff₀ h0] at hn1
        rw [lt_div_iff₀ h0] at hm1
        exact ⟨_, _, by rw [b]; linarith, by rw [a]; linarith⟩
    obtain ⟨a, b, ha, hb⟩ := h1
    exact mem_range_of_exists_le_of_exists_ge hf ⟨a, ha⟩ ⟨b, hb⟩
  choose G hG using hs
  have hstep : ∀ s, G (s + -K) + 1 = G s := fun s => hfi (by rw [hK, hG, hG]; ring)
  refine ⟨g, -K, fun s => w (G s), neg_ne_zero.2 hK0, fun s => by rw [hgf, hG], fun s => ?_,
    fun s => by rw [hwu, ← hr]; exact mem_range_self _,
    fun s s' hss => ?_, hside⟩
  · rw [← hstep s, hw1, map_inv]
    exact Homeomorph.apply_symm_apply (UniversalCover.deckHom c).1 _
  · rw [hwu, hwu] at hss
    obtain ⟨n, hn'⟩ := exists_int_of_eq one_pos hper hinj hss
    rw [mul_one] at hn'
    refine ⟨-n, ?_⟩
    rw [← hG s', hn', hn, hG]; push_cast; ring

namespace LineFrame

variable {dev : UniversalCover S s₀ → ℍ} {C : Set S} {c : FundamentalGroup S s₀} {g : PSL(2, ℝ)} {ℓ : ℝ} {v : ℝ → UniversalCover S s₀}

omit [CompactSpace S] [T2Space S] in
/-- The holonomy of the loop, on its line. -/
theorem smul_eq (L : LineFrame dev C c g ℓ v)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x) (s : ℝ) :
    (g⁻¹ * h c * g) • imAxisPt s = imAxisPt (s + ℓ) := by
  rw [mul_smul, mul_smul, ← L.dev_eq, ← hh, L.deck, L.dev_eq, inv_smul_smul]

omit [CompactSpace S] [T2Space S] in
/-- The powers of the loop are the translations by the multiples of `ℓ`. -/
theorem deck_zpow (L : LineFrame dev C c g ℓ v) (n : ℤ) (s : ℝ) : (UniversalCover.deckHom (c ^ n)).1 (v s) = v (s + n * ℓ) := by
  induction n using Int.induction_on generalizing s with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, map_mul]
    change (UniversalCover.deckHom (c ^ (n : ℤ))).1 ((UniversalCover.deckHom c).1 (v s)) = _
    rw [L.deck, ih]; congr 1; push_cast; ring
  | pred n ih =>
    have h1 : (UniversalCover.deckHom c⁻¹).1 (v s) = v (s + -ℓ) := by
      have := L.deck (s + -ℓ)
      rw [neg_add_cancel_right] at this
      rw [← this, map_inv]
      exact Homeomorph.symm_apply_apply (UniversalCover.deckHom c).1 _
    rw [zpow_sub_one, map_mul]
    change (UniversalCover.deckHom (c ^ (-(n : ℤ)))).1 ((UniversalCover.deckHom c⁻¹).1 (v s)) = _
    rw [h1, ih]; congr 1; push_cast; ring

end LineFrame

/-- A point of the image on the line of a boundary loop is the image of a point of this line. -/
theorem IsDevelopingMap.exists_eq_line {dev : UniversalCover S s₀ → ℍ} (hdev : A.IsDevelopingMap s₀ dev) {C : Set S}
    {c : FundamentalGroup S s₀} {g : PSL(2, ℝ)} {ℓ : ℝ} {v : ℝ → UniversalCover S s₀} (L : LineFrame dev C c g ℓ v)
    {x : UniversalCover S s₀} (hx : (g⁻¹ • dev x).re = 0) : ∃ s, x = v s :=
  ⟨Real.log (g⁻¹ • dev x).im, hdev.injective (by rw [L.dev_eq, imAxisPt_log hx, smul_inv_smul])⟩

/-- **The clause `eq_of_homotopic`** of `GX.HyperbolicHolonomyInput`: two boundary components whose loops are conjugate, with any
orientations, are equal. The line of `c'` is that of `c` moved by `h(g)`, so a point of the universal cover is over both. -/
theorem IsBoundaryComponent.eq_of_conj {C C' : Set S} (hC : A.IsBoundaryComponent C) (hC' : A.IsBoundaryComponent C')
    {c c' : FundamentalGroup S s₀} (hc : IsBoundaryLoop s₀ C c) (hc' : IsBoundaryLoop s₀ C' c') {δ : FundamentalGroup S s₀}
    (hcc : δ * c * δ⁻¹ = c' ∨ δ * c * δ⁻¹ = c'⁻¹) : C = C' := by
  obtain ⟨h, dev, hdev, hh⟩ := A.exists_isHolonomy s₀
  obtain ⟨g, ℓ, v, L⟩ := hdev.exists_lineFrame hh hC.subset hc
  obtain ⟨g', ℓ', v', L'⟩ := hdev.exists_lineFrame hh hC'.subset hc'
  have h1 := L.smul_eq hh
  have h2 := L'.smul_eq hh
  obtain ⟨m, hm⟩ : ∃ m, ∀ s, (g'⁻¹ * h (δ * c * δ⁻¹) * g') • imAxisPt s = imAxisPt (s + m) := by
    rcases hcc with e | e
    · exact ⟨ℓ', by rw [e]; exact h2⟩
    · refine ⟨-ℓ', fun s => ?_⟩
      have := h2 (s + -ℓ')
      rw [neg_add_cancel_right] at this
      rw [← this, ← mul_smul, e, map_inv]
      have : g'⁻¹ * (h c')⁻¹ * g' * (g'⁻¹ * h c' * g') = 1 := by group
      rw [this, one_smul]
  have h3 : (g'⁻¹ • dev ((UniversalCover.deckHom δ).1 (v 0))).re = 0 := by
    rw [hh]
    have := re_smul_eq_zero (k := g'⁻¹ * h δ * g) L.ne_zero h1 (m := m) (fun s => by
      rw [← hm s, map_mul, map_mul, map_inv]; congr 1; group) 0
    rwa [mul_smul, mul_smul, ← L.dev_eq] at this
  obtain ⟨s', hs'⟩ := hdev.exists_eq_line L' h3
  have h4 : (v 0).pt = (v' s').pt := by
    rw [← hs']; exact (congrFun (UniversalCover.deckHom δ).2 (v 0)).symm
  have h5 : (v 0).pt ∈ C' := h4 ▸ L'.mem s'
  exact subset_antisymm (hC'.subset_of_mem hC.isConnected.isPreconnected hC.subset h5 (L.mem 0))
    (hC.subset_of_mem hC'.isConnected.isPreconnected hC'.subset (L.mem 0) h5)

/-! ## 4. The clause `side` -/

omit [CompactSpace S] [T2Space S] in
/-- Two elements with a common eigenvector commute, no element but `1` having a holonomy that is not hyperbolic. -/
theorem commute_of_common (hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ)) {γ δ : FundamentalGroup S s₀} {A B : SL(2, ℝ)}
    (hA : pslMk A = h γ) (hB : pslMk B = h δ) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) {l m : ℝ} (hl : l ≠ 0) (hm : m ≠ 0)
    (h1 : slVec A ξ = l • ξ) (h2 : slVec B ξ = m • ξ) : γ * δ = δ * γ := by
  by_contra hne
  have h3 : γ * δ * γ⁻¹ * δ⁻¹ ≠ 1 := fun h => hne (by rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h; exact h)
  have i1 : slVec A⁻¹ ξ = l⁻¹ • ξ := by rw [eq_inv_smul_iff₀ hl, ← slVec_smul, ← h1, slVec_inv_slVec]
  have i2 : slVec B⁻¹ ξ = m⁻¹ • ξ := by rw [eq_inv_smul_iff₀ hm, ← slVec_smul, ← h2, slVec_inv_slVec]
  have h4 : slVec (A * B * A⁻¹ * B⁻¹) ξ = (1 : ℝ) • ξ := by
    rw [slVec_mul, slVec_mul, slVec_mul, i2, slVec_smul, i1, slVec_smul, slVec_smul, slVec_smul, h2, slVec_smul, slVec_smul, h1,
      smul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  have h5 := trSq_eq_of_eigen hξ one_ne_zero h4
  have h6 := hhyp _ h3
  have h7 : h (γ * δ * γ⁻¹ * δ⁻¹) = pslMk (A * B * A⁻¹ * B⁻¹) := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hA, ← hB]; rfl
  rw [h7] at h6
  have h8 : 4 < Matrix.trace ((A * B * A⁻¹ * B⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := h6
  rw [h5] at h8; norm_num at h8

/-- The matrix of determinant `1` with the columns `η` and `θ / det(η, θ)`. -/
def _root_.GX.HypSeg.eigenMat (η θ : Fin 2 → ℝ) (hd : planeDet η θ ≠ 0) : SL(2, ℝ) :=
  ⟨!![η 0, θ 0 / planeDet η θ; η 1, θ 1 / planeDet η θ], by
    rw [Matrix.det_fin_two_of]
    have e : planeDet η θ = η 0 * θ 1 - η 1 * θ 0 := rfl
    field_simp; linear_combination -e⟩

/-- In the basis of two eigenvectors a matrix is diagonal. -/
theorem _root_.GX.HypSeg.mul_eigenMat {η θ : Fin 2 → ℝ} (hd : planeDet η θ ≠ 0) {B : SL(2, ℝ)} {l : ℝ} (hl : l ≠ 0)
    (h1 : slVec B η = l • η) (h2 : slVec B θ = l⁻¹ • θ) : B * eigenMat η θ hd = eigenMat η θ hd * slDiag (Units.mk0 l hl) := by
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have b0 := congrFun h2 0
  have b1 := congrFun h2 1
  rw [slVec_zero_eq] at a0 b0
  rw [slVec_one_eq] at a1 b1
  simp only [Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, slDiag, eigenMat]
  · linear_combination a0
  · linear_combination (planeDet η θ)⁻¹ * b0
  · linear_combination a1
  · linear_combination (planeDet η θ)⁻¹ * b1

/-- **The attracting point of an element that preserves a set of the half-plane `{Re z ≥ 0}` is in its closure**: for the vector
`η` of this point, `η₀ η₁ ≥ 0`. -/
theorem _root_.GX.HypSeg.mul_nonneg_of_attracting {k : PSL(2, ℝ)} {η : Fin 2 → ℝ} (hη : IsAttractingVec k η) {θ : Fin 2 → ℝ}
    (hθ : IsAttractingVec k⁻¹ θ) {z : ℍ} (hz : ∀ n : ℕ, 0 ≤ (k ^ n • z).re) : 0 ≤ η 0 * η 1 := by
  obtain ⟨B, l, hB, hl, h1, h2⟩ := hη.exists_lift hθ
  have hdet := hη.planeDet_ne_zero hθ
  have hl0 : (0 : ℝ) < l := by linarith
  set P := eigenMat η θ hdet with hP
  have hBP := mul_eigenMat hdet hl0.ne' h1 h2
  have hk : ∀ n : ℕ, k ^ n • z = pslMk P • pslMk (slDiag (Units.mk0 l hl0.ne')) ^ n • (pslMk P)⁻¹ • z := fun n => by
    have e : k = pslMk P * pslMk (slDiag (Units.mk0 l hl0.ne')) * (pslMk P)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, ← hB]
      change pslMk (B * P) = pslMk (P * _)
      rw [hBP]
    rw [e, conj_pow, mul_smul, mul_smul]
  set z' := (pslMk P)⁻¹ • z
  have hdn : ∀ n : ℕ, (pslMk (slDiag (Units.mk0 l hl0.ne')) ^ n • z').re = (l ^ 2) ^ n * z'.re ∧
      (pslMk (slDiag (Units.mk0 l hl0.ne')) ^ n • z').im = (l ^ 2) ^ n * z'.im := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul]
      obtain ⟨a, b⟩ := slDiag_smul (Units.mk0 l hl0.ne') (pslMk (slDiag (Units.mk0 l hl0.ne')) ^ n • z')
      rw [a, b, ih.1, ih.2, Units.val_mk0]
      constructor <;> ring
  by_contra hneg
  push Not at hneg
  have hw : 0 < z'.re ^ 2 + z'.im ^ 2 := by have := z'.im_pos; positivity
  -- the sign of a polynomial of degree 2 in `l ^ (2 n)`
  have key : ∀ n : ℕ, 0 ≤ η 0 * η 1 * (z'.re ^ 2 + z'.im ^ 2) * ((l ^ 2) ^ n) ^ 2 +
      (η 0 * (θ 1 / planeDet η θ) + θ 0 / planeDet η θ * η 1) * z'.re * (l ^ 2) ^ n +
      θ 0 / planeDet η θ * (θ 1 / planeDet η θ) := fun n => by
    obtain ⟨N, hN, e, -⟩ := re_sl_smul P (pslMk (slDiag (Units.mk0 l hl0.ne')) ^ n • z')
    have e2 := hz n
    rw [hk] at e2
    have e3 := mul_nonneg e2 hN.le
    rw [e, (hdn n).1, (hdn n).2] at e3
    simp [P, eigenMat] at e3
    linarith
  have hlim : Tendsto (fun n : ℕ => (l ^ 2) ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)
  set α := η 0 * η 1 * (z'.re ^ 2 + z'.im ^ 2) with hα
  have hα0 : α < 0 := mul_neg_of_neg_of_pos hneg hw
  set β := (η 0 * (θ 1 / planeDet η θ) + θ 0 / planeDet η θ * η 1) * z'.re
  set κ := θ 0 / planeDet η θ * (θ 1 / planeDet η θ)
  obtain ⟨n, hn⟩ := (hlim.eventually (eventually_gt_atTop ((|β| + |κ|) / -α + 1))).exists
  have k1 := key n
  set X := (l ^ 2) ^ n
  have hX1 : 1 < X := lt_of_le_of_lt (by have : 0 ≤ (|β| + |κ|) / -α := div_nonneg (by positivity) (by linarith); linarith) hn
  have hX2 : (|β| + |κ|) < -α * X := by
    have : (|β| + |κ|) / -α < X := by linarith
    rw [div_lt_iff₀ (by linarith)] at this; linarith
  have b1 : β * X ≤ |β| * X := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have b2 : κ ≤ |κ| * X := (le_abs_self κ).trans (le_mul_of_one_le_right (abs_nonneg _) hX1.le)
  have b3 := mul_lt_mul_of_pos_right hX2 (show 0 < X by linarith)
  nlinarith

/-- **An attracting point off the line of a boundary loop**: in the frame of the line, `η₀ η₁ > 0` for the vector `η = G⁻¹ ξ` of
the attracting point of `γ ∉ ⟨c⟩`. -/
theorem IsDevelopingMap.mul_pos_of_attracting {dev : UniversalCover S s₀ → ℍ} (hdev : A.IsDevelopingMap s₀ dev)
    (hh : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), dev ((UniversalCover.deckHom γ).1 x) = h γ • dev x)
    {C : Set S} {c : FundamentalGroup S s₀} {G : SL(2, ℝ)} {ℓ : ℝ} {v : ℝ → UniversalCover S s₀} (L : LineFrame dev C c (pslMk G) ℓ v)
    {γ : FundamentalGroup S s₀} (hγ : γ ∉ Subgroup.zpowers c) {ξ : Fin 2 → ℝ} (hξ : IsAttractingVec (h γ) ξ) :
    0 < slVec G⁻¹ ξ 0 * slVec G⁻¹ ξ 1 := by
  have hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ) := fun γ hγ => IsHolonomy.isHyperbolic ⟨dev, hdev, hh⟩ hγ
  have hγ1 : γ ≠ 1 := fun h => hγ (h ▸ Subgroup.one_mem _)
  obtain ⟨θ, hθ⟩ := exists_isAttracting (isHyperbolic_inv (hhyp γ hγ1))
  set k := (pslMk G)⁻¹ * h γ * pslMk G with hk
  have hη : IsAttractingVec k (slVec G⁻¹ ξ) := by
    have := hξ.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv] at this
  have hθ' : IsAttractingVec k⁻¹ (slVec G⁻¹ θ) := by
    have := hθ.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv, show (pslMk G)⁻¹ * (h γ)⁻¹ * pslMk G = k⁻¹ by rw [hk]; group] at this
  set x := UniversalCover.base s₀
  have hw : 0 ≤ slVec G⁻¹ ξ 0 * slVec G⁻¹ ξ 1 := by
    refine mul_nonneg_of_attracting hη hθ' (z := (pslMk G)⁻¹ • dev x) fun n => ?_
    have : k ^ n • (pslMk G)⁻¹ • dev x = (pslMk G)⁻¹ • dev ((UniversalCover.deckHom (γ ^ n)).1 x) := by
      rw [hh, map_pow, ← mul_smul, ← mul_smul]
      congr 1
      rw [hk, show (pslMk G)⁻¹ * h γ * pslMk G = (pslMk G)⁻¹ * h γ * (pslMk G)⁻¹⁻¹ by rw [inv_inv], conj_pow]
      group
    rw [this]
    exact L.side _
  refine lt_of_le_of_ne hw fun h0 => hγ ?_
  -- a common fixed point: `γ` and `c` commute
  have h1 := L.smul_eq hh
  set E := slDiag (Units.mk0 (Real.exp (ℓ / 2)) (Real.exp_pos _).ne') with hE
  have hEc : pslMk (G * E * G⁻¹) = h c := by
    change pslMk G * pslMk E * (pslMk G)⁻¹ = _
    rw [← eq_slDiag h1]; group
  obtain ⟨M, hM⟩ := pslMk_surjective (h γ)
  obtain ⟨l, hl, hl'⟩ := hξ.exists_eigen hM
  have hl0 : l ≠ 0 := fun h => by rw [h, abs_zero] at hl; linarith
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, m ≠ 0 ∧ slVec (G * E * G⁻¹) ξ = m • ξ := by
    have key : ∀ m : ℝ, slVec E (slVec G⁻¹ ξ) = m • slVec G⁻¹ ξ → slVec (G * E * G⁻¹) ξ = m • ξ := fun m hm => by
      rw [slVec_mul, slVec_mul, hm, slVec_smul, slVec_slVec_inv]
    have hEv := slVec_slDiag (Units.mk0 (Real.exp (ℓ / 2)) (Real.exp_pos _).ne') (slVec G⁻¹ ξ)
    rw [← hE, Units.val_mk0] at hEv
    rcases mul_eq_zero.1 h0.symm with h2 | h2
    · refine ⟨(Real.exp (ℓ / 2))⁻¹, by positivity, key _ ?_⟩
      ext i; fin_cases i
      · simp [hEv.1, h2]
      · simp [hEv.2]
    · refine ⟨Real.exp (ℓ / 2), by positivity, key _ ?_⟩
      ext i; fin_cases i
      · simp [hEv.1]
      · simp [hEv.2, h2]
  have hcom := commute_of_common hhyp hM hEc hξ.1 hl0 hm0 hl' hm
  -- so `h γ` preserves the line of `c`
  have h3 : ((pslMk G)⁻¹ • dev ((UniversalCover.deckHom γ).1 (v 0))).re = 0 := by
    rw [hh]
    have := re_smul_eq_zero (k := (pslMk G)⁻¹ * h γ * pslMk G) L.ne_zero h1 (m := ℓ) (fun s => by
      rw [← h1 s]; congr 1
      have : h γ * h c * (h γ)⁻¹ = h c := by rw [← map_mul, hcom, map_mul, mul_inv_cancel_right]
      calc (pslMk G)⁻¹ * h γ * pslMk G * ((pslMk G)⁻¹ * h c * pslMk G) * ((pslMk G)⁻¹ * h γ * pslMk G)⁻¹
          = (pslMk G)⁻¹ * (h γ * h c * (h γ)⁻¹) * pslMk G := by group
        _ = _ := by rw [this]) 0
    rwa [mul_smul, mul_smul, ← L.dev_eq] at this
  obtain ⟨s', hs'⟩ := hdev.exists_eq_line L h3
  obtain ⟨n, hn⟩ := L.eq_of_pt 0 s' (by rw [← hs']; exact (congrFun (UniversalCover.deckHom γ).2 (v 0)).symm)
  rw [hn, ← L.deck_zpow] at hs'
  refine ⟨n, ?_⟩
  have h4 : γ⁻¹ * c ^ n = 1 := by
    refine A.eq_one_of_deck_fix (v 0) ?_
    rw [map_mul, map_inv]
    change (UniversalCover.deckHom γ).1.symm ((UniversalCover.deckHom (c ^ n)).1 (v 0)) = v 0
    rw [← hs', Homeomorph.symm_apply_apply]
  exact (inv_mul_eq_one.1 h4).symm

/-- **The clause `side`** of `GX.HyperbolicHolonomyInput`: the attracting points of the elements off `⟨c⟩` are strictly on one side of
the axis of the boundary loop `c`. -/
theorem IsHolonomy.side (H : A.IsHolonomy s₀ h) {C : Set S} (hC : A.IsBoundaryComponent C) {c : FundamentalGroup S s₀}
    (hc : IsBoundaryLoop s₀ C c) {p q : Fin 2 → ℝ} (hp : IsAttractingVec (h c) p) (hq : IsAttractingVec (h c)⁻¹ q)
    {γ γ' : FundamentalGroup S s₀} {ξ ξ' : Fin 2 → ℝ} (hγ : γ ∉ Subgroup.zpowers c) (hγ' : γ' ∉ Subgroup.zpowers c)
    (hξ : IsAttractingVec (h γ) ξ) (hξ' : IsAttractingVec (h γ') ξ') : 0 < cyclicDet p ξ q * cyclicDet p ξ' q := by
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨g, ℓ, v, L⟩ := hdev.exists_lineFrame hh hC.subset hc
  obtain ⟨G, rfl⟩ := pslMk_surjective g
  have h1 := hdev.mul_pos_of_attracting hh L hγ hξ
  have h2 := hdev.mul_pos_of_attracting hh L hγ' hξ'
  have hpq := hp.planeDet_ne_zero hq
  rw [← cyclicDet_slVec G⁻¹ p ξ q, ← cyclicDet_slVec G⁻¹ p ξ' q]
  rw [← planeDet_slVec G⁻¹] at hpq
  set η := slVec G⁻¹ ξ
  set η' := slVec G⁻¹ ξ'
  set P := slVec G⁻¹ p with hP
  set Q := slVec G⁻¹ q with hQ
  -- `P` and `Q` are the two vectors of the basis, up to a factor, in one of the two orders
  have h3 := L.smul_eq hh
  set r := Real.exp (ℓ / 2) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≠ 1 := fun h => L.ne_zero (by have := Real.exp_eq_one_iff (ℓ / 2) |>.1 h; linarith)
  set E := slDiag (Units.mk0 r hr0.ne') with hE
  have hEk : pslMk E = (pslMk G)⁻¹ * h c * pslMk G := (eq_slDiag h3).symm
  have key : ∀ {k : PSL(2, ℝ)} {w : Fin 2 → ℝ}, IsAttractingVec k w → (k = pslMk E ∨ k⁻¹ = pslMk E) → w 0 * w 1 = 0 := by
    intro k w hw hk
    have : ∃ m : ℝ, slVec E w = m • w := by
      rcases hk with hk | hk
      · obtain ⟨m, -, hm⟩ := hw.exists_eigen hk.symm
        exact ⟨m, hm⟩
      · obtain ⟨m, hm0, hm⟩ := hw.exists_eigen (A := E⁻¹) (by rw [show pslMk E⁻¹ = (pslMk E)⁻¹ from rfl, ← hk, inv_inv])
        have hm0' : m ≠ 0 := fun h => by rw [h, abs_zero] at hm0; linarith
        exact ⟨m⁻¹, by rw [eq_inv_smul_iff₀ hm0', ← slVec_smul, ← hm, slVec_slVec_inv]⟩
    obtain ⟨m, hm⟩ := this
    have e0 : r * w 0 = m * w 0 := (slVec_slDiag (Units.mk0 r hr0.ne') w).1.symm.trans (congrFun hm 0)
    have e1 : r⁻¹ * w 1 = m * w 1 := (slVec_slDiag (Units.mk0 r hr0.ne') w).2.symm.trans (congrFun hm 1)
    by_contra hne
    obtain ⟨hw0, hw1⟩ := mul_ne_zero_iff.1 hne
    have e2 : r = r⁻¹ := (mul_right_cancel₀ hw0 e0).trans (mul_right_cancel₀ hw1 e1).symm
    have : r * r = 1 := by nth_rw 2 [e2]; exact mul_inv_cancel₀ hr0.ne'
    exact hr1 (by nlinarith)
  have hp' : IsAttractingVec ((pslMk G)⁻¹ * h c * pslMk G) P := by
    have := hp.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv] at this
  have hq' : IsAttractingVec ((pslMk G)⁻¹ * h c * pslMk G)⁻¹ Q := by
    have := hq.conj G⁻¹
    rwa [show pslMk G⁻¹ = (pslMk G)⁻¹ from rfl, inv_inv,
      show (pslMk G)⁻¹ * (h c)⁻¹ * pslMk G = ((pslMk G)⁻¹ * h c * pslMk G)⁻¹ by group] at this
  have k1 := key hp' (Or.inl hEk.symm)
  have k2 := key hq' (Or.inr (by rw [inv_inv, hEk]))
  obtain ⟨x, hx, h5⟩ : ∃ x : ℝ, x ≠ 0 ∧ ∀ η : Fin 2 → ℝ, planeDet P η * planeDet η Q = x * (η 0 * η 1) := by
    rcases mul_eq_zero.1 k1 with e | e <;> rcases mul_eq_zero.1 k2 with e' | e' <;> simp only [planeDet, e, e'] at hpq ⊢
    · simp at hpq
    · exact ⟨P 1 * Q 0, fun h => hpq (by linarith), fun η => by ring⟩
    · exact ⟨P 0 * Q 1, fun h => hpq (by linarith), fun η => by ring⟩
    · simp at hpq
  have hqp : planeDet Q P ≠ 0 := by rw [planeDet_swap]; exact neg_ne_zero.2 hpq
  simp only [cyclicDet]
  rw [h5, h5, show x * (η 0 * η 1) * planeDet Q P * (x * (η' 0 * η' 1) * planeDet Q P) =
    (x * planeDet Q P) ^ 2 * ((η 0 * η 1) * (η' 0 * η' 1)) by ring]
  have := mul_ne_zero hx hqp
  positivity

/-! ## 5. The clause `nonelementary` -/

/-- **A set of `ℍ` that is a half-ball near each of its points is not in the region `|Re z| ≤ κ Im z` with a point on its edge**:
the region is strictly convex if `κ > 0`, and a line if `κ = 0`. -/
theorem _root_.GX.HypSeg.absurd_of_max {Y : Set ℍ} {p : ℍ} {g k : PSL(2, ℝ)} {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ)
    (hY : halfBall g p ε ⊆ Y) (hp : 0 ≤ (g • p).re) (h : ∀ z ∈ Y, |(k • z).re| ≤ κ * (k • z).im) (hpk : |(k • p).re| = κ * (k • p).im) :
    False := by
  rcases hκ.eq_or_lt with hκ0 | hκ0
  · -- a point of the half-ball off its boundary line
    set z₁ : ℍ := g⁻¹ • ⟨⟨1, 1⟩, one_pos⟩ with hz₁
    have h1 : (g • z₁).re = 1 := by rw [hz₁, smul_inv_smul]; rfl
    have hc := (continuous_segPt_right p z₁).tendsto 0
    rw [segPt_zero] at hc
    obtain ⟨t, ht0, ht⟩ := exists_pos_of_eventually (hc.eventually (Metric.ball_mem_nhds p hε))
    obtain ⟨α, hα, β, hβ, h2⟩ := re_segPt g p z₁ t
    have h3 : 0 < (g • segPt p z₁ t).re := by
      rw [h2, h1, mul_one]
      have : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
      positivity
    refine re_ne_zero_of_eventually (g := k) (p := segPt p z₁ t) ?_ ?_
    · filter_upwards [Metric.isOpen_ball.mem_nhds ht, (continuous_smul_re g).continuousAt.eventually (lt_mem_nhds h3)] with z h4 h5
      have := h z (hY ⟨h4, le_of_lt h5⟩)
      rw [← hκ0, zero_mul] at this
      exact (abs_eq_zero.1 (le_antisymm this (abs_nonneg _))).ge
    · have := h _ (hY ⟨ht, h3.le⟩)
      rw [← hκ0, zero_mul] at this
      exact abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
  · -- a geodesic through `p` with a part around `p` in the half-ball
    obtain ⟨q, s, δ, hδ, hq, ha, hb⟩ : ∃ (q : PSL(2, ℝ)) (s δ : ℝ), 0 < δ ∧ p = q • imAxisPt s ∧ q • imAxisPt (s - δ) ∈ halfBall g p ε ∧
        q • imAxisPt (s + δ) ∈ halfBall g p ε := by
      rcases hp.eq_or_lt with h0 | h0
      · have e := imAxisPt_log h0.symm
        refine ⟨g⁻¹, Real.log (g • p).im, ε / 2, half_pos hε, by rw [e, inv_smul_smul], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rw [Metric.mem_ball, ← dist_psl_smul g, smul_inv_smul, ← e, dist_imAxisPt]
          simp only [imAxisPt_im, Real.log_exp]
          rw [sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith
        · rw [mem_setOf_eq, smul_inv_smul]; exact le_rfl
        · rw [Metric.mem_ball, ← dist_psl_smul g, smul_inv_smul, ← e, dist_imAxisPt]
          simp only [imAxisPt_im, Real.log_exp]
          rw [add_sub_cancel_left, abs_of_pos] <;> linarith
        · rw [mem_setOf_eq, smul_inv_smul]; exact le_rfl
      · obtain ⟨q, s, -, hq, -⟩ := exists_axis p p
        have hc : Continuous fun s => q • imAxisPt s := (continuous_const_smul q).comp continuous_imAxisPt
        have h1 : ∀ᶠ s' in 𝓝 s, q • imAxisPt s' ∈ halfBall g p ε := by
          have h2 := hc.tendsto s
          rw [← hq] at h2
          filter_upwards [h2.eventually (Metric.ball_mem_nhds p hε),
            h2.eventually ((continuous_smul_re g).continuousAt.eventually (lt_mem_nhds h0))]
            with s' h3 h4 using ⟨h3, le_of_lt h4⟩
        obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 h1
        refine ⟨q, s, δ / 2, half_pos hδ, hq, H ?_, H ?_⟩
        · rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos] <;> linarith
        · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith
    obtain ⟨t, h0, h1, ht⟩ := exists_mid (k * q) (show s - δ < s by linarith) (show s < s + δ by linarith)
    have hne : (k * q) • imAxisPt (s - δ) ≠ (k * q) • imAxisPt (s + δ) := fun e => by
      have := imAxisPt_injective (smul_left_cancel _ e); linarith
    have h2 := im_segPt_gt hne h0 h1
    rw [← ht, mul_smul, mul_smul, mul_smul, ← hq] at h2
    have h3 := h _ (hY ha)
    have h4 := h _ (hY hb)
    have h5 : (k • p).re = (1 - t : ℝ) * (k • q • imAxisPt (s - δ)).re + t * (k • q • imAxisPt (s + δ)).re := by
      rw [← segPt_re, ← mul_smul, ← mul_smul, ← ht, mul_smul, ← hq]
    have h6 : |(k • p).re| ≤ (1 - t : ℝ) * |(k • q • imAxisPt (s - δ)).re| + t * |(k • q • imAxisPt (s + δ)).re| := by
      rw [h5]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (by linarith : (0 : ℝ) < 1 - t)]
    have h7 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 - t by linarith)
    have h8 := mul_le_mul_of_nonneg_left h4 h0.le
    have h9 := mul_lt_mul_of_pos_left h2 hκ0
    rw [hpk] at h6
    nlinarith

/-- **The clause `nonelementary`** of `GX.HyperbolicHolonomyInput`: three attracting points are distinct. Otherwise all the `h(γ)`
keep one geodesic, and the distance to it, which is a function on `S`, has a maximum, against the convexity of the distance. -/
theorem IsHolonomy.exists_three [ConnectedSpace S] (H : A.IsHolonomy s₀ h) : ∃ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃, IsAttractingVec (h γ₁) ξ₁ ∧
    IsAttractingVec (h γ₂) ξ₂ ∧ IsAttractingVec (h γ₃) ξ₃ ∧ cyclicDet ξ₁ ξ₂ ξ₃ ≠ 0 := by
  by_contra hno
  push Not at hno
  have hhyp : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (h γ) := fun γ hγ => H.isHyperbolic hγ
  -- all the `h δ` keep one geodesic
  obtain ⟨G, hG⟩ : ∃ G : SL(2, ℝ), ∀ δ, ∃ l : ℝˣ, h δ * pslMk G = pslMk G * pslMk (slDiag l) := by
    by_cases htriv : ∀ γ : FundamentalGroup S s₀, γ = 1
    · refine ⟨1, fun δ => ⟨1, ?_⟩⟩
      have : slDiag 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [slDiag]
      rw [htriv δ, map_one, this, one_mul]; exact (mul_one _).symm
    · push Not at htriv
      obtain ⟨γ, hγ⟩ := htriv
      obtain ⟨ξ, hξ⟩ := exists_isAttracting (hhyp γ hγ)
      obtain ⟨ζ, hζ⟩ := exists_isAttracting (isHyperbolic_inv (hhyp γ hγ))
      have hd := hξ.planeDet_ne_zero hζ
      have hζ' : IsAttractingVec (h γ⁻¹) ζ := by rw [map_inv]; exact hζ
      refine ⟨eigenMat ξ ζ hd, fun δ => ?_⟩
      obtain ⟨M, hM⟩ := pslMk_surjective (h δ)
      suffices hs : ∃ a b : ℝ, slVec M ξ = a • ξ ∧ slVec M ζ = b • ζ by
        obtain ⟨a, b, ha, hb⟩ := hs
        have hab := eigen_mul_eq_one ha hb hd
        have ha0 : a ≠ 0 := left_ne_zero_of_mul_eq_one hab
        refine ⟨Units.mk0 a ha0, ?_⟩
        rw [← hM]
        change pslMk (M * _) = pslMk (_ * _)
        rw [mul_eigenMat hd ha0 ha (by rw [hb, eq_inv_of_mul_eq_one_right hab])]
      by_cases hδ : δ = 1
      · rw [hδ, map_one] at hM
        rcases eq_or_eq_neg_of_pslMk_eq (show pslMk 1 = pslMk M from hM.symm) with rfl | rfl
        · exact ⟨1, 1, by simp, by simp⟩
        · exact ⟨-1, -1, by simp [slVec_neg], by simp [slVec_neg]⟩
      obtain ⟨ω, hω⟩ := exists_isAttracting (hhyp δ hδ)
      obtain ⟨ω', hω'⟩ := exists_isAttracting (isHyperbolic_inv (hhyp δ hδ))
      have hd' := hω.planeDet_ne_zero hω'
      obtain ⟨M', l, hM', hl, e1, e2⟩ := hω.exists_lift hω'
      have hl0 : l ≠ 0 := by positivity
      -- an eigenvector parallel to `ω` or `ω'`
      have par : ∀ {ω η : Fin 2 → ℝ} {l : ℝ}, ω ≠ 0 → slVec M' ω = l • ω → planeDet ω η = 0 → ∃ a : ℝ, slVec M η = a • η := by
        intro ω η l h0 he hz
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 hz
        rcases eq_or_eq_neg_of_pslMk_eq (hM'.trans hM.symm) with rfl | rfl
        · exact ⟨l, by rw [slVec_smul, he, smul_comm]⟩
        · exact ⟨-l, by rw [slVec_neg, slVec_smul, he, smul_comm, neg_smul]⟩
      have z1 := hno γ γ⁻¹ δ ξ ζ ω hξ hζ' hω
      have z2 := hno γ γ⁻¹ δ⁻¹ ξ ζ ω' hξ hζ' (by rw [map_inv]; exact hω')
      simp only [cyclicDet, mul_eq_zero, hd, false_or] at z1 z2
      have tr : ∀ {η : Fin 2 → ℝ}, η ≠ 0 → planeDet η ω = 0 → planeDet η ω' = 0 → False := fun h0 h1 h2 => by
        obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h1
        obtain ⟨r', rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h2
        exact hd' (by rw [planeDet_smul_left, planeDet_smul_right, planeDet_self]; ring)
      have sw : ∀ {η η' : Fin 2 → ℝ}, planeDet η η' = 0 → planeDet η' η = 0 := fun h => by rw [planeDet_swap, h, neg_zero]
      rcases z1 with z1 | z1 <;> rcases z2 with z2 | z2
      · exact (tr hζ.1 z1 z2).elim
      · obtain ⟨a, ha⟩ := par hω'.1 e2 z2
        obtain ⟨b, hb⟩ := par hω.1 e1 (sw z1)
        exact ⟨a, b, ha, hb⟩
      · obtain ⟨a, ha⟩ := par hω.1 e1 z1
        obtain ⟨b, hb⟩ := par hω'.1 e2 (sw z2)
        exact ⟨a, b, ha, hb⟩
      · exact (tr hξ.1 (sw z1) (sw z2)).elim
  obtain ⟨dev, hdev, hh⟩ := H
  obtain ⟨Q, hQ, hQr, hQo⟩ := hdev.exists_isCompact hh
  -- the slope `|Re / Im|` in the frame of the geodesic is invariant, and has a maximum
  set k := (pslMk G)⁻¹ with hk
  set F : ℍ → ℝ := fun z => |(k • z).re| / (k • z).im with hF
  have hFi : ∀ δ z, F (h δ • z) = F z := fun δ z => by
    obtain ⟨l, hl⟩ := hG δ
    have e : k • h δ • z = pslMk (slDiag l) • k • z := by
      rw [← mul_smul, ← mul_smul]; congr 1
      rw [hk, inv_mul_eq_iff_eq_mul, ← mul_assoc, ← hl, mul_inv_cancel_right]
    obtain ⟨e1, e2⟩ := slDiag_smul l (k • z)
    have hl2 : 0 < (l : ℝ) ^ 2 := by have := l.ne_zero; positivity
    simp only [hF]
    rw [e, e1, e2, abs_mul, abs_of_pos hl2, mul_div_mul_left _ _ hl2.ne']
  have hFc : Continuous F := (continuous_smul_re k).abs.div (UpperHalfPlane.continuous_im.comp (continuous_const_smul k))
    fun z => (k • z).im_pos.ne'
  obtain ⟨δ₀, hδ₀⟩ := hQo _ (mem_range_self (UniversalCover.base s₀))
  obtain ⟨p, hp, hmax⟩ := hQ.exists_isMaxOn ⟨_, hδ₀⟩ hFc.continuousOn
  obtain ⟨y, rfl⟩ := hQr hp
  obtain ⟨ε, hε, HB⟩ := hdev.exists_halfBall
  obtain ⟨g, h2, h3, -⟩ := HB y
  have hF0 : ∀ z, |(k • z).re| = F z * (k • z).im := fun z => (div_mul_cancel₀ _ (k • z).im_pos.ne').symm
  refine absurd_of_max (Y := range dev) (k := k) (κ := F (dev y)) hε (div_nonneg (abs_nonneg _) (k • dev y).im_pos.le)
    (by rw [← h2]; exact inter_subset_left) h3 (fun z hz => ?_) (hF0 _)
  obtain ⟨δ, hδ⟩ := hQo z hz
  rw [hF0, ← hFi δ z]
  exact mul_le_mul_of_nonneg_right (hmax hδ) (k • z).im_pos.le

/-- **`π₁(S)` is not cyclic.** -/
theorem IsHolonomy.exists_notMem_zpowers [ConnectedSpace S] (H : A.IsHolonomy s₀ h) (c : FundamentalGroup S s₀) :
    ∃ γ, γ ∉ Subgroup.zpowers c := by
  by_contra hall
  push Not at hall
  obtain ⟨γ₁, γ₂, γ₃, ξ₁, ξ₂, ξ₃, h1, h2, h3, hne⟩ := H.exists_three
  have hc : c ≠ 1 := by
    rintro rfl
    have : γ₁ = 1 := by simpa using hall γ₁
    rw [this, map_one] at h1
    exact h1.planeDet_ne_zero (by rw [inv_one]; exact h1) (planeDet_self _)
  obtain ⟨p, hp⟩ := exists_isAttracting (H.isHyperbolic hc)
  obtain ⟨q, hq⟩ := exists_isAttracting (isHyperbolic_inv (H.isHyperbolic hc))
  have key : ∀ γ ξ, IsAttractingVec (h γ) ξ → planeDet p ξ = 0 ∨ planeDet q ξ = 0 := fun γ ξ hξ => by
    obtain ⟨n, rfl⟩ := hall γ
    exact hp.of_zpow hq (n := n) (by rw [← map_zpow]; exact hξ)
  have par : ∀ {p ξ η : Fin 2 → ℝ}, p ≠ 0 → planeDet p ξ = 0 → planeDet p η = 0 → planeDet ξ η = 0 := fun h0 h1 h2 => by
    obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h1
    obtain ⟨r', rfl⟩ := exists_eq_smul_of_planeDet_eq_zero h0 h2
    rw [planeDet_smul_left, planeDet_smul_right, planeDet_self]; ring
  simp only [cyclicDet, ne_eq, mul_eq_zero, not_or] at hne
  rcases key _ _ h1 with a | a <;> rcases key _ _ h2 with b | b <;> rcases key _ _ h3 with d | d
  all_goals first
    | exact hne.1.1 (par hp.1 a b) | exact hne.1.1 (par hq.1 a b) | exact hne.1.2 (par hp.1 b d) | exact hne.1.2 (par hq.1 b d)
    | exact hne.2 (par hp.1 d a) | exact hne.2 (par hq.1 d a)

end GeodesicBoundaryStructure

/-! ## 6. The six clauses from `cyclicOrder` -/

universe u

open GeodesicBoundaryStructure

/-- **The six clauses of `GX.HyperbolicHolonomyInput` from one of them, `cyclicOrder`**: the five others are proved above, and
`cyclicOrder` in `GX.BBS.SurfaceCyclic`. -/
theorem hyperbolicHolonomyInput_of_cyclicOrder
    (H : ∀ (S : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
      (A B : GeodesicBoundaryStructure S), A.SameOrientation B → ∀ (s₀ : S) (h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)),
      A.IsHolonomy s₀ h → B.IsHolonomy s₀ h' → ∀ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃, IsAttractingVec (h γ₁) ξ₁ →
      IsAttractingVec (h γ₂) ξ₂ → IsAttractingVec (h γ₃) ξ₃ → IsAttractingVec (h' γ₁) η₁ → IsAttractingVec (h' γ₂) η₂ →
      IsAttractingVec (h' γ₃) η₃ → (0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃)) : HyperbolicHolonomyInput.{u} where
  discrete _ _ _ _ _ _ _ _ Hh C := Hh.finite_bounded C
  hyperbolic _ _ _ _ _ _ _ _ Hh _ hγ := Hh.isHyperbolic hγ
  nonelementary _ _ _ _ _ _ _ _ Hh := Hh.exists_three
  side _ _ _ _ _ _ _ _ Hh _ hC _ hc _ _ hp hq _ _ _ _ hγ hγ' hξ hξ' := Hh.side hC hc hp hq hγ hγ' hξ hξ'
  eq_of_homotopic _ _ _ _ _ _ _ _ _ hC hC' _ _ hc hc' _ hcc := hC.eq_of_conj hC' hc hc' hcc
  cyclicOrder := H

namespace PantsSurface

/-- **An instance with all the hypotheses at once**: on the pair of pants `GX.PantsSurface.pants` there are a holonomy `h`, a boundary
component `C`, a loop `c` of `C` and an element off `⟨c⟩`, and the attracting point of this element is off the axis of `h(c)`. -/
theorem exists_side_pants (s₀ : pants) : ∃ (h : FundamentalGroup pants s₀ →* PSL(2, ℝ)) (C : Set pants) (c γ : FundamentalGroup pants s₀)
    (p q ξ : Fin 2 → ℝ), pantsStructure.IsHolonomy s₀ h ∧ pantsStructure.IsBoundaryComponent C ∧ IsBoundaryLoop s₀ C c ∧
      γ ∉ Subgroup.zpowers c ∧ IsAttractingVec (h c) p ∧ IsAttractingVec (h c)⁻¹ q ∧ IsAttractingVec (h γ) ξ ∧ cyclicDet p ξ q ≠ 0 := by
  haveI := pantsStructure.locPathConnectedSpace
  haveI : PathConnectedSpace pants := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨h, H⟩ := pantsStructure.exists_isHolonomy s₀
  have hC : pantsStructure.IsBoundaryComponent (connectedComponentIn pantsStructure.bdry bdryPt) := ⟨_, bdryPt_mem, rfl⟩
  obtain ⟨c, hc⟩ := hC.exists_isBoundaryLoop s₀
  have hc1 : c ≠ 1 := by
    rintro rfl
    obtain ⟨h1, h2⟩ := H.trSq_eq hC hc
    rw [map_one, PSL2.trSq_one] at h2
    have h3 := Real.one_lt_cosh.2 (half_pos h1).ne'
    nlinarith
  obtain ⟨γ, hγ⟩ := H.exists_notMem_zpowers c
  obtain ⟨p, hp⟩ := exists_isAttracting (H.isHyperbolic hc1)
  obtain ⟨q, hq⟩ := exists_isAttracting (isHyperbolic_inv (H.isHyperbolic hc1))
  obtain ⟨ξ, hξ⟩ := exists_isAttracting (H.isHyperbolic (γ := γ) fun h => hγ (h ▸ Subgroup.one_mem _))
  exact ⟨h, _, c, γ, p, q, ξ, H, hC, hc, hγ, hp, hq, hξ, left_ne_zero_of_mul (H.side hC hc hp hq hγ hγ hξ hξ).ne'⟩

end PantsSurface
end GX

