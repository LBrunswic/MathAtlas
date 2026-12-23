import Lorentz.Kruskal.Plane

/-!
# The regions I–IV of the maximal Schwarzschild plane

Programme target T-loc-schwarzschild-plane (`programme/roadmap.toml`; layer 3, model `schwarzschild`), part 4. Source: Sbierski, arXiv 1507.00601, § 4.1 (`InexSchwarzschild2.tex:672–752`).
**No label is marked**: § 4.1 has no ledger row.

* `kruskalUV c (t, r) = (u, v)`; `kruskalInv c (u, v) = (t, r)`, `t = (r₊/(d-2)) log|v/u|`, `r = r(u, v)`: the coordinates (TFunction) of all four regions, since `|v/u|` is `-v/u` in I and IV and `v/u` in II
  and III. `kruskalInv_kruskalUV`, `kruskalUV_kruskalInv`: inverse to each other for `v > 0`; for `v < 0`, `kruskalUV (kruskalInv (u, v)) = (-u, -v)`.
* **`extKruskal`**, **`intKruskal`**: the maps `(t, r) ↦ (u, v)` from the planes of `M_ext` and `M_int`; smooth, injective, **isometric** (`extKruskal_isIsometricMap`, …), **preserving the time orientation**
  (`extKruskal_preserves`, …), with images I and II (`range_extKruskal`, `range_intKruskal`).
* `kruskalNeg : (u, v) ↦ (-u, -v)`, `kruskalSwap : (u, v) ↦ (v, u)`: isometries of `H`. The first **reverses** the time orientation, the second **preserves** it. The first exchanges I and IV, II and III;
  the second exchanges I and IV and keeps II and III.
* **Regions III and IV.** The printed coordinates `(t_A, r)` (`:712–721`) are the inverse of `kruskalNeg ∘ extKruskal` on IV and of `kruskalNeg ∘ intKruskal` on III (`kruskalNeg_extKruskal_inv`,
  `kruskalNeg_intKruskal_inv`). They are isometries, and reverse the time orientation (`negExtKruskal_reverses`, `negIntKruskal_reverses`), where `:721` says that they preserve it. For IV,
  `kruskalSwap ∘ extKruskal` preserves it (`swapExtKruskal_preserves`); it is `t ↦ -t` that differs. For III no isometry that keeps `r` preserves it, since `r` increases along `≪` between points of III
  (`kruskalR_lt_of_lt_regionIII`) and decreases along `≪` in `M_int` (`int_lt_of_lt`); this last conclusion is not a theorem here.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `r^*` normalised by `c > r₊`, or by (RStar) for `d = 3` | ⚠ weakened: any `c ≥ 0` |

## SCOPE (disclosed)

* That no isometry whatever of III onto `M_int` preserves the time orientation is not claimed. That none that keeps `r` does is a remark, from two theorems on `r`.
* The maps are smooth, C^∞; the paper says analytic of `r^*` and `r`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

variable (d : ℕ) (m : ℝ)

/-- `(t, r) ↦ (u, v)`. -/
def kruskalUV (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (kruskalU d m c p, kruskalV d m c p)

/-- **(TFunction)** (`:712–720`, `:752`): `(u, v) ↦ (t, r)`, `t = (r₊/(d-2)) log|v/u|`. `Real.log x` is `log|x|`. -/
def kruskalInv (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (scale d m * Real.log (q.2 / q.1), kruskalR d m c q)

variable {d m} {c : ℝ}

/-- `(t, r)` does not see the sign: it is the same at `(u, v)` and `(-u, -v)`. -/
theorem kruskalInv_neg (q : ℝ × ℝ) : kruskalInv d m c (-q) = kruskalInv d m c q := by
  simp only [kruskalInv, kruskalR, Prod.fst_neg, Prod.snd_neg, neg_div_neg_eq, neg_mul_neg]

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] {p q : ℝ × ℝ}

/-! ### The change of coordinates -/

theorem kruskalUV_mem (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) : kruskalUV d m c p ∈ kruskalPlane d m c := by
  have h1 := kruskal_mul (d := d) (m := m) (c := c) hp'
  have h2 : -kruskalBound d m c < tildeF d m c p.2 := (bijOn_tildeF hc).mapsTo hp
  rw [← h1] at h2
  exact neg_lt_neg_iff.1 h2

/-- `r(u(t, r), v(t, r)) = r`. -/
theorem kruskalR_kruskalUV (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) : kruskalR d m c (kruskalUV d m c p) = p.2 := by
  rw [kruskalR, kruskalUV, kruskal_mul hp', invTildeF_tildeF hc hp]

theorem kruskalInv_kruskalUV (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) : kruskalInv d m c (kruskalUV d m c p) = p :=
  Prod.ext t_eq_log.symm (kruskalR_kruskalUV hc hp hp')

/-- **`(t, r) ↦ (u, v)` inverts (TFunction)** where `v > 0`, `u ≠ 0`. -/
theorem kruskalUV_kruskalInv (hc : 0 ≤ c) (hq : q ∈ kruskalPlane d m c) (h1 : q.1 ≠ 0) (h2 : 0 < q.2) : kruskalUV d m c (kruskalInv d m c q) = q := by
  have hs := scale_pos (d := d) (m := m)
  have hr := kruskalR_lt_iff hc hq
  have hne : kruskalR d m c q ≠ rPlus d m := fun h ↦ by
    rcases (kruskalR_eq_rPlus_iff hc hq).1 h with h | h
    exacts [h1 h, h2.ne' h]
  -- `r^* = (r₊/(d-2)) log|uv|`
  have h3 : rStar d m c (kruskalR d m c q) = scale d m * (Real.log q.1 + Real.log q.2) := by
    have h4 := exp_rStar (d := d) (m := m) (c := c) hne
    have h5 : |kruskalR d m c q - rPlus d m| * Real.exp (bigW d m c (kruskalR d m c q) / scale d m) = |q.1 * q.2| := by
      rw [← abs_neg (q.1 * q.2), ← tildeF_kruskalR hc hq, tildeF, abs_mul, Real.abs_exp]
    rw [h5] at h4
    have h6 := congrArg Real.log h4
    rw [Real.log_exp, Real.log_abs, Real.log_mul h1 h2.ne', div_eq_iff hs.ne'] at h6
    rw [h6]; ring
  have hv : vStar d m c (kruskalInv d m c q) / (2 * scale d m) = Real.log q.2 := by
    rw [vStar, kruskalInv, h3, Real.log_div h2.ne' h1]; field_simp; ring
  have hu : uStar d m c (kruskalInv d m c q) / (2 * scale d m) = Real.log q.1 := by
    rw [uStar, kruskalInv, h3, Real.log_div h2.ne' h1]; field_simp; ring
  refine Prod.ext ?_ ?_
  · change kruskalU d m c _ = _
    rw [kruskalU, hu, Real.exp_log_eq_abs h1]
    change (if rPlus d m < kruskalR d m c q then (-1 : ℝ) else 1) * |q.1| = q.1
    rcases h1.lt_or_gt with h | h
    · rw [if_pos (hr.1.2 (mul_neg_of_neg_of_pos h h2)), abs_of_neg h]; ring
    · rw [if_neg (fun h' ↦ absurd (hr.1.1 h') (not_lt.2 (mul_pos h h2).le)), abs_of_pos h, one_mul]
  · change kruskalV d m c _ = _
    rw [kruskalV, hv, Real.exp_log h2]

/-- Where `v < 0`, `u ≠ 0`, the maps (TFunction) followed by `(t, r) ↦ (u, v)` give `(-u, -v)`. -/
theorem kruskalUV_kruskalInv_of_neg (hc : 0 ≤ c) (hq : q ∈ kruskalPlane d m c) (h1 : q.1 ≠ 0) (h2 : q.2 < 0) : kruskalUV d m c (kruskalInv d m c q) = -q := by
  rw [← kruskalInv_neg]
  exact kruskalUV_kruskalInv hc (by rw [mem_kruskalPlane] at hq ⊢; simpa using hq) (by simpa using h1) (by simpa using h2)

/-! ### Its derivative -/

theorem hasFDerivAt_kruskalUV (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) :
    HasFDerivAt (kruskalUV d m c) ((fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p)) p :=
  (hasFDerivAt_kruskalU hc hp hp').differentiableAt.hasFDerivAt.prodMk (hasFDerivAt_kruskalV hc hp hp').differentiableAt.hasFDerivAt

theorem contDiffOn_kruskalUV (hc : 0 ≤ c) {U : Set (ℝ × ℝ)} (hU : ∀ p ∈ U, 0 < p.2 ∧ p.2 ≠ rPlus d m) : ContDiffOn ℝ ∞ (kruskalUV d m c) U := by
  refine ContDiffOn.prodMk ?_ (((contDiffOn_vStar_uStar hc hU).1.div_const _).exp)
  refine ContDiffOn.mul (fun p hp ↦ ?_) (((contDiffOn_vStar_uStar hc hU).2.div_const _).exp)
  -- the sign is constant near `p`
  refine ContDiffAt.contDiffWithinAt ?_
  rcases (hU p hp).2.lt_or_gt with h | h
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with q hq using if_neg (not_lt.2 (le_of_lt hq))
  · refine (contDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with q hq using if_pos hq

/-- The map `(t, r) ↦ (u, v)` carries `-D dt² + D⁻¹ dr²` to the metric of `H`. -/
theorem kruskalForm_kruskalUV (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v w : ℝ × ℝ) :
    kruskalForm d m c (kruskalUV d m c p) ((fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p) v) ((fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p) w) =
      planeForm d m p v w := by
  rw [planeForm_kruskal hc hp hp', kruskalForm_apply, kruskalR_kruskalUV hc hp hp', kruskalCoef]
  rfl

/-- `du` and `dv` along `∂_t` and `∂_r`. -/
theorem fderiv_kruskalUV_apply (hc : 0 ≤ c) (hp : 0 < p.2) (hp' : p.2 ≠ rPlus d m) (v : ℝ × ℝ) :
    ((fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p) v : ℝ × ℝ) =
      (kruskalU d m c p / (2 * scale d m) * ((D d m p.2)⁻¹ * v.2 - v.1), kruskalV d m c p / (2 * scale d m) * (v.1 + (D d m p.2)⁻¹ * v.2)) := by
  rw [(hasFDerivAt_kruskalU hc hp hp').fderiv, (hasFDerivAt_kruskalV hc hp hp').fderiv]
  rfl

/-! ### Regions I and II -/

omit hd in
private theorem ext_ok (p : extPlane d m) : 0 < p.1.2 ∧ p.1.2 ≠ rPlus d m := ⟨ext_radius_pos p, ne_of_gt p.2⟩

omit hd hm in
private theorem int_ok (p : intPlane d m) : 0 < p.1.2 ∧ p.1.2 ≠ rPlus d m := ⟨p.2.1, p.2.2.ne⟩

/-- **The map `(t, r) ↦ (u, v)` of the exterior plane into `H`.** -/
def extKruskal (hc : 0 ≤ c) (p : extPlane d m) : kruskalPlane d m c := ⟨kruskalUV d m c p.1, kruskalUV_mem hc (ext_ok p).1 (ext_ok p).2⟩

/-- **The map `(t, r) ↦ (u, v)` of the interior plane into `H`.** -/
def intKruskal (hc : 0 ≤ c) (p : intPlane d m) : kruskalPlane d m c := ⟨kruskalUV d m c p.1, kruskalUV_mem hc (int_ok p).1 (int_ok p).2⟩

variable (hc : 0 ≤ c)

theorem contMDiff_extKruskal : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (extKruskal (d := d) (m := m) hc) :=
  contMDiff_opensMap (F := kruskalUV d m c) (fun _ ↦ rfl) (contDiffOn_kruskalUV hc fun p hp ↦ ext_ok ⟨p, hp⟩)

theorem contMDiff_intKruskal : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (intKruskal (d := d) (m := m) hc) :=
  contMDiff_opensMap (F := kruskalUV d m c) (fun _ ↦ rfl) (contDiffOn_kruskalUV hc fun p hp ↦ int_ok ⟨p, hp⟩)

private theorem one_le_inf : (1 : ℕ∞ω) ≤ ∞ := by simp

/-- **Region I is isometric to the plane of the exterior**: the map. -/
theorem extKruskal_isIsometricMap : (extPlaneMetric d m).IsIsometricMap (kruskalMetric hc) (extKruskal hc) :=
  isIsometricMap_opensMap (F := kruskalUV d m c) (F' := fun p ↦ (fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p)) (fun _ ↦ rfl) ((contDiffOn_kruskalUV hc fun p hp ↦ ext_ok ⟨p, hp⟩).of_le one_le_inf)
    (fun p ↦ hasFDerivAt_kruskalUV hc (ext_ok p).1 (ext_ok p).2) fun p v w ↦ kruskalForm_kruskalUV hc (ext_ok p).1 (ext_ok p).2 v w

/-- **Region II is isometric to the plane of the interior**: the map. -/
theorem intKruskal_isIsometricMap : (intPlaneMetric d m).IsIsometricMap (kruskalMetric hc) (intKruskal hc) :=
  isIsometricMap_opensMap (F := kruskalUV d m c) (F' := fun p ↦ (fderiv ℝ (kruskalU d m c) p).prod (fderiv ℝ (kruskalV d m c) p)) (fun _ ↦ rfl) ((contDiffOn_kruskalUV hc fun p hp ↦ int_ok ⟨p, hp⟩).of_le one_le_inf)
    (fun p ↦ hasFDerivAt_kruskalUV hc (int_ok p).1 (int_ok p).2) fun p v w ↦ kruskalForm_kruskalUV hc (int_ok p).1 (int_ok p).2 v w

/-- `∂_t` of the exterior is sent to a future vector (`u < 0 < v`). -/
theorem extKruskal_preserves : (extPlaneTime d m).PreservesTimeOrientation (kruskalTime hc) (extKruskal hc) := fun p ↦ by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc (extKruskal hc p).2)
  have hs := scale_pos (d := d) (m := m)
  change kruskalForm d m c (extKruskal hc p).1 ((1, 1) : ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (extKruskal hc) p ((1, 0) : ℝ × ℝ) : ℝ × ℝ) < 0
  rw [mfderiv_opensMap (F := kruskalUV d m c) (fun _ ↦ rfl) (extKruskal_isIsometricMap hc).contMDiff (hasFDerivAt_kruskalUV hc (ext_ok p).1 (ext_ok p).2),
    fderiv_kruskalUV_apply hc (ext_ok p).1 (ext_ok p).2, kruskalForm_apply]
  have hu : 0 < -kruskalU d m c p.1 := by rw [kruskalU_eq_of_lt c p.2, neg_neg]; exact Real.exp_pos _
  have h1 := mul_pos hq (add_pos (div_pos (kruskalV_pos (d := d) (m := m) c p.1) (mul_pos two_pos hs)) (div_pos hu (mul_pos two_pos hs)))
  dsimp only
  simp only [mul_zero, zero_sub, add_zero, one_mul, mul_one, mul_neg]
  rw [neg_div] at h1
  linarith

/-- `-∂_r` of the interior is sent to a future vector (`u, v > 0`). -/
theorem intKruskal_preserves : (intPlaneTime d m).PreservesTimeOrientation (kruskalTime hc) (intKruskal hc) := fun p ↦ by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc (intKruskal hc p).2)
  have hs := scale_pos (d := d) (m := m)
  change kruskalForm d m c (intKruskal hc p).1 ((1, 1) : ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (intKruskal hc) p ((0, -1) : ℝ × ℝ) : ℝ × ℝ) < 0
  rw [mfderiv_opensMap (F := kruskalUV d m c) (fun _ ↦ rfl) (intKruskal_isIsometricMap hc).contMDiff (hasFDerivAt_kruskalUV hc (int_ok p).1 (int_ok p).2),
    fderiv_kruskalUV_apply hc (int_ok p).1 (int_ok p).2, kruskalForm_apply]
  have hu : 0 < kruskalU d m c p.1 := by rw [kruskalU_eq_of_gt c p.2.2]; exact Real.exp_pos _
  have hD := neg_pos.2 (inv_lt_zero.2 (D_neg p.2.1 p.2.2))
  have h1 := mul_pos hq (mul_pos (add_pos (div_pos (kruskalV_pos (d := d) (m := m) c p.1) (mul_pos two_pos hs)) (div_pos hu (mul_pos two_pos hs))) hD)
  dsimp only
  simp only [sub_zero, zero_add, one_mul, mul_neg, mul_one]
  linarith

theorem extKruskal_injective : Function.Injective (extKruskal (d := d) (m := m) hc) := fun p q h ↦ Subtype.ext (by
  rw [← kruskalInv_kruskalUV hc (ext_ok p).1 (ext_ok p).2, ← kruskalInv_kruskalUV hc (ext_ok q).1 (ext_ok q).2]
  exact congrArg (fun x : kruskalPlane d m c ↦ kruskalInv d m c x.1) h)

theorem intKruskal_injective : Function.Injective (intKruskal (d := d) (m := m) hc) := fun p q h ↦ Subtype.ext (by
  rw [← kruskalInv_kruskalUV hc (int_ok p).1 (int_ok p).2, ← kruskalInv_kruskalUV hc (int_ok q).1 (int_ok q).2]
  exact congrArg (fun x : kruskalPlane d m c ↦ kruskalInv d m c x.1) h)

/-- (TFunction) maps region I to the plane of the exterior, and `(t, r) ↦ (u, v)` inverts it there. -/
theorem extKruskal_inv {x : kruskalPlane d m c} (hx : x ∈ regionI d m c) : ∃ h : kruskalInv d m c x.1 ∈ extPlane d m, extKruskal hc ⟨_, h⟩ = x :=
  ⟨(kruskalR_lt_iff hc x.2).1.2 (mul_neg_of_neg_of_pos hx.1 hx.2), Subtype.ext (kruskalUV_kruskalInv hc x.2 hx.1.ne hx.2)⟩

/-- The same for region II and the interior. -/
theorem intKruskal_inv {x : kruskalPlane d m c} (hx : x ∈ regionII d m c) : ∃ h : kruskalInv d m c x.1 ∈ intPlane d m, intKruskal hc ⟨_, h⟩ = x :=
  ⟨⟨kruskalR_pos hc x.2, (kruskalR_lt_iff hc x.2).2.2 (mul_pos hx.1 hx.2)⟩, Subtype.ext (kruskalUV_kruskalInv hc x.2 hx.1.ne' hx.2)⟩

/-- **The image is region I.** -/
theorem range_extKruskal : range (extKruskal (d := d) (m := m) hc) = regionI d m c := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨by change kruskalU d m c p.1 < 0; rw [kruskalU_eq_of_lt c p.2]; exact neg_lt_zero.2 (Real.exp_pos _), kruskalV_pos c p.1⟩
  · obtain ⟨h, h'⟩ := extKruskal_inv hc hx
    exact ⟨_, h'⟩

/-- **The image is region II.** -/
theorem range_intKruskal : range (intKruskal (d := d) (m := m) hc) = regionII d m c := by
  refine Subset.antisymm ?_ fun x hx ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨by change 0 < kruskalU d m c p.1; rw [kruskalU_eq_of_gt c p.2.2]; exact Real.exp_pos _, kruskalV_pos c p.1⟩
  · obtain ⟨h, h'⟩ := intKruskal_inv hc hx
    exact ⟨_, h'⟩

/-! ### `(u, v) ↦ (-u, -v)` and `(u, v) ↦ (v, u)` -/

variable (d m c)

/-- `(u, v) ↦ (-u, -v)`. -/
def kruskalNeg : kruskalPlane d m c ≃ₜ kruskalPlane d m c where
  toFun x := ⟨-x.1, by have := x.2; rw [mem_kruskalPlane] at this ⊢; simpa using this⟩
  invFun x := ⟨-x.1, by have := x.2; rw [mem_kruskalPlane] at this ⊢; simpa using this⟩
  left_inv x := Subtype.ext (neg_neg x.1)
  right_inv x := Subtype.ext (neg_neg x.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `(u, v) ↦ (v, u)`. -/
def kruskalSwap : kruskalPlane d m c ≃ₜ kruskalPlane d m c where
  toFun x := ⟨x.1.swap, by have := x.2; rw [mem_kruskalPlane, mul_comm] at this; exact this⟩
  invFun x := ⟨x.1.swap, by have := x.2; rw [mem_kruskalPlane, mul_comm] at this; exact this⟩
  left_inv x := Subtype.ext (Prod.swap_swap x.1)
  right_inv x := Subtype.ext (Prod.swap_swap x.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable {d m c}

omit hd hm in
theorem kruskalR_neg (q : ℝ × ℝ) : kruskalR d m c (-q) = kruskalR d m c q := by simp [kruskalR]

omit hd hm in
theorem kruskalR_swap (q : ℝ × ℝ) : kruskalR d m c q.swap = kruskalR d m c q := by simp [kruskalR, mul_comm]

omit hd hm in
theorem contMDiff_kruskalNeg (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (kruskalNeg d m c) :=
  contMDiff_opensMap (F := fun p ↦ -p) (fun _ ↦ rfl) contDiff_neg.contDiffOn

omit hd hm in
theorem contMDiff_kruskalSwap (n : ℕ∞ω) : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) n (kruskalSwap d m c) :=
  contMDiff_opensMap (F := Prod.swap) (fun _ ↦ rfl) (contDiff_snd.prodMk contDiff_fst).contDiffOn

private theorem hasFDerivAt_swap (p : ℝ × ℝ) :
    HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ) ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := hasFDerivAt_snd.prodMk hasFDerivAt_fst

/-- **`(u, v) ↦ (-u, -v)` is an isometry of `H`.** -/
theorem kruskalNeg_isIsometricMap : (kruskalMetric hc).IsIsometricMap (kruskalMetric hc) (kruskalNeg d m c) :=
  isIsometricMap_opensMap (F := fun p ↦ -p) (F' := fun _ ↦ -ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fun _ ↦ rfl) contDiff_neg.contDiffOn (fun _ ↦ (hasFDerivAt_id _).neg) fun p v w ↦ by
    rw [kruskalMetric_form, kruskalMetric_form]
    change -kruskalCoef d m c (kruskalR d m c (-p.1)) * (-v.1 * -w.2 + -v.2 * -w.1) = _
    rw [kruskalR_neg]; ring

/-- **`(u, v) ↦ (v, u)` is an isometry of `H`.** -/
theorem kruskalSwap_isIsometricMap : (kruskalMetric hc).IsIsometricMap (kruskalMetric hc) (kruskalSwap d m c) :=
  isIsometricMap_opensMap (F := Prod.swap) (F' := fun _ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) (fun _ ↦ rfl) (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun p ↦ hasFDerivAt_swap p.1) fun p v w ↦ by
    rw [kruskalMetric_form, kruskalMetric_form]
    change -kruskalCoef d m c (kruskalR d m c p.1.swap) * (v.2 * w.1 + v.1 * w.2) = _
    rw [kruskalR_swap]; ring

/-- **`(u, v) ↦ (-u, -v)` reverses the time orientation.** -/
theorem kruskalNeg_reverses : (kruskalTime hc).PreservesTimeOrientation (kruskalTime hc).reverse (kruskalNeg d m c) := fun p ↦ by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc (kruskalNeg d m c p).2)
  change kruskalForm d m c (kruskalNeg d m c p).1 (-((1, 1) : ℝ × ℝ)) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (kruskalNeg d m c) p ((1, 1) : ℝ × ℝ) : ℝ × ℝ) < 0
  rw [mfderiv_opensMap (F := fun p ↦ -p) (fun _ ↦ rfl) (contMDiff_kruskalNeg 1) (hasFDerivAt_id _).neg, kruskalForm_apply]
  change -kruskalCoef d m c _ * (-1 * -1 + -1 * -1) < 0
  linarith

/-- **`(u, v) ↦ (v, u)` preserves the time orientation.** -/
theorem kruskalSwap_preserves : (kruskalTime hc).PreservesTimeOrientation (kruskalTime hc) (kruskalSwap d m c) := fun p ↦ by
  have hq := kruskalCoef_pos (d := d) (m := m) hc (kruskalR_pos hc (kruskalSwap d m c p).2)
  change kruskalForm d m c (kruskalSwap d m c p).1 ((1, 1) : ℝ × ℝ) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (kruskalSwap d m c) p ((1, 1) : ℝ × ℝ) : ℝ × ℝ) < 0
  rw [mfderiv_opensMap (F := Prod.swap) (fun _ ↦ rfl) (contMDiff_kruskalSwap 1) (hasFDerivAt_swap p.1), kruskalForm_apply]
  change -kruskalCoef d m c _ * (1 * 1 + 1 * 1) < 0
  linarith

omit hd hm in
/-- What the two maps do to the regions. -/
theorem region_images (x : kruskalPlane d m c) :
    (kruskalNeg d m c x ∈ regionIV d m c ↔ x ∈ regionI d m c) ∧ (kruskalNeg d m c x ∈ regionIII d m c ↔ x ∈ regionII d m c) ∧
      (kruskalSwap d m c x ∈ regionIV d m c ↔ x ∈ regionI d m c) ∧ (kruskalSwap d m c x ∈ regionII d m c ↔ x ∈ regionII d m c) ∧
        (kruskalSwap d m c x ∈ regionIII d m c ↔ x ∈ regionIII d m c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 < -x.1.1 ∧ -x.1.2 < 0 ↔ x.1.1 < 0 ∧ 0 < x.1.2; rw [neg_pos, neg_lt_zero]
  · change -x.1.1 < 0 ∧ -x.1.2 < 0 ↔ 0 < x.1.1 ∧ 0 < x.1.2; rw [neg_lt_zero, neg_lt_zero]
  · exact and_comm
  · exact and_comm
  · exact and_comm

/-! ### Regions III and IV -/

/-- **The printed coordinates of region IV**, `(t_{IV}, r)`, `t_{IV} = (r₊/(d-2)) log(-v/u)` (`:712–718`), are the inverse there of `(t, r) ↦ (-u, -v)`. -/
theorem kruskalNeg_extKruskal_inv {x : kruskalPlane d m c} (hx : x ∈ regionIV d m c) :
    ∃ h : kruskalInv d m c x.1 ∈ extPlane d m, kruskalNeg d m c (extKruskal hc ⟨_, h⟩) = x := by
  refine ⟨(kruskalR_lt_iff hc x.2).1.2 (mul_neg_of_pos_of_neg hx.1 hx.2), Subtype.ext ?_⟩
  change -kruskalUV d m c (kruskalInv d m c x.1) = x.1
  rw [kruskalUV_kruskalInv_of_neg hc x.2 hx.1.ne' hx.2, neg_neg]

/-- **The printed coordinates of region III**, `(t_{III}, r)`, are the inverse there of `(t, r) ↦ (-u, -v)`. -/
theorem kruskalNeg_intKruskal_inv {x : kruskalPlane d m c} (hx : x ∈ regionIII d m c) :
    ∃ h : kruskalInv d m c x.1 ∈ intPlane d m, kruskalNeg d m c (intKruskal hc ⟨_, h⟩) = x := by
  refine ⟨⟨kruskalR_pos hc x.2, (kruskalR_lt_iff hc x.2).2.2 (mul_pos_of_neg_of_neg hx.1 hx.2)⟩, Subtype.ext ?_⟩
  change -kruskalUV d m c (kruskalInv d m c x.1) = x.1
  rw [kruskalUV_kruskalInv_of_neg hc x.2 hx.1.ne hx.2, neg_neg]

/-- **The printed identification of IV with the exterior reverses the time orientation** (`:721` says that it preserves it): `t_{IV}` decreases to the future. -/
theorem negExtKruskal_reverses : (extPlaneTime d m).PreservesTimeOrientation (kruskalTime hc).reverse (kruskalNeg d m c ∘ extKruskal hc) :=
  (kruskalNeg_reverses hc).comp (extKruskal_preserves hc) (kruskalNeg_isIsometricMap hc) (extKruskal_isIsometricMap hc)

/-- **The printed identification of III with the interior reverses the time orientation**: `r` increases to the future in III. -/
theorem negIntKruskal_reverses : (intPlaneTime d m).PreservesTimeOrientation (kruskalTime hc).reverse (kruskalNeg d m c ∘ intKruskal hc) :=
  (kruskalNeg_reverses hc).comp (intKruskal_preserves hc) (kruskalNeg_isIsometricMap hc) (intKruskal_isIsometricMap hc)

/-- **With `(u, v) ↦ (v, u)` in place of `(u, v) ↦ (-u, -v)`, region IV is identified with the exterior and the time orientation is preserved**; `t` is then `-t_{IV}`. -/
theorem swapExtKruskal_preserves : (extPlaneTime d m).PreservesTimeOrientation (kruskalTime hc) (kruskalSwap d m c ∘ extKruskal hc) :=
  (kruskalSwap_preserves hc).comp (extKruskal_preserves hc) (kruskalSwap_isIsometricMap hc) (extKruskal_isIsometricMap hc)

theorem range_swapExtKruskal : range (kruskalSwap d m c ∘ extKruskal hc) = regionIV d m c := by
  rw [range_comp, range_extKruskal]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (region_images y).2.2.1.2 hy
  · intro hx; exact ⟨kruskalSwap d m c x, (region_images _).2.2.1.1 (by exact hx), (kruskalSwap d m c).left_inv x⟩

theorem range_negExtKruskal : range (kruskalNeg d m c ∘ extKruskal hc) = regionIV d m c := by
  rw [range_comp, range_extKruskal]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (region_images y).1.2 hy
  · intro hx
    refine ⟨kruskalNeg d m c x, (region_images _).1.1 ?_, (kruskalNeg d m c).left_inv x⟩
    rw [show kruskalNeg d m c (kruskalNeg d m c x) = x from (kruskalNeg d m c).left_inv x]; exact hx

theorem range_negIntKruskal : range (kruskalNeg d m c ∘ intKruskal hc) = regionIII d m c := by
  rw [range_comp, range_intKruskal]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (region_images y).2.1.2 hy
  · intro hx
    refine ⟨kruskalNeg d m c x, (region_images _).2.1.1 ?_, (kruskalNeg d m c).left_inv x⟩
    rw [show kruskalNeg d m c (kruskalNeg d m c x) = x from (kruskalNeg d m c).left_inv x]; exact hx

/-! ### The radius along the relation -/

include hc in
/-- `r` is smaller where `uv` is larger. -/
theorem kruskalR_lt_kruskalR_iff (hp : p ∈ kruskalPlane d m c) (hq : q ∈ kruskalPlane d m c) : kruskalR d m c p < kruskalR d m c q ↔ q.1 * q.2 < p.1 * p.2 := by
  rw [← (strictMonoOn_tildeF (d := d) (m := m) hc).lt_iff_lt (kruskalR_pos hc hp).le (kruskalR_pos hc hq).le, tildeF_kruskalR hc hp, tildeF_kruskalR hc hq, neg_lt_neg_iff]

variable {U : Opens (kruskalPlane d m c)} {x y : kruskalPlane d m c}

/-- **In region III, `r` increases along `≪`.** -/
theorem kruskalR_lt_of_lt_regionIII (hy : y ∈ regionIII d m c) (hxy : (kruskalTime hc).causality.lt U x y) : kruskalR d m c x.1 < kruskalR d m c y.1 := by
  obtain ⟨h1, h2⟩ := kruskal_lt_of_lt hc hxy
  have h3 := hy.1
  have h4 := hy.2
  rw [kruskalR_lt_kruskalR_iff hc x.2 y.2]
  nlinarith

/-- In region II, `r` decreases along `≪`. -/
theorem kruskalR_lt_of_lt_regionII (hx : x ∈ regionII d m c) (hxy : (kruskalTime hc).causality.lt U x y) : kruskalR d m c y.1 < kruskalR d m c x.1 := by
  obtain ⟨h1, h2⟩ := kruskal_lt_of_lt hc hxy
  have h3 := hx.1
  have h4 := hx.2
  rw [kruskalR_lt_kruskalR_iff hc y.2 x.2]
  nlinarith

end Schwarzschild

end Lorentz
