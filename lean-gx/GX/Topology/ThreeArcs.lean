import Mathlib

/-!
# Three disjoint arcs of the disc from one point end on the circle in the cyclic order of their directions

Target `T-bbs-planar-three-arcs` (`roadmap/roadmap.toml`, kind `research`), step 3, « Planar lemma », of `removal_plan` in
`campaign/T-bbs-s7-pp-surface/AUDIT-2.json`: a part of the clause `cyclicOrder` of `GX.HyperbolicHolonomyInput`
(`GX.BBS.SurfacePair`). Pure plane topology, no surface. No ledger label is marked. 0 `sorry`, standard axioms only.

> Planar lemma: the η_i are then in the cyclic order of the d_i. (the plan)

## Main declarations

* **The cyclic order**: `IsCCW a b c`, two of the determinants `det(a, b)`, `det(b, c)`, `det(c, a)` are positive. It is the
  order of the arguments (`isCCW_iff_args`), the strict circular order `sbtw` of `Real.Angle` (`isCCW_iff_sbtw`), for three
  points of the circle the sign of the triangle (`isCCW_iff_triangle`), and for points of `ℝP¹` seen on the circle by the map
  of Cayley the sign of `GX.cyclicDet` (`cyclicDet_pos_iff`).
* `IsDiscArc c p d η`: a continuous `c : [0, 1] → closed disc` from `p`, with the right derivative `d ≠ 0`, to `η`, `|η| = 1`.
  `DisjointOff c c'`: `c s = c' t` only for `s = t = 0`.
* **`isCCW_iff_ends`**: three arcs from one `p`, two by two disjoint off `p`, with `dᵢ` two by two not on one ray:
  `IsCCW d₁ d₂ d₃ ↔ IsCCW η₁ η₂ η₃`. `IsCCW.ends`: one half, where the condition on the rays is contained in `IsCCW`.
* **`isCCW_iff_of_radii`**, the form for the map `φ` between two developed images: `φ` is continuous and injective on a set
  that contains the radii of `e₁, e₂, e₃`, differentiable at the centre with positive determinant, and tends to `ηᵢ` along the
  radius of `eᵢ`; `IsCCW e₁ e₂ e₃ ↔ IsCCW η₁ η₂ η₃`. **`cyclicDet_pos_iff_of_radii`**: the same with `cyclicDet`.
* `spirals`, `twist_spec`: instances. **`exists_reversed`**: without the disjointness of one pair it is false.

## The proof

`uᵢ(t) = (cᵢ(t) - p) / t`, `uᵢ(0) = dᵢ`, is continuous without zero: it has a logarithm `Lᵢ`. For two arcs,
`w(r, x) = (cⱼ(r b) - cᵢ(r a)) / r`, `(a, b)` on the two sides `a = 1`, `b = 1` of the square, extends to `r = 0` by
`b dⱼ - a dᵢ` and has no zero, so it has a logarithm `W` on `ℝ²`. Its ends in `x` are `-uᵢ(r)` and `uⱼ(r)`: so
`Im Lⱼ(r) - Im Lᵢ(r) - π` is the turn of `W(r, ·)` up to a whole number of turns, the same for all `r` (`pair_turn`). For
`r = 0` the path is in one half-plane. For `r = 1` it is in that of the tangent at `ηᵢ`, then in that of the tangent at `ηⱼ`,
which gives the turn in terms of `arg (1 - ηᵢ / ηⱼ)`, in `]-π/2, π/2[`: the arguments of `ηⱼ` and `ηᵢ` got along the arcs differ
by a number of `]0, 2π[` as those of `dⱼ` and `dᵢ` do.

## Hypothesis checklist

| plan | here |
|---|---|
| `p` in the open disc | ⚠ weakened: not asked, the closed disc is enough |
| arcs in the open disc but for their ends | ⚠ weakened: in the closed disc, they may touch the circle before |
| disjoint off `p` | ✓ carried; needed (`exists_reversed`); `ηᵢ ≠ ηⱼ`, and `cᵢ(t) ≠ p` for `t > 0`, follow from it |
| derivatives `dᵢ ≠ 0` at `p` | ✓ carried, on the right |
| `dᵢ` two by two not positively proportional | ✓ carried, `¬ SameRay ℝ dᵢ dⱼ`; opposite directions are allowed |
| each arc injective | ⚠ weakened: not asked, not used |

In `isCCW_iff_of_radii` two of the `eᵢ` may be equal; `ηᵢ = ηⱼ → eᵢ = eⱼ` has to be given, as an injective `φ` with values in
the open disc may have one limit along two radii.

## SCOPE (disclosed)

Nothing on surfaces: that the map between the developed images has the limits `ηᵢ` along the radii is for the consumer
(`T-bbs-s7-pp-cyclic`), as is moving the inner point to the centre of the disc. The products of determinants in
`cyclicDet_pos_iff` and `cyclicDet_pos_iff_of_radii` are `GX.cyclicDet` written out, equal to it by definition, so that this file
imports mathlib only. `circlePt` is the formula of `GX.cay` (`GX.Hyperbolic.Plane`), the map of Cayley of `ℍ`, on the boundary.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology ComplexConjugate

namespace GX

namespace ThreeArcs

/-! ## 1. The cyclic order of three directions -/

/-- `det(a, b)`, for two vectors of the oriented plane `ℂ`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

/-- **`a`, `b`, `c` are in the direct (counterclockwise) cyclic order**, as directions: two of the three determinants
`det(a, b)`, `det(b, c)`, `det(c, a)` are positive. That is, `a`, `b`, `c` have arguments `α < β < γ < α + 2π`
(`isCCW_iff_args`), or: their arguments are in the strict circular order of `Real.Angle` (`isCCW_iff_sbtw`). -/
def IsCCW (a b c : ℂ) : Prop :=
  (0 < cross a b ∧ 0 < cross b c) ∨ (0 < cross b c ∧ 0 < cross c a) ∨ (0 < cross c a ∧ 0 < cross a b)

theorem cross_swap (a b : ℂ) : cross b a = -cross a b := by simp only [cross]; ring

theorem IsCCW.rotate {a b c : ℂ} (h : IsCCW a b c) : IsCCW b c a := by
  rcases h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem IsCCW.asymm {a b c : ℂ} (h : IsCCW a b c) : ¬ IsCCW a c b := by
  unfold IsCCW at *
  rw [cross_swap a c, cross_swap b c, cross_swap a b] at *
  rintro (h' | h' | h') <;> rcases h with h | h | h <;> linarith [h.1, h.2, h'.1, h'.2]

theorem cross_smul_left (r : ℝ) (a b : ℂ) : cross (r • a) b = r * cross a b := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem cross_smul_right (r : ℝ) (a b : ℂ) : cross a (r • b) = r * cross a b := by
  simp only [cross, Complex.smul_re, Complex.smul_im, smul_eq_mul]; ring

theorem IsCCW.ne_zero {a b c : ℂ} (h : IsCCW a b c) : a ≠ 0 := by
  rintro rfl
  rcases h with h | h | h <;> simp [cross] at h

theorem IsCCW.ray_ne {a b c : ℂ} (h : IsCCW a b c) : ¬ SameRay ℝ a b := by
  intro hr
  have e := sameRay_iff_norm_smul_eq.1 hr
  have ha := norm_pos_iff.2 h.ne_zero
  have hb := norm_pos_iff.2 h.rotate.ne_zero
  have e1 : ‖a‖ * cross a b = 0 := by
    rw [← cross_smul_right, e, cross_smul_right]; simp [cross, mul_comm]
  have e2 : ‖a‖ * cross b c = -(‖b‖ * cross c a) := by
    rw [← cross_smul_left, e, cross_smul_left, cross_swap c a]; ring
  have e3 : cross a b = 0 := by simpa [ha.ne'] using e1
  rcases h with h | h | h
  · linarith [h.1]
  · nlinarith [mul_pos ha h.1, mul_pos hb h.2]
  · linarith [h.2]

/-- The unit vector of argument `θ`. -/
def dir (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem dir_re (θ : ℝ) : (dir θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
theorem dir_im (θ : ℝ) : (dir θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem cross_dir (α β : ℝ) : cross (dir α) (dir β) = Real.sin (β - α) := by
  simp only [cross, dir_re, dir_im, Real.sin_sub]; ring

theorem isCCW_of_args {a b c : ℂ} {r s t α β γ : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (h1 : α < β) (h2 : β < γ)
    (h3 : γ < α + 2 * Real.pi) (ha : a = r • dir α) (hb : b = s • dir β) (hc : c = t • dir γ) : IsCCW a b c := by
  have e1 : cross a b = r * s * Real.sin (β - α) := by
    rw [ha, hb, cross_smul_left, cross_smul_right, cross_dir]; ring
  have e2 : cross b c = s * t * Real.sin (γ - β) := by
    rw [hb, hc, cross_smul_left, cross_smul_right, cross_dir]; ring
  have e3 : cross c a = t * r * Real.sin (α + 2 * Real.pi - γ) := by
    rw [hc, ha, cross_smul_left, cross_smul_right, cross_dir, add_sub_right_comm, Real.sin_add_two_pi]; ring
  have p1 : β - α < Real.pi → 0 < cross a b := fun h => by
    rw [e1]; exact mul_pos (mul_pos hr hs) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h)
  have p2 : γ - β < Real.pi → 0 < cross b c := fun h => by
    rw [e2]; exact mul_pos (mul_pos hs ht) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h)
  have p3 : α + 2 * Real.pi - γ < Real.pi → 0 < cross c a := fun h => by
    rw [e3]; exact mul_pos (mul_pos ht hr) (Real.sin_pos_of_pos_of_lt_pi (by linarith) h)
  rcases lt_or_ge (β - α) Real.pi with q1 | q1
  · rcases lt_or_ge (γ - β) Real.pi with q2 | q2
    · exact Or.inl ⟨p1 q1, p2 q2⟩
    · exact Or.inr (Or.inr ⟨p3 (by linarith), p1 q1⟩)
  · exact Or.inr (Or.inl ⟨p2 (by linarith), p3 (by linarith)⟩)

theorem eq_norm_smul_dir_arg (b : ℂ) : b = ‖b‖ • dir b.arg := by
  rw [dir, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

theorem sameRay_of_dir {a b : ℂ} {α : ℝ} (ha : a = ‖a‖ • dir α) (hb : b = ‖b‖ • dir α) : SameRay ℝ a b := by
  rw [ha, hb]
  exact ((SameRay.refl (dir α)).nonneg_smul_left (norm_nonneg a)).nonneg_smul_right (norm_nonneg b)

/-- An argument of `b` in the turn after the argument `α` of `a`. -/
theorem exists_arg_above {a b : ℂ} {α : ℝ} (ha : a = ‖a‖ • dir α) (h : ¬ SameRay ℝ a b) :
    ∃ β, α < β ∧ β < α + 2 * Real.pi ∧ b = ‖b‖ • dir β := by
  have hm := toIcoMod_mem_Ico Real.two_pi_pos α b.arg
  have hb : b = ‖b‖ • dir (toIcoMod Real.two_pi_pos α b.arg) := by
    conv_lhs => rw [eq_norm_smul_dir_arg b]
    congr 1
    rw [dir, dir, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨toIcoDiv Real.two_pi_pos α b.arg, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos α b.arg
    conv_lhs => rw [← this]
    push_cast [zsmul_eq_mul]; ring
  refine ⟨_, lt_of_le_of_ne hm.1 fun e => h ?_, hm.2, hb⟩
  rw [← e] at hb
  exact sameRay_of_dir ha hb

/-- Three directions two by two different are in one of the two cyclic orders. -/
theorem isCCW_or {a b c : ℂ} (hab : ¬ SameRay ℝ a b) (hbc : ¬ SameRay ℝ b c) (hca : ¬ SameRay ℝ c a) :
    ((∃ α β γ, α < β ∧ β < γ ∧ γ < α + 2 * Real.pi ∧ a = ‖a‖ • dir α ∧ b = ‖b‖ • dir β ∧ c = ‖c‖ • dir γ) ∧
      IsCCW a b c) ∨ IsCCW a c b := by
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h => hab (h ▸ SameRay.zero_left b)
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 fun h => hbc (h ▸ SameRay.zero_left c)
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 fun h => hca (h ▸ SameRay.zero_left a)
  obtain ⟨β, b1, b2, b3⟩ := exists_arg_above (eq_norm_smul_dir_arg a) hab
  obtain ⟨γ, c1, c2, c3⟩ := exists_arg_above (eq_norm_smul_dir_arg a) (fun h => hca h.symm)
  rcases lt_trichotomy β γ with h | rfl | h
  · exact Or.inl ⟨⟨_, β, γ, b1, h, c2, eq_norm_smul_dir_arg a, b3, c3⟩,
      isCCW_of_args ha0 hb0 hc0 b1 h c2 (eq_norm_smul_dir_arg a) b3 c3⟩
  · exact absurd (sameRay_of_dir b3 c3) hbc
  · exact Or.inr (isCCW_of_args ha0 hc0 hb0 c1 h b2 (eq_norm_smul_dir_arg a) c3 b3)

/-- **The cyclic order by arguments**: `a`, `b`, `c` are not `0` and have arguments `α < β < γ < α + 2π`. -/
theorem isCCW_iff_args {a b c : ℂ} : IsCCW a b c ↔ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ ∃ α β γ, α < β ∧ β < γ ∧
    γ < α + 2 * Real.pi ∧ a = ‖a‖ • dir α ∧ b = ‖b‖ • dir β ∧ c = ‖c‖ • dir γ := by
  constructor
  · intro h
    rcases isCCW_or h.ray_ne h.rotate.ray_ne h.rotate.rotate.ray_ne with h' | h'
    · exact ⟨h.ne_zero, h.rotate.ne_zero, h.rotate.rotate.ne_zero, h'.1⟩
    · exact absurd h' h.asymm
  · rintro ⟨ha, hb, hc, α, β, γ, h1, h2, h3, a1, b1, c1⟩
    exact isCCW_of_args (norm_pos_iff.2 ha) (norm_pos_iff.2 hb) (norm_pos_iff.2 hc) h1 h2 h3 a1 b1 c1

theorem coe_arg_eq {b : ℂ} (hb : b ≠ 0) {β : ℝ} (h : b = ‖b‖ • dir β) : (b.arg : Real.Angle) = β := by
  have h' : b.arg = toIocMod Real.two_pi_pos (-Real.pi) β := by
    conv_lhs => rw [h, dir, Complex.real_smul, Complex.arg_real_mul _ (norm_pos_iff.2 hb), Complex.arg_exp_mul_I]
  rw [h', Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) β
  refine ⟨-toIocDiv Real.two_pi_pos (-Real.pi) β, ?_⟩
  rw [zsmul_eq_mul] at this
  push_cast
  linarith

theorem IsCCW.sbtw {a b c : ℂ} (h : IsCCW a b c) : sbtw (a.arg : Real.Angle) b.arg c.arg := by
  obtain ⟨ha, hb, hc, α, β, γ, h1, h2, h3, a1, b1, c1⟩ := isCCW_iff_args.1 h
  rw [coe_arg_eq ha a1, coe_arg_eq hb b1, coe_arg_eq hc c1, sbtw_iff_not_btw]
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  intro hb'
  have hb'' := (QuotientAddGroup.btw_coe_iff (p := 2 * Real.pi)).1 hb'
  rw [show toIcoMod Real.two_pi_pos γ β = β + 2 * Real.pi from
      (toIcoMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by simp⟩,
    show toIocMod Real.two_pi_pos γ α = α + 2 * Real.pi from
      (toIocMod_eq_iff _).2 ⟨⟨by linarith, by linarith⟩, -1, by simp⟩] at hb''
  linarith

/-- **`IsCCW` is the strict circular order of mathlib on the arguments.** -/
theorem isCCW_iff_sbtw {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsCCW a b c ↔ sbtw (a.arg : Real.Angle) b.arg c.arg := by
  refine ⟨IsCCW.sbtw, fun h => ?_⟩
  have key : ∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 → SameRay ℝ x y → x.arg = y.arg := fun hx hy h' =>
    (Complex.sameRay_iff.1 h').resolve_left hx |>.resolve_left hy
  by_cases hab : SameRay ℝ a b
  · rw [key ha hb hab] at h; exact absurd h (by simp [sbtw_iff_not_btw, btw_rfl_right])
  by_cases hbc : SameRay ℝ b c
  · rw [key hb hc hbc] at h; exact absurd h (by simp [sbtw_iff_not_btw, btw_rfl_left])
  by_cases hca : SameRay ℝ c a
  · rw [key hc ha hca] at h; exact absurd h (by simp [sbtw_iff_not_btw, btw_rfl_left_right])
  rcases isCCW_or hab hbc hca with h' | h'
  · exact h'.2
  · exact absurd h'.sbtw.btw.cyclic_left (sbtw_iff_not_btw.1 h)

theorem sameRay_unit {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : SameRay ℝ a b ↔ a = b :=
  ⟨fun h => h.eq_of_norm_eq (ha.trans hb.symm), fun h => h ▸ SameRay.rfl⟩

/-- **Three points of the unit circle**: they are in the direct cyclic order iff the triangle `a b c` is direct. -/
theorem isCCW_iff_triangle {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    IsCCW a b c ↔ 0 < cross (b - a) (c - a) := by
  have e : ∀ a b c : ℂ, cross (b - a) (c - a) = cross a b + cross b c + cross c a := fun a b c => by
    simp only [cross, Complex.sub_re, Complex.sub_im]; ring
  have key : ∀ {a b c : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → IsCCW a b c → 0 < cross (b - a) (c - a) := by
    intro a b c ha hb hc h
    obtain ⟨-, -, -, α, β, γ, h1, h2, h3, a1, b1, c1⟩ := isCCW_iff_args.1 h
    rw [ha, one_smul] at a1
    rw [hb, one_smul] at b1
    rw [hc, one_smul] at c1
    have s1 : 0 < Real.sin ((β - α) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : 0 < Real.sin ((γ - β) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin ((γ - α) / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have f : cross (b - a) (c - a) =
        4 * (Real.sin ((β - α) / 2) * Real.sin ((γ - β) / 2) * Real.sin ((γ - α) / 2)) := by
      rw [e, a1, b1, c1, cross_dir, cross_dir, cross_dir]
      obtain ⟨x, hx⟩ : ∃ x, x = (β - α) / 2 := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = (γ - β) / 2 := ⟨_, rfl⟩
      rw [show β - α = 2 * x by linarith, show γ - β = 2 * y by linarith, show α - γ = -(2 * (x + y)) by linarith,
        show 2 * x / 2 = x by ring, show 2 * y / 2 = y by ring, show (γ - α) / 2 = x + y by linarith, Real.sin_neg,
        Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
      have p := Real.sin_sq_add_cos_sq x
      have q := Real.sin_sq_add_cos_sq y
      linear_combination (-2 * Real.sin y * Real.cos y) * p + (-2 * Real.sin x * Real.cos x) * q
    rw [f]; positivity
  refine ⟨key ha hb hc, fun h => ?_⟩
  have z : ∀ x : ℂ, cross x x = 0 := fun x => by simp only [cross]; ring
  by_cases hab : a = b
  · rw [hab, sub_self] at h; simp [cross] at h
  by_cases hbc : b = c
  · rw [hbc, z] at h; exact absurd h (lt_irrefl _)
  by_cases hca : c = a
  · rw [hca, sub_self] at h; simp [cross] at h
  rcases isCCW_or (mt (sameRay_unit ha hb).1 hab) (mt (sameRay_unit hb hc).1 hbc) (mt (sameRay_unit hc ha).1 hca)
    with h' | h'
  · exact h'.2
  · have := key ha hc hb h'
    rw [cross_swap] at this
    linarith

/-! ## 2. Logarithms along paths -/

theorem exists_log {X : Type*} [TopologicalSpace X] [LocPathConnectedSpace X] [SimplyConnectedSpace X] {g : X → ℂ}
    (hg : Continuous g) (h0 : ∀ x, g x ≠ 0) {x₀ : X} {z₀ : ℂ} (hz : Complex.exp z₀ = g x₀) :
    ∃ f : X → ℂ, Continuous f ∧ (∀ x, Complex.exp (f x) = g x) ∧ f x₀ = z₀ := by
  obtain ⟨f, ⟨h1, h2⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts ⟨g, hg⟩ hz (fun x => h0 x)
  exact ⟨f, f.continuous, fun x => congrFun h2 x, h1⟩

/-- A continuous function on an interval with values in `2πℤ` is constant. -/
theorem const_of_int {F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (h : ∀ x ∈ Icc a b, ∃ n : ℤ, F x = n * (2 * Real.pi)) : F a = F b := by
  have h1 : ContinuousOn (fun x => F x / (2 * Real.pi)) (Icc a b) := hF.div_const _
  have h2 : MapsTo (fun x => F x / (2 * Real.pi)) (Icc a b) (range ((↑) : ℤ → ℝ)) := fun x hx => by
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by simp only [hn]; field_simp⟩
  have h3 := isPreconnected_Icc.constant_of_mapsTo (_root_.IsInducing.isDiscrete_range Int.isClosedEmbedding_coe_real.isInducing) h1 h2
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  simpa [div_left_inj' this] using h3

theorem exp_im {z w : ℂ} (h : Complex.exp z = w) : Complex.exp (z.im * Complex.I) = Complex.exp (w.arg * Complex.I) := by
  have hw : w ≠ 0 := h ▸ Complex.exp_ne_zero z
  have h1 : (‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I) = w := Complex.norm_mul_exp_arg_mul_I w
  have h2 : (‖w‖ : ℂ) * Complex.exp (z.im * Complex.I) = w := by
    rw [← h, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    exact Complex.re_add_im z
  exact mul_left_cancel₀ (by simpa using hw) (h2.trans h1.symm)

/-- **The turn of a path in a half-plane** `{w | Re (w m) > 0}` is the difference of the arguments. -/
theorem turn_eq {L : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hL : Continuous L) (m : ℂ)
    (h : ∀ x ∈ Icc a b, 0 < (Complex.exp (L x) * m).re) :
    (L b).im - (L a).im = (Complex.exp (L b) * m).arg - (Complex.exp (L a) * m).arg := by
  have hc : ContinuousOn (fun x => (L x).im + m.arg - (Complex.exp (L x) * m).arg) (Icc a b) := by
    refine ((Complex.continuous_im.comp hL).add continuous_const).continuousOn.sub fun x hx => ?_
    have k : Continuous fun x => Complex.exp (L x) * m := (Complex.continuous_exp.comp hL).mul continuous_const
    exact ContinuousAt.comp_continuousWithinAt (f := fun x => Complex.exp (L x) * m)
      (Complex.continuousAt_arg (Or.inl (h x hx))) k.continuousWithinAt
  have := const_of_int hab hc fun x hx => by
    have hm : m ≠ 0 := by rintro rfl; simpa using h x hx
    have e : Complex.exp (L x + Complex.log m) = Complex.exp (L x) * m := by rw [Complex.exp_add, Complex.exp_log hm]
    have e' := exp_im e
    rw [Complex.exp_eq_exp_iff_exists_int] at e'
    obtain ⟨n, hn⟩ := e'
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at this
    linarith
  linarith

/-! ## 3. Arcs of the closed disc -/

/-- **An arc of the closed unit disc** from `p` to the point `η` of the circle, with the derivative `d ≠ 0` at `p` (on the
right). It is not asked to be injective, and it may touch the circle before its end. -/
structure IsDiscArc (c : ℝ → ℂ) (p d η : ℂ) : Prop where
  continuousOn : ContinuousOn c (Icc 0 1)
  map_zero : c 0 = p
  map_one : c 1 = η
  hasDeriv : HasDerivWithinAt c d (Icc 0 1) 0
  deriv_ne : d ≠ 0
  norm_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t‖ ≤ 1
  norm_end : ‖η‖ = 1

/-- **The two arcs are disjoint off their common origin.** -/
def DisjointOff (c c' : ℝ → ℂ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, c s = c' t → s = 0 ∧ t = 0

theorem DisjointOff.symm {c c' : ℝ → ℂ} (h : DisjointOff c c') : DisjointOff c' c :=
  fun s hs t ht e => (h t ht s hs e.symm).symm

/-- `t` brought into `[0, 1]`. -/
def cl (t : ℝ) : ℝ := max 0 (min 1 t)

theorem cl_mem (t : ℝ) : cl t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem cl_eq {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : cl t = t := by rw [cl, min_eq_right h.2, max_eq_right h.1]
theorem continuous_cl : Continuous cl := by unfold cl; fun_prop

/-- **The blown-up arc** `(c t - p) / t`, with the value `d` at `0`. -/
def blow (c : ℝ → ℂ) (d : ℂ) (t : ℝ) : ℂ := Function.update (slope c 0) 0 d (cl t)

theorem blow_zero (c : ℝ → ℂ) (d : ℂ) : blow c d 0 = d := by
  rw [blow, cl_eq ⟨le_rfl, zero_le_one⟩, Function.update_self]

theorem smul_blow (c : ℝ → ℂ) (d : ℂ) (t : ℝ) : cl t • blow c d t = c (cl t) - c 0 := by
  unfold blow
  by_cases h : cl t = 0
  · rw [h]; simp
  · rw [Function.update_of_ne h, slope_def_module, sub_zero, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem IsDiscArc.continuous_blow {c : ℝ → ℂ} {p d η : ℂ} (h : IsDiscArc c p d η) : Continuous (blow c d) := by
  have : ContinuousOn (Function.update (slope c 0) 0 d) (Icc 0 1) := by
    intro t ht
    by_cases h0 : t = 0
    · subst h0
      rw [continuousWithinAt_update_same]
      exact hasDerivWithinAt_iff_tendsto_slope.1 h.hasDeriv
    · rw [continuousWithinAt_update_of_ne h0]
      have : ContinuousWithinAt (fun t => (t - 0)⁻¹ • (c t - c 0)) (Icc 0 1) t :=
        ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (by simpa using h0)).smul
          ((h.continuousOn t ht).sub continuousWithinAt_const)
      exact this
  exact this.comp_continuous continuous_cl cl_mem

theorem IsDiscArc.blow_ne {c c' : ℝ → ℂ} {p d η d' η' : ℂ} (h : IsDiscArc c p d η) (h' : IsDiscArc c' p d' η')
    (hd : DisjointOff c c') (t : ℝ) : blow c d t ≠ 0 := by
  by_cases h0 : cl t = 0
  · rw [blow, h0, Function.update_self]; exact h.deriv_ne
  · intro e
    have := smul_blow c d t
    rw [e, smul_zero, eq_comm, sub_eq_zero, h.map_zero, ← h'.map_zero] at this
    exact h0 (hd _ (cl_mem t) 0 ⟨le_rfl, zero_le_one⟩ this).1

theorem IsDiscArc.blow_one {c : ℝ → ℂ} {p d η : ℂ} (h : IsDiscArc c p d η) : blow c d 1 = η - p := by
  have := smul_blow c d 1
  rwa [cl_eq ⟨zero_le_one, le_rfl⟩, one_smul, h.map_zero, h.map_one] at this

/-- The closed disc is on one side of the tangent at `η`, and meets it at `η` only. -/
theorem re_pos_of_disc {z η : ℂ} (hz : ‖z‖ ≤ 1) (hη : ‖η‖ = 1) (hne : z ≠ η) : 0 < ((η - z) * conj η).re := by
  have h1 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  have h2 : η.re ^ 2 + η.im ^ 2 = 1 := by
    have := Complex.sq_norm η
    rw [Complex.normSq_apply, hη] at this
    linarith
  have h3 : 0 < (η.re - z.re) ^ 2 + (η.im - z.im) ^ 2 := by
    rcases not_and_or.1 (mt (fun h => Complex.ext h.1 h.2) hne) with h | h
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)); positivity
    · have := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm h)); positivity
  simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  nlinarith

theorem re_inner_lt {a b : ℂ} (h : ¬ SameRay ℝ a b) : a.re * b.re + a.im * b.im < ‖a‖ * ‖b‖ := by
  have h1 : (inner ℝ a b : ℝ) < ‖a‖ * ‖b‖ := by
    rw [inner_lt_norm_mul_iff_real]
    exact fun e => h (sameRay_iff_norm_smul_eq.2 e.symm)
  rw [Complex.inner] at h1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h1
  linarith

/-- The end of an arc has the argument `θ - arg ((η - p) / η)`, `θ` the argument of `η - p` got along the arc. -/
theorem end_eq_dir {L p η : ℂ} (h : Complex.exp L = η - p) (hη : ‖η‖ = 1) :
    η = dir (L.im - ((η - p) * conj η).arg) := by
  have h0 : η - p ≠ 0 := h ▸ Complex.exp_ne_zero L
  have hc : η * conj η = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; simp
  have hn : ‖(η - p) * conj η‖ = ‖η - p‖ := by rw [norm_mul, Complex.norm_conj, hη, mul_one]
  have e1 := Complex.norm_mul_exp_arg_mul_I ((η - p) * conj η)
  have e2 := Complex.norm_mul_exp_arg_mul_I (η - p)
  rw [← exp_im h] at e2
  rw [hn] at e1
  rw [dir, Complex.ofReal_sub, sub_mul, Complex.exp_sub, eq_div_iff (Complex.exp_ne_zero _)]
  have hn0 : (‖η - p‖ : ℂ) ≠ 0 := by simpa using h0
  apply mul_left_cancel₀ hn0
  linear_combination η * e1 - e2 + (η - p) * hc

/-- **Two arcs do not turn past each other.** `L`, `L'` are logarithms of the blown-up arcs. If the second initial direction
is less than one turn ahead of the first, so is the second end on the circle. -/
theorem pair_turn {c c' : ℝ → ℂ} {p d η d' η' : ℂ} (h : IsDiscArc c p d η) (h' : IsDiscArc c' p d' η')
    (hd : DisjointOff c c') (hr : ¬ SameRay ℝ d d') {L L' : ℝ → ℂ} (hL : Continuous L) (hL' : Continuous L')
    (eL : ∀ t, Complex.exp (L t) = blow c d t) (eL' : ∀ t, Complex.exp (L' t) = blow c' d' t)
    (h1 : (L 0).im < (L' 0).im) (h2 : (L' 0).im < (L 0).im + 2 * Real.pi) :
    (L 1).im - ((η - p) * conj η).arg < (L' 1).im - ((η' - p) * conj η').arg ∧
    (L' 1).im - ((η' - p) * conj η').arg < (L 1).im - ((η - p) * conj η).arg + 2 * Real.pi := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the difference of the arcs on the blown-up corner: `r` the size, `x` the place on the side of the square
  let A : ℝ → ℝ := fun x => cl (2 - 2 * x)
  let B : ℝ → ℝ := fun x => cl (2 * x)
  have hA : Continuous A := continuous_cl.comp (by fun_prop)
  have hB : Continuous B := continuous_cl.comp (by fun_prop)
  have A0 : A 0 = 1 := by simp [A, cl]
  have B0 : B 0 = 0 := by simp [B, cl]
  have A1 : A 1 = 0 := by simp [A, cl]
  have B1 : B 1 = 1 := by simp [B, cl]
  have hAB : ∀ x, A x = 1 ∨ B x = 1 := fun x => by
    rcases le_total x (1 / 2) with hx | hx
    · left; simp only [A, cl]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    · right; simp only [B, cl]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let w : ℝ × ℝ → ℂ := fun q => B q.2 • blow c' d' (cl q.1 * B q.2) - A q.2 • blow c d (cl q.1 * A q.2)
  have hw : Continuous w := by
    have k1 : Continuous fun q : ℝ × ℝ => cl q.1 := continuous_cl.comp continuous_fst
    have k2 : Continuous fun q : ℝ × ℝ => B q.2 := hB.comp continuous_snd
    have k3 : Continuous fun q : ℝ × ℝ => A q.2 := hA.comp continuous_snd
    exact (k2.smul (h'.continuous_blow.comp (k1.mul k2))).sub (k3.smul (h.continuous_blow.comp (k1.mul k3)))
  have mA : ∀ r x, cl r * A x ∈ Icc (0 : ℝ) 1 := fun r x =>
    ⟨mul_nonneg (cl_mem r).1 (cl_mem _).1, mul_le_one₀ (cl_mem r).2 (cl_mem _).1 (cl_mem _).2⟩
  have mB : ∀ r x, cl r * B x ∈ Icc (0 : ℝ) 1 := fun r x =>
    ⟨mul_nonneg (cl_mem r).1 (cl_mem _).1, mul_le_one₀ (cl_mem r).2 (cl_mem _).1 (cl_mem _).2⟩
  have hsw : ∀ q : ℝ × ℝ, cl q.1 • w q = c' (cl q.1 * B q.2) - c (cl q.1 * A q.2) := fun q => by
    have e1 := smul_blow c' d' (cl q.1 * B q.2)
    have e2 := smul_blow c d (cl q.1 * A q.2)
    rw [cl_eq (mB _ _), h'.map_zero] at e1
    rw [cl_eq (mA _ _), h.map_zero] at e2
    simp only [w, smul_sub, smul_smul]
    rw [e1, e2]; ring
  -- in the corner: the half-plane of `d' / |d'| - d / |d|`
  have hin := re_inner_lt hr
  have nd : 0 < ‖d‖ := norm_pos_iff.2 h.deriv_ne
  have nd' : 0 < ‖d'‖ := norm_pos_iff.2 h'.deriv_ne
  have sd : d.re ^ 2 + d.im ^ 2 = ‖d‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have sd' : d'.re ^ 2 + d'.im ^ 2 = ‖d'‖ ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  let m : ℂ := conj ((‖d‖ : ℝ) • d' - (‖d'‖ : ℝ) • d)
  have corner : ∀ x, 0 < (w (0, x) * m).re := fun x => by
    have cl0 : cl 0 = 0 := cl_eq m0
    have e : (w (0, x) * m).re =
        (B x * ‖d'‖ + A x * ‖d‖) * (‖d‖ * ‖d'‖ - (d.re * d'.re + d.im * d'.im)) := by
      simp only [w, m, cl0, zero_mul, blow_zero, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
        Complex.conj_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      linear_combination (B x * ‖d‖) * sd' + (A x * ‖d'‖) * sd
    rw [e]
    refine mul_pos ?_ (by linarith)
    have a0 : 0 ≤ A x := (cl_mem _).1
    have b0 : 0 ≤ B x := (cl_mem _).1
    rcases hAB x with q | q <;> rw [q] <;> positivity
  have hw0 : ∀ q, w q ≠ 0 := by
    rintro ⟨r, x⟩ e
    by_cases hr0 : cl r = 0
    · have e' : w (0, x) = w (r, x) := by simp only [w, hr0, cl_eq m0]
      have := corner x
      rw [e', e, zero_mul] at this
      exact lt_irrefl _ this
    · have := hsw (r, x)
      rw [e, smul_zero, eq_comm, sub_eq_zero] at this
      have := hd _ (mA r x) _ (mB r x) this.symm
      simp only [mul_eq_zero, hr0, false_or] at this
      rcases hAB x with q | q
      · linarith [this.1]
      · linarith [this.2]
  obtain ⟨W, cW, eW, -⟩ := exists_log hw hw0 (x₀ := (0, 0)) (Complex.exp_log (hw0 (0, 0)))
  have w0 : ∀ r ∈ Icc (0 : ℝ) 1, w (r, 0) = -blow c d r := fun r hr' => by
    simp only [w, A0, B0, zero_smul, one_smul, mul_one, cl_eq hr', zero_sub]
  have w1 : ∀ r ∈ Icc (0 : ℝ) 1, w (r, 1) = blow c' d' r := fun r hr' => by
    simp only [w, A1, B1, zero_smul, one_smul, mul_one, cl_eq hr', sub_zero]
  -- the angle from arc to arc is the turn on the square, up to `π` and whole turns, the same for all `r`
  have hconst := const_of_int (F := fun r => (L' r).im - (L r).im - ((W (r, 1)).im - (W (r, 0)).im) - Real.pi)
    zero_le_one (by
      have c1 : Continuous fun r : ℝ => W (r, 1) := cW.comp (by fun_prop)
      have c0 : Continuous fun r : ℝ => W (r, 0) := cW.comp (by fun_prop)
      exact (((Complex.continuous_im.comp hL').sub (Complex.continuous_im.comp hL)).sub
        ((Complex.continuous_im.comp c1).sub (Complex.continuous_im.comp c0))).sub continuous_const |>.continuousOn)
    (fun r hr' => by
      have e1 : Complex.exp (L' r) = Complex.exp (W (r, 1)) := by rw [eL', eW, w1 r hr']
      have e0 : Complex.exp (L r) = Complex.exp (W (r, 0) + Real.pi * Complex.I) := by
        rw [eL, Complex.exp_add, eW, w0 r hr', Complex.exp_pi_mul_I]; ring
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e0
      refine ⟨n - k - 1, ?_⟩
      have hn' := congrArg Complex.im hn
      have hk' := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
        at hn' hk'
      push_cast
      linarith)
  -- at `r = 0` the turn is less than `π`
  have t0 := turn_eq (L := fun x => W (0, x)) zero_le_one (cW.comp (by fun_prop)) m
    (fun x _ => by rw [eW]; exact corner x)
  have b0 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [eW]; exact corner 0)) :
    |(Complex.exp (W (0, 0)) * m).arg| < Real.pi / 2)
  have b1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by rw [eW]; exact corner 1)) :
    |(Complex.exp (W (0, 1)) * m).arg| < Real.pi / 2)
  -- so the whole number of turns is `0`
  have hzero : (L' 0).im - (L 0).im - ((W (0, 1)).im - (W (0, 0)).im) - Real.pi = 0 := by
    have e1 : Complex.exp (L' 0) = Complex.exp (W (0, 1)) := by rw [eL', eW, w1 0 m0]
    have e0 : Complex.exp (L 0) = Complex.exp (W (0, 0) + Real.pi * Complex.I) := by
      rw [eL, Complex.exp_add, eW, w0 0 m0, Complex.exp_pi_mul_I]; ring
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e0
    have hn' := congrArg Complex.im hn
    have hk' := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
      at hn' hk'
    have hq : (L' 0).im - (L 0).im - ((W (0, 1)).im - (W (0, 0)).im) - Real.pi = ((n - k - 1 : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    have pp := Real.pi_pos
    have u1 : ((n - k - 1 : ℤ) : ℝ) < 1 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) Real.two_pi_pos.le
      linarith
    have u2 : (-1 : ℝ) < ((n - k - 1 : ℤ) : ℝ) := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) Real.two_pi_pos.le
      linarith
    have u3 : n - k - 1 = 0 := by
      have v1 : n - k - 1 < 1 := by exact_mod_cast u1
      have v2 : -1 < n - k - 1 := by exact_mod_cast u2
      omega
    rw [hq, u3]; simp
  rw [hzero] at hconst
  -- at `r = 1`: two half-planes, tangent to the disc at `η` and at `η'`
  have w1x : ∀ x, w (1, x) = c' (B x) - c (A x) := fun x => by
    have := hsw (1, x)
    simpa only [cl_eq m1, one_smul, one_mul] using this
  have xl : ∀ x ∈ Icc (0 : ℝ) (1 / 2), A x = 1 := fun x hx => by
    simp only [A, cl]; rw [min_eq_left (by linarith [hx.2]), max_eq_right zero_le_one]
  have xr : ∀ x ∈ Icc (1 / 2 : ℝ) 1, B x = 1 := fun x hx => by
    simp only [B, cl]; rw [min_eq_left (by linarith [hx.1]), max_eq_right zero_le_one]
  have t1 := turn_eq (L := fun x => W (1, x)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (cW.comp (by fun_prop)) (-conj η)
    (fun x hx => by
      rw [eW, w1x, xl x hx, h.map_one]
      have := re_pos_of_disc (h'.norm_le _ (cl_mem (2 * x))) h.norm_end fun e => by
        have := hd 1 m1 _ (cl_mem (2 * x)) (h.map_one.trans e.symm)
        linarith [this.1]
      rwa [show (c' (B x) - η) * -conj η = (η - c' (cl (2 * x))) * conj η by simp only [B]; ring])
  have t2 := turn_eq (L := fun x => W (1, x)) (show (1 / 2 : ℝ) ≤ 1 by norm_num) (cW.comp (by fun_prop)) (conj η')
    (fun x hx => by
      rw [eW, w1x, xr x hx, h'.map_one]
      exact re_pos_of_disc (h.norm_le _ (cl_mem (2 - 2 * x))) h'.norm_end fun e => by
        have := hd _ (cl_mem (2 - 2 * x)) 1 m1 (e.trans h'.map_one.symm)
        linarith [this.2])
  have hh : w (1, 1 / 2) = η' - η := by
    rw [w1x, xl _ ⟨by norm_num, le_rfl⟩, xr _ ⟨le_rfl, by norm_num⟩, h.map_one, h'.map_one]
  have hne : η ≠ η' := fun e => by
    have := hd 1 m1 1 m1 (by rw [h.map_one, h'.map_one, e])
    linarith [this.1]
  simp only [eW] at t1 t2
  rw [hh, w0 1 m1, h.blow_one] at t1
  rw [hh, w1 1 m1, h'.blow_one] at t2
  rw [show -(η - p) * -conj η = (η - p) * conj η by ring] at t1
  have hc : η * conj η = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_end]; simp
  have hc' : η' * conj η' = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h'.norm_end]; simp
  have pos := re_pos_of_disc h.norm_end.le h'.norm_end hne
  have b := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl pos))
  have hconj : ((η' - η) * -conj η).arg = -((η' - η) * conj η').arg := by
    rw [show (η' - η) * -conj η = conj ((η' - η) * conj η') by
      simp only [map_mul, map_sub, Complex.conj_conj]; linear_combination hc - hc', Complex.arg_conj,
      if_neg (fun e => by rw [e] at b; linarith [b.2, Real.pi_pos])]
  rw [hconj] at t1
  constructor <;> linarith [b.1, b.2]

/-! ## 4. Three arcs -/

/-- **Three arcs, one half**: the initial directions in the direct cyclic order, so are the ends. -/
theorem IsCCW.ends {c₁ c₂ c₃ : ℝ → ℂ} {p d₁ d₂ d₃ η₁ η₂ η₃ : ℂ} (hd : IsCCW d₁ d₂ d₃) (h₁ : IsDiscArc c₁ p d₁ η₁)
    (h₂ : IsDiscArc c₂ p d₂ η₂) (h₃ : IsDiscArc c₃ p d₃ η₃) (h₁₂ : DisjointOff c₁ c₂) (h₂₃ : DisjointOff c₂ c₃)
    (h₁₃ : DisjointOff c₁ c₃) : IsCCW η₁ η₂ η₃ := by
  obtain ⟨n1, n2, n3, α, β, γ, a1, a2, a3, e1, e2, e3⟩ := isCCW_iff_args.1 hd
  have key : ∀ {c : ℝ → ℂ} {d η : ℂ} {θ : ℝ}, IsDiscArc c p d η → (∀ t, blow c d t ≠ 0) → d ≠ 0 → d = ‖d‖ • dir θ →
      ∃ L : ℝ → ℂ, Continuous L ∧ (∀ t, Complex.exp (L t) = blow c d t) ∧ (L 0).im = θ := by
    intro c d η θ hc h0 hd0 he
    obtain ⟨L, l1, l2, l3⟩ := exists_log hc.continuous_blow h0 (x₀ := 0) (z₀ := (Real.log ‖d‖ : ℝ) + θ * Complex.I) (by
      rw [blow_zero, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hd0)]
      conv_rhs => rw [he, Complex.real_smul, dir])
    exact ⟨L, l1, l2, by rw [l3]; simp⟩
  obtain ⟨L₁, p1, q1, r1⟩ := key h₁ (h₁.blow_ne h₂ h₁₂) n1 e1
  obtain ⟨L₂, p2, q2, r2⟩ := key h₂ (h₂.blow_ne h₃ h₂₃) n2 e2
  obtain ⟨L₃, p3, q3, r3⟩ := key h₃ (h₃.blow_ne h₁ h₁₃.symm) n3 e3
  have k12 := pair_turn h₁ h₂ h₁₂ hd.ray_ne p1 p2 q1 q2 (by linarith) (by linarith)
  have k23 := pair_turn h₂ h₃ h₂₃ hd.rotate.ray_ne p2 p3 q2 q3 (by linarith) (by linarith)
  have k13 := pair_turn h₁ h₃ h₁₃ (fun h => hd.rotate.rotate.ray_ne h.symm) p1 p3 q1 q3 (by linarith) (by linarith)
  refine isCCW_of_args one_pos one_pos one_pos k12.1 k23.1 k13.2 ?_ ?_ ?_ <;> rw [one_smul]
  · exact end_eq_dir (by rw [q1, h₁.blow_one]) h₁.norm_end
  · exact end_eq_dir (by rw [q2, h₂.blow_one]) h₂.norm_end
  · exact end_eq_dir (by rw [q3, h₃.blow_one]) h₃.norm_end

/-- **Three arcs of the closed disc from one point, disjoint off it, end on the circle in the cyclic order of their initial
directions**, these being two by two not positively proportional. -/
theorem isCCW_iff_ends {c₁ c₂ c₃ : ℝ → ℂ} {p d₁ d₂ d₃ η₁ η₂ η₃ : ℂ} (h₁ : IsDiscArc c₁ p d₁ η₁)
    (h₂ : IsDiscArc c₂ p d₂ η₂) (h₃ : IsDiscArc c₃ p d₃ η₃) (h₁₂ : DisjointOff c₁ c₂) (h₂₃ : DisjointOff c₂ c₃)
    (h₁₃ : DisjointOff c₁ c₃) (r₁₂ : ¬ SameRay ℝ d₁ d₂) (r₂₃ : ¬ SameRay ℝ d₂ d₃) (r₁₃ : ¬ SameRay ℝ d₁ d₃) :
    IsCCW d₁ d₂ d₃ ↔ IsCCW η₁ η₂ η₃ := by
  refine ⟨fun h => h.ends h₁ h₂ h₃ h₁₂ h₂₃ h₁₃, fun h => ?_⟩
  rcases isCCW_or r₁₂ r₂₃ (fun h => r₁₃ h.symm) with h' | h'
  · exact h'.2
  · exact absurd (h'.ends h₁ h₃ h₂ h₁₃ h₂₃.symm h₁₂) h.asymm

/-! ## 5. The images of three rays by an injective map -/

theorem cross_map (L : ℂ →L[ℝ] ℂ) (a b : ℂ) : cross (L a) (L b) = L.det * cross a b := by
  have hd : L.det = cross (L 1) (L Complex.I) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, cross]
    ring
  have e : ∀ z : ℂ, L z = z.re • L 1 + z.im • L Complex.I := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hd, e a, e b]
  simp only [cross, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem isCCW_map_iff {L : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) (a b c : ℂ) : IsCCW (L a) (L b) (L c) ↔ IsCCW a b c := by
  simp only [IsCCW, cross_map, mul_pos_iff_of_pos_left hL]

/-- **The form for a developing map.** `φ` is continuous and injective on a set `S` that contains the half-open radii of three
points `e₁`, `e₂`, `e₃` of the circle, with values in the open disc, differentiable at the centre with a positive
determinant; along the radius of `eᵢ` it tends to the point `ηᵢ` of the circle, and `ηᵢ = ηⱼ` only if `eᵢ = eⱼ`. Then `φ`
keeps the cyclic order: that of the `ηᵢ` is that of the `eᵢ`. -/
theorem isCCW_iff_of_radii {φ : ℂ → ℂ} {S : Set ℂ} {L : ℂ →L[ℝ] ℂ} {e₁ e₂ e₃ η₁ η₂ η₃ : ℂ} (hφ : HasFDerivAt φ L 0)
    (hL : 0 < L.det) (hc : ContinuousOn φ S) (hi : InjOn φ S) (hm : ∀ z ∈ S, ‖φ z‖ < 1)
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (s1 : ∀ t ∈ Ico (0 : ℝ) 1, t • e₁ ∈ S) (s2 : ∀ t ∈ Ico (0 : ℝ) 1, t • e₂ ∈ S) (s3 : ∀ t ∈ Ico (0 : ℝ) 1, t • e₃ ∈ S)
    (l1 : Tendsto (fun t : ℝ => φ (t • e₁)) (𝓝[<] 1) (𝓝 η₁)) (l2 : Tendsto (fun t : ℝ => φ (t • e₂)) (𝓝[<] 1) (𝓝 η₂))
    (l3 : Tendsto (fun t : ℝ => φ (t • e₃)) (𝓝[<] 1) (𝓝 η₃)) (n1 : ‖η₁‖ = 1) (n2 : ‖η₂‖ = 1) (n3 : ‖η₃‖ = 1)
    (h12 : η₁ = η₂ → e₁ = e₂) (h23 : η₂ = η₃ → e₂ = e₃) (h13 : η₁ = η₃ → e₁ = e₃) :
    IsCCW e₁ e₂ e₃ ↔ IsCCW η₁ η₂ η₃ := by
  have hLi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have a := cross_map L z 1
    have b := cross_map L z Complex.I
    rw [hz] at a b
    simp only [cross, Complex.zero_re, Complex.zero_im, zero_mul, sub_zero, Complex.one_im, Complex.one_re, mul_zero,
      mul_one, zero_sub, Complex.I_re, Complex.I_im, eq_comm (a := (0 : ℝ)), mul_eq_zero, hL.ne', false_or, neg_eq_zero]
      at a b
    exact Complex.ext b a
  -- the arc of one radius
  have arc : ∀ {e η : ℂ}, ‖e‖ = 1 → (∀ t ∈ Ico (0 : ℝ) 1, t • e ∈ S) →
      Tendsto (fun t : ℝ => φ (t • e)) (𝓝[<] 1) (𝓝 η) → ‖η‖ = 1 →
      IsDiscArc (Function.update (fun t : ℝ => φ (t • e)) 1 η) (φ 0) (L e) η := by
    intro e η he hs hl hη
    refine ⟨fun t ht => ?_, ?_, Function.update_self .., ?_, ?_, fun t ht => ?_, hη⟩
    · by_cases ht1 : t = 1
      · subst ht1
        rw [continuousWithinAt_update_same]
        exact hl.mono_left (nhdsWithin_mono _ fun x hx => lt_of_le_of_ne hx.1.2 hx.2)
      · rw [continuousWithinAt_update_of_ne ht1]
        have ht' : t < 1 := lt_of_le_of_ne ht.2 ht1
        have k : ContinuousWithinAt (fun t : ℝ => φ (t • e)) (Ico 0 1) t :=
          ContinuousWithinAt.comp (t := S) (hc _ (hs t ⟨ht.1, ht'⟩))
            (continuous_id.smul continuous_const).continuousWithinAt hs
        refine k.mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with x hx hx'
        exact ⟨hx.1, hx'⟩
    · rw [Function.update_of_ne zero_ne_one]; simp
    · have k : HasDerivAt (fun t : ℝ => φ (t • e)) (L e) 0 := by
        have k1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
        exact HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) (f := fun t : ℝ => t • e) (by simpa using hφ) k1
      refine (k.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact Function.update_of_ne (ne_of_lt ht) ..
    · intro h0
      have : e = 0 := hLi (by rw [h0, map_zero])
      rw [this, norm_zero] at he
      exact zero_ne_one he
    · by_cases ht1 : t = 1
      · subst ht1; rw [Function.update_self]; exact hη.le
      · rw [Function.update_of_ne ht1]; exact (hm _ (hs t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩)).le
  have disj : ∀ {e e' η η' : ℂ}, ‖e‖ = 1 → ‖e'‖ = 1 → (∀ t ∈ Ico (0 : ℝ) 1, t • e ∈ S) →
      (∀ t ∈ Ico (0 : ℝ) 1, t • e' ∈ S) → ‖η‖ = 1 → ‖η'‖ = 1 → e ≠ e' → (η = η' → e = e') →
      DisjointOff (Function.update (fun t : ℝ => φ (t • e)) 1 η) (Function.update (fun t : ℝ => φ (t • e')) 1 η') := by
    intro e e' η η' he he' hs hs' hη hη' hne hh s hs1 t ht1 heq
    by_cases s1 : s = 1 <;> by_cases t1 : t = 1
    · subst s1; subst t1
      rw [Function.update_self, Function.update_self] at heq
      exact absurd (hh heq) hne
    · subst s1
      rw [Function.update_self, Function.update_of_ne t1] at heq
      have := hm _ (hs' t ⟨ht1.1, lt_of_le_of_ne ht1.2 t1⟩)
      rw [← heq, hη] at this
      exact absurd this (lt_irrefl _)
    · subst t1
      rw [Function.update_self, Function.update_of_ne s1] at heq
      have := hm _ (hs s ⟨hs1.1, lt_of_le_of_ne hs1.2 s1⟩)
      rw [heq, hη'] at this
      exact absurd this (lt_irrefl _)
    · rw [Function.update_of_ne s1, Function.update_of_ne t1] at heq
      have h' := hi (hs s ⟨hs1.1, lt_of_le_of_ne hs1.2 s1⟩) (hs' t ⟨ht1.1, lt_of_le_of_ne ht1.2 t1⟩) heq
      have hst : s = t := by
        have := congrArg norm h'
        rwa [norm_smul, norm_smul, he, he', mul_one, mul_one, Real.norm_of_nonneg hs1.1, Real.norm_of_nonneg ht1.1] at this
      subst hst
      by_contra hcon
      exact hne (smul_right_injective ℂ (fun h0 : s = 0 => hcon ⟨h0, h0⟩) h')
  have degen : ∀ {a b c : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖c‖ = 1 → IsCCW a b c → a ≠ b ∧ b ≠ c ∧ a ≠ c :=
    fun ha hb hc h => ⟨fun q => h.ray_ne (q ▸ SameRay.rfl), fun q => h.rotate.ray_ne (q ▸ SameRay.rfl),
      fun q => h.rotate.rotate.ray_ne (q ▸ SameRay.rfl)⟩
  by_cases e12 : e₁ = e₂
  · have : η₁ = η₂ := tendsto_nhds_unique l1 (e12 ▸ l2)
    exact ⟨fun h => absurd e12 (degen h1 h2 h3 h).1, fun h => absurd this (degen n1 n2 n3 h).1⟩
  by_cases e23 : e₂ = e₃
  · have : η₂ = η₃ := tendsto_nhds_unique l2 (e23 ▸ l3)
    exact ⟨fun h => absurd e23 (degen h1 h2 h3 h).2.1, fun h => absurd this (degen n1 n2 n3 h).2.1⟩
  by_cases e13 : e₁ = e₃
  · have : η₁ = η₃ := tendsto_nhds_unique l1 (e13 ▸ l3)
    exact ⟨fun h => absurd e13 (degen h1 h2 h3 h).2.2, fun h => absurd this (degen n1 n2 n3 h).2.2⟩
  rw [← isCCW_map_iff hL]
  have ray : ∀ {a b : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b → ¬ SameRay ℝ (L a) (L b) := fun ha hb hne h =>
    hne ((sameRay_unit ha hb).1 ((Function.Injective.sameRay_map_iff (f := (L : ℂ →ₗ[ℝ] ℂ)) hLi).1 h))
  exact isCCW_iff_ends (arc h1 s1 l1 n1) (arc h2 s2 l2 n2) (arc h3 s3 l3 n3) (disj h1 h2 s1 s2 n1 n2 e12 h12)
    (disj h2 h3 s2 s3 n2 n3 e23 h23) (disj h1 h3 s1 s3 n1 n3 e13 h13) (ray h1 h2 e12) (ray h2 h3 e23) (ray h1 h3 e13)

/-! ## 6. The circle as `ℝP¹` -/

/-- **The point of the circle of a line of `ℝ²`**: the image of `ξ 0 / ξ 1 ∈ ℝ ∪ {∞}`, the boundary of the upper half-plane, by
the map of Cayley `z ↦ (z - i) / (z + i)`. -/
def circlePt (ξ : Fin 2 → ℝ) : ℂ := (ξ 0 - ξ 1 * Complex.I) / (ξ 0 + ξ 1 * Complex.I)

theorem circlePt_den_ne {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : (ξ 0 + ξ 1 * Complex.I : ℂ) ≠ 0 := by
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp at a b
  exact h (by ext i; fin_cases i <;> simp [a, b])

theorem circlePt_smul {r : ℝ} (hr : r ≠ 0) (ξ : Fin 2 → ℝ) : circlePt (r • ξ) = circlePt ξ := by
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [circlePt, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  rw [show (r * ξ 0 - r * ξ 1 * Complex.I : ℂ) = r * (ξ 0 - ξ 1 * Complex.I) by ring,
    show (r * ξ 0 + r * ξ 1 * Complex.I : ℂ) = r * (ξ 0 + ξ 1 * Complex.I) by ring, mul_div_mul_left _ _ this]

/-- The point `x` of `ℝ` is sent to its image by the map of Cayley. -/
theorem circlePt_of_ne {ξ : Fin 2 → ℝ} (h : ξ 1 ≠ 0) :
    circlePt ξ = ((ξ 0 / ξ 1 : ℝ) - Complex.I) / ((ξ 0 / ξ 1 : ℝ) + Complex.I) := by
  have h' : (ξ 1 : ℂ) ≠ 0 := by exact_mod_cast h
  rw [circlePt, ← mul_div_mul_left ((ξ 0 / ξ 1 : ℝ) - Complex.I) _ h', mul_sub, mul_add]
  congr 2 <;> · push_cast; field_simp

theorem norm_circlePt {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : ‖circlePt ξ‖ = 1 := by
  have e : (ξ 0 - ξ 1 * Complex.I : ℂ) = conj (ξ 0 + ξ 1 * Complex.I : ℂ) := by simp [sub_eq_add_neg]
  rw [circlePt, e, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.2 (circlePt_den_ne h))]

/-- **The cyclic order of three lines of `ℝ²`** is that of their points of the circle. The left side is, by definition,
`0 < GX.cyclicDet ξ η ζ` (`GX.BBS.HolonomyPairMatrix`). -/
theorem cyclicDet_pos_iff {ξ η ζ : Fin 2 → ℝ} (h1 : ξ ≠ 0) (h2 : η ≠ 0) (h3 : ζ ≠ 0) :
    0 < (ξ 0 * η 1 - ξ 1 * η 0) * (η 0 * ζ 1 - η 1 * ζ 0) * (ζ 0 * ξ 1 - ζ 1 * ξ 0) ↔
      IsCCW (circlePt ξ) (circlePt η) (circlePt ζ) := by
  rw [isCCW_iff_triangle (norm_circlePt h1) (norm_circlePt h2) (norm_circlePt h3)]
  have n : ∀ {ξ : Fin 2 → ℝ}, ξ ≠ 0 → 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := fun {ξ} h => by
    rcases not_and_or.1 (fun q : ξ 0 = 0 ∧ ξ 1 = 0 => h (by ext i; fin_cases i <;> simp [q.1, q.2])) with q | q
    · have := sq_pos_of_ne_zero q; positivity
    · have := sq_pos_of_ne_zero q; positivity
  have co : ∀ {ξ : Fin 2 → ℝ}, ξ ≠ 0 → circlePt ξ = ⟨(ξ 0 ^ 2 - ξ 1 ^ 2) / (ξ 0 ^ 2 + ξ 1 ^ 2),
      -(2 * ξ 0 * ξ 1) / (ξ 0 ^ 2 + ξ 1 ^ 2)⟩ := fun {ξ} h => by
    rw [circlePt, div_eq_iff (circlePt_den_ne h)]
    have := (n h).ne'
    apply Complex.ext <;> simp <;> field_simp <;> ring
  have a := n h1
  have b := n h2
  have c := n h3
  have e : cross (circlePt η - circlePt ξ) (circlePt ζ - circlePt ξ) =
      4 / ((ξ 0 ^ 2 + ξ 1 ^ 2) * (η 0 ^ 2 + η 1 ^ 2) * (ζ 0 ^ 2 + ζ 1 ^ 2)) *
        ((ξ 0 * η 1 - ξ 1 * η 0) * (η 0 * ζ 1 - η 1 * ζ 0) * (ζ 0 * ξ 1 - ζ 1 * ξ 0)) := by
    rw [co h1, co h2, co h3]
    simp only [cross, Complex.sub_re, Complex.sub_im]
    field_simp
    ring
  rw [e]
  exact (mul_pos_iff_of_pos_left (by positivity)).symm

/-- **`isCCW_iff_of_radii` with `GX.cyclicDet`** (written out): the radii go to the points `circlePt ξᵢ`, the limits are the
points `circlePt ηᵢ`. This is the form of the clause `cyclicOrder` of `GX.HyperbolicHolonomyInput`. -/
theorem cyclicDet_pos_iff_of_radii {φ : ℂ → ℂ} {S : Set ℂ} {L : ℂ →L[ℝ] ℂ} {ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ}
    (hφ : HasFDerivAt φ L 0) (hL : 0 < L.det) (hc : ContinuousOn φ S) (hi : InjOn φ S) (hm : ∀ z ∈ S, ‖φ z‖ < 1)
    (h1 : ξ₁ ≠ 0) (h2 : ξ₂ ≠ 0) (h3 : ξ₃ ≠ 0) (n1 : η₁ ≠ 0) (n2 : η₂ ≠ 0) (n3 : η₃ ≠ 0)
    (s1 : ∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ₁ ∈ S) (s2 : ∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ₂ ∈ S)
    (s3 : ∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ₃ ∈ S)
    (l1 : Tendsto (fun t : ℝ => φ (t • circlePt ξ₁)) (𝓝[<] 1) (𝓝 (circlePt η₁)))
    (l2 : Tendsto (fun t : ℝ => φ (t • circlePt ξ₂)) (𝓝[<] 1) (𝓝 (circlePt η₂)))
    (l3 : Tendsto (fun t : ℝ => φ (t • circlePt ξ₃)) (𝓝[<] 1) (𝓝 (circlePt η₃)))
    (h12 : circlePt η₁ = circlePt η₂ → circlePt ξ₁ = circlePt ξ₂)
    (h23 : circlePt η₂ = circlePt η₃ → circlePt ξ₂ = circlePt ξ₃)
    (h13 : circlePt η₁ = circlePt η₃ → circlePt ξ₁ = circlePt ξ₃) :
    0 < (ξ₁ 0 * ξ₂ 1 - ξ₁ 1 * ξ₂ 0) * (ξ₂ 0 * ξ₃ 1 - ξ₂ 1 * ξ₃ 0) * (ξ₃ 0 * ξ₁ 1 - ξ₃ 1 * ξ₁ 0) ↔
      0 < (η₁ 0 * η₂ 1 - η₁ 1 * η₂ 0) * (η₂ 0 * η₃ 1 - η₂ 1 * η₃ 0) * (η₃ 0 * η₁ 1 - η₃ 1 * η₁ 0) := by
  rw [cyclicDet_pos_iff h1 h2 h3, cyclicDet_pos_iff n1 n2 n3]
  exact isCCW_iff_of_radii hφ hL hc hi hm (norm_circlePt h1) (norm_circlePt h2) (norm_circlePt h3) s1 s2 s3 l1 l2 l3
    (norm_circlePt n1) (norm_circlePt n2) (norm_circlePt n3) h12 h23 h13

/-! ## 7. Instances: spirals, and a twist of the disc -/

/-- The spiral `t ↦ t exp(iκt) ω`. -/
def spiral (κ : ℝ) (ω : ℂ) (t : ℝ) : ℂ := t * dir (κ * t) * ω

theorem norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem isDiscArc_spiral (κ : ℝ) {ω : ℂ} (h : ‖ω‖ = 1) : IsDiscArc (spiral κ ω) 0 ω (dir κ * ω) := by
  have nt : ∀ t ∈ Icc (0 : ℝ) 1, ‖spiral κ ω t‖ = t := fun t ht => by
    rw [spiral, norm_mul, norm_mul, norm_dir, h, Complex.norm_real, Real.norm_of_nonneg ht.1]; ring
  refine ⟨?_, by simp [spiral], by simp [spiral], ?_, ?_, fun t ht => (nt t ht).trans_le ht.2, ?_⟩
  · unfold spiral dir; fun_prop
  · have k1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    have k2 : HasDerivAt (fun t : ℝ => dir (κ * t)) (Complex.I * κ) 0 := by
      have : HasDerivAt (fun t : ℝ => ((κ * t : ℝ) : ℂ) * Complex.I) (κ * Complex.I) 0 := by
        have := (k1.const_mul (κ : ℂ)).mul_const Complex.I
        simpa using this
      simpa [dir, mul_comm] using this.cexp
    have := ((k1.mul k2).mul_const ω).hasDerivWithinAt (s := Icc 0 1)
    exact this.congr_deriv (by simp [dir])
  · rintro rfl; simp at h
  · rw [norm_mul, norm_dir, h, one_mul]

theorem disjointOff_spiral (κ : ℝ) {ω ω' : ℂ} (h : ‖ω‖ = 1) (h' : ‖ω'‖ = 1) (hne : ω ≠ ω') :
    DisjointOff (spiral κ ω) (spiral κ ω') := by
  intro s hs t ht e
  have hst := congrArg norm e
  rw [spiral, spiral, norm_mul, norm_mul, norm_mul, norm_mul, norm_dir, norm_dir, h, h', Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg ht.1, mul_one, mul_one, mul_one, mul_one] at hst
  subst hst
  by_contra hcon
  refine hne (mul_left_cancel₀ (mul_ne_zero ?_ (Complex.exp_ne_zero _)) e)
  exact_mod_cast fun h0 : s = 0 => hcon ⟨h0, h0⟩

/-- **An instance of all the hypotheses of `isCCW_iff_ends`**: three spirals that make any number `κ / 2π` of turns, from the
directions `1`, `i`, `-1`. The conclusion holds with both sides true. -/
theorem spirals (κ : ℝ) :
    (IsDiscArc (spiral κ 1) 0 1 (dir κ * 1) ∧ IsDiscArc (spiral κ Complex.I) 0 Complex.I (dir κ * Complex.I) ∧
      IsDiscArc (spiral κ (-1)) 0 (-1) (dir κ * -1)) ∧
    (DisjointOff (spiral κ 1) (spiral κ Complex.I) ∧ DisjointOff (spiral κ Complex.I) (spiral κ (-1)) ∧
      DisjointOff (spiral κ 1) (spiral κ (-1))) ∧
    (¬ SameRay ℝ 1 Complex.I ∧ ¬ SameRay ℝ Complex.I (-1) ∧ ¬ SameRay ℝ (1 : ℂ) (-1)) ∧
    IsCCW 1 Complex.I (-1) ∧ IsCCW (dir κ * 1) (dir κ * Complex.I) (dir κ * -1) := by
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have n2 : ‖Complex.I‖ = 1 := Complex.norm_I
  have n3 : ‖(-1 : ℂ)‖ = 1 := by simp
  have d12 : (1 : ℂ) ≠ Complex.I := fun h => by simpa using congrArg Complex.re h
  have d23 : Complex.I ≠ (-1 : ℂ) := fun h => by simpa using congrArg Complex.im h
  have d13 : (1 : ℂ) ≠ -1 := fun h => by have := congrArg Complex.re h; norm_num at this
  have hc : IsCCW 1 Complex.I (-1) := Or.inl (by simp [cross])
  have D := (⟨disjointOff_spiral κ n1 n2 d12, disjointOff_spiral κ n2 n3 d23, disjointOff_spiral κ n1 n3 d13⟩ :
    _ ∧ _ ∧ _)
  exact ⟨⟨isDiscArc_spiral κ n1, isDiscArc_spiral κ n2, isDiscArc_spiral κ n3⟩, D,
    ⟨mt (sameRay_unit n1 n2).1 d12, mt (sameRay_unit n2 n3).1 d23, mt (sameRay_unit n1 n3).1 d13⟩, hc,
    hc.ends (isDiscArc_spiral κ n1) (isDiscArc_spiral κ n2) (isDiscArc_spiral κ n3) D.1 D.2.1 D.2.2⟩

/-- The twist `z ↦ z exp(iκ|z|²)` of the disc. -/
def twist (κ : ℝ) (z : ℂ) : ℂ := z * dir (κ * Complex.normSq z)

/-- **An instance of the hypotheses on `φ` in `isCCW_iff_of_radii`**, on the whole open disc and for every point `e` of the
circle: the twist, with the identity as derivative at `0` and the limit `exp(iκ) e` along the radius of `e`. The last
hypotheses, `ηᵢ = ηⱼ → eᵢ = eⱼ`, hold as `exp(iκ) ≠ 0`; so the theorem applies to any three points of the circle. -/
theorem twist_spec (κ : ℝ) :
    HasFDerivAt (twist κ) (ContinuousLinearMap.id ℝ ℂ) 0 ∧ 0 < (ContinuousLinearMap.id ℝ ℂ).det ∧
    ContinuousOn (twist κ) (Metric.ball 0 1) ∧ InjOn (twist κ) (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖twist κ z‖ < 1) ∧
    ∀ e : ℂ, ‖e‖ = 1 → (∀ t ∈ Ico (0 : ℝ) 1, t • e ∈ Metric.ball (0 : ℂ) 1) ∧
      Tendsto (fun t : ℝ => twist κ (t • e)) (𝓝[<] 1) (𝓝 (dir κ * e)) ∧ ‖dir κ * e‖ = 1 := by
  have nt : ∀ z, ‖twist κ z‖ = ‖z‖ := fun z => by rw [twist, norm_mul, norm_dir, mul_one]
  have hcont : Continuous (twist κ) := by
    unfold twist dir
    have := Complex.continuous_normSq
    fun_prop
  refine ⟨?_, ?_, hcont.continuousOn, fun z _ z' _ h => ?_, fun z hz => ?_, fun e he => ⟨fun t ht => ?_, ?_, ?_⟩⟩
  · have hg : DifferentiableAt ℝ (fun z : ℂ => dir (κ * Complex.normSq z)) 0 := by
      have k : DifferentiableAt ℝ (fun z : ℂ => ((κ * (‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) 0 :=
        (Complex.ofRealCLM.differentiableAt.comp (0 : ℂ)
          ((differentiableAt_id.norm_sq ℝ).const_mul κ)).mul_const _
      have := k.cexp
      simpa only [dir, Complex.sq_norm] using this
    refine ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).mul hg.hasFDerivAt).congr_fderiv ?_
    ext; simp [dir]
  · simp [ContinuousLinearMap.det]
  · have hn : Complex.normSq z = Complex.normSq z' := by
      have := congrArg norm h
      rw [nt, nt] at this
      rw [← Complex.sq_norm, ← Complex.sq_norm, this]
    rw [twist, twist, hn] at h
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) h
  · rw [nt]; simpa using hz
  · rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_of_nonneg ht.1]; exact ht.2
  · have : Tendsto (fun t : ℝ => twist κ (t • e)) (𝓝 1) (𝓝 (twist κ ((1 : ℝ) • e))) :=
      (hcont.comp (continuous_id.smul continuous_const)).tendsto 1
    rw [one_smul, twist, ← Complex.sq_norm, he, one_pow, mul_one, mul_comm] at this
    exact this.mono_left nhdsWithin_le_nhds
  · rw [norm_mul, norm_dir, he, one_mul]

/-! ## 8. Without the disjointness -/

/-- The arc `i (t - 2 t²) - t² (1 - t)`, from `0` to `-i`, that starts towards `i`. -/
def loopArc (t : ℝ) : ℂ := ⟨-(t ^ 2 * (1 - t)), t - 2 * t ^ 2⟩

/-- **Without the disjointness of one pair the conclusion is false**: the arcs `t`, `loopArc`, `conj ∘ loopArc` have all the
other properties, are in the open disc but for their ends, start in the directions `1`, `i`, `-i` and end at `1`, `-i`, `i`.
The second and the third meet at `-1/8`; the first meets none of them off `0`. -/
theorem exists_reversed : ∃ c₁ c₂ c₃ : ℝ → ℂ,
    (IsDiscArc c₁ 0 1 1 ∧ IsDiscArc c₂ 0 Complex.I (-Complex.I) ∧ IsDiscArc c₃ 0 (-Complex.I) Complex.I) ∧
    (∀ t ∈ Ico (0 : ℝ) 1, ‖c₁ t‖ < 1 ∧ ‖c₂ t‖ < 1 ∧ ‖c₃ t‖ < 1) ∧
    (DisjointOff c₁ c₂ ∧ DisjointOff c₁ c₃) ∧ (∀ t ∈ Icc (0 : ℝ) 1, c₂ t = 0 ∨ c₃ t = 0 → t = 0) ∧
    c₂ (1 / 2) = c₃ (1 / 2) ∧
    (¬ SameRay ℝ 1 Complex.I ∧ ¬ SameRay ℝ Complex.I (-Complex.I) ∧ ¬ SameRay ℝ 1 (-Complex.I)) ∧
    IsCCW 1 Complex.I (-Complex.I) ∧ ¬ IsCCW 1 (-Complex.I) Complex.I := by
  have hc : IsCCW 1 Complex.I (-Complex.I) := Or.inr (Or.inr (by simp [cross]))
  have ns : ∀ t : ℝ, ‖loopArc t‖ ^ 2 = (t ^ 2 * (1 - t)) ^ 2 + (t - 2 * t ^ 2) ^ 2 := fun t => by
    rw [Complex.sq_norm, Complex.normSq_apply, loopArc]; ring
  have hlt : ∀ t ∈ Ico (0 : ℝ) 1, ‖loopArc t‖ < 1 := fun t ht => by
    have hu : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith [ht.2])
    have hu' : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
    have e : ‖loopArc t‖ ^ 2 = t ^ 2 * (1 - (t * (1 - t)) * (4 - t * (1 - t))) := by rw [ns]; ring
    have : ‖loopArc t‖ ^ 2 < 1 := by
      rw [e]
      have q : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have q' := mul_nonneg hu (show 0 ≤ 4 - t * (1 - t) by linarith)
      nlinarith [sq_nonneg t]
    nlinarith [norm_nonneg (loopArc t)]
  have l1 : loopArc 1 = -Complex.I := by
    apply Complex.ext
    · simp [loopArc]
    · simp only [loopArc, Complex.neg_im, Complex.I_im]; norm_num
  have hle : ∀ t ∈ Icc (0 : ℝ) 1, ‖loopArc t‖ ≤ 1 := fun t ht => by
    rcases eq_or_lt_of_le ht.2 with rfl | h
    · rw [l1]; simp
    · exact (hlt t ⟨ht.1, h⟩).le
  have le : loopArc = fun t : ℝ => (-((t : ℂ) ^ 2 * (1 - t)) + (t - 2 * (t : ℂ) ^ 2) * Complex.I) := by
    ext t
    apply Complex.ext <;> simp [loopArc, ← Complex.ofReal_pow]
  have k1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have a2 : IsDiscArc loopArc 0 Complex.I (-Complex.I) := by
    refine ⟨?_, by apply Complex.ext <;> simp [loopArc], l1, ?_, Complex.I_ne_zero, hle, by simp⟩
    · rw [le]; fun_prop
    · rw [le]
      have := (((k1.pow 2).mul (k1.const_sub 1)).neg.add ((k1.sub ((k1.pow 2).const_mul 2)).mul_const Complex.I))
      exact this.hasDerivWithinAt.congr_deriv (by simp)
  have a3 : IsDiscArc (fun t => conj (loopArc t)) 0 (-Complex.I) Complex.I := by
    refine ⟨Complex.continuous_conj.comp_continuousOn a2.continuousOn, by simp [a2.map_zero], by simp [a2.map_one], ?_,
      by simp, fun t ht => by rw [Complex.norm_conj]; exact hle t ht, by simp⟩
    have := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ) a2.hasDeriv
    exact this.congr_deriv (by simp)
  have a1 : IsDiscArc (fun t : ℝ => (t : ℂ)) 0 1 1 :=
    ⟨Complex.continuous_ofReal.continuousOn, by simp, by simp, k1.hasDerivWithinAt, one_ne_zero,
      fun t ht => by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2, by simp⟩
  have rn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t ^ 2 * (1 - t) := fun t ht => mul_nonneg (sq_nonneg t) (by linarith [ht.2])
  have z0 : ∀ t : ℝ, t ^ 2 * (1 - t) = 0 → t - 2 * t ^ 2 = 0 → t = 0 := fun t h h' => by
    rcases mul_eq_zero.1 h with q | q
    · exact pow_eq_zero_iff two_ne_zero |>.1 q
    · have : t = 1 := by linarith
      subst this; norm_num at h'
  have d12 : DisjointOff (fun t : ℝ => (t : ℂ)) loopArc := fun s hs t ht e => by
    have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    simp only [loopArc, Complex.ofReal_re, Complex.ofReal_im] at a b
    have r := rn t ht
    exact ⟨by linarith [hs.1], z0 t (by linarith [hs.1]) b.symm⟩
  have hre : ∀ {a b : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b → ¬ SameRay ℝ a b := fun ha hb h => mt (sameRay_unit ha hb).1 h
  refine ⟨fun t => (t : ℂ), loopArc, fun t => conj (loopArc t), ⟨a1, a2, a3⟩, fun t ht => ⟨?_, hlt t ht, ?_⟩,
    ⟨d12, fun s hs t ht e => d12 s hs t ht ?_⟩, fun t ht h => ?_, ?_, ⟨?_, ?_, ?_⟩, hc, hc.asymm⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  · rw [Complex.norm_conj]; exact hlt t ht
  · have := congrArg conj e
    simpa using this
  · have h' : loopArc t = 0 := h.elim id fun q => by simpa using q
    have a := congrArg Complex.re h'
    have b := congrArg Complex.im h'
    simp only [loopArc, Complex.zero_re, Complex.zero_im, neg_eq_zero] at a b
    exact z0 t a b
  · apply Complex.ext
    · simp [loopArc]
    · simp [loopArc]; norm_num
  · exact hre (by simp) (by simp) fun h => by simpa using congrArg Complex.re h
  · exact hre (by simp) (by simp) fun h => by have := congrArg Complex.im h; norm_num at this
  · exact hre (by simp) (by simp) fun h => by simpa using congrArg Complex.re h

end ThreeArcs

end GX
