import Mathlib

/-!
# A compact space with a collared circle, the rest of which is an open disc, is a closed disc

Research target `T-bbs-s7-collared-disc` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N73 § 3), the general theorem; `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards the slab of `bbsprop:example`; no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only. The application to the closed hyperbolic parts of a HS-sphere is `GX/BBS/ClosedDiscs.lean`.

> Take an open deformation retract $M'\subset M$ with spacelike boundary such that
> $\partial_\pm C\subset\partial M'$. […] we get a spacetime $\hat M$ homeomorphic to
> $\Sigma\times\mathbb R$ (l.3053–3057)

`o` is the end `0` of `[0, 1[`; the closed unit disc is `Metric.closedBall (0 : ℂ) 1`.

## Main declarations

* **The theorem** `exists_homeo_closedBall`: `D` compact Hausdorff, `c : Circle × [0, 1[ → D` an open embedding, `D` less the circle `{c (u, 0)}` homeomorphic to `ℂ`. For every `t < 1` there is a homeomorphism `h` of `D` onto the closed unit disc with `h (c (u, x)) = (1 - x) u` for `x ≤ t`; so `h (c (u, 0)) = u`, and only the circle goes to the unit circle.
* `exists_homeo_extending`: with any homeomorphism `ψ` of the circle of `D` onto the unit circle, `h` extends `ψ`.
* **Tools.** `squeeze`, `exists_slide`: radial homeomorphisms of a normed space with support in a ball, slides of `[0, 1[`. `exists_extend`: a homeomorphism of an open piece, the identity off a compact set, extends by the identity. `IsCollar.step`, `IsCollar.exists_limit`: the limit collar.

## The proof

*The step.* `i : ℂ → D` is the open disc, `K_s` is `D` less `c (Circle × [0, s[)`, compact in `i(ℂ)`. For `t < s < 1`, `K_s` is in the image `P` of a closed ball of `ℂ`, and `P` does not meet `c (Circle × [0, τ[)` for some `τ > 0`. A slide `σ` along the collar, the identity on `K_s`, takes `P` off `c (Circle × [0, t])`. If `β` is a squeeze in the ball, `g = σ β σ⁻¹` is the identity on `c (Circle × [0, t])` and `g(K_s)` is as small as one likes, read in `ℂ` by `i`. The new collar is `g ∘ c`.
*The limit.* Iterate with `t_n → 1`: the collar `c_{n+1}` is `c_n` on `{x ≤ t_n}`, and the diameter in `ℂ` of the rest of `D` tends to `0`. So the `c_n` have a limit `C`, an open embedding, equal to `c` on `{x ≤ t}`, whose image is `D` less one point `x₀`. Then `C (u, x) ↦ (1 - x) u`, `x₀ ↦ 0` is a continuous bijection from `D` compact to the closed disc.
No annulus theorem, no Schoenflies theorem, no quotient `D/K`, no metric on `D` and no uniform limit of maps `D → D` is used.

## Hypothesis checklist

| the target | here |
|---|---|
| `D` compact Hausdorff | ✓ the same |
| `c : Circle × [0, 1[ → D` an open embedding | ✓ `IsOpenEmbedding c` |
| `D` less `c (Circle × {0})` homeomorphic to `ℂ` | ✓ the same |
| « a homeomorphism of `D` onto the closed unit disc that takes `c (u, 0)` to `u` » | ✓, and `c (u, x)` to `(1 - x) u` for `x ≤ t`, any `t < 1` |

## SCOPE (disclosed)

* **(a) Nothing on `bbsprop:example` itself**: no slab, no `M' ≃ₜ S × ℝ`. This is the first step of `T-bbs-s7-example-slab`.
* **(b) `h` is a homeomorphism only**: nothing is said on smoothness.
* **(c) A collar is a hypothesis, and cannot be left out**: the wedge of a sphere and a circle is compact Hausdorff, and less its circle it is homeomorphic to `ℂ`; it is not a closed disc, being disconnected by one point (by hand).
* **(d) `exists_homeo_extending` controls `h` on the circle only**, not near it; for a control near the circle use `exists_homeo_closedBall` with `t > 0`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology Metric

namespace GX.CollaredDisc

/-! ## 1. Radial squeezes -/

section Squeeze

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b R ρ : ℝ}

/-- The factor `a / (1 - ρ + a ρ)`; it is `1` at `ρ = 1`. -/
def factor (a ρ : ℝ) : ℝ := a / (1 - ρ + a * ρ)

theorem den_pos (ha : 0 < a) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 < 1 - ρ + a * ρ := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · nlinarith [mul_pos ha h]

/-- The radial map `x ↦ a x / (1 - ρ + a ρ)`, `ρ = ‖x‖ / R`, in the ball of radius `R`, the identity outside. -/
def squeezeFun (a R : ℝ) (x : E) : E := factor a (min (‖x‖ / R) 1) • x

theorem squeezeFun_of_le (ha : 0 < a) (hR : 0 < R) {x : E} (h : R ≤ ‖x‖) : squeezeFun a R x = x := by
  rw [squeezeFun, min_eq_right ((one_le_div hR).2 h), factor]
  rw [show 1 - 1 + a * 1 = a by ring, div_self ha.ne', one_smul]

theorem norm_squeezeFun (ha : 0 < a) (hR : 0 < R) {x : E} (h : ‖x‖ ≤ R) : ‖squeezeFun a R x‖ / R = a * (‖x‖ / R) / (1 - ‖x‖ / R + a * (‖x‖ / R)) := by
  have h1 : ‖x‖ / R ≤ 1 := (div_le_one hR).2 h
  have h2 := den_pos ha (by positivity : 0 ≤ ‖x‖ / R) h1
  rw [squeezeFun, min_eq_left h1, norm_smul, factor, Real.norm_of_nonneg (div_pos ha h2).le]
  ring

theorem squeezeFun_comp (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) (x : E) : squeezeFun b R (squeezeFun a R x) = squeezeFun (b * a) R x := by
  rcases le_total R ‖x‖ with h | h
  · rw [squeezeFun_of_le ha hR h, squeezeFun_of_le hb hR h, squeezeFun_of_le (mul_pos hb ha) hR h]
  · have h0 : 0 ≤ ‖x‖ / R := by positivity
    have h1 : ‖x‖ / R ≤ 1 := (div_le_one hR).2 h
    have h2 := den_pos ha h0 h1
    have h3 := den_pos (mul_pos hb ha) h0 h1
    have h4 := norm_squeezeFun ha hR h
    have h5 : a * (‖x‖ / R) / (1 - ‖x‖ / R + a * (‖x‖ / R)) ≤ 1 := by rw [div_le_one h2]; linarith
    have h6 := den_pos hb (by positivity : 0 ≤ a * (‖x‖ / R) / (1 - ‖x‖ / R + a * (‖x‖ / R))) h5
    rw [squeezeFun, h4, min_eq_left h5, squeezeFun, squeezeFun, min_eq_left h1, smul_smul]
    congr 1
    generalize ‖x‖ / R = r at *
    have h7 : 1 - a * r / (1 - r + a * r) + b * (a * r / (1 - r + a * r)) = (1 - r + b * a * r) / (1 - r + a * r) := by
      field_simp; ring
    rw [factor, factor, factor, h7, div_div_eq_mul_div, div_mul_div_comm, mul_comm (1 - r + b * a * r), mul_assoc b, mul_comm (1 - r + a * r) a, ← mul_assoc b, mul_comm (1 - r + a * r) (1 - r + b * a * r), mul_div_mul_right _ _ h2.ne']

theorem squeezeFun_one (R : ℝ) (x : E) : squeezeFun 1 R x = x := by
  rw [squeezeFun, factor]; norm_num

theorem continuous_squeezeFun (ha : 0 < a) (hR : 0 < R) : Continuous (squeezeFun a R : E → E) := by
  refine Continuous.smul (continuous_const.div (by fun_prop) fun x => ?_) continuous_id
  exact (den_pos ha (le_min (by positivity) zero_le_one) (min_le_right _ _)).ne'

/-- The squeeze is a homeomorphism, the identity off the ball of radius `R`. -/
def squeeze (ha : 0 < a) (hR : 0 < R) : E ≃ₜ E where
  toFun := squeezeFun a R
  invFun := squeezeFun a⁻¹ R
  left_inv x := by rw [squeezeFun_comp ha (inv_pos.2 ha) hR, inv_mul_cancel₀ ha.ne', squeezeFun_one R]
  right_inv x := by rw [squeezeFun_comp (inv_pos.2 ha) ha hR, mul_inv_cancel₀ ha.ne', squeezeFun_one R]
  continuous_toFun := continuous_squeezeFun ha hR
  continuous_invFun := continuous_squeezeFun (inv_pos.2 ha) hR

/-- A squeeze takes a smaller ball into a ball as small as one likes. -/
theorem exists_squeeze_small {R' η : ℝ} (hR : 0 < R) (hRR : R' < R) (hη : 0 < η) : ∃ (b : ℝ) (_ : 0 < b), ∀ x : E, ‖x‖ ≤ R' → ‖squeezeFun b R x‖ < η := by
  have hd : 0 < 1 - R' / R := by rw [sub_pos, div_lt_one hR]; exact hRR
  refine ⟨η / R * (1 - R' / R) / 2, by positivity, fun x hx => ?_⟩
  set b := η / R * (1 - R' / R) / 2 with hb
  have hb0 : 0 < b := by positivity
  have h1 := norm_squeezeFun (x := x) hb0 hR (hx.trans hRR.le)
  have h0 : 0 ≤ ‖x‖ / R := by positivity
  have h2 : ‖x‖ / R ≤ R' / R := by gcongr
  have h3 : b * (‖x‖ / R) / (1 - ‖x‖ / R + b * (‖x‖ / R)) < η / R := by
    have h5 : 0 < η / R := by positivity
    rw [div_lt_iff₀ (den_pos hb0 h0 (by linarith))]
    have h6 : b * (‖x‖ / R) ≤ b := by nlinarith
    have h7 : η / R * (1 - R' / R) ≤ η / R * (1 - ‖x‖ / R + b * (‖x‖ / R)) := by
      apply mul_le_mul_of_nonneg_left _ h5.le
      nlinarith [mul_nonneg hb0.le h0]
    have h8 : 0 < η / R * (1 - R' / R) := by positivity
    linarith
  rw [← h1] at h3
  exact (div_lt_div_iff_of_pos_right hR).1 h3

/-- The end `0` of `[0, 1[`. -/
def o : Ico (0 : ℝ) 1 := ⟨0, le_rfl, one_pos⟩

/-- **A slide of `[0, 1[`**: the identity on `[s, 1[`, sending `[τ, 1[` into `[m, 1[`. -/
theorem exists_slide {τ m s : ℝ} (hτ : 0 < τ) (hτs : τ < s) (hm : 0 < m) (hms : m < s) (hs : s < 1) :
    ∃ Λ : Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) 1, Λ o = o ∧ (∀ x : Ico (0 : ℝ) 1, s ≤ (x : ℝ) → Λ x = x) ∧ (∀ x : Ico (0 : ℝ) 1, τ ≤ (x : ℝ) → m ≤ (Λ x : ℝ)) := by
  have hs0 : 0 < s := hm.trans hms
  have key : ∀ {a : ℝ}, 0 < a → ∀ x : ℝ, x ∈ Ico (0 : ℝ) 1 → squeezeFun a s x ∈ Ico (0 : ℝ) 1 := fun {a} ha x hx => by
    refine ⟨?_, ?_⟩
    · exact mul_nonneg (div_pos ha (den_pos ha (le_min (by positivity) zero_le_one) (min_le_right _ _))).le hx.1
    · rcases le_total s ‖x‖ with h | h
      · rw [squeezeFun_of_le ha hs0 h]; exact hx.2
      · have h1 := norm_squeezeFun ha hs0 h
        have h2 : ‖squeezeFun a s x‖ / s ≤ 1 := by
          have h3 : ‖x‖ / s ≤ 1 := (div_le_one hs0).2 h
          rw [h1, div_le_one (den_pos ha (by positivity) h3)]; linarith
        exact ((le_abs_self _).trans ((div_le_one hs0).1 h2)).trans_lt hs
  set a := (m / s) * (1 - τ / s) / ((τ / s) * (1 - m / s)) with ha
  have e1 : 0 < 1 - τ / s := by rw [sub_pos, div_lt_one hs0]; exact hτs
  have e2 : 0 < 1 - m / s := by rw [sub_pos, div_lt_one hs0]; exact hms
  have ha0 : 0 < a := by positivity
  refine ⟨(squeeze ha0 hs0).subtype fun x => ⟨key ha0 x, fun h => ?_⟩, Subtype.ext (show squeezeFun a s (0 : ℝ) = 0 from smul_zero _), fun x hx => Subtype.ext ?_, fun x hx => ?_⟩
  · have := key (inv_pos.2 ha0) _ h
    rwa [show squeezeFun a⁻¹ s ((squeeze ha0 hs0) x) = x from (squeeze ha0 hs0).symm_apply_apply x] at this
  · exact squeezeFun_of_le ha0 hs0 (hx.trans (le_abs_self _))
  · show m ≤ squeezeFun a s (x : ℝ)
    rcases le_total s ‖(x : ℝ)‖ with h | h
    · rw [squeezeFun_of_le ha0 hs0 h]
      rw [Real.norm_of_nonneg x.2.1] at h
      linarith
    · have h1 := norm_squeezeFun ha0 hs0 h
      rw [Real.norm_of_nonneg (key ha0 x x.2).1, Real.norm_of_nonneg x.2.1] at h1
      rw [Real.norm_of_nonneg x.2.1] at h
      have h3 : (x : ℝ) / s ≤ 1 := (div_le_one hs0).2 h
      have h4 : τ / s ≤ x / s := by gcongr
      have h5 : m / s ≤ squeezeFun a s (x : ℝ) / s := by
        rw [h1, le_div_iff₀ (den_pos ha0 (by have := x.2.1; positivity) h3)]
        have h6 : a * (τ / s) * (1 - m / s) = m / s * (1 - τ / s) := by rw [mul_assoc, ha, div_mul_cancel₀]; positivity
        have h7 : a * (τ / s) * (1 - m / s) ≤ a * (x / s) * (1 - m / s) := by gcongr
        have h8 : m / s * (1 - x / s) ≤ m / s * (1 - τ / s) := by gcongr
        nlinarith
      exact (div_le_div_iff_of_pos_right hs0).1 h5

end Squeeze

/-! ## 2. Extension by the identity -/

section Extend

variable {Y D : Type*} [TopologicalSpace Y] [TopologicalSpace D] {i : Y → D}

theorem continuous_extend [T2Space D] (hi : IsOpenEmbedding i) {k : Y → Y} (hk : Continuous k) {Q : Set Y} (hQ : IsCompact Q) (hid : ∀ y ∉ Q, k y = y) : Continuous (Function.extend i (i ∘ k) id) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range i
  · obtain ⟨y, rfl⟩ := hx
    rw [← hi.continuousAt_iff, show Function.extend i (i ∘ k) id ∘ i = i ∘ k from funext fun y => hi.injective.extend_apply _ _ y]
    exact (hi.continuous.comp hk).continuousAt
  · have h1 : (i '' Q)ᶜ ∈ 𝓝 x := (hQ.image hi.continuous).isClosed.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)
    refine (continuousAt_id (x := x)).congr (eventually_of_mem h1 fun z hz => ?_)
    by_cases hz' : z ∈ range i
    · obtain ⟨y, rfl⟩ := hz'
      rw [hi.injective.extend_apply, Function.comp_apply, hid y fun h => hz ⟨y, h, rfl⟩]; rfl
    · rw [Function.extend_apply' _ _ _ hz']

/-- **A homeomorphism of an open piece of a Hausdorff space, the identity off a compact set, extends by the identity.** -/
theorem exists_extend [T2Space D] (hi : IsOpenEmbedding i) (h : Y ≃ₜ Y) {Q : Set Y} (hQ : IsCompact Q) (hid : ∀ y ∉ Q, h y = y) : ∃ H : D ≃ₜ D, (∀ y, H (i y) = i (h y)) ∧ ∀ x ∉ range i, H x = x := by
  have e1 : ∀ (k : Y → Y) y, Function.extend i (i ∘ k) id (i y) = i (k y) := fun k y => hi.injective.extend_apply _ _ y
  have e2 : ∀ (k : Y → Y) x, x ∉ range i → Function.extend i (i ∘ k) id x = x := fun k x hx => Function.extend_apply' _ _ _ hx
  have inv : ∀ k k' : Y → Y, (∀ y, k' (k y) = y) → ∀ x, Function.extend i (i ∘ k') id (Function.extend i (i ∘ k) id x) = x := fun k k' hkk x => by
    by_cases hx : x ∈ range i
    · obtain ⟨y, rfl⟩ := hx
      rw [e1, e1, hkk]
    · rw [e2 k x hx, e2 k' x hx]
  exact ⟨{ toFun := Function.extend i (i ∘ h) id, invFun := Function.extend i (i ∘ h.symm) id
           left_inv := inv _ _ h.symm_apply_apply, right_inv := inv _ _ h.apply_symm_apply
           continuous_toFun := continuous_extend hi h.continuous hQ hid
           continuous_invFun := continuous_extend hi h.symm.continuous hQ fun y hy => (h.symm_apply_eq).2 (hid y hy).symm }, e1 h, e2 h⟩

end Extend

/-! ## 3. Collars -/

section Collar

variable {D : Type*} [TopologicalSpace D] {i : ℂ → D} {c : Circle × Ico (0 : ℝ) 1 → D}

/-- **A collar**, `i : ℂ → D` being the open disc: an open embedding `c` of `Circle × [0, 1[` whose circle `c (u, 0)` is the complement of `i(ℂ)`. -/
structure IsCollar (i : ℂ → D) (c : Circle × Ico (0 : ℝ) 1 → D) : Prop where
  emb : IsOpenEmbedding c
  mem_range : ∀ x, x ∈ range i ↔ ∀ u, x ≠ c (u, o)

theorem isCompact_le {s : ℝ} (hs : s < 1) : IsCompact {p : Circle × Ico (0 : ℝ) 1 | (p.2 : ℝ) ≤ s} := by
  have h1 : IsCompact {x : Ico (0 : ℝ) 1 | (x : ℝ) ≤ s} := by
    rw [Subtype.isCompact_iff]
    convert isCompact_Icc (a := (0 : ℝ)) (b := s) using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · intro hx; exact ⟨⟨x, hx.1, hx.2.trans_lt hs⟩, hx.2, rfl⟩
  convert (isCompact_univ (X := Circle)).prod h1 using 1
  ext p; simp

theorem isOpen_lt (s : ℝ) : IsOpen {p : Circle × Ico (0 : ℝ) 1 | (p.2 : ℝ) < s} :=
  _root_.isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const

/-- **The step**: a collar can be changed off `{x ≤ t}` so that the rest of `D` is small in the disc. -/
theorem IsCollar.step [CompactSpace D] [T2Space D] (hi : IsOpenEmbedding i) (hc : IsCollar i c) {t ε : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) (hε : 0 < ε) :
    ∃ (c' : Circle × Ico (0 : ℝ) 1 → D) (s : ℝ), IsCollar i c' ∧ t < s ∧ 1 - ε < s ∧ s < 1 ∧ (∀ p, (p.2 : ℝ) ≤ t → c' p = c p) ∧
      ∃ z, ∀ w, i w ∉ c' '' {p | (p.2 : ℝ) < s} → dist w z < ε := by
  obtain ⟨s, hs, hs1⟩ := exists_between (max_lt h1 (by linarith : 1 - ε < 1))
  have hts := (le_max_left _ _).trans_lt hs
  obtain ⟨m, htm, hms⟩ := exists_between hts
  have hs0 : 0 < s := h0.trans_lt hts
  -- the compact rest, in a ball
  have hK : IsCompact (c '' {p | (p.2 : ℝ) < s})ᶜ := (hc.emb.isOpenMap _ (isOpen_lt s)).isClosed_compl.isCompact
  have hKi : (c '' {p | (p.2 : ℝ) < s})ᶜ ⊆ range i := fun x hx => (hc.mem_range x).2 fun u hu => hx ⟨(u, o), hs0, hu.symm⟩
  obtain ⟨R', hR'⟩ := (hi.isInducing.isCompact_preimage' hK hKi).isBounded.subset_closedBall 0
  set R := |R'| + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRR : |R'| < R := by linarith
  have hP : IsCompact (i '' closedBall 0 R) := (isCompact_closedBall _ _).image hi.continuous
  obtain ⟨τ, hτ, hτs, hτP⟩ : ∃ τ, 0 < τ ∧ τ < s ∧ ∀ p : Circle × Ico (0 : ℝ) 1, (p.2 : ℝ) < τ → c p ∉ i '' closedBall 0 R := by
    obtain ⟨U, V, -, hV, hU, hoV, hUV⟩ := generalized_tube_lemma (isCompact_univ (X := Circle)) (isCompact_singleton (x := o)) (n := c ⁻¹' (i '' closedBall 0 R)ᶜ)
      (hP.isClosed.isOpen_compl.preimage hc.emb.continuous) (by
        rintro ⟨u, x⟩ ⟨-, hx⟩ ⟨w, -, hw⟩
        obtain rfl : x = o := hx
        exact (hc.mem_range _).1 ⟨w, rfl⟩ u hw)
    obtain ⟨τ, hτ, h⟩ := Metric.isOpen_iff.1 hV o (hoV rfl)
    refine ⟨min τ (s / 2), lt_min hτ (by linarith), (min_le_right _ _).trans_lt (by linarith), fun p hp => hUV ⟨hU trivial, h ?_⟩⟩
    show |(p.2 : ℝ) - 0| < τ
    rw [sub_zero, abs_of_nonneg p.2.2.1]
    exact hp.trans_le (min_le_left _ _)
  -- the slide
  obtain ⟨Λ, hΛo, hΛs, hΛτ⟩ := exists_slide hτ hτs (h0.trans_lt htm) hms hs1
  obtain ⟨σ, hσ, hσ'⟩ := exists_extend hc.emb ((Homeomorph.refl Circle).prodCongr Λ) (isCompact_le hs1) fun p hp => Prod.ext rfl (hΛs p.2 (not_le.1 hp).le)
  have hσc : ∀ u x, σ (c (u, x)) = c (u, Λ x) := fun u x => hσ (u, x)
  have hΛt : ∀ x, (Λ x : ℝ) ≤ t → (x : ℝ) < τ := fun x hx => by
    by_contra h
    linarith [hΛτ x (not_lt.1 h)]
  have hσK : ∀ x ∉ c '' {p | (p.2 : ℝ) < s}, σ x = x := fun x hx => by
    by_cases h : x ∈ range c
    · obtain ⟨⟨u, y⟩, rfl⟩ := h
      rw [hσc, hΛs y (not_lt.1 fun h' => hx ⟨_, h', rfl⟩)]
    · exact hσ' x h
  -- the squeeze, in the disc
  obtain ⟨z, hz⟩ : σ (i 0) ∈ range i := (hc.mem_range _).2 fun u hu => by
    refine (hc.mem_range (i 0)).1 ⟨0, rfl⟩ u (σ.injective ?_)
    rw [hu, hσc, hΛo]
  obtain ⟨η, hη, hηz⟩ : ∃ η > 0, ∀ y : ℂ, ‖y‖ < η → σ (i y) ∈ i '' ball z ε := by
    have h2 : (fun y => σ (i y)) ⁻¹' (i '' ball z ε) ∈ 𝓝 (0 : ℂ) :=
      ((hi.isOpenMap _ isOpen_ball).preimage (σ.continuous.comp hi.continuous)).mem_nhds ⟨z, mem_ball_self hε, hz⟩
    obtain ⟨η, hη, h⟩ := Metric.mem_nhds_iff.1 h2
    exact ⟨η, hη, fun y hy => h (mem_ball_zero_iff.2 hy)⟩
  obtain ⟨b, hb, hbη⟩ := exists_squeeze_small (E := ℂ) hR0 hRR hη
  obtain ⟨β, hβ, hβ'⟩ := exists_extend hi (squeeze hb hR0) (isCompact_closedBall (0 : ℂ) R) fun y hy =>
    squeezeFun_of_le hb hR0 (by rw [mem_closedBall_zero_iff, not_le] at hy; exact hy.le)
  have hβP : ∀ x ∉ i '' closedBall 0 R, β x = x := fun x hx => by
    by_cases h : x ∈ range i
    · obtain ⟨y, rfl⟩ := h
      rw [hβ]
      refine congrArg i (squeezeFun_of_le hb hR0 ?_)
      by_contra h'
      exact hx ⟨y, mem_closedBall_zero_iff.2 (not_le.1 h').le, rfl⟩
    · exact hβ' x h
  set g : D ≃ₜ D := (σ.symm.trans β).trans σ with hg
  have hgx : ∀ x, g x = σ (β (σ.symm x)) := fun _ => rfl
  have hgt : ∀ p, (p.2 : ℝ) ≤ t → g (c p) = c p := fun p hp => by
    have h2 : σ.symm (c p) = c (p.1, Λ.symm p.2) := by rw [σ.symm_apply_eq, hσc, Λ.apply_symm_apply]
    have h3 : β (σ.symm (c p)) = σ.symm (c p) := by
      refine hβP _ ?_
      rw [h2]
      exact hτP _ (hΛt _ (by rwa [Λ.apply_symm_apply]))
    rw [hgx, h3, σ.apply_symm_apply]
  refine ⟨g ∘ c, s, ⟨g.isOpenEmbedding.comp hc.emb, fun x => ?_⟩, hts, (le_max_right _ _).trans_lt hs, hs1, hgt, z, fun w hw => ?_⟩
  · rw [hc.mem_range]
    exact forall_congr' fun u => by rw [Function.comp_apply, hgt (u, o) h0]
  · obtain ⟨x, hx⟩ := g.surjective (i w)
    have hxK : x ∉ c '' {p | (p.2 : ℝ) < s} := by
      rintro ⟨p, hp, rfl⟩
      exact hw ⟨p, hp, hx⟩
    obtain ⟨v, rfl⟩ := hKi hxK
    have h2 : σ.symm (i v) = i v := by rw [σ.symm_apply_eq, hσK _ hxK]
    rw [hgx, h2, hβ] at hx
    have h3 : ‖v‖ ≤ |R'| := (mem_closedBall_zero_iff.1 (hR' hxK)).trans (le_abs_self _)
    obtain ⟨w', hw', h4⟩ := hηz _ (hbη v h3)
    have h5 : i w' = i w := h4.trans hx
    rw [← hi.injective h5]
    exact hw'

/-! ## 4. The limit collar and the theorem -/

/-- `(u, x) ↦ (1 - x) u`, from the cylinder to the closed unit disc. -/
def polar (p : Circle × Ico (0 : ℝ) 1) : closedBall (0 : ℂ) 1 :=
  ⟨(1 - (p.2 : ℝ)) • (p.1 : ℂ), by
    have h1 := p.2.2.1; have h2 := p.2.2.2
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith)]; linarith⟩

theorem coe_polar (p : Circle × Ico (0 : ℝ) 1) : (polar p : ℂ) = (1 - (p.2 : ℝ)) • (p.1 : ℂ) := rfl

theorem norm_polar (p : Circle × Ico (0 : ℝ) 1) : ‖(polar p : ℂ)‖ = 1 - p.2 := by
  rw [coe_polar, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by linarith [p.2.2.2])]

theorem continuous_polar : Continuous polar := by
  unfold polar; fun_prop

theorem polar_injective : Function.Injective polar := fun p q h => by
  have h1 : (polar p : ℂ) = polar q := congrArg _ h
  have h2 : (p.2 : ℝ) = q.2 := by have := congrArg norm h1; rw [norm_polar, norm_polar] at this; linarith
  rw [coe_polar, coe_polar, h2] at h1
  have h3 : (1 - (q.2 : ℝ)) ≠ 0 := by have := q.2.2.2; linarith
  exact Prod.ext (Circle.coe_injective (smul_right_injective ℂ h3 h1)) (Subtype.ext h2)

theorem exists_polar_eq {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) ≠ 0) : ∃ p, polar p = z := by
  have h1 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
  have h2 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  refine ⟨(⟨‖(z : ℂ)‖⁻¹ • (z : ℂ), ?_⟩, ⟨1 - ‖(z : ℂ)‖, by linarith, by linarith⟩), Subtype.ext ?_⟩
  · rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h1.ne']
  · rw [coe_polar]
    show (1 - (1 - ‖(z : ℂ)‖)) • (‖(z : ℂ)‖⁻¹ • (z : ℂ)) = z
    rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-- **The limit collar**: it is `c` on `{x ≤ t}`, and its image is `D` less one point. -/
theorem IsCollar.exists_limit [CompactSpace D] [T2Space D] (hi : IsOpenEmbedding i) (hc : IsCollar i c) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ (C : Circle × Ico (0 : ℝ) 1 → D) (x₀ : D), IsOpenEmbedding C ∧ range C = {x₀}ᶜ ∧ ∀ p, (p.2 : ℝ) ≤ t → C p = c p := by
  have st : ∀ (n : ℕ) (q : {q : (Circle × Ico (0 : ℝ) 1 → D) × ℝ // IsCollar i q.1 ∧ 0 ≤ q.2 ∧ q.2 < 1}),
      ∃ q' : {q : (Circle × Ico (0 : ℝ) 1 → D) × ℝ // IsCollar i q.1 ∧ 0 ≤ q.2 ∧ q.2 < 1}, q.1.2 < q'.1.2 ∧ 1 - 1 / ((n : ℝ) + 1) < q'.1.2 ∧
        (∀ p, (p.2 : ℝ) ≤ q.1.2 → q'.1.1 p = q.1.1 p) ∧ ∃ z, ∀ w, i w ∉ q'.1.1 '' {p | (p.2 : ℝ) < q'.1.2} → dist w z < 1 / ((n : ℝ) + 1) := by
    rintro n ⟨⟨c, t⟩, h1, h2, h3⟩
    obtain ⟨c', s, k1, k2, k3, k4, k5, k6⟩ := h1.step hi h2 h3 (Nat.one_div_pos_of_nat (n := n) (α := ℝ))
    exact ⟨⟨(c', s), k1, h2.trans k2.le, k4⟩, k2, k3, k5, k6⟩
  choose f f1 f2 f3 f4 using st
  let q : ℕ → {q : (Circle × Ico (0 : ℝ) 1 → D) × ℝ // IsCollar i q.1 ∧ 0 ≤ q.2 ∧ q.2 < 1} := fun n => Nat.rec ⟨(c, t), hc, h0, h1⟩ f n
  let k : ℕ → Circle × Ico (0 : ℝ) 1 → D := fun n => (q n).1.1
  let T : ℕ → ℝ := fun n => (q n).1.2
  have hk : ∀ n, IsCollar i (k n) := fun n => (q n).2.1
  have hT1 : ∀ n, T n < 1 := fun n => (q n).2.2.2
  have hT : StrictMono T := strictMono_nat_of_lt_succ fun n => f1 n (q n)
  have hlim : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < T (n + 1) := fun n => f2 n (q n)
  have hstep : ∀ n p, (p.2 : ℝ) ≤ T n → k (n + 1) p = k n p := fun n => f3 n (q n)
  have hsmall : ∀ n, ∃ z, ∀ w, i w ∉ k (n + 1) '' {p | (p.2 : ℝ) < T (n + 1)} → dist w z < 1 / ((n : ℝ) + 1) := fun n => f4 n (q n)
  have hagree : ∀ m n, m ≤ n → ∀ p, (p.2 : ℝ) ≤ T m → k n p = k m p := fun m n hmn p hp => by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => rw [hstep n p (hp.trans (hT.monotone hmn)), ih]
  have hex : ∀ p : Circle × Ico (0 : ℝ) 1, ∃ n, (p.2 : ℝ) < T n := fun p => by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 p.2.2.2)
    exact ⟨n + 1, by linarith [hlim n]⟩
  classical
  let C : Circle × Ico (0 : ℝ) 1 → D := fun p => k (Nat.find (hex p)) p
  have hC : ∀ n p, (p.2 : ℝ) ≤ T n → C p = k n p := fun n p hp => by
    have h2 := (Nat.find_spec (hex p)).le
    rcases le_total (Nat.find (hex p)) n with h | h
    · exact (hagree _ _ h p h2).symm
    · exact hagree _ _ h p hp
  have himg : ∀ n, C '' {p | (p.2 : ℝ) < T n} = k n '' {p | (p.2 : ℝ) < T n} := fun n => image_congr fun p hp => hC n p (le_of_lt hp)
  have hev : ∀ n p, (p.2 : ℝ) < T n → C =ᶠ[𝓝 p] k n := fun n p hp => eventually_of_mem ((isOpen_lt (T n)).mem_nhds hp) fun p' hp' => hC n p' (le_of_lt hp')
  have hCo : IsOpenEmbedding C := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuous_iff_continuousAt.2 fun p => ?_
      obtain ⟨n, hn⟩ := hex p
      exact ((hk n).emb.continuous.continuousAt).congr (hev n p hn).symm
    · intro p p' h
      obtain ⟨n, hn⟩ := hex p
      obtain ⟨n', hn'⟩ := hex p'
      rw [hC (max n n') p (hn.le.trans (hT.monotone (le_max_left _ _))), hC (max n n') p' (hn'.le.trans (hT.monotone (le_max_right _ _)))] at h
      exact (hk _).emb.injective h
    · refine isOpenMap_iff_nhds_le.2 fun p => ?_
      obtain ⟨n, hn⟩ := hex p
      rw [hC n p hn.le, map_congr (hev n p hn)]
      exact (hk n).emb.isOpenMap.nhds_le p
  have hrange : ∀ x, x ∉ range C ↔ ∀ n, x ∉ k n '' {p | (p.2 : ℝ) < T n} := fun x => by
    constructor
    · intro h n hn
      rw [← himg] at hn
      exact h (image_subset_range _ _ hn)
    · rintro h ⟨p, rfl⟩
      obtain ⟨n, hn⟩ := hex p
      exact h n (himg n ▸ ⟨p, hn, rfl⟩)
  -- one point is left
  obtain ⟨x₀, hx₀⟩ : (⋂ n, (k n '' {p | (p.2 : ℝ) < T n})ᶜ).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun n => ?_) (fun n => ?_)
      ((hk 0).emb.isOpenMap _ (isOpen_lt _)).isClosed_compl.isCompact fun n => ((hk n).emb.isOpenMap _ (isOpen_lt _)).isClosed_compl
    · refine compl_subset_compl.2 ?_
      rw [← himg n, ← himg (n + 1)]
      exact image_mono fun p hp => lt_trans hp (hT n.lt_succ_self)
    · refine ⟨k n (1, ⟨T n, (q n).2.2.1, hT1 n⟩), ?_⟩
      rintro ⟨p, hp, h⟩
      rw [(hk n).emb.injective h] at hp
      exact lt_irrefl (T n) hp
  have hx₀' : x₀ ∉ range C := (hrange x₀).2 fun n => mem_iInter.1 hx₀ n
  refine ⟨C, x₀, hCo, ?_, fun p hp => hC 0 p hp⟩
  refine Subset.antisymm (fun x hx h => hx₀' (mem_singleton_iff.1 h ▸ hx)) fun x hx => ?_
  by_contra hxC
  have hin : ∀ y ∉ range C, y ∈ range i := fun y hy => ((hk 0).mem_range y).2 fun u hu => hy ⟨(u, o), (hC 0 _ h0).trans hu.symm⟩
  obtain ⟨w, rfl⟩ := hin x hxC
  obtain ⟨w₀, rfl⟩ := hin x₀ hx₀'
  refine hx (congrArg i (eq_of_dist_eq_zero (le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg)))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨z, hz⟩ := hsmall n
  have h2 := hz w ((hrange _).1 hxC (n + 1))
  have h3 := hz w₀ ((hrange _).1 hx₀' (n + 1))
  linarith [dist_triangle_right w w₀ z]

/-- **A compact Hausdorff space with a collared circle, the rest of which is an open disc, is a closed disc.** `D` is compact Hausdorff, `c : Circle × [0, 1[ → D` an open embedding, and `D` less the circle `c (u, 0)` is homeomorphic to `ℂ`. Then for every `t < 1` there is a homeomorphism of `D` onto the closed unit disc which is `c (u, x) ↦ (1 - x) u` for `x ≤ t`; in particular it takes `c (u, 0)` to `u`, and only these points to the unit circle. -/
theorem exists_homeo_closedBall [CompactSpace D] [T2Space D] (hc : IsOpenEmbedding c) (hD : Nonempty (((range fun u => c (u, o))ᶜ : Set D) ≃ₜ ℂ)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ∃ h : D ≃ₜ closedBall (0 : ℂ) 1, (∀ p, (p.2 : ℝ) ≤ t → (h (c p) : ℂ) = (1 - (p.2 : ℝ)) • (p.1 : ℂ)) ∧ (∀ u, (h (c (u, o)) : ℂ) = u) ∧ ∀ x, ‖(h x : ℂ)‖ = 1 ↔ ∃ u, x = c (u, o) := by
  obtain ⟨φ⟩ := hD
  have hcl : IsClosed (range fun u => c (u, o)) := (isCompact_range (hc.continuous.comp (by fun_prop))).isClosed
  have hi : IsOpenEmbedding (fun w => (φ.symm w : D)) := hcl.isOpen_compl.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
  have hcol : IsCollar (fun w => (φ.symm w : D)) c := by
    refine ⟨hc, fun x => ?_⟩
    have e : range (fun w => (φ.symm w : D)) = (range fun u => c (u, o))ᶜ := by
      rw [show (fun w => (φ.symm w : D)) = Subtype.val ∘ φ.symm from rfl, φ.symm.surjective.range_comp, Subtype.range_coe]
    rw [e]
    exact ⟨fun h u hu => h ⟨u, hu.symm⟩, fun h ⟨u, hu⟩ => h u hu.symm⟩
  obtain ⟨C, x₀, hC, hr, hCc⟩ := hcol.exists_limit hi h0 h1
  have hx₀ : x₀ ∉ range C := by rw [hr]; simp
  have cases : ∀ x, (∃ p, x = C p) ∨ x = x₀ := fun x => by
    by_cases h : x = x₀
    · exact Or.inr h
    · have h2 : x ∈ range C := by rw [hr]; exact h
      obtain ⟨p, hp⟩ := h2
      exact Or.inl ⟨p, hp.symm⟩
  let z₀ : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set g : D → closedBall (0 : ℂ) 1 := Function.extend C polar fun _ => z₀ with hg
  have g1 : ∀ p, g (C p) = polar p := fun p => hC.injective.extend_apply _ _ p
  have g2 : g x₀ = z₀ := Function.extend_apply' _ _ _ hx₀
  have hpol : ∀ p, polar p ≠ z₀ := fun p h => by
    have h2 : ‖(polar p : ℂ)‖ = 0 := by rw [h]; exact norm_zero
    rw [norm_polar] at h2
    linarith [p.2.2.2]
  have hbij : Function.Bijective g := by
    constructor
    · intro x y h
      rcases cases x with ⟨p, rfl⟩ | rfl <;> rcases cases y with ⟨p', rfl⟩ | rfl
      · rw [g1, g1] at h; rw [polar_injective h]
      · rw [g1, g2] at h; exact absurd h (hpol p)
      · rw [g1, g2] at h; exact absurd h.symm (hpol p')
      · rfl
    · intro z
      by_cases hz : (z : ℂ) = 0
      · exact ⟨x₀, g2.trans (Subtype.ext hz.symm)⟩
      · obtain ⟨p, hp⟩ := exists_polar_eq hz
        exact ⟨C p, (g1 p).trans hp⟩
  have hcont : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases cases x with ⟨p, rfl⟩ | rfl
    · rw [← hC.continuousAt_iff, show g ∘ C = polar from funext g1]
      exact continuous_polar.continuousAt
    · rw [ContinuousAt, g2, Metric.tendsto_nhds]
      intro ε hε
      have h2 : (C '' {p | (p.2 : ℝ) ≤ 1 - ε / 2})ᶜ ∈ 𝓝 x :=
        ((isCompact_le (by linarith)).image hC.continuous).isClosed.isOpen_compl.mem_nhds fun h => hx₀ (image_subset_range _ _ h)
      refine eventually_of_mem h2 fun y hy => ?_
      rcases cases y with ⟨p, rfl⟩ | rfl
      · have h3 : ¬ (p.2 : ℝ) ≤ 1 - ε / 2 := fun h => hy ⟨p, h, rfl⟩
        rw [g1, Subtype.dist_eq, dist_zero_right, norm_polar]
        linarith [not_le.1 h3]
      · rw [g2, dist_self]; exact hε
  have hu : ∀ u, g (c (u, o)) = polar (u, o) := fun u => by rw [← hCc (u, o) h0, g1]
  refine ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij), fun p hp => ?_, fun u => ?_, fun x => ?_⟩
  · show (g (c p) : ℂ) = _
    rw [← hCc p hp, g1, coe_polar]
  · show (g (c (u, o)) : ℂ) = _
    rw [hu, coe_polar]; simp [o]
  · show ‖(g x : ℂ)‖ = 1 ↔ _
    constructor
    · intro h
      rcases cases x with ⟨⟨u, y⟩, rfl⟩ | rfl
      · rw [g1, norm_polar] at h
        obtain rfl : y = o := Subtype.ext (by show (y : ℝ) = 0; have h' : 1 - (y : ℝ) = 1 := h; linarith)
        exact ⟨u, hCc _ h0⟩
      · rw [g2, show ((z₀ : closedBall (0 : ℂ) 1) : ℂ) = 0 from rfl, norm_zero] at h
        exact absurd h zero_ne_one
    · rintro ⟨u, rfl⟩
      rw [hu, norm_polar]; simp [o]

/-- **The same with any coordinate `ψ` on the circle**: the homeomorphism extends `ψ`. -/
theorem exists_homeo_extending [CompactSpace D] [T2Space D] (hc : IsOpenEmbedding c) {Z : Set D} (hZ : range (fun u => c (u, o)) = Z) (hD : Nonempty ((Zᶜ : Set D) ≃ₜ ℂ)) (ψ : Z ≃ₜ Circle) :
    ∃ h : D ≃ₜ closedBall (0 : ℂ) 1, (∀ z : Z, (h z : ℂ) = ψ z) ∧ ∀ x, ‖(h x : ℂ)‖ = 1 ↔ x ∈ Z := by
  subst hZ
  -- the coordinate of the collar on its circle, compared with `ψ`
  let k : Circle ≃ₜ Circle := Homeomorph.trans (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (fun u => c (u, o)) fun u v h => congrArg Prod.fst (hc.injective h))
    ((hc.continuous.comp (by fun_prop : Continuous fun u : Circle => (u, o))).subtype_mk _)) ψ
  have hk : ∀ u, k u = ψ ⟨c (u, o), u, rfl⟩ := fun _ => rfl
  have hc' : IsOpenEmbedding (c ∘ (k.symm.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1)))) := hc.comp (Homeomorph.isOpenEmbedding _)
  have e : ∀ u, (c ∘ (k.symm.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1)))) (u, o) = c (k.symm u, o) := fun _ => rfl
  have hr : (range fun u => (c ∘ (k.symm.prodCongr (Homeomorph.refl (Ico (0 : ℝ) 1)))) (u, o)) = range fun u => c (u, o) := by
    rw [← k.symm.surjective.range_comp fun u => c (u, o)]; rfl
  obtain ⟨h, -, h1, h2⟩ := exists_homeo_closedBall hc' (by rw [hr]; exact hD) le_rfl one_pos
  refine ⟨h, ?_, fun x => (h2 x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, u, rfl⟩
    have h3 := h1 (k u)
    rw [e, k.symm_apply_apply] at h3
    rw [← hk]; exact h3
  · rintro ⟨u, rfl⟩; exact ⟨k.symm u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨k u, by rw [e, k.symm_apply_apply]⟩

end Collar

end GX.CollaredDisc
