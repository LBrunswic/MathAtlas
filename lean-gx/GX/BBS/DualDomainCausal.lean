import GX.BBS.SurfaceComplete
import GX.BBS.HolonomyPairTorus
import GX.BBS.AdSCoverFutures

/-!
# `M = Ω/π₁(S)` is strongly causal, and `Ω` is not convex when `S` has a boundary component (BBS § 7.3, l.3196–3199)

Target `T-bbs-s7-pp-strongly-causal` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N75 § 3). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.3182–3217. No label is marked: `bbsprop:pp` (l.3243), certified in
`GX.BBS.SurfaceComplete`, does not state what is here. 0 `sorry`, standard axioms only.

> In \cite{barbtz1,barbtz2, bks} it is proved that there exists a convex domain $\Omega$ in $\AdS_{3,+}$ invariant under the action of
> $\pi_1(S)$ and the quotient $M=\Omega/\pi_1(\Sigma)$ is a strongly causal manifold homeomorphic to $S\times\mathbb R$. (l.3196–3199)
>
> One then defines $\Omega$ as the set of points whose dual plane is disjoint from $K$. (l.3217)

« Strongly causal » is proved; « convex » is false for the `Ω` of l.3217. None of the works cited there is used.

## Main declarations

* **Strongly causal.** `GX.HolonomyPair.SingularSpacetime.stronglyCausal`: `D` a `GX.HolonomyPair`, `h_l` and `h_r` each discrete
  (`GX.IsDiscreteHolonomy`), `N` any spacetime of `bbsprop:pp` for `D`: `M = N.toDual.Space`, isometric to the regular part of `M̂` (`N.isom`, `N.regular`), with the
  Causality of record of a structure without singular point, `GX.DualDomainData.causality` (`x ≤ y` iff a future causal curve joins them,
  `causality_le_iff`), is `Causal.Causality.StronglyCausal`; so it has no causal cycle, `GX.DualDomainData.isCausal`.
* **Not convex.** `GX.HolonomyPair.SingularSpacetime.exists_neither_segment`: for each boundary loop, two points of `Ω` that neither of
  the two segments of `ℝP³` between them joins in `Ω`. `omega_convex_false`: `Ω` is not convex in `ℝP³` (`GX.IsProjConvex`), nor in any
  affine chart that contains it (`GX.IsProjConvex.of_convex_chart`).
* **What is true of `Ω`.** `GX.dualDomain_eq_trace`: it is the trace on `X₋₁` of a convex cone, so it has with two points every point
  `a x + b z`, `a, b ≥ 0`, of `X₋₁`. `GX.isProjConvex_dualDomain_iff`: it is convex in `ℝP³` iff `B₋₁ > −1` between its points; so it is
  for `Λ` a round circle (`GX.isProjConvex_circle`).
* **For surfaces**: `GX.CompleteSurfacePair.stronglyCausal`, both sentences for every pair of complete metrics with their holonomies;
  `exists_spacetime_stronglyCausal`, with the existence, there being at least one boundary component.
* **Instances**, no hypothesis left: `GX.Pants.stronglyCausal_pantsPair`; `GX.Torus.stronglyCausal_examplePair`, `h_l` and `h_r` not
  conjugate; `GX.FunnelPants.stronglyCausal_fpants`, on a surface that is not compact.
* **On the way**: `GX.DualCausal.Below.kPolar_le_one`, a causal curve of `X₋₁` on which `B₋₁(·, l) > 0`, `l` null, has `B₋₁ ≤ 1` between
  its ends (with `below_of_isCurve`); `GX.DualCausal.exists_lift_curve`; `GX.DualCausal.IsTwoSided.finite_kPolar_le`, for `x`, `z ∈ Ω`
  finitely many `γ` have `B₋₁(a, γ b) ≤ K` with `a` near `x`, `b` near `z`; `SingularSpacetime.exists_sign`, `Ω` is determined up to `±1`.

## The proof

*(i)* Let `l` be a null vector, at the time `θ_l` of `ũAdS₃`. `B₋₁(x, l) > 0` is `|θ_x − θ_l| < e(x)`, `e(x)` the angle on the sphere
between `Y_x` and the point of `l`; this gives a continuous section of `ũAdS₃ → X₋₁` over the half-space. For a causal curve from `x` to
`z` in it, `d(Y_x, Y_z) ≤ Δθ < e(x) + e(z) ≤ 2π − d(Y_x, Y_z)`, so `cos Δθ ≤ cos d`, which is `B₋₁(x, z) ≤ 1`.
*(ii)* Let `γ_n` be distinct, `x_n → x`, `z_n → z` in `Ω`. `A_n/‖A_n‖`, `B_n/‖B_n‖` tend, for a subsequence, to matrices of determinant 0,
each side being discrete. So `ρ(γ_n)/(‖A_n‖‖B_n‖)` tends to a map `v ↦ B(μ, v) ν`, `μ`, `ν` null, and `ρ(γ_n)⁻¹` to `v ↦ B(ν, v) μ`; both keep
the closed cone of `Λ`, on which `x`, `z` are positive: `B(μ, z) B(x, ν) > 0`, and `B(x_n, γ_n z_n)` is not bounded.
*(iii)* If for `γ ≠ 1` causal curves of `Ω` go from near `x` to near `γ x`, then `x ⪯ γ x ⪯ γ² x ⪯ …`, the relation of the section being
closed and transitive, so `B(x, γⁿ x) ≤ 1` for all `n ≥ 1`, against (ii).
*(iv)* A causal curve of `M` with its ends near `[x]` lifts to `Ω`, from near `x` to near `γ x`; by (i), (ii) finitely many `γ` are
possible, by (iii) only `γ = 1`, and then it stays near `x`, as in `ũAdS₃`.
*Not convex.* Near two points of the future and the past ray of one loop there are `x`, `z ∈ Ω` with `B₋₁(x, z) < −1`. The middle of
`[x, z]` has `F < 0`; on `[x, −z]` each `B₋₁(·, λ)`, `λ ∈ Λ`, changes sign.

## Hypothesis checklist

| text | here |
|---|---|
| `S`, `μ_l`, `μ_r` (l.3182–3187) | `GX.CompleteSurfacePair`, the readings of `bbsprop:pp` (DEC-349): complete, no cusp, compact boundary components |
| from the holonomies alone | (H1)–(H4) of `GX.HolonomyPair`, and (!) `h_l`, `h_r` each discrete; (H1) has it for the pair only. Proved for surfaces, `IsComplete.finite_bounded` |
| « strongly causal » | reading: `StronglyCausal` of lean-causal (every neighbourhood of a point contains a causally convex one, open or not) for the curves of record |
| « convex » (l.3196) | refuted for a segment of `ℝP³`, for every affine chart containing `Ω`, and for geodesics, see SCOPE |
| « some boundary component » (l.3182) | one `i ∈ I`; strong causality does not need it |
| `Ω` (l.3217) | `B₋₁ > 0` on `Λ`, in the quadric `X₋₁`, `AdS_{3,+} = X₋₁/±1` (`GX.BBS.DualDomain`, SCOPE (a)) |

## SCOPE (disclosed)

* **The readings of « convex ».** Two points of `AdS_{3,+}` are joined by two segments of one line of `ℝP³`; the geodesic segments are those of
  them that stay in `AdS_{3,+}`. Neither is in `Ω`, so all three readings fail. By hand: for the two points here the geodesic segment is unique. In the
  double cover `X₋₁` a weaker one holds: a geodesic of `X₋₁` with its ends in `Ω`, of length `< π` if it is time-like, is in `Ω`
  (`dualDomain_eq_trace`; that its points are the `a x + b z` is by hand), but not every two points of `Ω` are joined by one. « Causally
  convex », which the text writes in full where it means it (l.2623), holds for the lift of `Ω` to `ũAdS₃` (by hand); in `AdS_{3,+}`,
  where any two points are on a closed causal curve, it holds for no domain but the whole.
* **What l.3196 says is « there exists a convex domain »**: what is refuted is the word for the `Ω` that l.3201–3217 construct, the one of
  `M` and of `bbsprop:pp`. Another invariant domain can be convex: the interior of `K`, when `Λ` is not in a plane (by hand).
* **Not here**: `M` homeomorphic to `S × ℝ` (l.3199); the causality of `M̂` with its singular lines; `M` is not globally hyperbolic (by
  hand), and the text does not say that it is.
* By hand, not used: each side of a `GX.HolonomyPair` is discrete, a non-elementary group of hyperbolic elements being so.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through `GX.BBS.SingularCausality`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped MatrixGroups RealInnerProductSpace ComplexConjugate

namespace GX

open AcausalSlice (adsQuadricStructure)

namespace DualCausal

open AdSCover InnerProductGeometry

/-! ## 1. A section of the covering map over the half-space of a null vector -/

/-- `x₀ + i t`. -/
def horC (q : KAmb 2) : ℂ := ⟨q.1, q.2.1⟩

theorem continuous_horC : Continuous horC := by
  have : horC = fun q : KAmb 2 => (q.1 : ℂ) + (q.2.1 : ℂ) * Complex.I := by
    funext q; apply Complex.ext <;> simp [horC]
  rw [this]; fun_prop

theorem norm_horC_kModel (q : kModel (-1) 2) : ‖horC q‖ = adsRad (q : KAmb 2).2.2 := by
  have h := fst_sq_add_sq_of_mem q.2
  have h1 : ‖horC q‖ ^ 2 = adsRad (q : KAmb 2).2.2 ^ 2 := by
    rw [← h, Complex.sq_norm, Complex.normSq_apply]; simp only [horC]; ring
  exact (pow_left_inj₀ (norm_nonneg _) (adsRad_pos _).le two_ne_zero).1 h1

/-- For a null vector `|x₀ + i t| = |y|`. -/
theorem norm_horC_null {l : KAmb 2} (h : kForm (-1) l = 0) : ‖horC l‖ = ‖l.2.2‖ := by
  have h1 : ‖horC l‖ ^ 2 = ‖l.2.2‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [horC]
    simp only [kForm, Causal.Flat.minkQ] at h; linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem norm_space_pos {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) : 0 < ‖l.2.2‖ := by
  rw [norm_pos_iff]; intro h1
  have h2 := norm_horC_null h
  rw [h1, norm_zero, norm_eq_zero] at h2
  refine h0 (Prod.ext ?_ (Prod.ext ?_ h1))
  · simpa [horC] using congrArg Complex.re h2
  · simpa [horC] using congrArg Complex.im h2

theorem kPolar_eq_re (q l : KAmb 2) :
    kPolar (-1) q l = (horC q * conj (horC l)).re - ⟪q.2.2, l.2.2⟫ := by
  simp only [kPolar, Causal.Flat.minkB, horC, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

/-- **The section** of `ũAdS₃ → X₋₁` over `{B₋₁(·, l) > 0}`, `l` a null vector: the lift with time in `]θ_l − π, θ_l + π[`. -/
def nullLift (l : KAmb 2) (q : kModel (-1) 2) : AdSCover 2 :=
  mk (Complex.arg (horC l) + Complex.arg (horC q * conj (horC l))) (q : KAmb 2).2.2

theorem adsCover_nullLift {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) (q : kModel (-1) 2) :
    adsCover (nullLift l q) = q := by
  have hl : horC l ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_horC_null h]; exact (norm_space_pos h h0).ne')
  have e1 := Complex.norm_mul_exp_arg_mul_I (horC l)
  have e2 := Complex.norm_mul_exp_arg_mul_I (horC q * conj (horC l))
  have key : horC q = (adsRad (q : KAmb 2).2.2 : ℂ) *
      Complex.exp (((Complex.arg (horC l) + Complex.arg (horC q * conj (horC l)) : ℝ) : ℂ) * Complex.I) := by
    have h3 : horC q * conj (horC l) * horC l = horC q * (‖horC l‖ : ℂ) ^ 2 := by
      rw [mul_assoc, mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    have h4 : (‖horC l‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.2 hl)
    apply mul_right_cancel₀ h4
    rw [← h3]
    conv_lhs => rw [← e2]
    rw [norm_mul, Complex.norm_conj, norm_horC_kModel]
    push_cast
    rw [add_mul, Complex.exp_add]
    linear_combination (-(adsRad (q : KAmb 2).2.2 : ℂ) * (‖horC l‖ : ℂ) *
      Complex.exp ((Complex.arg (horC q * conj (horC l)) : ℂ) * Complex.I)) * e1
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · have := congrArg Complex.re key
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    exact this.symm
  · have := congrArg Complex.im key
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
    exact this.symm

theorem mem_slitPlane {l : KAmb 2} (h : kForm (-1) l = 0) {q : kModel (-1) 2}
    (hq : 0 < kPolar (-1) q l) : horC q * conj (horC l) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have h3 : -(horC q * conj (horC l)).re = adsRad (q : KAmb 2).2.2 * ‖l.2.2‖ := by
    rw [← norm_horC_kModel, ← norm_horC_null h, ← Complex.norm_conj (horC l), ← norm_mul, ← abs_of_nonpos h1,
      Complex.abs_re_eq_norm]
    exact h2
  rw [kPolar_eq_re] at hq
  have h4 := neg_le_of_abs_le (abs_real_inner_le_norm (q : KAmb 2).2.2 l.2.2)
  have h5 : ‖(q : KAmb 2).2.2‖ ≤ adsRad (q : KAmb 2).2.2 :=
    Real.le_sqrt_of_sq_le (by linarith)
  have h6 := mul_le_mul_of_nonneg_right h5 (norm_nonneg l.2.2)
  linarith

theorem continuousAt_nullLift {l : KAmb 2} (h : kForm (-1) l = 0) {q : kModel (-1) 2}
    (hq : 0 < kPolar (-1) q l) : ContinuousAt (nullLift l) q := by
  have h1 : Continuous fun p : kModel (-1) 2 => horC p * conj (horC l) :=
    (continuous_horC.comp continuous_subtype_val).mul continuous_const
  have h2 : ContinuousAt (fun p : kModel (-1) 2 => Complex.arg (horC p * conj (horC l))) q :=
    ContinuousAt.comp (f := fun p : kModel (-1) 2 => horC p * conj (horC l)) (Complex.continuousAt_arg (mem_slitPlane h hq)) h1.continuousAt
  have h3 : ContinuousAt (fun p : kModel (-1) 2 => (p : KAmb 2).2.2) q := by fun_prop
  exact ContinuousAt.comp (f := fun p : kModel (-1) 2 => (_, _)) continuous_mk.continuousAt ((continuousAt_const.add h2).prodMk h3)

/-- The angle on the sphere between `Y_q` and the boundary point of `l`. -/
def nullAngle (l : KAmb 2) (q : kModel (-1) 2) : ℝ :=
  angle (adsConfVec (nullLift l q)) (WithLp.toLp 2 ((0 : ℝ), l.2.2))

/-- **`B₋₁(q, l) > 0` is `|θ_q − θ_l| < nullAngle`.** -/
theorem abs_angle_lt_nullAngle {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) {q : kModel (-1) 2}
    (hq : 0 < kPolar (-1) q l) :
    |Complex.arg (horC q * conj (horC l))| < nullAngle l q := by
  have hl := norm_space_pos h h0
  have hr := adsRad_pos (q : KAmb 2).2.2
  have hn : ‖horC q * conj (horC l)‖ = adsRad (q : KAmb 2).2.2 * ‖l.2.2‖ := by
    rw [norm_mul, Complex.norm_conj, norm_horC_kModel, norm_horC_null h]
  have h1 : Real.cos (nullAngle l q) = ⟪(q : KAmb 2).2.2, l.2.2⟫ / (adsRad (q : KAmb 2).2.2 * ‖l.2.2‖) := by
    rw [nullAngle, cos_angle, norm_adsConfVec]
    have e : ‖(WithLp.toLp 2 ((0 : ℝ), l.2.2) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))‖ = ‖l.2.2‖ := by
      rw [WithLp.prod_norm_eq_of_L2]; simp
    rw [e]
    simp [adsConfVec, nullLift]
  have h2 : Real.cos |Complex.arg (horC q * conj (horC l))| =
      (horC q * conj (horC l)).re / (adsRad (q : KAmb 2).2.2 * ‖l.2.2‖) := by
    rw [Real.cos_abs, Complex.cos_arg (norm_ne_zero_iff.1 (by rw [hn]; positivity)), hn]
  by_contra hc
  have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (Complex.abs_arg_le_pi _) (not_lt.1 hc)
  change Real.cos _ ≤ Real.cos (nullAngle l q) at h3
  rw [h1, h2, div_le_div_iff_of_pos_right (by positivity)] at h3
  rw [kPolar_eq_re] at hq
  linarith

/-- The perimeter of a triangle of the sphere is at most `2π`. -/
theorem angle_perimeter_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x y z : V) :
    angle x y + angle y z + angle x z ≤ 2 * Real.pi := by
  have h := angle_le_angle_add_angle x (-y) z
  rw [angle_neg_right, angle_neg_left] at h
  linarith

/-! ## 2. The causal relation of `{B₋₁(·, l) > 0}` -/

/-- **`p ⪯ q`**: the lifts of `p`, `q` are causally related in `ũAdS₃`, `d ≤ Δθ`. -/
def Below (l : KAmb 2) (p q : kModel (-1) 2) : Prop :=
  adsSphDist (nullLift l p) (nullLift l q) ≤ (nullLift l q).angle - (nullLift l p).angle

theorem Below.trans {l : KAmb 2} {p q r : kModel (-1) 2} (h : Below l p q) (h' : Below l q r) : Below l p r := by
  have := adsSphDist_triangle (nullLift l p) (nullLift l q) (nullLift l r)
  unfold Below at *; linarith

/-- **If `p ⪯ q` then `B₋₁(p, q) ≤ 1`**, `p`, `q` being in the half-space of one null vector. -/
theorem Below.kPolar_le_one {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) {p q : kModel (-1) 2}
    (hp : 0 < kPolar (-1) p l) (hq : 0 < kPolar (-1) q l) (hpq : Below l p q) : kPolar (-1) (p : KAmb 2) q ≤ 1 := by
  have h1 := abs_lt.1 (abs_angle_lt_nullAngle h h0 hp)
  have h2 := abs_lt.1 (abs_angle_lt_nullAngle h h0 hq)
  have h3 := angle_perimeter_le (adsConfVec (nullLift l p)) (WithLp.toLp 2 ((0 : ℝ), l.2.2)) (adsConfVec (nullLift l q))
  rw [angle_comm (WithLp.toLp 2 ((0 : ℝ), l.2.2)), ← adsSphDist_eq_angle] at h3
  change nullAngle l p + nullAngle l q + _ ≤ _ at h3
  have h4 := adsSphDist_nonneg (nullLift l p) (nullLift l q)
  have h5 := adsSphDist_le_pi (nullLift l p) (nullLift l q)
  have h6 : (nullLift l q).angle - (nullLift l p).angle = Complex.arg (horC q * conj (horC l)) -
      Complex.arg (horC p * conj (horC l)) := by simp [nullLift]
  unfold Below at hpq
  have key : Real.cos ((nullLift l q).angle - (nullLift l p).angle) ≤
      Real.cos (adsSphDist (nullLift l p) (nullLift l q)) := by
    rcases le_total ((nullLift l q).angle - (nullLift l p).angle) Real.pi with h7 | h7
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h4 h7 hpq
    · rw [← Real.cos_two_pi_sub ((nullLift l q).angle - (nullLift l p).angle)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h4 (by linarith) (by linarith)
  have h8 := (kPolar_adsCover_le_one_iff (nullLift l p) (nullLift l q)).2 (by rwa [← cos_adsSphDist_eq_inner])
  rwa [adsCover_nullLift h h0, adsCover_nullLift h h0] at h8

/-- **A causal curve of `X₋₁` in the half-space of a null vector gives `⪯`.** -/
theorem below_of_isCurve {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) {c : ℝ → kModel (-1) 2}
    (hc : adsQuadricStructure.IsCurve (KLe (-1)) c) (hl : ∀ s ∈ Icc (0 : ℝ) 1, 0 < kPolar (-1) (c s) l) :
    Below l (c 0) (c 1) := by
  refine adsSphDist_le_of_isCausalCurve (γ := fun s => nullLift l (c s)) ⟨fun s hs =>
    (continuousAt_nullLift h (hl s hs)).comp_continuousWithinAt (hc.1 s hs), fun s hs => ?_⟩
  obtain ⟨e, he, ε, hε, hw⟩ := hc.2.1 s hs (notMem_empty _)
  obtain rfl := mem_singleton_iff.1 he
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  rw [adsCover_nullLift h h0, adsCover_nullLift h h0]
  exact (hw s₁ h₁).2 s₂ h₂ h12

/-- `⪯` is closed at the points of the half-space. -/
theorem below_of_frequently {l : KAmb 2} (h : kForm (-1) l = 0) {X : Type*} {F : Filter X} {f g : X → kModel (-1) 2}
    {p q : kModel (-1) 2} (hp : 0 < kPolar (-1) p l) (hq : 0 < kPolar (-1) q l) (hf : Tendsto f F (𝓝 p))
    (hg : Tendsto g F (𝓝 q)) (hfg : ∃ᶠ x in F, Below l (f x) (g x)) : Below l p q := by
  have h1 : Tendsto (fun x => nullLift l (f x)) F (𝓝 (nullLift l p)) := (continuousAt_nullLift h hp).tendsto.comp hf
  have h2 : Tendsto (fun x => nullLift l (g x)) F (𝓝 (nullLift l q)) := (continuousAt_nullLift h hq).tendsto.comp hg
  have h3 : Tendsto (fun x => adsSphDist (nullLift l (f x)) (nullLift l (g x))) F (𝓝 (adsSphDist (nullLift l p) (nullLift l q))) :=
    (continuous_adsSphDist.tendsto (nullLift l p, nullLift l q)).comp
      (f := fun x => (nullLift l (f x), nullLift l (g x))) (h1.prodMk_nhds h2)
  have h4 : Tendsto (fun x => (nullLift l (g x)).angle - (nullLift l (f x)).angle) F
      (𝓝 ((nullLift l q).angle - (nullLift l p).angle)) :=
    ((continuous_angle.tendsto _).comp h2).sub ((continuous_angle.tendsto _).comp h1)
  exact le_of_tendsto_of_tendsto_of_frequently h3 h4 hfg

/-- `(θ, Y) ↦ (θ, y)`, `Y = (1, y)/√(1 + |y|²)`. -/
def ofHemi (p : ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) : AdSCover 2 :=
  mk p.1 ((WithLp.ofLp p.2).1⁻¹ • (WithLp.ofLp p.2).2)

theorem ofHemi_adsHemi (w : AdSCover 2) : ofHemi (w.angle, adsHemi w) = w := by
  have hr := (adsRad_pos w.space).ne'
  rw [ext_iff']
  refine ⟨rfl, ?_⟩
  simp only [ofHemi, space_mk, adsHemi, adsConfVec, WithLp.ofLp_smul, Prod.smul_mk, smul_eq_mul, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ hr, one_smul]

theorem continuousAt_ofHemi (z : AdSCover 2) : ContinuousAt ofHemi (z.angle, adsHemi z) := by
  have h : Continuous fun p : ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) => WithLp.ofLp p.2 :=
    (WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd
  have h1 : ContinuousAt (fun p : ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) =>
      (WithLp.ofLp p.2).1⁻¹ • (WithLp.ofLp p.2).2) (z.angle, adsHemi z) :=
    (ContinuousAt.inv₀ (f := fun p : ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) => (WithLp.ofLp p.2).1)
      (continuous_fst.comp h).continuousAt (adsHemi_fst_pos z).ne').smul (continuous_snd.comp h).continuousAt
  exact ContinuousAt.comp (f := fun p : ℝ × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) =>
    (p.1, (WithLp.ofLp p.2).1⁻¹ • (WithLp.ofLp p.2).2)) continuous_mk.continuousAt (continuousAt_fst.prodMk h1)

/-- A neighbourhood of `z` in `ũAdS₃` contains the `w` with `|Δθ| < ε`, `d(Y_z, Y_w) < ε`. -/
theorem exists_nhds_of_dist (z : AdSCover 2) {U : Set (AdSCover 2)} (hU : U ∈ 𝓝 z) :
    ∃ ε > 0, ∀ w : AdSCover 2, |w.angle - z.angle| < ε → adsSphDist z w < ε → w ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 ((continuousAt_ofHemi z).preimage_mem_nhds (by rwa [ofHemi_adsHemi]))
  refine ⟨ε, hε, fun w h1 h2 => ?_⟩
  rw [← ofHemi_adsHemi w]
  refine h (?_ : (w.angle, adsHemi w) ∈ _)
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨by rwa [Real.dist_eq], ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ h2
  have h3 : ‖adsHemi w - adsHemi z‖ ^ 2 ≤ adsSphDist z w ^ 2 := by
    rw [norm_sub_sq_real, norm_adsHemi, norm_adsHemi, real_inner_comm, ← cos_adsSphDist_eq_inner]
    have := Real.one_sub_sq_div_two_le_cos (x := adsSphDist z w)
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (adsSphDist_nonneg _ _)).1 h3

/-- **Strong causality of `⪯`**: what is between two points near `p` is near `p`. -/
theorem exists_nhds_between {l : KAmb 2} (h : kForm (-1) l = 0) (h0 : l ≠ 0) {p : kModel (-1) 2}
    (hp : 0 < kPolar (-1) p l) {U : Set (kModel (-1) 2)} (hU : U ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, ∀ a ∈ W, ∀ b ∈ W, ∀ c, Below l a c → Below l c b → c ∈ U := by
  have h1 : adsCover ⁻¹' U ∈ 𝓝 (nullLift l p) :=
    continuous_adsCover.continuousAt.preimage_mem_nhds (by rwa [adsCover_nullLift h h0])
  obtain ⟨ε, hε, h2⟩ := exists_nhds_of_dist _ h1
  have hc := continuousAt_nullLift h hp
  have h3 : ∀ᶠ a in 𝓝 p, |(nullLift l a).angle - (nullLift l p).angle| < ε / 4 := by
    have := (continuous_angle.continuousAt.comp hc).tendsto
    simpa [Real.dist_eq] using this.eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))
  have h4 : ∀ᶠ a in 𝓝 p, adsSphDist (nullLift l p) (nullLift l a) < ε / 4 := by
    have := ((continuous_adsSphDist_right (nullLift l p)).continuousAt.comp hc).tendsto
    simp only [Function.comp_apply, adsSphDist_self] at this
    exact this.eventually_lt_const (by positivity)
  refine ⟨_, h3.and h4, fun a ha b hb c hac hcb => ?_⟩
  have h5 := h2 (nullLift l c)
  rw [mem_preimage, adsCover_nullLift h h0] at h5
  unfold Below at hac hcb
  have a1 := abs_lt.1 ha.1; have b1 := abs_lt.1 hb.1
  have d1 := adsSphDist_nonneg (nullLift l a) (nullLift l c)
  have d2 := adsSphDist_nonneg (nullLift l c) (nullLift l b)
  have d3 := adsSphDist_triangle (nullLift l p) (nullLift l a) (nullLift l c)
  have a2 := ha.2
  exact h5 (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)

/-! ## 3. Causal curves of `M = Ω/Γ` lift to `Ω` -/

section Lift

variable {Γ : Type*} [Group Γ] (D : DualDomainData Γ)

theorem isCoveringMap_proj : IsCoveringMap D.proj := by
  refine IsQuotientCoveringMap.isCoveringMap (G := Γ) (f := D.proj)
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := continuous_const_smul
      apply_eq_iff_mem_orbit := Quotient.eq''
      disjoint := fun e => ?_ }
  obtain ⟨U, hU, h⟩ := D.isProperlyDiscontinuous.exists_nhds e
  exact ⟨U, hU, fun g hg => D.eq_one_of_smul_eq g e (h g hg)⟩

theorem exists_lift_curve {c : ℝ → D.Space} (hc : D.str.IsCurve (KLe (-1)) c) {a : D.Omega} (ha : D.proj a = c 0) :
    ∃ u : ℝ → D.Omega, D.structureOmega.IsCurve (KLe (-1)) u ∧ u 0 = a ∧ ∀ s ∈ Icc (0 : ℝ) 1, D.proj (u s) = c s := by
  let c' : C(unitInterval, D.Space) := ⟨fun s => c s, continuousOn_iff_continuous_restrict.1 hc.1⟩
  obtain ⟨G, hG, hG0⟩ := (isCoveringMap_proj D).exists_path_lifts c' a ha.symm
  set u : ℝ → D.Omega := fun s => G (projIcc 0 1 zero_le_one s) with hu
  have hcu : Continuous u := G.continuous.comp continuous_projIcc
  have hpu : ∀ s ∈ Icc (0 : ℝ) 1, D.proj (u s) = c s := fun s hs => by
    have := congrFun hG (projIcc 0 1 zero_le_one s)
    simpa [c', hu, projIcc_of_mem zero_le_one hs] using this
  refine ⟨u, ⟨hcu.continuousOn, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (notMem_empty _)⟩, by simp [hu, hG0], hpu⟩
  obtain ⟨ψ, h1, h2, h3⟩ := D.exists_isIso_proj (u s)
  have h4 : c s ∈ ψ.symm.source := by rw [← hpu s hs, ← h2]; exact ψ.map_source h1
  have hns : ∀ q : D.Space, q ∉ D.str.sing := fun q => by rw [D.str_sing]; exact notMem_empty q
  obtain ⟨e, he, ε, hε, h5⟩ := h3.symm.regClause (isKInvariant_kle (-1)) hc.1 hs h4 (hns _) (hc.2.1 s hs (hns _))
  obtain ⟨δ, hδ, h6⟩ := exists_parWin_mapsTo hcu.continuousOn hs (ψ.open_source.mem_nhds h1)
  have h7 : ∀ t ∈ parWin s δ, (ψ.symm ∘ c) t = u t := fun t ht => by
    rw [Function.comp_apply, ← hpu t ht.2, ← h2, ψ.left_inv (h6 t ht)]
  have m1 := fun {t} (ht : t ∈ parWin s (min ε δ)) => parWin_subset_of_le (min_le_left ε δ) ht
  have m2 := fun {t} (ht : t ∈ parWin s (min ε δ)) => parWin_subset_of_le (min_le_right ε δ) ht
  refine ⟨e, he, min ε δ, lt_min hε hδ, fun t ht => ⟨?_, fun t' ht' h => ?_⟩⟩
  · rw [← h7 t (m2 ht)]; exact (h5 t (m1 ht)).1
  · rw [← h7 t (m2 ht), ← h7 t' (m2 ht')]; exact (h5 t (m1 ht)).2 t' (m1 ht') h

/-- The Causality of record of `Ω`. -/
def omegaCausality : Causal.Causality D.Omega :=
  D.structureOmega.regularCausality (hasChords_neg (by norm_num)) D.structureOmega_sing

/-- **The Causality of record of `M = Ω/Γ`**: `x ≤ y` iff a future causal curve of the structure joins them. -/
def _root_.GX.DualDomainData.causality : Causal.Causality D.Space :=
  D.str.regularCausality (hasChords_neg (by norm_num)) D.str_sing

theorem omega_le_iff {a b : D.Omega} : (omegaCausality D).le ⊤ a b ↔
    ∃ u, D.structureOmega.IsCurve (KLe (-1)) u ∧ u 0 = a ∧ u 1 = b := by
  refine (SingularChartStructure.regularCausality_le_iff_of_neg (by norm_num) D.structureOmega_sing).trans ⟨?_, ?_⟩
  · rintro ⟨u, h1, -, h2⟩; exact ⟨u, h1, h2⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h1, fun _ _ => trivial, h2⟩

theorem _root_.GX.DualDomainData.causality_le_iff {p q : D.Space} : D.causality.le ⊤ p q ↔
    ∃ c, D.str.IsCurve (KLe (-1)) c ∧ c 0 = p ∧ c 1 = q := by
  refine (SingularChartStructure.regularCausality_le_iff_of_neg (by norm_num) D.str_sing).trans ⟨?_, ?_⟩
  · rintro ⟨u, h1, -, h2⟩; exact ⟨u, h1, h2⟩
  · rintro ⟨u, h1, h2⟩; exact ⟨u, h1, fun _ _ => trivial, h2⟩

theorem omega_le_of_le {a : D.Omega} {q : D.Space} (h : D.causality.le ⊤ (D.proj a) q) :
    ∃ b, D.proj b = q ∧ (omegaCausality D).le ⊤ a b := by
  obtain ⟨c, hc, h0, h1⟩ := (D.causality_le_iff).1 h
  obtain ⟨u, hu, hu0, hu1⟩ := exists_lift_curve D hc h0.symm
  exact ⟨u 1, (hu1 1 ⟨zero_le_one, le_rfl⟩).trans h1, (omega_le_iff D).2 ⟨u, hu, hu0, rfl⟩⟩

theorem omega_le_smul {a b : D.Omega} (h : (omegaCausality D).le ⊤ a b) (γ : Γ) :
    (omegaCausality D).le ⊤ (γ • a) (γ • b) := by
  obtain ⟨u, hu, rfl, rfl⟩ := (omega_le_iff D).1 h
  exact (omega_le_iff D).2 ⟨_, (D.isIso_smul γ).isCurve (isKInvariant_kle (-1)) hu fun _ _ => trivial, rfl, rfl⟩

theorem below_of_omega_le {l : KAmb 2} (hl : l ∈ D.Λ) (h : kForm (-1) l = 0) (h0 : l ≠ 0) {a b : D.Omega}
    (hab : (omegaCausality D).le ⊤ a b) : Below l a.1 b.1 := by
  obtain ⟨u, hu, rfl, rfl⟩ := (omega_le_iff D).1 hab
  exact below_of_isCurve h h0 (c := fun s => (u s).1)
    ((SingularChartStructure.isCurve_restrictOpens_iff (isKInvariant_kle (-1))).1 hu) fun s _ => (u s).2 l hl

/-! ## 4. Strong causality, from the finiteness of the `γ` with `B₋₁(a, γ b) ≤ 1` -/

/-- **No return of an element other than `1`.** -/
theorem exists_nhds_no_return {l : KAmb 2} (hl : l ∈ D.Λ) (h : kForm (-1) l = 0) (h0 : l ≠ 0) {x : D.Omega}
    (hfin : {γ : Γ | kPolar (-1) (x.1 : KAmb 2) (γ • x).1 ≤ 1}.Finite) {γ : Γ} (hγ : γ ≠ 1) :
    ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W, ¬ (omegaCausality D).le ⊤ a (γ • b) := by
  by_contra hc
  push Not at hc
  have hf : ∃ᶠ p : D.Omega × D.Omega in 𝓝 x ×ˢ 𝓝 x, (omegaCausality D).le ⊤ p.1 (γ • p.2) := by
    intro hev
    obtain ⟨W, hW, h1⟩ := (Filter.eventually_prod_self_iff (r := fun a b => ¬ (omegaCausality D).le ⊤ a (γ • b))).1 hev
    obtain ⟨a, ha, b, hb, hab⟩ := hc W hW
    exact h1 a ha b hb hab
  have h2 : ∀ m : ℕ, Below l (γ ^ m • x).1 (γ ^ (m + 1) • x).1 := fun m => by
    have t1 : Tendsto (fun p : D.Omega × D.Omega => (γ ^ m • p.1).1) (𝓝 x ×ˢ 𝓝 x) (𝓝 (γ ^ m • x).1) :=
      ((continuous_subtype_val.comp (continuous_const_smul (γ ^ m))).tendsto x).comp tendsto_fst
    have t2 : Tendsto (fun p : D.Omega × D.Omega => (γ ^ (m + 1) • p.2).1) (𝓝 x ×ˢ 𝓝 x) (𝓝 (γ ^ (m + 1) • x).1) :=
      ((continuous_subtype_val.comp (continuous_const_smul (γ ^ (m + 1)))).tendsto x).comp tendsto_snd
    refine below_of_frequently h ((γ ^ m • x).2 l hl) ((γ ^ (m + 1) • x).2 l hl) t1 t2 (hf.mono fun p hp => ?_)
    have := below_of_omega_le D hl h h0 (omega_le_smul D hp (γ ^ m))
    rwa [← mul_smul, ← pow_succ] at this
  have h3 : ∀ m : ℕ, Below l x.1 (γ ^ (m + 1) • x).1 := fun m => by
    induction m with
    | zero => simpa using h2 0
    | succ m ih => exact ih.trans (h2 (m + 1))
  have hinj := injective_pow_iff_not_isOfFinOrder.2 fun hf => hγ (D.torsionFree γ hf)
  refine Set.infinite_univ (α := ℕ) ((hfin.preimage (f := fun m : ℕ => γ ^ (m + 1)) fun a _ b _ hab => ?_).subset fun m _ => ?_)
  · exact Nat.succ_injective (hinj hab)
  · exact (h3 m).kPolar_le_one h h0 (x.2 l hl) ((γ ^ (m + 1) • x).2 l hl)

theorem stronglyCausal_of_finite {l : KAmb 2} (hl : l ∈ D.Λ) (h : kForm (-1) l = 0) (h0 : l ≠ 0)
    (hfin : ∀ x z : D.Omega, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 z,
      {γ : Γ | ∃ a ∈ U, ∃ b ∈ V, kPolar (-1) (a.1 : KAmb 2) (γ • b).1 ≤ 1}.Finite) : D.causality.StronglyCausal := by
  intro p U hU
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
  change U ∈ 𝓝 (D.proj x) at hU
  have hpc : Continuous D.proj := (isCoveringMap_proj D).continuous
  have h1 : Subtype.val '' (D.proj ⁻¹' U) ∈ 𝓝 x.1 :=
    D.Omega.2.isOpenMap_subtype_val.image_mem_nhds (hpc.continuousAt.preimage_mem_nhds hU)
  obtain ⟨W₀, hW₀, hb⟩ := exists_nhds_between h h0 (x.2 l hl) h1
  obtain ⟨U₂, hU₂, V₂, hV₂, hF⟩ := hfin x x
  set F := {γ : Γ | ∃ a ∈ U₂, ∃ b ∈ V₂, kPolar (-1) (a.1 : KAmb 2) (γ • b).1 ≤ 1}
  have hx : {γ : Γ | kPolar (-1) (x.1 : KAmb 2) (γ • x).1 ≤ 1}.Finite :=
    hF.subset fun γ hγ => ⟨x, mem_of_mem_nhds hU₂, x, mem_of_mem_nhds hV₂, hγ⟩
  have h2 : ∀ γ : Γ, ∃ W ∈ 𝓝 x, γ ≠ 1 → ∀ a ∈ W, ∀ b ∈ W, ¬ (omegaCausality D).le ⊤ a (γ • b) := fun γ => by
    by_cases hγ : γ = 1
    · exact ⟨univ, univ_mem, fun h => absurd hγ h⟩
    · obtain ⟨W, hW, h⟩ := exists_nhds_no_return D hl h h0 hx hγ
      exact ⟨W, hW, fun _ => h⟩
  choose N hN hN' using h2
  set W : Set D.Omega := (U₂ ∩ V₂) ∩ (Subtype.val ⁻¹' W₀ ∩ ⋂ γ ∈ F, N γ) with hWdef
  have hW : W ∈ 𝓝 x := inter_mem (inter_mem hU₂ hV₂)
    (inter_mem (continuous_subtype_val.continuousAt.preimage_mem_nhds hW₀) ((biInter_mem hF).2 fun γ _ => hN γ))
  have hV : D.proj '' W ∈ 𝓝 (D.proj x) := (isCoveringMap_proj D).isOpenMap.image_mem_nhds hW
  refine ⟨{c | ∃ a ∈ D.proj '' W, ∃ b ∈ D.proj '' W, D.causality.le ⊤ a c ∧ D.causality.le ⊤ c b},
    mem_of_superset hV fun a ha => ⟨a, ha, a, ha, D.causality.le_refl trivial, D.causality.le_refl trivial⟩, ?_,
    subset_univ _, ?_⟩
  · rintro c ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb', rfl⟩, hac, hcb⟩
    obtain ⟨c, rfl, hac'⟩ := omega_le_of_le D hac
    obtain ⟨b₁, hb₁, hcb'⟩ := omega_le_of_le D hcb
    clear hac hcb
    rename' hac' => hac, hcb' => hcb
    obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq hb₁.symm
    have hab := (omegaCausality D).le_trans hac hcb
    have hγ : γ ∈ F := ⟨a, ha.1.1, b, hb'.1.2,
      (below_of_omega_le D hl h h0 hab).kPolar_le_one h h0 (a.2 l hl) ((γ • b).2 l hl)⟩
    have hγ1 : γ = 1 := by
      by_contra hne
      exact hN' γ hne a (mem_iInter₂.1 ha.2.2 γ hγ) b (mem_iInter₂.1 hb'.2.2 γ hγ) hab
    rw [hγ1, one_smul] at hcb
    obtain ⟨c', hc', e⟩ := hb a.1 ha.2.1 b.1 hb'.2.1 c.1 (below_of_omega_le D hl h h0 hac) (below_of_omega_le D hl h h0 hcb)
    rwa [Subtype.ext e] at hc'
  · rintro p ⟨a, ha, -, -, hap, -⟩ q ⟨-, -, b, hb, -, hqb⟩ c ⟨hpc', hcq⟩
    refine ⟨a, ha, b, hb, D.causality.le_trans hap ?_, D.causality.le_trans ?_ hqb⟩
    · simpa using hcq
    · simpa using hpc'

end Lift

/-! ## 5. `B₋₁(a, γ b) → ∞`: the limits of `ρ γ` have rank one -/

section RankOne

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

open Matrix

/-- `v ↦ A v adj(B)`, on matrices: the action of `(A, B)` when `det B = 1`. -/
def act (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : KAmb 2) : KAmb 2 := kMat.symm (A * kMat v * B.adjugate)

theorem act_smul (c d : ℝ) (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : KAmb 2) :
    act (c • A) (d • B) v = (c * d) • act A B v := by
  simp only [act, adjugate_smul, Fintype.card_fin, Nat.add_one_sub_one, pow_one]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_smul]

theorem adsLRHom_eq_act (A B : SL(2, ℝ)) (v : KAmb 2) :
    (adsLRHom (A, B) : KAmb 2 ≃ₗ[ℝ] KAmb 2) v = act A B v := by
  rw [adsLRHom_apply]
  apply kMat.injective
  rw [kMat_adsLR, act, LinearEquiv.apply_symm_apply, Matrix.SpecialLinearGroup.coe_inv]

theorem continuous_act : Continuous fun p : (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) × KAmb 2 => act p.1.1 p.1.2 p.2 := by
  have h1 : Continuous (kMat.symm : Matrix (Fin 2) (Fin 2) ℝ → KAmb 2) :=
    LinearMap.continuous_of_finiteDimensional (kMat.symm : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] KAmb 2)
  have h2 : Continuous (kMat : KAmb 2 → Matrix (Fin 2) (Fin 2) ℝ) :=
    LinearMap.continuous_of_finiteDimensional (kMat : KAmb 2 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
  exact h1.comp (((continuous_fst.comp continuous_fst).matrix_mul (h2.comp continuous_snd)).matrix_mul
    (continuous_snd.comp continuous_fst).matrix_adjugate)

theorem adjugate_adjugate_two (A : Matrix (Fin 2) (Fin 2) ℝ) : A.adjugate.adjugate = A := by
  rw [adjugate_fin_two, adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The map `v ↦ a v b` for `a`, `b` of rank one. -/
theorem act_vecMulVec (ξ e q η : Fin 2 → ℝ) (v : KAmb 2) :
    kMat.symm (vecMulVec ξ ![e 1, -e 0] * kMat v * vecMulVec q ![η 1, -η 0]) =
      (-2 * kPolar (-1) (kNull e q) v) • kNull ξ η := by
  apply kMat.injective
  obtain ⟨a, b, c, d⟩ := kNull_coord e q
  rw [LinearEquiv.apply_symm_apply, map_smul, kMat_kNull, kPolar_neg_one_eq, a, b, c, d]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The same for the adjugates. -/
theorem act_adjugate_vecMulVec (ξ e q η : Fin 2 → ℝ) (v : KAmb 2) :
    kMat.symm ((vecMulVec ξ ![e 1, -e 0]).adjugate * kMat v * (vecMulVec q ![η 1, -η 0]).adjugate) =
      (-2 * kPolar (-1) (kNull ξ η) v) • kNull e q := by
  apply kMat.injective
  obtain ⟨a, b, c, d⟩ := kNull_coord ξ η
  rw [LinearEquiv.apply_symm_apply, map_smul, kMat_kNull, kPolar_neg_one_eq, a, b, c, d, adjugate_fin_two, adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct] <;> ring

theorem exists_vecMulVec {a : Matrix (Fin 2) (Fin 2) ℝ} (h : a.det = 0) (h0 : a ≠ 0) :
    ∃ ξ e : Fin 2 → ℝ, ξ ≠ 0 ∧ e ≠ 0 ∧ a = vecMulVec ξ ![e 1, -e 0] := by
  obtain ⟨ξ, e, h1, h2, h3⟩ := exists_eq_kNull (p := kMat.symm a) (by rw [← det_kMat, LinearEquiv.apply_symm_apply, h])
    fun h => h0 (by simpa using h)
  exact ⟨ξ, e, h1, h2, by rw [← kMat_kNull, ← h3, LinearEquiv.apply_symm_apply]⟩

/-- **The positivity of the limit**, for two forms `B μ` and `B ν` whose rank one maps keep a cone `C`. -/
theorem pos_of_rankOne {C : Set (KAmb 2)} {x z ν μ : KAmb 2}
    (hx : ∀ v ∈ C, v ≠ 0 → 0 < kPolar (-1) x v) (hz : ∀ v ∈ C, v ≠ 0 → 0 < kPolar (-1) z v)
    (hnn : ∀ v ∈ C, ∀ w ∈ C, 0 ≤ kPolar (-1) v w)
    (hT : ∀ v ∈ C, kPolar (-1) μ v • ν ∈ C) (hT' : ∀ v ∈ C, kPolar (-1) ν v • μ ∈ C)
    (hν : ν ≠ 0) (hμ : μ ≠ 0) (h1 : ∃ l ∈ C, kPolar (-1) μ l ≠ 0) (h2 : ∃ l ∈ C, kPolar (-1) ν l ≠ 0) :
    0 < kPolar (-1) x (kPolar (-1) μ z • ν) := by
  obtain ⟨l, hl, hl0⟩ := h1
  obtain ⟨m, hm, hm0⟩ := h2
  have a := hx _ (hT l hl) (smul_ne_zero hl0 hν)
  have b := hz _ (hT' m hm) (smul_ne_zero hm0 hμ)
  have e := hnn _ (hT l hl) _ hm
  rw [kPolar_smul_right] at a b ⊢
  rw [kPolar_smul_left] at e
  rw [kPolar_comm (-1) z μ] at b
  have s : 0 < kPolar (-1) μ l * kPolar (-1) ν m := lt_of_le_of_ne e (mul_ne_zero hl0 hm0).symm
  have : 0 < (kPolar (-1) μ l * kPolar (-1) ν m) * (kPolar (-1) μ z * kPolar (-1) x ν) := by nlinarith [mul_pos a b]
  exact (mul_pos_iff_of_pos_left s).1 this

variable {Γ : Type*} [Group Γ]

/-- **What the finiteness needs**: `ρ γ` is `x ↦ A_γ x B_γ⁻¹`, for every `C` finitely many `A_γ` have entries `≤ C`, and finitely many
`B_γ`: each side is discrete; `Λ` is made of null vectors, `≥ 0` on each other, and three of its elements are over distinct points of
`ℝP¹` on each side. -/
structure IsTwoSided (D : DualDomainData Γ) : Prop where
  exists_lift : ∃ A B : Γ → SL(2, ℝ), (∀ γ, D.ρ γ = adsLRHom (A γ, B γ)) ∧
    (∀ C : ℝ, {γ | ∀ m n, |(A γ : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite) ∧
    ∀ C : ℝ, {γ | ∀ m n, |(B γ : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite
  ne_zero : ∀ l ∈ D.Λ, l ≠ 0
  null : ∀ l ∈ D.Λ, kForm (-1) l = 0
  nonneg : ∀ l ∈ D.Λ, ∀ n ∈ D.Λ, 0 ≤ kPolar (-1) l n
  exists_three : ∃ x y : Fin 3 → Fin 2 → ℝ, (∀ i, ∃ r : ℝ, r ≠ 0 ∧ r • kNull (x i) (y i) ∈ D.Λ) ∧
    ∀ i j, i ≠ j → planeDet (x i) (x j) ≠ 0 ∧ planeDet (y i) (y j) ≠ 0

/-- A null vector is orthogonal to at most two of the three. -/
theorem exists_kPolar_ne_zero {x y : Fin 3 → Fin 2 → ℝ}
    (h : ∀ i j, i ≠ j → planeDet (x i) (x j) ≠ 0 ∧ planeDet (y i) (y j) ≠ 0) {e q : Fin 2 → ℝ} (he : e ≠ 0) (hq : q ≠ 0) :
    ∃ i, kPolar (-1) (kNull e q) (kNull (x i) (y i)) ≠ 0 := by
  by_contra hc
  push Not at hc
  have h1 : ∀ i, planeDet e (x i) = 0 ∨ planeDet q (y i) = 0 := fun i => by
    have := hc i
    rw [kPolar_kNull] at this
    exact mul_eq_zero.1 (by linarith)
  have hx : ∀ i j, i ≠ j → planeDet e (x i) = 0 → planeDet e (x j) = 0 → False := fun i j hij a b =>
    (h i j hij).1 (planeDet_eq_zero_of_common he (by rw [planeDet_swap, a, neg_zero]) (by rw [planeDet_swap, b, neg_zero]))
  have hy : ∀ i j, i ≠ j → planeDet q (y i) = 0 → planeDet q (y j) = 0 → False := fun i j hij a b =>
    (h i j hij).2 (planeDet_eq_zero_of_common hq (by rw [planeDet_swap, a, neg_zero]) (by rw [planeDet_swap, b, neg_zero]))
  rcases h1 0 with a | a <;> rcases h1 1 with b | b <;> rcases h1 2 with c | c
  all_goals first
    | exact hx 0 1 (by decide) a b
    | exact hx 0 2 (by decide) a c
    | exact hx 1 2 (by decide) b c
    | exact hy 0 1 (by decide) a b
    | exact hy 0 2 (by decide) a c
    | exact hy 1 2 (by decide) b c

namespace IsTwoSided

variable {D : DualDomainData Γ}

variable (D) in
/-- The closed convex cone of `Λ`. -/
def cone : Set (KAmb 2) := closure (PointedCone.hull ℝ D.Λ : Set (KAmb 2))

theorem subset_cone : D.Λ ⊆ cone D := fun _ hl => subset_closure (PointedCone.subset_hull hl)

theorem smul_mem_cone {c : ℝ} (hc : 0 ≤ c) {v : KAmb 2} (hv : v ∈ cone D) : c • v ∈ cone D :=
  map_mem_closure (continuous_const_smul c) hv fun _ hw => (PointedCone.hull ℝ D.Λ).smul_mem hc hw

theorem map_mem_cone (γ : Γ) {v : KAmb 2} (hv : v ∈ cone D) : (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) v ∈ cone D :=
  map_mem_closure (f := (D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2))
    (LinearMap.continuous_of_finiteDimensional ((D.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)) hv
    fun _ hw => D.map_mem_hull γ hw

theorem pos_of_mem_cone (x : D.Omega) {v : KAmb 2} (hv : v ∈ cone D) (h0 : v ≠ 0) : 0 < kPolar (-1) (x.1 : KAmb 2) v := by
  obtain ⟨δ, hδ, h⟩ := exists_mul_norm_le_kPolar D.isCompact x.2
  have h1 : cone D ⊆ {v | δ * ‖v‖ ≤ kPolarCLM (x.1 : KAmb 2) v} :=
    closure_minimal (fun w hw => h.self_of_nhds w hw)
      (isClosed_le (continuous_const.mul continuous_norm) (kPolarCLM (x.1 : KAmb 2)).continuous)
  exact lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.2 h0)) (h1 hv)

theorem nonneg_of_mem_cone (H : IsTwoSided D) {v w : KAmb 2} (hv : v ∈ cone D) (hw : w ∈ cone D) : 0 ≤ kPolar (-1) v w := by
  have key : ∀ u : KAmb 2, (∀ l ∈ D.Λ, 0 ≤ kPolar (-1) u l) → ∀ w ∈ cone D, 0 ≤ kPolar (-1) u w := fun u hu => by
    refine fun w hw => closure_minimal (t := {w | 0 ≤ kPolarCLM u w}) (fun w hw => ?_)
      (isClosed_le continuous_const (kPolarCLM u).continuous) hw
    change 0 ≤ kPolar (-1) u w
    induction hw using Submodule.span_induction with
    | mem l hl => exact hu l hl
    | zero => rw [← kPolarCLM_apply, map_zero]
    | add x y _ _ h1 h2 => rw [kPolar_add_right]; exact add_nonneg h1 h2
    | smul c x _ h1 =>
      change 0 ≤ kPolar (-1) _ ((c : ℝ) • x)
      rw [kPolar_smul_right]; exact mul_nonneg c.2 h1
  exact key v (fun l hl => by rw [kPolar_comm]; exact key l (fun n hn => H.nonneg l hl n hn) v hv) w hw

/-- **`B₋₁(x_n, γ_n z_n)` is not bounded**, for distinct `γ_n` and `x_n`, `z_n` that converge in `Ω`. -/
theorem exists_lt_kPolar (H : IsTwoSided D) {g : ℕ → Γ} (hg : Function.Injective g) {xs zs : ℕ → D.Omega} {x z : D.Omega}
    (hx : Tendsto xs atTop (𝓝 x)) (hz : Tendsto zs atTop (𝓝 z)) (K : ℝ) :
    ∃ n, K < kPolar (-1) ((xs n).1 : KAmb 2) (g n • zs n).1 := by
  obtain ⟨A, B, hAB, hA, hB⟩ := H.exists_lift
  have hinf : ∀ E : Γ → SL(2, ℝ), (∀ C : ℝ, {γ | ∀ m n, |(E γ : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite) →
      Tendsto (fun n => ‖(E (g n) : Matrix (Fin 2) (Fin 2) ℝ)‖) atTop atTop := fun E hE => by
    refine tendsto_atTop.2 fun C => ?_
    rw [← Nat.cofinite_eq_atTop]
    refine ((hE C).preimage hg.injOn).subset fun n hn => ?_
    have h1 : ‖(E (g n) : Matrix (Fin 2) (Fin 2) ℝ)‖ < C := not_le.1 hn
    exact fun i j => ((Matrix.norm_le_iff ((norm_nonneg _).trans h1.le)).1 h1.le i j)
  have hA' := hinf A hA
  have hB' := hinf B hB
  have hne : ∀ E : SL(2, ℝ), (E : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun E h => by
    simpa [h] using sl_det_entries E
  have hsph : ∀ E : SL(2, ℝ), ‖(E : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ • (E : Matrix (Fin 2) (Fin 2) ℝ) ∈
      Metric.sphere (0 : Matrix (Fin 2) (Fin 2) ℝ) 1 := fun E => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne E))]
  haveI : ProperSpace (Matrix (Fin 2) (Fin 2) ℝ) := FiniteDimensional.proper_real _
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, φ, hφ, hlim⟩ := ((isCompact_sphere (0 : Matrix (Fin 2) (Fin 2) ℝ) 1).prod
    (isCompact_sphere (0 : Matrix (Fin 2) (Fin 2) ℝ) 1)).tendsto_subseq (x := fun n => (_, _))
      fun n => ⟨hsph (A (g n)), hsph (B (g n))⟩
  have hdet : ∀ E : ℕ → SL(2, ℝ), ∀ c : Matrix (Fin 2) (Fin 2) ℝ, Tendsto (fun n => ‖(E n : Matrix (Fin 2) (Fin 2) ℝ)‖) atTop atTop →
      Tendsto (fun n => ‖(E n : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ • (E n : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 c) → c.det = 0 := by
    intro E c h1 h2
    have h3 := ((Continuous.matrix_det continuous_id).tendsto c).comp h2
    refine tendsto_nhds_unique h3 ?_
    have h4 := (tendsto_inv_atTop_zero.comp h1).pow 2
    rw [zero_pow two_ne_zero] at h4
    refine h4.congr fun n => ?_
    simp
  have ha1 : Tendsto (fun n => ‖(A (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ • (A (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 a) :=
    (continuous_fst.tendsto _).comp hlim
  have hb1 : Tendsto (fun n => ‖(B (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ • (B (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 b) :=
    (continuous_snd.tendsto _).comp hlim
  have had := hdet (fun n => A (g (φ n))) a (hA'.comp hφ.tendsto_atTop) ha1
  have hbd := hdet (fun n => B (g (φ n))) b (hB'.comp hφ.tendsto_atTop) hb1
  have ha0 : a ≠ 0 := fun h => by rw [mem_sphere_zero_iff_norm, h, norm_zero] at ha; exact zero_ne_one ha
  have hb0 : b.adjugate ≠ 0 := fun h => by
    have h1 := adjugate_adjugate_two b
    rw [h] at h1
    rw [mem_sphere_zero_iff_norm, ← h1] at hb
    simp at hb
  obtain ⟨ξ, e, hξ, he, hae⟩ := exists_vecMulVec had ha0
  obtain ⟨q, η, hq, hη, hbe⟩ := exists_vecMulVec (a := b.adjugate) (by rw [det_adjugate, hbd]; simp) hb0
  -- the scale
  set N : ℕ → ℝ := fun n => ‖(A (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ * ‖(B (g (φ n)) : Matrix (Fin 2) (Fin 2) ℝ)‖⁻¹ with hN
  have hN0 : ∀ n, 0 ≤ N n := fun n => by positivity
  have hNlim : Tendsto N atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (hA'.comp hφ.tendsto_atTop)).mul (tendsto_inv_atTop_zero.comp (hB'.comp hφ.tendsto_atTop))
    rwa [mul_zero] at this
  -- the limits of `ρ γ` and of `ρ γ⁻¹`
  have T1 : ∀ (vs : ℕ → KAmb 2) (v : KAmb 2), Tendsto vs atTop (𝓝 v) →
      Tendsto (fun n => N n • (D.ρ (g (φ n)) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (vs n)) atTop
        (𝓝 (kPolar (-1) (kNull e q) v • ((-2 : ℝ) • kNull ξ η))) := fun vs v hv => by
    have h1 := (continuous_act.tendsto ((a, b), v)).comp ((ha1.prodMk_nhds hb1).prodMk_nhds hv)
    have h2 : act a b v = kPolar (-1) (kNull e q) v • ((-2 : ℝ) • kNull ξ η) := by
      rw [act, hbe, hae, act_vecMulVec, smul_smul, mul_comm]
    rw [← h2]
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply]
    rw [act_smul, hAB, adsLRHom_eq_act]
  have T2 : ∀ v : KAmb 2, Tendsto (fun n => N n • (D.ρ (g (φ n))⁻¹ : KAmb 2 ≃ₗ[ℝ] KAmb 2) v) atTop
        (𝓝 (kPolar (-1) ((-2 : ℝ) • kNull ξ η) v • kNull e q)) := fun v => by
    have hadj : Continuous fun M : Matrix (Fin 2) (Fin 2) ℝ => M.adjugate := continuous_id.matrix_adjugate
    have h1 := (continuous_act.tendsto ((a.adjugate, b.adjugate), v)).comp
      ((((hadj.tendsto a).comp ha1).prodMk_nhds ((hadj.tendsto b).comp hb1)).prodMk_nhds (tendsto_const_nhds (x := v)))
    have h2 : act a.adjugate b.adjugate v = kPolar (-1) ((-2 : ℝ) • kNull ξ η) v • kNull e q := by
      rw [act, hbe, hae, act_adjugate_vecMulVec, kPolar_smul_left]
    rw [← h2]
    refine h1.congr fun n => ?_
    simp only [Function.comp_apply, adjugate_smul, Fintype.card_fin, Nat.add_one_sub_one, pow_one]
    rw [act_smul, ← Matrix.SpecialLinearGroup.coe_inv, ← Matrix.SpecialLinearGroup.coe_inv, ← adsLRHom_eq_act, map_inv, hAB, ← map_inv]
    rfl
  have hcl : IsClosed (cone D) := isClosed_closure
  obtain ⟨X, Y, hXY, hne3⟩ := H.exists_three
  have hspan : ∀ {s t : Fin 2 → ℝ}, s ≠ 0 → t ≠ 0 → ∃ l ∈ cone D, kPolar (-1) (kNull s t) l ≠ 0 := fun hs ht => by
    obtain ⟨i, hi⟩ := exists_kPolar_ne_zero hne3 hs ht
    obtain ⟨r, hr, hl⟩ := hXY i
    exact ⟨_, subset_cone hl, by rw [kPolar_smul_right]; exact mul_ne_zero hr hi⟩
  have hpos : 0 < kPolar (-1) (x.1 : KAmb 2) (kPolar (-1) (kNull e q) z.1 • ((-2 : ℝ) • kNull ξ η)) := by
    refine pos_of_rankOne (C := cone D) (fun v => pos_of_mem_cone x) (fun v => pos_of_mem_cone z)
      (fun v hv w hw => H.nonneg_of_mem_cone hv hw) (fun v hv => ?_) (fun v hv => ?_)
      (smul_ne_zero (by norm_num) (kNull_ne_zero hξ hη)) (kNull_ne_zero he hq) (hspan he hq) ?_
    · exact hcl.mem_of_tendsto (T1 _ v tendsto_const_nhds) (.of_forall fun n => smul_mem_cone (hN0 n) (map_mem_cone _ hv))
    · exact hcl.mem_of_tendsto (T2 v) (.of_forall fun n => smul_mem_cone (hN0 n) (map_mem_cone _ hv))
    · obtain ⟨l, hl, h⟩ := hspan hξ hη
      exact ⟨l, hl, by rw [kPolar_smul_left]; exact mul_ne_zero (by norm_num) h⟩
  by_contra hc
  push Not at hc
  have hv1 : Continuous fun p : D.Omega => (p.1 : KAmb 2) := continuous_subtype_val.comp continuous_subtype_val
  have L1 := T1 _ _ ((hv1.tendsto z).comp (hz.comp hφ.tendsto_atTop))
  have L2 := (hv1.tendsto x).comp (hx.comp hφ.tendsto_atTop)
  have hB2 : Continuous fun p : KAmb 2 × KAmb 2 => kPolar (-1) p.1 p.2 := kPolarCLM.continuous₂
  have L3 := (hB2.tendsto (_, _)).comp (L2.prodMk_nhds L1)
  have L4 := hNlim.mul_const K
  rw [zero_mul] at L4
  refine absurd (le_of_tendsto_of_tendsto' L3 L4 fun n => ?_) (not_le.2 hpos)
  simp only [Function.comp_apply]
  rw [kPolar_smul_right]
  exact mul_le_mul_of_nonneg_left (hc (φ n)) (hN0 n)

/-- **Finitely many `γ` have `B₋₁(a, γ b) ≤ K`**, `K` any real number, for `a` near `x` and `b` near `z` in `Ω`. -/
theorem finite_kPolar_le (H : IsTwoSided D) (K : ℝ) (x z : D.Omega) : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 z,
    {γ : Γ | ∃ a ∈ U, ∃ b ∈ V, kPolar (-1) (a.1 : KAmb 2) (γ • b).1 ≤ K}.Finite := by
  by_contra hc
  push Not at hc
  obtain ⟨u, hu⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨v, hv⟩ := (𝓝 z).exists_antitone_basis
  have hS : ∀ n, {γ : Γ | ∃ a ∈ u n, ∃ b ∈ v n, kPolar (-1) (a.1 : KAmb 2) (γ • b).1 ≤ K}.Infinite := fun n =>
    hc _ (hu.1.mem_of_mem trivial) _ (hv.1.mem_of_mem trivial)
  classical
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (fun p : ℕ × Γ => ∃ a ∈ u p.1, ∃ b ∈ v p.1, kPolar (-1) (a.1 : KAmb 2) (p.2 • b).1 ≤ K)
    (fun p p' => p.1 < p'.1 ∧ p.2 ≠ p'.2) fun s _ => by
      obtain ⟨γ, hγ, hγs⟩ := (hS (s.sup Prod.fst + 1)).exists_notMem_finset (s.image Prod.snd)
      exact ⟨(_, γ), hγ, fun p hp => ⟨Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hp),
        fun h => hγs (Finset.mem_image.2 ⟨p, hp, h⟩)⟩⟩
  have hm : StrictMono fun n => (f n).1 := fun m n h => (hr m n h).1
  have hinj : Function.Injective fun n => (f n).2 := fun m n h => by
    rcases lt_trichotomy m n with h' | h' | h'
    exacts [absurd h (hr m n h').2, h', absurd h.symm (hr n m h').2]
  choose a ha b hb hab using hf
  have ha' : Tendsto a atTop (𝓝 x) := hu.tendsto fun n => hu.antitone hm.le_apply (ha n)
  have hb' : Tendsto b atTop (𝓝 z) := hv.tendsto fun n => hv.antitone hm.le_apply (hb n)
  obtain ⟨n, hn⟩ := H.exists_lt_kPolar hinj ha' hb' K
  exact absurd (hab n) (not_le.2 hn)

/-- **`M = Ω/Γ` is strongly causal**, for data with two discrete sides. -/
theorem stronglyCausal (H : IsTwoSided D) : D.causality.StronglyCausal := by
  obtain ⟨X, Y, h, -⟩ := H.exists_three
  obtain ⟨r, -, hl⟩ := h 0
  exact stronglyCausal_of_finite D hl (H.null _ hl) (H.ne_zero _ hl) (H.finite_kPolar_le 1)

end IsTwoSided

end RankOne

end DualCausal

/-! ## 6. `M` of `bbsprop:pp` is strongly causal -/

/-- **No causal cycle**: `x ≤ y ≤ x` in `M` gives `x = y`. -/
theorem DualDomainData.isCausal {Γ : Type*} [Group Γ] (D : DualDomainData Γ) (h : D.causality.StronglyCausal) : D.causality.IsCausal := by
  intro x y hxy hyx
  by_contra hne
  obtain ⟨V, hV, hVU, -, hc⟩ := h x {y}ᶜ (isOpen_compl_singleton.mem_nhds hne)
  exact hVU (hc x (mem_of_mem_nhds hV) x (mem_of_mem_nhds hV) ⟨by simpa using hyx, by simpa using hxy⟩) rfl

/-- **`h` is discrete**: for every `C` finitely many `γ` have a matrix with entries `≤ C` in absolute value. -/
def IsDiscreteHolonomy {Γ : Type*} [Group Γ] (h : Γ →* PSL(2, ℝ)) : Prop :=
  ∀ C : ℝ, {γ | ∃ A : SL(2, ℝ), pslMk A = h γ ∧ ∀ m n, |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite

namespace HolonomyPair

open DualCausal

universe u w

variable {Γ : Type u} {I : Type w} [Group Γ] {D : HolonomyPair Γ I}

theorem SingularSpacetime.isTwoSided (N : D.SingularSpacetime) (hl : IsDiscreteHolonomy D.hl) (hr : IsDiscreteHolonomy D.hr) :
    IsTwoSided N.toDual := by
  choose A B hA hB h using N.lift
  obtain ⟨x, y, hb⟩ := D.exists_isBase
  refine ⟨⟨A, B, h, fun C => (hl C).subset fun γ hγ => ⟨A γ, hA γ, hγ⟩, fun C => (hr C).subset fun γ hγ => ⟨B γ, hB γ, hγ⟩⟩,
    fun l hl => (N.null l hl).1, fun l hl => (N.null l hl).2.1, fun l hl => (N.null l hl).2.2, x, y, fun i => ?_,
    fun i j hij => ⟨hb.ne_left i j hij, hb.ne_right i j hij⟩⟩
  obtain ⟨γ, hγ⟩ := hb.1 i
  exact N.exists_mem γ _ _ hγ

/-- **« the quotient `M = Ω/π₁(S)` is a strongly causal manifold »** (l.3198), for two holonomies, each of them discrete. `N` is any
spacetime of `bbsprop:pp` for `D`, `N.toDual.Space` its `M`. -/
theorem SingularSpacetime.stronglyCausal (N : D.SingularSpacetime) (hl : IsDiscreteHolonomy D.hl) (hr : IsDiscreteHolonomy D.hr) :
    N.toDual.causality.StronglyCausal :=
  (N.isTwoSided hl hr).stronglyCausal

end HolonomyPair

/-! ## 7. `Ω` is not convex -/

/-- The vectors over the points of `S` in `ℝP³`: the multiples `c q`, `c ≠ 0`, of the `q ∈ S`. -/
def projCone (S : Set (kModel (-1) 2)) : Set (KAmb 2) := {v | ∃ c : ℝ, c ≠ 0 ∧ ∃ q ∈ S, v = c • (q : KAmb 2)}

/-- **Convex in `ℝP³`**: of the two projective segments between the images of two points of `S`, over `[x, z]` and over `[x, −z]`, one is
in the image of `S`. -/
def IsProjConvex (S : Set (kModel (-1) 2)) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, segment ℝ (x : KAmb 2) z ⊆ projCone S ∨ segment ℝ (x : KAmb 2) (-z) ⊆ projCone S

theorem kPolar_neg_left' (v w : KAmb 2) : kPolar (-1) (-v) w = -kPolar (-1) v w := by
  rw [kPolar_comm, kPolar_neg_right, kPolar_comm]

theorem pos_of_mul_pos_nonneg {a b : ℝ} (h : 0 < a * b) (hb : 0 ≤ b) : 0 < a := by
  by_contra hc
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hb))

theorem div_pos_of_mul_pos {a k : ℝ} (h : 0 < k * a) : 0 < a / k := by
  have hk := left_ne_zero_of_mul h.ne'
  have : a / k = k * a / k ^ 2 := by field_simp
  rw [this]; positivity

theorem smul_mem_projCone {S : Set (kModel (-1) 2)} {v : KAmb 2} {k : ℝ} (hk : k ≠ 0) (hv : v ∈ projCone S) : k • v ∈ projCone S := by
  obtain ⟨c, hc, q, hq, rfl⟩ := hv
  exact ⟨k * c, mul_ne_zero hk hc, q, hq, by rw [smul_smul]⟩

theorem kForm_pos_of_mem_projCone {S : Set (kModel (-1) 2)} {v : KAmb 2} (hv : v ∈ projCone S) : 0 < kForm (-1) v := by
  obtain ⟨c, hc, q, -, rfl⟩ := hv
  have h1 : kForm (-1) (q : KAmb 2) = 1 := q.2
  rw [← kPolar_self, kPolar_smul_left, kPolar_smul_right, kPolar_self, h1, mul_one]; exact mul_self_pos.2 hc

/-- **A set that is convex in an affine chart of `ℝP³` that contains it is convex in this sense.** The chart is `{φ ≠ 0}`, read in
`{φ = 1}`. -/
theorem IsProjConvex.of_convex_chart {S : Set (kModel (-1) 2)} (φ : KAmb 2 →ₗ[ℝ] ℝ) (hφ : ∀ x ∈ S, φ x ≠ 0)
    (h : Convex ℝ {v | φ v = 1 ∧ v ∈ projCone S}) : IsProjConvex S := by
  have key : ∀ x u : KAmb 2, x ∈ projCone S → u ∈ projCone S → 0 < φ x * φ u → segment ℝ x u ⊆ projCone S := by
    rintro x u hx hu hpos _ ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : φ x ≠ 0 := left_ne_zero_of_mul hpos.ne'
    have h2 : φ u ≠ 0 := right_ne_zero_of_mul hpos.ne'
    have m1 : (φ x)⁻¹ • x ∈ {v | φ v = 1 ∧ v ∈ projCone S} :=
      ⟨by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h1], smul_mem_projCone (inv_ne_zero h1) hx⟩
    have m2 : (φ u)⁻¹ • u ∈ {v | φ v = 1 ∧ v ∈ projCone S} :=
      ⟨by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h2], smul_mem_projCone (inv_ne_zero h2) hu⟩
    set k := a * φ x + b * φ u with hk
    have h3 : 0 < k * φ x := by
      have : k * φ x = a * φ x ^ 2 + b * (φ x * φ u) := by rw [hk]; ring
      rw [this]
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using hpos
      · exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hb hpos.le)
    have hk0 : k ≠ 0 := left_ne_zero_of_mul h3.ne'
    have h4 : 0 < k * φ u := by
      have : (k * φ u) * φ x ^ 2 = (k * φ x) * (φ x * φ u) := by ring
      exact pos_of_mul_pos_nonneg (this ▸ mul_pos h3 hpos) (sq_nonneg _)
    have h5 : 0 ≤ a * φ x / k := by rw [mul_div_assoc]; exact mul_nonneg ha (div_pos_of_mul_pos h3).le
    have h6 : 0 ≤ b * φ u / k := by rw [mul_div_assoc]; exact mul_nonneg hb (div_pos_of_mul_pos h4).le
    have h7 := h m1 m2 h5 h6 (by rw [← add_div, ← hk, div_self hk0])
    have h8 := smul_mem_projCone hk0 h7.2
    rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul] at h8
    convert h8 using 3 <;> field_simp
  intro x hx z hz
  have hx' : (x : KAmb 2) ∈ projCone S := ⟨1, one_ne_zero, x, hx, (one_smul _ _).symm⟩
  rcases lt_or_gt_of_ne (mul_ne_zero (hφ x hx) (hφ z hz)) with h1 | h1
  · refine Or.inr (key _ _ hx' ⟨-1, by norm_num, z, hz, by simp⟩ ?_)
    rw [map_neg, mul_neg]; linarith
  · exact Or.inl (key _ _ hx' ⟨1, one_ne_zero, z, hz, (one_smul _ _).symm⟩ h1)

theorem kForm_combo (x z : kModel (-1) 2) (a b : ℝ) :
    kForm (-1) (a • (x : KAmb 2) + b • (z : KAmb 2)) = a ^ 2 + b ^ 2 + 2 * a * b * kPolar (-1) (x : KAmb 2) z := by
  have h1 : kForm (-1) (x : KAmb 2) = 1 := x.2
  have h2 : kForm (-1) (z : KAmb 2) = 1 := z.2
  rw [← kPolar_self] at h1 h2 ⊢
  simp only [kPolar_add_left, kPolar_add_right, kPolar_smul_left, kPolar_smul_right, h1, h2, kPolar_comm (-1) (z : KAmb 2) x]
  ring

/-- **Neither segment**: two points of a dual domain with `B₋₁(x, z) ≤ −1`. The one over `[x, z]` leaves `AdS_{3,+}` at its middle; on
the other, over `[x, −z]`, `B₋₁(·, l)` changes sign, `l ∈ Λ`. -/
theorem neither_segment {Λ : Set (KAmb 2)} (hne : Λ.Nonempty) {x z : kModel (-1) 2} (hx : x ∈ dualDomain Λ) (hz : z ∈ dualDomain Λ)
    (h : kPolar (-1) (x : KAmb 2) z ≤ -1) :
    ¬ segment ℝ (x : KAmb 2) z ⊆ projCone (dualDomain Λ) ∧ ¬ segment ℝ (x : KAmb 2) (-z) ⊆ projCone (dualDomain Λ) := by
  constructor
  · intro hs
    have h1 := kForm_pos_of_mem_projCone (hs ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩)
    rw [kForm_combo] at h1
    linarith
  · intro hs
    obtain ⟨l, hl⟩ := hne
    have a := hx l hl
    have b := hz l hl
    obtain ⟨c, hc, q, hq, e⟩ := hs ⟨kPolar (-1) (z : KAmb 2) l / (kPolar (-1) (x : KAmb 2) l + kPolar (-1) (z : KAmb 2) l),
      kPolar (-1) (x : KAmb 2) l / (kPolar (-1) (x : KAmb 2) l + kPolar (-1) (z : KAmb 2) l), by positivity, by positivity,
      by field_simp; ring, rfl⟩
    have h1 := congrArg (fun v => kPolar (-1) v l) e
    simp only [kPolar_add_left, kPolar_smul_left, smul_neg] at h1
    rw [kPolar_neg_left', kPolar_smul_left] at h1
    refine mul_ne_zero hc (hq l hl).ne' (h1.symm.trans ?_)
    field_simp; ring

/-- **When the word holds**: a dual domain is convex in `ℝP³` iff `B₋₁ > −1` between its points. -/
theorem isProjConvex_dualDomain_iff {Λ : Set (KAmb 2)} (hne : Λ.Nonempty) : IsProjConvex (dualDomain Λ) ↔
    ∀ x ∈ dualDomain Λ, ∀ z ∈ dualDomain Λ, -1 < kPolar (-1) (x : KAmb 2) z := by
  constructor
  · intro h x hx z hz
    by_contra hc
    obtain ⟨h1, h2⟩ := neither_segment hne hx hz (not_lt.1 hc)
    exact (h x hx z hz).elim h1 h2
  · intro h x hx z hz
    left
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have h1 := h x hx z hz
    have h2 : 0 < kForm (-1) (a • (x : KAmb 2) + b • (z : KAmb 2)) := by
      rw [kForm_combo]
      have h3 : a ^ 2 + b ^ 2 + 2 * a * b * kPolar (-1) (x : KAmb 2) z =
          (a - b) ^ 2 + 2 * (a * b) * (1 + kPolar (-1) (x : KAmb 2) z) := by ring
      rw [h3]
      rcases (mul_nonneg ha hb).eq_or_lt with h4 | h4
      · rw [← h4]
        have : a - b ≠ 0 := fun h5 => by
          have h6 : a = b := by linarith
          rw [h6] at h4 hab
          nlinarith
        rw [mul_zero, zero_mul, add_zero]
        positivity
      · have : 0 < 1 + kPolar (-1) (x : KAmb 2) z := by linarith
        positivity
    have hs := Real.sqrt_pos.2 h2
    refine ⟨_, hs.ne', ⟨(Real.sqrt (kForm (-1) (a • (x : KAmb 2) + b • (z : KAmb 2))))⁻¹ • (a • (x : KAmb 2) + b • (z : KAmb 2)), ?_⟩,
      fun l hl => ?_, ?_⟩
    · change kForm (-1) _ = 1
      rw [← kPolar_self, kPolar_smul_left, kPolar_smul_right, kPolar_self, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt h2.le, inv_mul_cancel₀ h2.ne']
    · rw [kPolar_smul_left, kPolar_add_left, kPolar_smul_left, kPolar_smul_left]
      refine mul_pos (inv_pos.2 hs) ?_
      have a1 := hx l hl; have b1 := hz l hl
      rcases ha.eq_or_lt with rfl | ha
      · obtain rfl : b = 1 := by linarith
        simpa using b1
      · exact add_pos_of_pos_of_nonneg (mul_pos ha a1) (mul_nonneg hb b1.le)
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- **An instance where it is convex**: `Λ` the round circle `{(0, (1, u)) : |u| = 1}`, the limit set of a closed surface with
`μ_l = μ_r`; `Ω = {|y| < t}`. -/
theorem isProjConvex_circle : IsProjConvex (dualDomain {l : KAmb 2 | l.1 = 0 ∧ l.2.1 = 1 ∧ ‖l.2.2‖ = 1}) ∧
    (dualDomain {l : KAmb 2 | l.1 = 0 ∧ l.2.1 = 1 ∧ ‖l.2.2‖ = 1}).Nonempty := by
  have hB : ∀ (v w : KAmb 2), kPolar (-1) v w = v.1 * w.1 + v.2.1 * w.2.1 - ⟪v.2.2, w.2.2⟫ := fun v w => by
    simp only [kPolar, Causal.Flat.minkB]; ring
  have hu : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have key : ∀ x ∈ dualDomain {l : KAmb 2 | l.1 = 0 ∧ l.2.1 = 1 ∧ ‖l.2.2‖ = 1},
      ‖(x : KAmb 2).2.2‖ < (x : KAmb 2).2.1 ∧ |(x : KAmb 2).1| < 1 := fun x hx => by
    have h1 : ‖(x : KAmb 2).2.2‖ < (x : KAmb 2).2.1 := by
      by_cases h0 : (x : KAmb 2).2.2 = 0
      · have := hx (0, (1, EuclideanSpace.single 0 1)) ⟨rfl, rfl, hu⟩
        rw [hB] at this
        simpa [h0] using this
      · have hn : ‖(x : KAmb 2).2.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
        have := hx (0, (1, ‖(x : KAmb 2).2.2‖⁻¹ • (x : KAmb 2).2.2)) ⟨rfl, rfl, by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]⟩
        rw [hB, real_inner_smul_right, real_inner_self_eq_norm_sq] at this
        have e : ‖(x : KAmb 2).2.2‖⁻¹ * ‖(x : KAmb 2).2.2‖ ^ 2 = ‖(x : KAmb 2).2.2‖ := by field_simp
        simp only [e] at this
        linarith
    refine ⟨h1, ?_⟩
    have h2 : kForm (-1) (x : KAmb 2) = 1 := x.2
    simp only [kForm, Causal.Flat.minkQ] at h2
    rw [← sq_lt_one_iff_abs_lt_one]
    nlinarith [norm_nonneg (x : KAmb 2).2.2]
  have hne : {l : KAmb 2 | l.1 = 0 ∧ l.2.1 = 1 ∧ ‖l.2.2‖ = 1}.Nonempty := ⟨(0, (1, EuclideanSpace.single 0 1)), rfl, rfl, hu⟩
  refine ⟨(isProjConvex_dualDomain_iff hne).2 fun x hx z hz => ?_,
    ⟨⟨(0, (1, 0)), by simp [kModel, kForm, Causal.Flat.minkQ]⟩, fun l hl => ?_⟩⟩
  · obtain ⟨a1, a2⟩ := key x hx
    obtain ⟨b1, b2⟩ := key z hz
    rw [hB]
    have h1 := real_inner_le_norm (x : KAmb 2).2.2 (z : KAmb 2).2.2
    have h2 := mul_lt_mul'' a1 b1 (norm_nonneg _) (norm_nonneg _)
    have h3 := mul_lt_mul'' a2 b2 (abs_nonneg _) (abs_nonneg _)
    rw [← abs_mul, one_mul] at h3
    linarith [(abs_lt.1 h3).1]
  · rw [hB, hl.1, hl.2.1]; simp

/-- **What holds for every dual domain**: it is the trace on `X₋₁` of a convex cone, `{v | B₋₁(v, l) > 0 on Λ}`; so the points
`a x + b z`, `a, b ≥ 0`, of `X₋₁` are in it with `x` and `z`: a geodesic segment of `X₋₁` with ends in it, of length `< π` if it is
time-like, is in it. -/
theorem dualDomain_eq_trace (Λ : Set (KAmb 2)) :
    Convex ℝ {v : KAmb 2 | ∀ l ∈ Λ, 0 < kPolar (-1) v l} ∧
    (∀ x : kModel (-1) 2, x ∈ dualDomain Λ ↔ (x : KAmb 2) ∈ {v : KAmb 2 | ∀ l ∈ Λ, 0 < kPolar (-1) v l}) ∧
    ∀ x ∈ dualDomain Λ, ∀ z ∈ dualDomain Λ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ p : kModel (-1) 2,
      (p : KAmb 2) = a • (x : KAmb 2) + b • (z : KAmb 2) → p ∈ dualDomain Λ := by
  have key : ∀ v w : KAmb 2, (∀ l ∈ Λ, 0 < kPolar (-1) v l) → (∀ l ∈ Λ, 0 < kPolar (-1) w l) → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b →
      ∀ l ∈ Λ, 0 < kPolar (-1) (a • v + b • w) l := fun v w hv hw a b ha hb hab l hl => by
    rw [kPolar_add_left, kPolar_smul_left, kPolar_smul_left]
    rcases ha.eq_or_lt with rfl | ha
    · have := mul_pos (show 0 < b by linarith) (hw l hl); linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos ha (hv l hl)) (mul_nonneg hb (hw l hl).le)
  refine ⟨fun v hv w hw a b ha hb hab => key v w hv hw a b ha hb (by linarith), fun x => Iff.rfl,
    fun x hx z hz a b ha hb p hp l hl => ?_⟩
  rw [hp]
  refine key x z hx hz a b ha hb ?_ l hl
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    have h1 : kForm (-1) (p : KAmb 2) = 1 := p.2
    rw [hp, kForm_combo] at h1; norm_num at h1
  · exact h

namespace HolonomyPair

universe u' w'

variable {Γ : Type u'} {I : Type w'} [Group Γ] {D : HolonomyPair Γ I}

/-- For a boundary loop there are `x`, `z ∈ Ω` with `B₋₁(x, z) < −1`, near the future and the past ray. -/
theorem QuadricData.exists_kPolar_lt (Q : D.QuadricData) (i : I) :
    ∃ x ∈ Q.toDualDomainData.Omega, ∃ z ∈ Q.toDualDomainData.Omega, kPolar (-1) (x : KAmb 2) z < -1 := by
  have hb := (Q.rayBound_mem i true).1
  have hb' := (Q.rayBound_mem i false).1
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, r < 0 ∧ Real.tanh r < min (Q.rayBound i true) (Q.rayBound i false) := by
    set m := min (Q.rayBound i true) (Q.rayBound i false)
    have hm : m ∈ Ioo (-1 : ℝ) 1 := ⟨lt_min hb hb', (min_le_left _ _).trans_lt (Q.rayBound_mem i true).2⟩
    refine ⟨min (Real.artanh m) 0 - 1, by linarith [min_le_right (Real.artanh m) 0], ?_⟩
    have := (sign_tanh_lt_iff (ε := 1) (Or.inl rfl) hm (min (Real.artanh m) 0 - 1)).2 (by linarith [min_le_left (Real.artanh m) 0])
    simpa using this
  have hε := Q.ε_mul_self i
  have hεe := (Q.isEnd i).ε_eq
  have ht : Q.ε i * Real.tanh (Q.ε i * r) = Real.tanh r := by
    rcases hεe with h | h <;> rw [h] <;> simp
  have hv : ∀ b, adsBTZLinePt (adsBTZSign_eq b) (Q.ε i * r) ∈ Q.halfLine i b := fun b => by
    rw [halfLine, adsBTZHalfLine_eq_image (adsBTZSign_eq b)]
    exact ⟨_, by rw [mem_setOf_eq, ht]; cases b; exacts [hr.trans_le (min_le_right _ _), hr.trans_le (min_le_left _ _)], rfl⟩
  have h1 := frontier_subset_closure (Q.smul_halfLine_mem_frontier i true (hv true))
  have h2 := frontier_subset_closure (Q.smul_halfLine_mem_frontier i false (hv false))
  have h3 : kPolar (-1) ((Q.g i • adsBTZLinePt (adsBTZSign_eq true) (Q.ε i * r) : kModel (-1) 2) : KAmb 2)
      (Q.g i • adsBTZLinePt (adsBTZSign_eq false) (Q.ε i * r) : kModel (-1) 2) < -1 := by
    rw [coe_smul_kModel, coe_smul_kModel, kPolar_kGroup, kPolar_neg_one_eq]
    simp only [adsBTZLinePt, adsBTZSign, cond_true, cond_false, eSp]
    have h4 : 0 < Real.sinh (Q.ε i * r) ^ 2 := by
      have : Real.sinh (Q.ε i * r) ≠ 0 := fun h => by
        rw [Real.sinh_eq_zero] at h
        rcases mul_eq_zero.1 h with h | h
        · rw [h] at hε; norm_num at hε
        · exact hr0.ne h
      positivity
    have h5 := Real.cosh_sq (Q.ε i * r)
    simp
    nlinarith
  have hB : Continuous fun p : kModel (-1) 2 × kModel (-1) 2 => kPolar (-1) (p.1 : KAmb 2) p.2 :=
    kPolarCLM.continuous₂.comp ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  have h6 : (Q.g i • adsBTZLinePt (adsBTZSign_eq true) (Q.ε i * r), Q.g i • adsBTZLinePt (adsBTZSign_eq false) (Q.ε i * r)) ∈
      closure ((Q.toDualDomainData.Omega : Set (kModel (-1) 2)) ×ˢ (Q.toDualDomainData.Omega : Set (kModel (-1) 2))) := by
    rw [closure_prod_eq]; exact ⟨h1, h2⟩
  obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 h6 _ (isOpen_lt hB continuous_const) h3
  exact ⟨p.1, hp'.1, p.2, hp'.2, hp⟩

/-- **`Ω` is determined by `(h_l, h_r)` up to the sign**: `x ↦ σ x`, `σ = ±1`, takes the domain of any data on the quadric into that of any
spacetime of `bbsprop:pp`. In `AdS_{3,+} = X₋₁/±1` there is one `Ω`. -/
theorem SingularSpacetime.exists_sign (N : D.SingularSpacetime) (Q : D.QuadricData) : ∃ σ : ℝ, σ * σ = 1 ∧
    ∀ x ∈ Q.toDualDomainData.Omega, ∀ l ∈ N.toDual.Λ, 0 < kPolar (-1) (σ • (x : KAmb 2)) l := by
  obtain ⟨X, Y, hb⟩ := D.exists_isBase
  have hr : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ r • kNull (X i) (Y i) ∈ Q.Λ := fun i => by
    obtain ⟨γ, hγ⟩ := hb.1 i; exact Q.exists_mem γ _ _ hγ
  have hs : ∀ i, ∃ s : ℝ, s ≠ 0 ∧ s • kNull (X i) (Y i) ∈ N.toDual.Λ := fun i => by
    obtain ⟨γ, hγ⟩ := hb.1 i; exact N.exists_mem γ _ _ hγ
  choose r hr0 hr using hr
  choose s hs0 hs using hs
  have pos : ∀ t : Fin 3 → ℝ, (∀ i, t i ≠ 0) → (∀ i j, 0 ≤ kPolar (-1) (t i • kNull (X i) (Y i)) (t j • kNull (X j) (Y j))) →
      ∀ i, 0 < t 0 * t i := fun t ht h i => by
    by_cases hi : i = 0
    · rw [hi]; exact mul_self_pos.2 (ht 0)
    · have h1 := h 0 i
      rw [kPolar_smul_left, kPolar_smul_right, ← mul_assoc] at h1
      exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h1 (hb.2 0 i (Ne.symm hi))) (mul_ne_zero (ht 0) (ht i)).symm
  have pr := pos r hr0 fun i j => Q.nonneg _ (hr i) _ (hr j)
  have ps := pos s hs0 fun i j => (N.null _ (hs i)).2.2 _ (hs j)
  have hτ : r 0 * s 0 ≠ 0 := mul_ne_zero (hr0 0) (hs0 0)
  -- a pair of attracting points has the same relative sign as the base
  have key : ∀ γ ξ η, D.Attr γ ξ η → kNull ξ η ∈ N.toDual.Λ → ∃ t : ℝ, 0 < (r 0 * s 0) * t ∧ t • kNull ξ η ∈ Q.Λ := by
    intro γ ξ η hγ hn
    obtain ⟨t, ht, htQ⟩ := Q.exists_mem γ ξ η hγ
    refine ⟨t, ?_, htQ⟩
    obtain ⟨i, hi⟩ := DualCausal.exists_kPolar_ne_zero (x := X) (y := Y) (fun i j hij => ⟨hb.ne_left i j hij, hb.ne_right i j hij⟩)
      hγ.1.1 hγ.2.1
    set β := kPolar (-1) (kNull ξ η) (kNull (X i) (Y i))
    have h1 : 0 ≤ s i * β := by
      have := (N.null _ hn).2.2 _ (hs i); rwa [kPolar_smul_right] at this
    have h2 : 0 ≤ t * (r i * β) := by
      have := Q.nonneg _ htQ _ (hr i); rwa [kPolar_smul_left, kPolar_smul_right] at this
    have h1' : 0 < s i * β := lt_of_le_of_ne h1 (mul_ne_zero (hs0 i) hi).symm
    have h2' : 0 < t * (r i * β) := lt_of_le_of_ne h2 (mul_ne_zero ht (mul_ne_zero (hr0 i) hi)).symm
    have h3 : (r 0 * s 0 * t) * (r i * β * s i) ^ 2 = (r 0 * r i) * (s 0 * s i) * (t * (r i * β)) * (s i * β) := by ring
    exact pos_of_mul_pos_nonneg (h3 ▸ mul_pos (mul_pos (mul_pos (pr i) (ps i)) h2') h1') (sq_nonneg _)
  set σ := (r 0 * s 0) / |r 0 * s 0| with hσ
  have hσσ : σ * σ = 1 := by rw [hσ, div_mul_div_comm, abs_mul_abs_self, div_self (mul_self_ne_zero.2 hτ)]
  refine ⟨σ, hσσ, fun x hx l hl => ?_⟩
  obtain ⟨δ, hδ, h⟩ := exists_mul_norm_le_kPolar Q.isCompact hx
  have h1 : N.toDual.Λ ⊆ {v | δ * ‖v‖ ≤ kPolarCLM (σ • (x : KAmb 2)) v} := by
    rw [N.eq_closure]
    refine closure_minimal ?_ (isClosed_le (continuous_const.mul continuous_norm) (kPolarCLM (σ • (x : KAmb 2))).continuous)
    rintro _ ⟨hn, γ, ξ, η, hγ, rfl⟩
    obtain ⟨t, ht, htQ⟩ := key γ ξ η hγ hn
    have h2 := h.self_of_nhds _ (PointedCone.subset_hull htQ)
    rw [norm_smul, kPolar_smul_right, Real.norm_eq_abs] at h2
    have ht0 : t ≠ 0 := right_ne_zero_of_mul ht.ne'
    have h3 : t = |t| * σ := by
      have h4 := abs_of_pos ht
      rw [abs_mul] at h4
      rw [hσ, ← mul_div_assoc, eq_div_iff (abs_ne_zero.2 hτ)]
      rcases lt_or_gt_of_ne ht0 with h5 | h5
      · rw [abs_of_neg h5, abs_of_neg (neg_of_mul_pos_left ht h5.le)]; ring
      · rw [abs_of_pos h5, abs_of_pos (pos_of_mul_pos_nonneg ht h5.le)]
    change δ * _ ≤ kPolar (-1) _ _
    rw [kPolar_smul_left]
    have h6 : 0 < |t| := abs_pos.2 ht0
    refine le_of_mul_le_mul_left ?_ h6
    calc |t| * (δ * ‖kNull ξ η‖) = δ * (|t| * ‖kNull ξ η‖) := by ring
      _ ≤ _ := h2
      _ = |t| * (σ * kPolar (-1) (x : KAmb 2) (kNull ξ η)) := by rw [← mul_assoc, ← h3]
  exact lt_of_lt_of_le (mul_pos hδ (norm_pos_iff.2 (N.null l hl).1)) (h1 hl)

/-- **`Ω` is not convex as soon as there is a boundary component** (against l.3196): two points of it that neither projective segment
joins in it. -/
theorem SingularSpacetime.exists_neither_segment (N : D.SingularSpacetime) (i : I) :
    ∃ x ∈ N.toDual.Omega, ∃ z ∈ N.toDual.Omega, kPolar (-1) (x : KAmb 2) z < -1 ∧
      ¬ segment ℝ (x : KAmb 2) z ⊆ projCone N.toDual.Omega ∧ ¬ segment ℝ (x : KAmb 2) (-z) ⊆ projCone N.toDual.Omega := by
  obtain ⟨Q⟩ := D.nonempty_quadricData
  obtain ⟨σ, hσ, h⟩ := N.exists_sign Q
  obtain ⟨x, hx, z, hz, hxz⟩ := Q.exists_kPolar_lt i
  have hm : ∀ y : kModel (-1) 2, σ • (y : KAmb 2) ∈ kModel (-1) 2 := fun y => by
    change kForm (-1) _ = 1
    have h1 : kForm (-1) (y : KAmb 2) = 1 := y.2
    rw [← kPolar_self, kPolar_smul_left, kPolar_smul_right, kPolar_self, h1, mul_one, hσ]
  have h1 : (⟨_, hm x⟩ : kModel (-1) 2) ∈ dualDomain N.toDual.Λ := h x hx
  have h2 : (⟨_, hm z⟩ : kModel (-1) 2) ∈ dualDomain N.toDual.Λ := h z hz
  have h3 : kPolar (-1) (σ • (x : KAmb 2)) (σ • (z : KAmb 2)) < -1 := by
    rwa [kPolar_smul_left, kPolar_smul_right, ← mul_assoc, hσ, one_mul]
  obtain ⟨γ, ξ, η, -, hγ⟩ := D.exists_not_mem i
  obtain ⟨t, -, ht⟩ := N.exists_mem γ ξ η hγ
  exact ⟨_, h1, _, h2, h3, neither_segment ⟨_, ht⟩ h1 h2 h3.le⟩

/-- **`Ω` is not convex in `ℝP³`**, nor in any affine chart `{φ ≠ 0}` that contains it. -/
theorem SingularSpacetime.omega_convex_false (N : D.SingularSpacetime) (i : I) : ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) ∧
    ∀ φ : KAmb 2 →ₗ[ℝ] ℝ, (∀ x ∈ N.toDual.Omega, φ x ≠ 0) →
      ¬ Convex ℝ {v | φ v = 1 ∧ v ∈ projCone (N.toDual.Omega : Set (kModel (-1) 2))} := by
  obtain ⟨x, hx, z, hz, -, h1, h2⟩ := N.exists_neither_segment i
  have h : ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) := fun hc => (hc x hx z hz).elim h1 h2
  exact ⟨h, fun φ hφ hc => h (.of_convex_chart φ hφ hc)⟩

end HolonomyPair

/-! ## 8. Surfaces -/

namespace CompleteSurfacePair

universe v

variable {S : Type v} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] (P : CompleteSurfacePair S)

omit [ConnectedSpace S] in
/-- **l.3196–3199 for a surface**: for the holonomies of two complete metrics, every `M = Ω/π₁(S)` of `bbsprop:pp` is strongly causal, and,
if one boundary loop is given at least, its `Ω` is not convex. -/
theorem stronglyCausal {s₀ : S} {I : Type v} {D : HolonomyPair (FundamentalGroup S s₀) I} (Hl : P.left.IsHolonomy s₀ D.hl)
    (Hr : P.right.IsHolonomy s₀ D.hr) (N : D.SingularSpacetime) :
    N.toDual.causality.StronglyCausal ∧ (Nonempty I → ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2))) :=
  ⟨N.stronglyCausal (P.complete_left.finite_bounded Hl) (P.complete_right.finite_bounded Hr),
    fun ⟨i⟩ => (N.omega_convex_false i).1⟩

/-- **With the existence**, as in `GX.CompleteSurfacePair.exists_spacetime`. -/
theorem exists_spacetime_stronglyCausal {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧
      (∀ C, GeodesicBoundaryStructure.IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧ ∃ N : D.SingularSpacetime,
        N.toDual.causality.StronglyCausal ∧ ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) := by
  obtain ⟨D, rfl, rfl, h1, h2, ⟨N⟩⟩ := P.exists_spacetime Hl Hr
  obtain ⟨h3, h4⟩ := P.stronglyCausal Hl Hr N
  exact ⟨D, rfl, rfl, h1, h2, N, h3, h4 h2⟩

end CompleteSurfacePair

/-! ## 9. Instances -/

namespace Pants

theorem isDiscreteHolonomy : IsDiscreteHolonomy pslHom := fun C =>
  (finite_bounded C).subset fun _ ⟨A, hA, h⟩ => ⟨A, A, hA, hA, h, h⟩

/-- **A pair of pants, two of its boundary loops, `h_l = h_r`**: `M̂` exists, `M` is strongly causal and `Ω` is not convex. -/
theorem stronglyCausal_pantsPair : ∃ N : pantsPair.SingularSpacetime,
    N.toDual.causality.StronglyCausal ∧ ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) := by
  obtain ⟨N⟩ := pantsPair.nonempty_singularSpacetime
  exact ⟨N, N.stronglyCausal isDiscreteHolonomy isDiscreteHolonomy, (N.omega_convex_false true).1⟩

end Pants

namespace Torus

theorem isDiscreteHolonomy (p : Params) : IsDiscreteHolonomy (pslHom p) := finite_bounded p

/-- **A one-holed torus, `h_l` and `h_r` not conjugate**, the commutator for boundary loop. -/
theorem stronglyCausal_examplePair : (∀ g : PSL(2, ℝ), ∃ γ, examplePair.hr γ ≠ g * examplePair.hl γ * g⁻¹) ∧
    ∃ N : examplePair.SingularSpacetime,
      N.toDual.causality.StronglyCausal ∧ ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) := by
  obtain ⟨N⟩ := examplePair.nonempty_singularSpacetime
  exact ⟨examplePair_ne_conj, N, N.stronglyCausal (isDiscreteHolonomy pL) (isDiscreteHolonomy pR), (N.omega_convex_false ()).1⟩

end Torus

/-- **A surface that is not compact**, a pair of pants with a funnel, `μ_l = μ_r`. -/
theorem FunnelPants.stronglyCausal_fpants (s₀ : fpants) : ¬ CompactSpace fpants ∧
    ∃ D : HolonomyPair (FundamentalGroup fpants s₀) fpantsPair.left.BoundaryComponent,
      fpantsPair.left.IsHolonomy s₀ D.hl ∧ fpantsPair.right.IsHolonomy s₀ D.hr ∧ ∃ N : D.SingularSpacetime,
        N.toDual.causality.StronglyCausal ∧ ¬ IsProjConvex (N.toDual.Omega : Set (kModel (-1) 2)) := by
  obtain ⟨hl, Hl⟩ := fpantsPair.left.exists_isHolonomy s₀
  obtain ⟨hr, Hr⟩ := fpantsPair.right.exists_isHolonomy s₀
  obtain ⟨D, rfl, rfl, -, -, N, h⟩ := fpantsPair.exists_spacetime_stronglyCausal Hl Hr
  exact ⟨noncompactSpace, D, Hl, Hr, N, h⟩

end GX
