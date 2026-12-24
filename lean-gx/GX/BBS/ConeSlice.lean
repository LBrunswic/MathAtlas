import GX.BBS.ConeValue
import GX.Lorentz.RadialGraph
import GX.Lorentz.ParticleChart
import GX.Lorentz.CylindricalRetract
import GX.Lorentz.GraphReplace

/-!
# The cylindrical neighbourhoods of the interaction `p₀` in `e(Σ)` (BBS § 7.2)

Research target `T-bbs-s7-cone-slice` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N69 § 3); `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. A step towards `bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042–3050); no label is marked (SCOPE (a)). 0 `sorry`, standard axioms only.

> There is a cylindrical neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the
> interaction point $p_0$ in $e(\Sigma)$ such that $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to
> $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. (l.3046–3050)

`Σ` is a causally regular HS-sphere with elliptic singularities only, as in `GX.SurgeryKey.surgery_key`; `e(Σ)` its suspension at `κ = −1`, `p₀ = x` the vertex; `𝒫_θ`, of points `(t, σ, φ)`, the model of a massive particle of cone angle `θ`. `Ψ` is a collar of `GX.ConeValue.surgery_key_collar_value`: an embedding of record of `{p₀} ∪ e(N)` in `𝒫_θ`, `N` an open neighbourhood of the closed de Sitter region, `p₀ ↦ (t₀, c)`, which keeps the distance `d` to the vertex. `I^±(p₀)` are `ownChronFuture`, `ownChronPast`.

## Main declarations

* **`IsConeSlice`**, the data `S₋⁰`, `S₊⁰`, `C₀` for `δ`, `R`: `S±⁰` are space-like surfaces of record, disjoint, homeomorphic to `ℂ`, equal to `Ψ⁻¹{t = t₀ ± δ}` off `I^±(p₀)`, every point of `S₋⁰` joined to a point of `S₊⁰` by an own time-like curve; `C₀ ∋ p₀` is open, `≃ₜ ℝ³`, with `∂C₀ ∩ I^±(p₀) = S±⁰ ∩ I^±(p₀) ≃ₜ ℂ`;
  and `Ψ` restricted to `C₀ ∖ (I⁺(p₀) ∪ I⁻(p₀))` is an embedding of record whose range is exactly `{|t − t₀| < δ, σ < R, |t − t₀| ≤ σ}`.
* **`exists_isConeSlice`**, for every such collar `Ψ`: they exist for all `0 < δ < R < π/2`; and in any neighbourhood `O` of `p₀` there is one `r₀` such that for all `0 < δ < R ≤ r₀` they exist with `closure C₀ ⊆ O`.
* **`cone_slice`**: the same under the hypotheses of `GX.SurgeryKey.surgery_key`, one `N` and one `Ψ` for all `δ`, `R`.
* **The sets.** `IsFrame`, `exists_frame`: what is used of the collar. `slice`, `core`: `S±⁰` and `C₀`. `isSpacelikeSurface_slice`; `clausesAt_radial`: a radial graph in any chart into `𝒫_α`, of a particle structure, has the clauses of record, on the line too.
* **Tools.** `exists_radius`, `frontier_star`, `nonempty_star_homeo`, `nonempty_cap_homeo`: star-shaped sets of a suspension. `nonempty_stretch`: a surface that is a graph over `{σ > σ₂}` is homeomorphic to its part `{σ < δ}` and the rest. `ray_reach`, `ray_star`, `ray_exit`: rays of `𝒫_θ`. `ownChronFuture_through`, `isOwnCurve_concat`: own curves through the vertex.
* **Instance** `instance_cone_slice`: every `θ > 0`, three singular lines, `δ = 1/2`, `R = 1`.

## The proof

*The choices.* The set `K ⊆ N` of the directions of the rays that meet `{σ = 1, |t − t₀| ≤ s₁}`, `s₁ > 1` close to `1`, is compact, and contains the closed de Sitter region. Off `K` the rays of `N` have `sin σ ≤ T sin |t − t₀|`, `T = sin 1 / sin s₁ < 1`. Then `F` is a profile of `GX.RadialGraph.eventually_exists_isCapProfile`, for this `T`, `σ₁ = δ/2` and `c` small: `F = a_c`, the level `{d = c}`, for `σ ≤ σ₁`, `F = δ` for `σ ≥ σ₂`, `σ₂ < δ`, and `sin σ > T sin F(σ)` for `σ ≥ σ₁`.
*The sets.* In `e(N)`, `S±⁰ = {±(t − t₀) = F(σ)}` and `C₀ = {|t − t₀| < F(σ), σ < R}`; over the complement of `K`, `S±⁰ = {d = c}` in `e(ℍ²±(Σ))` and `C₀ = {d < c}`. Over `N ∖ K` the two definitions agree (`IsFrame.compare`). The two open sets of directions cover `Σ`, which gives that `S±⁰`, `C₀` are closed, open.
*Space-like.* Off `p₀`, where `e(Σ)` is a particle structure: the graph of `F` in the collar, that of `a_c` in the chart of `GX.ConeValue.exists_cone_chart` about each ray, over a cone point too.
*Topology.* `C₀` is star-shaped, with a continuous radius `ρ₀` on `Σ`; so `C₀ ≃ₜ e(Σ) ≃ₜ ℝ³` and `∂C₀ ∩ I^±(p₀) ≃ₜ ℍ²±(Σ) ≃ₜ ℂ`. `S±⁰` is homeomorphic to `S±⁰ ∩ I^±(p₀)` by a stretch along `σ` that moves only `{σ > σ₂}`; no Schoenflies theorem is used.
*Curves.* From `I⁻(p₀)` through `p₀`; elsewhere a vertical segment of `𝒫_θ` in `{|t − t₀| ≤ σ}`.

## Hypothesis checklist

| the target | here |
|---|---|
| `Σ` as in `GX.SurgeryKey.surgery_key` | ✓ the same terms |
| `Ψ` the collar of T-bbs-s7-cone-value | ✓ every `Ψ` with `IsKeyCollar`, `IsConeMap`, `closure T ⊆ N` |
| `0 < δ < r < π/2` | ✓ all; `r` is `R` |
| `{t = ±δ}`, `p₀ ↦ (0, c)` | ✓ `t₀ ± δ`, `(t₀, c)`, every `t₀` |
| `S±⁰` disjoint, space-like of record, `≃ₜ ℂ`, equal to `Ψ⁻¹{t = ±δ}` off `I^±(p₀)` | ✓ |
| own time-like curves from `S₋⁰` to `S₊⁰` | ✓ |
| `C₀` open, `≃ₜ ℝ³`, its caps, `C₀` off `I^±(p₀)` | ✓ |
| « in any given neighbourhood of `p₀` for `δ`, `r` small » | ✓ one `r₀` for all `δ < r ≤ r₀`; `closure C₀` |

## SCOPE (disclosed)

* **(a) The corollary l.3042–3050 is not proved**: nothing on `M`, and no definition of « cylindrical » for a relation at an interaction.
* **(b) `S±⁰`, `C₀` depend on `δ`, `R`** and on a choice of `F`; no uniqueness, no monotonicity in `δ` is stated.
* **(c) No causal property of `S±⁰` in the large** is stated: neither acausal nor Cauchy, only the local clauses of record.
* **(d) `d`** is the formula of `GX.ConeValue.coneDist`, not a supremum of lengths.
* **(e) `C¹`.** « Space-like surface of record » is `C¹` off the lines (DEC-257 (d)). `S±⁰` are not claimed `C^∞`, and those built here are not `C²`: `F` is a `C¹` minimum, whose second derivative jumps where `a_c = δ ± η`. With a `C^∞` profile: `GX/BBS/ConeSliceSmooth.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`. The proof of `isOwnCurve_concat` is the probe of `campaign/T-bbs-vertex-own-futures/AUDIT-1.json`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped NNReal
open GX.AnnulusIso GX.DeSitterSide GX.EndsProjective GX.SurgeryKey GX.SurgeryExample GX.SphHemiCone GX.AnnulusCollar GX.ConeValue
open GX.RadialGraph GX.SlicePush GX.SingularChartStructure
open GX.AnnulusNormalForm (leafSign)

namespace GX.ConeSlice


/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The motion along a ray of `𝒫_θ` -/

section Ray

variable {θ : ℝ} {t₀ a b : ℝ} {φ : AddCircle θ}

theorem kStrX_nonneg' {y : ℝ} (hy : y ≤ 4) : 0 ≤ kStrX y := by
  rcases le_or_gt y 0 with h | h
  · rw [kStrX_of_nonpos h]; exact Real.sqrt_nonneg _
  · rw [kStrX_of_pos h]; exact div_nonneg (by linarith) (by linarith)

theorem cos_rad_pos (w : SphHemiCone θ) : 0 < Real.cos (rad w) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w, Real.pi_pos], rad_lt w⟩

theorem sin_rad_nonneg (w : SphHemiCone θ) : 0 ≤ Real.sin (rad w) := Real.sin_nonneg_of_nonneg_of_le_pi (rad_nonneg w) (by linarith [rad_lt w, Real.pi_pos])

theorem abs_sin {u : ℝ} (hu : |u| < Real.pi) : |Real.sin u| = Real.sin |u| := (Real.abs_sin_eq_sin_abs_of_abs_le_pi hu.le)

theorem abs_le_pi_div_two {u : ℝ} (hu : |u| < Real.pi) (hc : 0 ≤ Real.cos u) : |u| ≤ Real.pi / 2 := by
  by_contra h
  have := Real.cos_neg_of_pi_div_two_lt_of_lt (not_le.1 h) (by linarith)
  rw [Real.cos_abs] at this; linarith

/-- `sin σ |a| = b sin |t|` along a ray. -/
theorem ray_sin {r : ℝ} {w : ParticleSpace θ} (h : IsRayPt t₀ a b φ r w) (hb : 0 ≤ b) (hw : |w.1 - t₀| < Real.pi) : Real.sin (rad w.2) * |a| = b * Real.sin |w.1 - t₀| := by
  have h1 := h.sin_eq
  have h2 := congrArg abs h1
  rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (sin_rad_nonneg w.2)] at h2
  rw [← abs_sin hw, h2, mul_comm]

/-- **A ray reaches every distance `s` allowed by its direction**, at a time `|t - t₀| ≤ π/2`. -/
theorem ray_reach {P : ℝ≥0 → ParticleSpace θ} (h : ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (P r)) (hP : ∀ r, |(P r).1 - t₀| < Real.pi) (hb : 0 < b) {s : ℝ} (hs : 0 < s) (hs' : s < Real.pi / 2) (hab : Real.sin s * |a| ≤ b) :
    ∃ r : ℝ≥0, 0 < r ∧ rad (P r).2 = s ∧ |(P r).1 - t₀| ≤ Real.pi / 2 := by
  have htan : 0 < Real.tan s := Real.tan_pos_of_pos_of_lt_pi_div_two hs hs'
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, hs'⟩
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs (by linarith)
  have key : ∃ r : ℝ, 0 < r ∧ kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r * b = Real.tan s ∧ (a ^ 2 - b ^ 2) * r ^ 2 ≤ 4 := by
    rcases le_or_gt (a ^ 2 - b ^ 2) 0 with hy | hy
    · have k := fun r : ℝ => mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg r)
      exact ⟨Real.tan s / b, div_pos htan hb, by rw [kStrM_of_nonpos (k _), one_mul, div_mul_cancel₀ _ hb.ne'], (k _).trans (by norm_num)⟩
    · set y := a ^ 2 - b ^ 2 with hydef
      have hsq : 0 < √y := Real.sqrt_pos.2 hy
      have hsy : √y ^ 2 = y := Real.sq_sqrt hy.le
      have hle : Real.tan s ≤ b / √y := by
        rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcos hsq]
        refine le_of_sq_le_sq ?_ (mul_pos hb hcos).le
        have h1 : (Real.sin s * |a|) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hab 2
        rw [mul_pow, sq_abs] at h1
        rw [mul_pow, mul_pow, hsy, Real.cos_sq', hydef]; nlinarith
      have hc : ContinuousOn (fun r : ℝ => kStrM (y * r ^ 2) * r * b) (Icc 0 (2 / √y)) := (((continuous_kStrM.comp (by fun_prop)).mul continuous_id).mul continuous_const).continuousOn
      have h4 : y * (2 / √y) ^ 2 = 4 := by rw [div_pow, hsy]; field_simp; norm_num
      obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := intermediate_value_Icc (by positivity) hc (show Real.tan s ∈ Icc _ _ from ⟨by simp [htan.le], by
        simp only [h4]
        rw [kStrM_of_nonneg (by norm_num)]
        refine hle.trans (le_of_eq ?_); field_simp; norm_num⟩)
      refine ⟨r, lt_of_le_of_ne hr0 ?_, hr, ?_⟩
      · rintro rfl
        simp only [mul_zero, zero_mul] at hr
        exact htan.ne hr
      · rw [← h4]; gcongr
  obtain ⟨r, hr, h1, h2⟩ := key
  obtain ⟨c1, c2, c3, -⟩ := h ⟨r, hr.le⟩
  refine ⟨⟨r, hr.le⟩, hr, ?_, abs_le_pi_div_two (hP _) ?_⟩
  · refine Real.injOn_tan ⟨by linarith [rad_nonneg (P ⟨r, hr.le⟩).2], rad_lt _⟩ ⟨by linarith, hs'⟩ ?_
    rw [c3]; exact h1
  · rw [c1]; exact mul_nonneg (cos_rad_pos _).le (kStrX_nonneg' h2)

/-- Along a ray `|t - t₀|` is `0` if `a = 0`, and increases if `a ≠ 0`, as long as it is at most `π/2`. -/
theorem ray_abs_lt {r r' : ℝ} {w w' : ParticleSpace θ} (h : IsRayPt t₀ a b φ r w) (h' : IsRayPt t₀ a b φ r' w') (hr : 0 ≤ r) (hrr : r < r') (hw : |w.1 - t₀| < Real.pi) (hw' : |w'.1 - t₀| ≤ Real.pi / 2) :
    (a = 0 → |w.1 - t₀| = 0) ∧ (a ≠ 0 → |w.1 - t₀| < |w'.1 - t₀|) := by
  obtain ⟨-, l2, l3⟩ := h.lt h' hr hrr hw hw'
  have hs := h.2.1
  have hm : 0 ≤ Real.cos (rad w.2) * (kStrM ((a ^ 2 - b ^ 2) * r ^ 2) * r) := mul_nonneg (cos_rad_pos _).le (mul_nonneg (kStrM_pos _).le hr)
  rw [← mul_assoc] at hs
  have hw1 := abs_lt.1 hw
  refine ⟨fun ha => ?_, fun ha => ?_⟩
  · rw [ha, mul_zero] at hs
    rw [abs_eq_zero]
    exact (Real.sin_eq_zero_iff_of_lt_of_lt hw1.1 hw1.2).1 hs
  · rcases lt_or_gt_of_ne ha with ha | ha
    · have h1 : w.1 - t₀ ≤ 0 := by
        by_contra h2
        have := Real.sin_pos_of_pos_of_lt_pi (not_le.1 h2) hw1.2
        rw [hs] at this; nlinarith
      rw [abs_of_nonpos h1, abs_of_nonpos (by linarith [l3 ha])]; linarith [l3 ha]
    · have h1 : 0 ≤ w.1 - t₀ := by
        by_contra h2
        have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 h2) hw1.1
        rw [hs] at this; nlinarith
      rw [abs_of_nonneg h1, abs_of_nonneg (by linarith [l2 ha])]; linarith [l2 ha]

/-- Along a time-like ray `t` increases faster than `σ`. -/
theorem sub_lt_sub_of_sin {σ σ' u u' : ℝ} {A : ℝ} (hA : 0 < A) (hbA : b ≤ A) (h : Real.sin σ * A = b * Real.sin u) (h' : Real.sin σ' * A = b * Real.sin u') (h0 : 0 ≤ σ) (h1 : σ < u) (h2 : u < u') (h3 : u' ≤ Real.pi / 2) (h4 : σ' ≤ Real.pi / 2) :
    σ' - σ < u' - u := by
  by_contra h5
  have hd : 0 < (u' - u) / 2 := by linarith
  have k1 : Real.sin u' - Real.sin u = 2 * Real.sin ((u' - u) / 2) * Real.cos ((u' + u) / 2) := Real.sin_sub_sin _ _
  have k2 : Real.sin (σ + (u' - u)) - Real.sin σ = 2 * Real.sin ((u' - u) / 2) * Real.cos (σ + (u' - u) / 2) := by
    rw [Real.sin_sub_sin]; congr 2 <;> [congr 1; skip] <;> ring_nf
  have k3 : Real.sin (σ + (u' - u)) ≤ Real.sin σ' := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, h4⟩ (by linarith)
  have k4 : 0 < Real.sin ((u' - u) / 2) := Real.sin_pos_of_pos_of_lt_pi hd (by linarith)
  have k5 : Real.cos ((u' + u) / 2) < Real.cos (σ + (u' - u) / 2) := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have k6 : 0 ≤ Real.cos ((u' + u) / 2) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have k7 : Real.sin u' - Real.sin u < Real.sin σ' - Real.sin σ := by
    have := mul_lt_mul_of_pos_left k5 (by linarith : 0 < 2 * Real.sin ((u' - u) / 2))
    linarith
  have k8 : 0 ≤ Real.sin u' - Real.sin u := by rw [k1]; positivity
  nlinarith

variable {c δ σ₁ σ₂ : ℝ} {F : ℝ → ℝ}

theorem capProfile_sub_le (hF : IsCapProfile c δ σ₁ σ₂ F) {σ σ' : ℝ} (h : σ ≤ σ') : F σ' - F σ ≤ σ' - σ := by
  have := Convex.image_sub_le_mul_sub_of_deriv_le (D := univ) convex_univ (hF.contDiff.continuous.continuousOn) ((hF.contDiff.differentiable one_ne_zero).differentiableOn) (C := 1) (fun x _ => (abs_lt.1 (hF.abs_deriv_lt x)).2.le) σ trivial σ' trivial h
  linarith

/-- **Star-shaped**: on a ray, if `(σ', t')` is under the profile, in the wide sense, all the points before are strictly under it. -/
theorem ray_star (hF : IsCapProfile c δ σ₁ σ₂ F) (hδ : 0 < δ) (hδ' : δ < Real.pi / 2) (h₂ : σ₂ ≤ δ) {R r r' : ℝ} (hR : 0 < R) {w w' : ParticleSpace θ} (h : IsRayPt t₀ a b φ r w) (h' : IsRayPt t₀ a b φ r' w') (hb : 0 ≤ b) (hr : 0 ≤ r) (hrr : r < r')
    (hw : |w.1 - t₀| < Real.pi) (h1 : |w'.1 - t₀| ≤ F (rad w'.2)) (h2 : rad w'.2 ≤ R) : |w.1 - t₀| < F (rad w.2) ∧ rad w.2 < R := by
  have hu' : |w'.1 - t₀| ≤ δ := h1.trans (hF.le_const _ (rad_nonneg _))
  have hw' : |w'.1 - t₀| ≤ Real.pi / 2 := by linarith
  obtain ⟨m1, m2⟩ := ray_abs_lt h h' hr hrr hw hw'
  have m3 := (h.lt h' hr hrr hw hw').1
  have s1 := ray_sin h hb hw
  have s2 := ray_sin h' hb (by linarith)
  have hz : b = 0 → rad w.2 = 0 := fun hb0 => by
    have := h.2.2.1
    rw [hb0, mul_zero, Real.tan_eq_sin_div_cos, div_eq_zero_iff] at this
    exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [rad_nonneg w.2, Real.pi_pos]) (by linarith [rad_lt w.2, Real.pi_pos])).1 (this.resolve_right (cos_rad_pos _).ne')
  have hσ : rad w.2 ≤ rad w'.2 := by
    rcases hb.eq_or_lt with hb0 | hb0
    · rw [hz hb0.symm]; exact rad_nonneg _
    · exact (m3 hb0).le
  constructor
  · have hu : |w.1 - t₀| < δ := by
      by_cases ha : a = 0
      · rw [m1 ha]; exact hδ
      · exact (m2 ha).trans_le hu'
    rcases le_or_gt |w.1 - t₀| (rad w.2) with h3 | h3
    · rcases lt_or_ge (rad w.2) δ with h4 | h4
      · exact h3.trans_lt (hF.lt _ h4)
      · rwa [hF.eq_const _ (h₂.trans h4)]
    · have ha : a ≠ 0 := fun ha => by rw [m1 ha] at h3; exact absurd h3 (not_lt.2 (rad_nonneg _))
      have hA : 0 < |a| := abs_pos.2 ha
      have h5 : Real.sin (rad w.2) < Real.sin |w.1 - t₀| := Real.strictMonoOn_sin ⟨by linarith [rad_nonneg w.2, Real.pi_pos], (rad_lt _).le⟩ ⟨by linarith [abs_nonneg (w.1 - t₀), Real.pi_pos], by linarith⟩ h3
      have h6 : 0 ≤ Real.sin (rad w.2) := sin_rad_nonneg _
      have hbA : b ≤ |a| := by
        by_contra h7
        have := mul_lt_mul_of_pos_right (not_le.1 h7) (h6.trans_lt h5)
        nlinarith
      have h8 := sub_lt_sub_of_sin hA hbA s1 s2 (rad_nonneg _) h3 (m2 ha) hw' (rad_lt _).le
      linarith [capProfile_sub_le hF hσ]
  · rcases hb.eq_or_lt with hb0 | hb0
    · rw [hz hb0.symm]; exact hR
    · exact (m3 hb0).trans_le h2

/-- Every ray which is not constant leaves `{|t - t₀| ≤ δ, σ ≤ R}`. -/
theorem ray_exit {P : ℝ≥0 → ParticleSpace θ} (h : ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (P r)) (hP : ∀ r, |(P r).1 - t₀| < Real.pi) (hb : 0 ≤ b) (hne : a ≠ 0 ∨ b ≠ 0) {R : ℝ} (hδ' : δ < Real.pi / 2) (hR : 0 < R) (hR' : R < Real.pi / 2) :
    ∃ r, ¬ (|(P r).1 - t₀| ≤ δ ∧ rad (P r).2 ≤ R) := by
  set s := (R + Real.pi / 2) / 2 with hs
  have hs1 : Real.sin s < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have hs0 : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rcases le_or_gt (Real.sin s * |a|) b with h1 | h1
  · have hb0 : 0 < b := hb.lt_of_ne fun h2 => by
      rw [← h2] at h1
      have : |a| ≤ 0 := by by_contra h3; nlinarith [mul_pos hs0 (not_le.1 h3)]
      exact hne.elim (fun h4 => h4 (abs_nonpos_iff.1 this)) fun h4 => h4 h2.symm
    obtain ⟨r, -, h2, -⟩ := ray_reach h hP hb0 (by linarith) (by linarith) h1
    exact ⟨r, fun h3 => by linarith [h3.2]⟩
  · have h2 : b < |a| := h1.trans_le (mul_le_of_le_one_left (abs_nonneg _) hs1.le)
    have hy : 0 < a ^ 2 - b ^ 2 := by rw [← sq_abs a]; nlinarith
    have hsq : 0 < √(a ^ 2 - b ^ 2) := Real.sqrt_pos.2 hy
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = 2 / √(a ^ 2 - b ^ 2) := ⟨⟨_, by positivity⟩, rfl⟩
    refine ⟨ρ, fun h3 => ?_⟩
    have h4 := (h ρ).1
    have h6 : (a ^ 2 - b ^ 2) * (ρ : ℝ) ^ 2 = 4 := by
      rw [hρ, div_pow, Real.sq_sqrt hy.le, mul_div_cancel₀ _ hy.ne']; norm_num
    rw [h6, kStrX_of_nonneg (by norm_num)] at h4
    have h5 : 0 < Real.cos ((P ρ).1 - t₀) := Real.cos_pos_of_mem_Ioo (abs_lt.1 (h3.1.trans_lt hδ'))
    rw [h4] at h5; norm_num at h5

end Ray

/-! ## 2. The level of the distance and the profile -/

section Level

/-- In the future of the centre `d < c` is `t < a_c(σ)`, and `d = c` is `t = a_c(σ)`. -/
theorem level_compare {c Q t σ : ℝ} (h0 : 0 < c) (h1 : c < Real.pi / 2) (hQ : Q ≤ 0) (ht : 0 ≤ t) (ht' : t < Real.pi) (hσ : |σ| < Real.pi / 2) (h : Real.cos t / Real.cos σ = kStrX (-Q)) :
    (t < levelAngle c σ ↔ coneDist Q < c) ∧ (t = levelAngle c σ ↔ coneDist Q = c) := by
  have hc : 0 < Real.cos σ := Real.cos_pos_of_mem_Ioo (abs_lt.1 hσ)
  have hm := levelAngle_mem c σ
  rw [← cos_coneDist hQ, div_eq_iff hc.ne'] at h
  have k1 : t < levelAngle c σ ↔ coneDist Q < c := by
    rw [← Real.strictAntiOn_cos.lt_iff_gt hm ⟨ht, ht'.le⟩, cos_levelAngle, h, mul_lt_mul_iff_left₀ hc]
    exact Real.strictAntiOn_cos.lt_iff_gt ⟨h0.le, by linarith⟩ ⟨coneDist_nonneg _, (coneDist_lt_pi _).le⟩
  refine ⟨k1, ?_⟩
  rw [← Real.injOn_cos.eq_iff ⟨ht, ht'.le⟩ hm, cos_levelAngle, h, mul_left_inj' hc.ne']
  exact Real.injOn_cos.eq_iff ⟨coneDist_nonneg _, (coneDist_lt_pi _).le⟩ ⟨h0.le, by linarith⟩

variable {c δ σ₁ σ₂ T : ℝ} {F : ℝ → ℝ}

/-- **Away from the light cone the profile and the level say the same**: `sin σ ≤ T sin t`, and `sin σ / sin F(σ) > T` for `σ ≥ σ₁`. -/
theorem profile_compare (hF : IsCapProfile c δ σ₁ σ₂ F) (h0 : 0 < c) (h1 : c < Real.pi / 2) (hσ₁ : 0 < σ₁) (hσ₁δ : σ₁ < δ) (h₂ : σ₂ ≤ δ) (hδ' : δ < Real.pi / 2) (hT0 : 0 < T) (hT : ∀ σ ∈ Icc σ₁ (Real.pi / 2), T < Real.sin σ / Real.sin (F σ)) {Q t σ : ℝ} (hQ : Q ≤ 0) (ht : 0 ≤ t) (ht' : t < Real.pi) (hσ0 : 0 ≤ σ) (hσ : σ < Real.pi / 2)
    (h : Real.cos t / Real.cos σ = kStrX (-Q)) (hs : Real.sin σ ≤ T * Real.sin t) : (t < F σ ↔ coneDist Q < c) ∧ (t = F σ ↔ coneDist Q = c) ∧ (σ₁ ≤ σ → F σ < t) := by
  obtain ⟨k1, k2⟩ := level_compare h0 h1 hQ ht ht' (by rwa [abs_of_nonneg hσ0]) h
  have key : ∀ x, 0 ≤ x → x ≤ Real.pi / 2 → T * Real.sin x < Real.sin σ → x < t := fun x hx0 hx hx' => by
    by_contra h3
    have := Real.strictMonoOn_sin.monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hx⟩ (not_lt.1 h3)
    nlinarith
  have hFpos : 0 < F σ := by
    rcases lt_or_ge σ δ with h | h
    · linarith [hF.lt σ h]
    · rw [hF.eq_const σ (h₂.trans h)]; linarith
  have hFsin : ∀ σ, 0 ≤ σ → 0 < F σ → 0 < Real.sin (F σ) := fun σ hσ h => Real.sin_pos_of_pos_of_lt_pi h (by linarith [hF.le_const σ hσ])
  have hF1 : σ₁ ≤ σ → F σ < t := fun h3 => key _ hFpos.le (by linarith [hF.le_const σ hσ0]) ((lt_div_iff₀ (hFsin _ hσ0 hFpos)).1 (hT σ ⟨h3, hσ.le⟩))
  have hL1 : σ₁ ≤ σ → levelAngle c σ < t := fun h3 => by
    have h4 : 0 < levelAngle c σ₁ := by linarith [lt_levelAngle h0 h1 (hσ₁δ.trans hδ')]
    have h5 := hT σ₁ ⟨le_rfl, by linarith⟩
    rw [hF.eq_level σ₁ le_rfl, lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi h4 (by linarith [levelAngle_le_pi_div_two h0 h1 (σ := σ₁) (by rw [abs_of_pos hσ₁]; linarith), Real.pi_pos]))] at h5
    exact key _ (levelAngle_mem c σ).1 (levelAngle_le_pi_div_two h0 h1 (by rw [abs_of_nonneg hσ0]; exact hσ.le)) (lt_sin_div_of_le h0 h1 hσ₁ h3 hσ.le h5)
  rcases le_or_gt σ₁ σ with h3 | h3
  · rw [← k1, ← k2]
    have h4 := hF1 h3
    have h5 := hL1 h3
    exact ⟨iff_of_false h4.not_gt h5.not_gt, iff_of_false h4.ne' h5.ne', hF1⟩
  · rw [hF.eq_level σ h3.le]; exact ⟨k1, k2, fun h => absurd h (not_le.2 h3)⟩

end Level

/-! ## 3. Star-shaped sets of a suspension -/

section Star

variable {S : Type*} [TopologicalSpace S]

omit [TopologicalSpace S] in
theorem mk_injective_dir {q q' : S} {r r' : ℝ≥0} (hr : 0 < r) (h : Susp.mk (q, r) = Susp.mk (q', r')) : q = q' ∧ r = r' := Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos h hr)

/-- **A star-shaped pair**: `U` open, `K` closed, `U` contains the vertex, before a point of `K` on a ray all points are in `U`, and no ray is in `K`. Then `U = {r < ρ₀}`, `K = {r ≤ ρ₀}`, `ρ₀ > 0` continuous on `Σ`. -/
theorem exists_radius [CompactSpace S] {U K : Set (Susp S)} (hU : IsOpen U) (hK : IsClosed K) (hUK : U ⊆ K) (h0 : ∀ q : S, Susp.mk (q, 0) ∈ U) (hstar : ∀ (q : S) (r r' : ℝ≥0), r < r' → Susp.mk (q, r') ∈ K → Susp.mk (q, r) ∈ U)
    (hex : ∀ q : S, ∃ r : ℝ≥0, Susp.mk (q, r) ∉ K) : ∃ ρ₀ : S → ℝ≥0, Continuous ρ₀ ∧ (∀ q, 0 < ρ₀ q) ∧ (∀ q r, Susp.mk (q, r) ∈ U ↔ r < ρ₀ q) ∧ ∀ q r, Susp.mk (q, r) ∈ K ↔ r ≤ ρ₀ q := by
  have hU' : IsOpen (Susp.mk ⁻¹' U : Set (S × ℝ≥0)) := hU.preimage Susp.continuous_mk
  have hK' : IsClosed (Susp.mk ⁻¹' K : Set (S × ℝ≥0)) := hK.preimage Susp.continuous_mk
  have key : ∀ q : S, ∃ ρ : ℝ≥0, 0 < ρ ∧ (∀ r, Susp.mk (q, r) ∈ U ↔ r < ρ) ∧ ∀ r, Susp.mk (q, r) ∈ K ↔ r ≤ ρ := fun q => by
    obtain ⟨r₁, hr₁⟩ := hex q
    have hbd : ∀ r, Susp.mk (q, r) ∈ K → r ≤ r₁ := fun r hr => by
      by_contra h
      exact hr₁ (hUK (hstar q r₁ r (not_le.1 h) hr))
    have hc : IsCompact {r : ℝ≥0 | Susp.mk (q, r) ∈ K} := by
      refine (isCompact_Icc (a := (0 : ℝ≥0)) (b := r₁)).of_isClosed_subset (hK'.preimage (f := fun r : ℝ≥0 => (q, r)) (by fun_prop)) fun r hr => ⟨zero_le, hbd r hr⟩
    obtain ⟨ρ, hρ, hmax⟩ := hc.exists_isGreatest ⟨0, hUK (h0 q)⟩
    have hUo : IsOpen {r : ℝ≥0 | Susp.mk (q, r) ∈ U} := hU'.preimage (f := fun r : ℝ≥0 => (q, r)) (by fun_prop)
    have hup : ∀ r, Susp.mk (q, r) ∈ U → r < ρ := fun r hr => by
      obtain ⟨u, hu, hur⟩ := exists_Ico_subset_of_mem_nhds (hUo.mem_nhds hr) ⟨r + 1, by simp⟩
      obtain ⟨v, hv1, hv2⟩ := exists_between hu
      exact hv1.trans_le (hmax (hUK (hur ⟨hv1.le, hv2⟩)))
    exact ⟨ρ, hup 0 (h0 q), fun r => ⟨hup r, fun h => hstar q r ρ h hρ⟩, fun r => ⟨fun h => hmax h, fun h => h.eq_or_lt.elim (fun h => h ▸ hρ) fun h => hUK (hstar q r ρ h hρ)⟩⟩
  choose ρ₀ h1 h2 h3 using key
  refine ⟨ρ₀, continuous_iff_continuousAt.2 fun q => tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩, h1, h2, h3⟩
  · have := (hU'.preimage (f := fun q : S => (q, r)) (by fun_prop)).mem_nhds ((h2 q r).2 hr)
    filter_upwards [this] with q' hq' using (h2 q' r).1 hq'
  · have := (hK'.isOpen_compl.preimage (f := fun q : S => (q, r)) (by fun_prop)).mem_nhds (show (q, r) ∈ (Susp.mk ⁻¹' K)ᶜ from fun h => absurd ((h3 q r).1 h) (not_le.2 hr))
    filter_upwards [this] with q' hq' using not_le.1 fun h => hq' ((h3 q' r).2 h)

variable {U K : Set (Susp S)} {ρ₀ : S → ℝ≥0}

/-- The frontier of `{r < ρ₀}` is `{r = ρ₀}`. -/
theorem frontier_star (hU : IsOpen U) (hK : IsClosed K) (h0 : ∀ q, 0 < ρ₀ q) (h2 : ∀ q r, Susp.mk (q, r) ∈ U ↔ r < ρ₀ q) (h3 : ∀ q r, Susp.mk (q, r) ∈ K ↔ r ≤ ρ₀ q) : closure U = K ∧ frontier U = K \ U := by
  have hUK : U ⊆ K := fun z hz => by
    obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    exact (h3 q r).2 ((h2 q r).1 hz).le
  have hcl : closure U = K := by
    refine (closure_minimal hUK hK).antisymm fun z hz => ?_
    obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    rcases ((h3 q r).1 hz).eq_or_lt with h | h
    · subst h
      have hf : Continuous fun r : ℝ≥0 => Susp.mk (q, r) := Susp.continuous_mk.comp (by fun_prop)
      have hr : ρ₀ q ∈ closure (Iio (ρ₀ q)) := by rw [closure_Iio' (show (Iio (ρ₀ q)).Nonempty from ⟨0, h0 q⟩)]; exact mem_Iic.2 le_rfl
      exact closure_mono (by rintro _ ⟨r, hr, rfl⟩; exact (h2 q r).2 hr) (image_closure_subset_closure_image hf ⟨_, hr, rfl⟩)
    · exact subset_closure ((h2 q r).2 h)
  exact ⟨hcl, by rw [frontier, hcl, hU.interior_eq]⟩

/-- **A star-shaped open set is homeomorphic to the whole suspension.** -/
theorem nonempty_star_homeo [CompactSpace S] (hU : IsOpen U) (hρ : Continuous ρ₀) (h0 : ∀ q, 0 < ρ₀ q) (h2 : ∀ q r, Susp.mk (q, r) ∈ U ↔ r < ρ₀ q) : Nonempty (U ≃ₜ Susp S) := by
  have hq := Susp.isQuotientMap_mk_of_compactSpace (S := S)
  let f : S × ℝ≥0 → S × ℝ≥0 := fun p => (p.1, p.2 * ρ₀ p.1 / (ρ₀ p.1 + p.2))
  let g : S × ℝ≥0 → S × ℝ≥0 := fun p => (p.1, p.2 * ρ₀ p.1 / (ρ₀ p.1 - p.2))
  have hd : ∀ p : S × ℝ≥0, 0 < ρ₀ p.1 + p.2 := fun p => add_pos_of_pos_of_nonneg (h0 _) zero_le
  have hfc : Continuous f := continuous_fst.prodMk ((continuous_snd.mul (hρ.comp continuous_fst)).div ((hρ.comp continuous_fst).add continuous_snd) fun p => (hd p).ne')
  have hf : ∀ p, (f p).2 < ρ₀ p.1 := fun p => by
    show _ / _ < _
    rw [div_lt_iff₀ (hd p), mul_add, mul_comm p.2]
    exact lt_add_of_pos_left _ (mul_pos (h0 _) (h0 _))
  have hgf : ∀ p, g (f p) = p := fun p => by
    refine Prod.ext rfl (NNReal.coe_injective ?_)
    have hd' : (0 : ℝ) < ρ₀ p.1 + p.2 := hd p
    have h0' : (0 : ℝ) < ρ₀ p.1 := h0 p.1
    show ((p.2 * ρ₀ p.1 / (ρ₀ p.1 + p.2) * ρ₀ p.1 / (ρ₀ p.1 - p.2 * ρ₀ p.1 / (ρ₀ p.1 + p.2)) : ℝ≥0) : ℝ) = p.2
    have hfp : ((f p).2 : ℝ) = p.2 * ρ₀ p.1 / (ρ₀ p.1 + p.2) := by simp [f]
    rw [NNReal.coe_div, NNReal.coe_sub (hf p).le, hfp]
    push_cast
    have : (ρ₀ p.1 : ℝ) - p.2 * ρ₀ p.1 / (ρ₀ p.1 + p.2) = ρ₀ p.1 * ρ₀ p.1 / (ρ₀ p.1 + p.2) := by field_simp; ring
    rw [this]; field_simp
  have hfg : ∀ p : S × ℝ≥0, p.2 < ρ₀ p.1 → f (g p) = p := fun p hp => by
    refine Prod.ext rfl (NNReal.coe_injective ?_)
    have h0' : (0 : ℝ) < ρ₀ p.1 := h0 p.1
    have hp' : (0 : ℝ) < ρ₀ p.1 - p.2 := sub_pos.2 hp
    show ((p.2 * ρ₀ p.1 / (ρ₀ p.1 - p.2) * ρ₀ p.1 / (ρ₀ p.1 + p.2 * ρ₀ p.1 / (ρ₀ p.1 - p.2)) : ℝ≥0) : ℝ) = p.2
    push_cast [NNReal.coe_sub hp.le]
    have : (ρ₀ p.1 : ℝ) + p.2 * ρ₀ p.1 / (ρ₀ p.1 - p.2) = ρ₀ p.1 * ρ₀ p.1 / (ρ₀ p.1 - p.2) := by field_simp; ring
    rw [this]; field_simp
  have hz1 : ∀ p : S × ℝ≥0, p.2 = 0 → (f p).2 = 0 := fun p hp => by simp [f, hp]
  have hz2 : ∀ p : S × ℝ≥0, p.2 = 0 → (g p).2 = 0 := fun p hp => by simp [g, hp]
  let F : Susp S → Susp S := Quotient.lift (fun p => Susp.mk (f p)) fun p p' h => h.elim (fun h => h ▸ rfl) fun h => Susp.mk_eq_mk.2 (Or.inr ⟨hz1 p h.1, hz1 p' h.2⟩)
  let G : Susp S → Susp S := Quotient.lift (fun p => Susp.mk (g p)) fun p p' h => h.elim (fun h => h ▸ rfl) fun h => Susp.mk_eq_mk.2 (Or.inr ⟨hz2 p h.1, hz2 p' h.2⟩)
  have hF : ∀ p, F (Susp.mk p) = Susp.mk (f p) := fun _ => rfl
  have hG : ∀ p, G (Susp.mk p) = Susp.mk (g p) := fun _ => rfl
  have hFc : Continuous F := hq.continuous_iff.2 (Susp.continuous_mk.comp hfc)
  have hFU : ∀ z, F z ∈ U := fun z => by
    obtain ⟨p, rfl⟩ := Susp.mk_surjective z
    exact (h2 _ _).2 (hf p)
  have hGc : Continuous fun z : U => G z := by
    refine (hq.restrictPreimage_isOpen hU).continuous_iff.2 ?_
    have : ContinuousOn g (Susp.mk ⁻¹' U) := by
      refine continuousOn_fst.prodMk (((continuous_snd.mul (hρ.comp continuous_fst)).continuousOn).div ((hρ.comp continuous_fst).sub continuous_snd).continuousOn fun p hp => ?_)
      exact (tsub_pos_of_lt ((h2 p.1 p.2).1 hp)).ne'
    exact Susp.continuous_mk.comp (continuousOn_iff_continuous_restrict.1 this)
  exact ⟨{ toFun := fun z => G z, invFun := fun z => ⟨F z, hFU z⟩
           left_inv := fun ⟨z, hz⟩ => Subtype.ext (by
             obtain ⟨p, rfl⟩ := Susp.mk_surjective z
             show F (G (Susp.mk p)) = _
             rw [hG, hF, hfg p ((h2 p.1 p.2).1 hz)])
           right_inv := fun z => by
             obtain ⟨p, rfl⟩ := Susp.mk_surjective z
             show G (F (Susp.mk p)) = _
             rw [hF, hG, hgf]
           continuous_toFun := hGc, continuous_invFun := hFc.subtype_mk _ }⟩

/-- The part of `{r = ρ₀}` over `H` is homeomorphic to `H`, by the direction. -/
theorem nonempty_cap_homeo (hρ : Continuous ρ₀) (h0 : ∀ q, 0 < ρ₀ q) {H : Set S} {X : Set (Susp S)} (hX : ∀ q r, Susp.mk (q, r) ∈ X ↔ q ∈ H ∧ r = ρ₀ q) : Nonempty (X ≃ₜ H) := by
  have hm : ∀ z ∈ X, z = Susp.mk (z.dir, ρ₀ z.dir) ∧ z.dir ∈ H := fun z hz => by
    obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
    obtain ⟨h1, rfl⟩ := (hX q r).1 hz
    rw [Susp.dir_mk_of_pos (h0 q)]; exact ⟨rfl, h1⟩
  exact ⟨{ toFun := fun z => ⟨(z : Susp S).dir, (hm z z.2).2⟩, invFun := fun q => ⟨Susp.mk ((q : S), ρ₀ q), (hX _ _).2 ⟨q.2, rfl⟩⟩
           left_inv := fun z => Subtype.ext (hm z z.2).1.symm
           right_inv := fun q => Subtype.ext (Susp.dir_mk_of_pos (h0 _))
           continuous_toFun := by
             refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
             refine ContinuousAt.comp (f := Subtype.val) (Susp.continuousAt_dir ?_) continuous_subtype_val.continuousAt
             rw [(hm z z.2).1]; exact h0 _
           continuous_invFun := (Susp.continuous_mk.comp (continuous_subtype_val.prodMk (hρ.comp continuous_subtype_val))).subtype_mk _ }⟩

end Star

/-! ## 4. The frame: the collar and the cones, in coordinates -/

section Frame

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {N : Set S} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ} {ω : S → 𝕄}

open Classical in
/-- `Ψ`, extended by a constant. -/
def col (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) (z : Susp S) : ParticleSpace θ := if h : z ∈ insert x (suspCone N) then Ψ ⟨z, h⟩ else (0, apex)

omit [TopologicalSpace S] hθ0 in
theorem col_eq {z : Susp S} (h : z ∈ insert x (suspCone N)) : col Ψ z = Ψ ⟨z, h⟩ := dif_pos h

/-- **What is used of the collar** `P (q, r) = Ψ [q, r]`, `q ∈ N`, and of a closed `K ⊆ N` (« the directions near the de Sitter region »). `t - t₀`, `σ` are the coordinates of `P`, `T < 1`: off `K` the rays of `N` are far from the light cone, `sin σ ≤ T sin |t - t₀|`, and all the points of `𝒫_θ` with `|t - t₀| ≤ π/2` and `sin σ > T sin |t - t₀|` are in the image. -/
structure IsFrame (B : LiftedSingularHSStructure S) (t₀ : ℝ) (ω : S → 𝕄) (N K : Set S) (P : S × ℝ≥0 → ParticleSpace θ) (T : ℝ) : Prop where
  isOpen : IsOpen N
  isClosed : IsClosed K
  subset : K ⊆ N
  cont : ContinuousOn P (N ×ˢ univ)
  zero : ∀ q ∈ N, P (q, 0) = (t₀, apex)
  inj : ∀ q ∈ N, ∀ q' ∈ N, ∀ r r', P (q, r) = P (q', r') → Susp.mk (q, r) = Susp.mk (q', r')
  ray : ∀ q ∈ N, ∃ (a b : ℝ) (φ : AddCircle θ), 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (P (q, r))
  strip : ∀ q ∈ N, ∀ r, |(P (q, r)).1 - t₀| < Real.pi
  side : ∀ q ∈ N, ∀ r, 0 < r → ∀ b, rad (P (q, r)).2 < leafSign b * ((P (q, r)).1 - t₀) ↔ q ∈ B.toSingular.hypPart b
  cover : ∀ q ∉ K, ∃ b, q ∈ B.toSingular.hypPart b
  cone : ∀ q ∈ N, q ∉ K → ∀ r, Real.sin (rad (P (q, r)).2) ≤ T * Real.sin |(P (q, r)).1 - t₀|
  value : ∀ q ∈ N, ∀ r, Real.cos ((P (q, r)).1 - t₀) / Real.cos (rad (P (q, r)).2) = kStrX (-(B.valQ ω (Susp.mk (q, r))))
  reach : ∀ w : ParticleSpace θ, |w.1 - t₀| ≤ Real.pi / 2 → T * Real.sin |w.1 - t₀| < Real.sin (rad w.2) → ∃ q ∈ N, ∃ r, 0 < r ∧ P (q, r) = w
  T_pos : 0 < T
  T_lt : T < 1

theorem isCompact_slab (a : ℝ) {s : ℝ} (hs : s < Real.pi / 2) : IsCompact {w : ParticleSpace θ | |w.1 - t₀| ≤ a ∧ rad w.2 = s} := by
  refine ((isCompact_Icc (a := t₀ - a) (b := t₀ + a)).prod (isCompact_closedBall_apex hs)).of_isClosed_subset ((isClosed_le (f := fun w : ParticleSpace θ => |w.1 - t₀|) (by fun_prop) continuous_const).inter (isClosed_eq (f := fun w : ParticleSpace θ => rad w.2) (continuous_rad.comp continuous_snd) continuous_const)) fun w hw => ⟨?_, ?_⟩
  · have := abs_le.1 hw.1; exact ⟨by linarith, by linarith⟩
  · rw [mem_closedBall, dist_comm]; exact hw.2.le

/-- **A collar which is a cone map is a frame.** -/
theorem exists_frame (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (hne : N.Nonempty) (hc : IsKeyCollar B x t₀ N Ψ) (hm : IsConeMap B x t₀ N Ψ) (hω : B.IsRayDir ω) :
    ∃ (K : Set S) (T : ℝ), IsFrame B t₀ ω N K (fun p => col Ψ (Susp.mk p)) T := by
  haveI := hB.1.t2Space
  have hπ := Real.pi_gt_three
  have hmem : ∀ q ∈ N, ∀ r : ℝ≥0, Susp.mk (q, r) ∈ insert x (suspCone N) := fun q hq r => by
    rcases eq_zero_or_pos r with rfl | hr
    · exact Or.inl (Susp.eq_of_mem_O rfl hx)
    · exact Or.inr ⟨(q, r), ⟨hq, hr⟩, rfl⟩
  have hP : ∀ q (hq : q ∈ N) r, col Ψ (Susp.mk (q, r)) = Ψ ⟨_, hmem q hq r⟩ := fun q hq r => col_eq _
  obtain ⟨Θ, e1, -, e3, -, e5, -, -⟩ := hc.exists_isIso hx hne
  have hΘ : ∀ q ∈ N, ∀ r : ℝ≥0, 0 < r → Susp.mk (q, r) ∈ Θ.source ∧ Θ (Susp.mk (q, r)) = col Ψ (Susp.mk (q, r)) := fun q hq r hr => by
    refine ⟨e1 ▸ ⟨(q, r), ⟨hq, hr⟩, rfl⟩, ?_⟩
    rw [hP q hq]
    exact e5 ⟨_, hmem q hq r⟩ fun h => notMem_suspCone_of_mem_O hx N (h ▸ ⟨(q, r), ⟨hq, hr⟩, rfl⟩)
  have hzero : ∀ q ∈ N, col Ψ (Susp.mk (q, 0)) = (t₀, apex) := fun q hq => by rw [hP q hq]; exact hc.vertex _ (Susp.eq_of_mem_O rfl hx)
  have hinj : ∀ q ∈ N, ∀ q' ∈ N, ∀ r r', col Ψ (Susp.mk (q, r)) = col Ψ (Susp.mk (q', r')) → Susp.mk (q, r) = Susp.mk (q', r') := fun q hq q' hq' r r' h => by
    rw [hP q hq, hP q' hq'] at h
    exact congrArg Subtype.val (hc.emb.embedding.injective h)
  have hstrip : ∀ q ∈ N, ∀ r, |(col Ψ (Susp.mk (q, r))).1 - t₀| < Real.pi := fun q hq r => by rw [hP q hq]; exact hm.strip _
  have hray : ∀ q ∈ N, ∃ (a b : ℝ) (φ : AddCircle θ), 0 ≤ b ∧ (a ≠ 0 ∨ b ≠ 0) ∧ ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (col Ψ (Susp.mk (q, r))) := fun q hq => by
    obtain ⟨a, b, φ, hb, h⟩ := hm.ray q hq
    have h' : ∀ r : ℝ≥0, IsRayPt t₀ a b φ r (col Ψ (Susp.mk (q, r))) := fun r => by rw [hP q hq]; exact h r _ rfl
    refine ⟨a, b, φ, hb, ?_, h'⟩
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl⟩ := h0
    obtain ⟨-, k2, k3, -⟩ := h' 1
    have k4 := abs_lt.1 (hstrip q hq 1)
    have k5 := (Real.sin_eq_zero_iff_of_lt_of_lt k4.1 k4.2).1 (by rw [k2]; ring)
    have k6 : rad (col Ψ (Susp.mk (q, 1))).2 = 0 := by
      rw [mul_zero, Real.tan_eq_sin_div_cos, div_eq_zero_iff] at k3
      exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [rad_nonneg (col Ψ (Susp.mk (q, 1))).2]) (by linarith [rad_lt (col Ψ (Susp.mk (q, 1))).2])).1 (k3.resolve_right (cos_rad_pos _).ne')
    have k7 : col Ψ (Susp.mk (q, 1)) = col Ψ (Susp.mk (q, 0)) := by rw [hzero q hq]; exact Prod.ext (by show _ = t₀; linarith) (rad_eq_zero.1 k6)
    exact one_ne_zero (mk_injective_dir one_pos (hinj q hq q hq _ _ k7)).2
  have hside : ∀ q ∈ N, ∀ r, 0 < r → ∀ b, rad (col Ψ (Susp.mk (q, r))).2 < leafSign b * ((col Ψ (Susp.mk (q, r))).1 - t₀) ↔ q ∈ B.toSingular.hypPart b := fun q hq r hr b => by
    have k : ∀ H : Set S, Susp.mk (q, r) ∈ suspCone H ↔ q ∈ H := fun H => by rw [LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos hr]; exact and_iff_right hr
    rw [hP q hq, ← k]
    cases b
    · rw [← LiftedSingularHSStructure.ownChronPast_vertex hB hx, ← hc.past ⟨_, hmem q hq r⟩]
      show _ < -1 * _ ↔ _
      rw [neg_one_mul, neg_sub]
    · rw [← LiftedSingularHSStructure.ownChronFuture_vertex hB hx, ← hc.future ⟨_, hmem q hq r⟩]
      show _ < 1 * _ ↔ _
      rw [one_mul]
  -- the compact set of directions
  obtain ⟨δ, hδ, hδt⟩ := (isCompact_slab (θ := θ) (t₀ := t₀) 1 (by linarith : (1 : ℝ) < Real.pi / 2)).exists_thickening_subset_open Θ.open_target (fun w hw => e3 ⟨not_lt.2 (hw.1.trans hw.2.ge), fun h => by
    have : rad w.2 = 0 := by rw [show w = (t₀, apex) from h]; exact rad_eq_zero.2 rfl
    linarith [hw.2]⟩)
  set s₁ : ℝ := 1 + min (δ / 2) (1 / 4) with hs₁
  have h1s : 1 < s₁ := by have : 0 < min (δ / 2) (1 / 4) := lt_min (by linarith) (by norm_num); linarith
  have hs₁' : s₁ < Real.pi / 2 := by have := min_le_right (δ / 2) (1 / 4 : ℝ); linarith
  set D : Set (ParticleSpace θ) := {w | |w.1 - t₀| ≤ s₁ ∧ rad w.2 = 1} with hD
  have hDt : D ⊆ Θ.target := fun w hw => hδt <| mem_thickening_iff.2 ⟨(t₀ + max (-1) (min 1 (w.1 - t₀)), w.2), ⟨by
      show |t₀ + _ - t₀| ≤ 1
      rw [add_sub_cancel_left, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, hw.2⟩, by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_lt (lt_of_le_of_lt ?_ (half_lt_self hδ)) hδ
      have h2 := abs_le.1 hw.1
      have h3 := min_le_left (δ / 2) (1 / 4 : ℝ)
      rw [abs_le]
      rcases le_total 1 (w.1 - t₀) with h4 | h4
      · rw [min_eq_left h4, max_eq_right (by norm_num)]; constructor <;> linarith
      · rw [min_eq_right h4]
        rcases le_total (-1) (w.1 - t₀) with h5 | h5
        · rw [max_eq_right h5]; constructor <;> linarith
        · rw [max_eq_left h5]; constructor <;> linarith⟩
  have hsym : ∀ w ∈ Θ.target, ∃ q ∈ N, ∃ r, 0 < r ∧ Θ.symm w = Susp.mk (q, r) ∧ col Ψ (Susp.mk (q, r)) = w := fun w hw => by
    obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, h⟩ : Θ.symm w ∈ suspCone N := e1 ▸ Θ.map_target hw
    exact ⟨q, hq, r, hr, h.symm, by rw [← (hΘ q hq r hr).2, h, Θ.right_inv hw]⟩
  have hsin1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith)
  have hsins : 0 < Real.sin s₁ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set T : ℝ := Real.sin 1 / Real.sin s₁ with hT
  have hTpos : 0 < T := div_pos hsin1 hsins
  have hT1 : Real.sin 1 ≤ T := by rw [hT, le_div_iff₀ hsins]; exact mul_le_of_le_one_right hsin1.le (Real.sin_le_one _)
  have hTs : T * Real.sin s₁ = Real.sin 1 := div_mul_cancel₀ _ hsins.ne'
  have hT' : T < 1 := by
    rw [hT, div_lt_one hsins]
    exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, hs₁'.le⟩ h1s
  set K : Set S := Susp.dir '' (Θ.symm '' D) with hK
  have hKmem : ∀ q ∈ N, ∀ r, 0 < r → col Ψ (Susp.mk (q, r)) ∈ D → q ∈ K := fun q hq r hr h => by
    refine ⟨Susp.mk (q, r), ⟨_, h, ?_⟩, Susp.dir_mk_of_pos hr⟩
    rw [← (hΘ q hq r hr).2]; exact Θ.left_inv (hΘ q hq r hr).1
  have hKN : K ⊆ N := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨q, hq, r, hr, h, -⟩ := hsym w (hDt hw)
    rw [h, Susp.dir_mk_of_pos hr]; exact hq
  have hKc : IsClosed K := by
    refine IsCompact.isClosed (((isCompact_slab s₁ (by linarith)).image_of_continuousOn (Θ.symm.continuousOn.mono hDt)).image_of_continuousOn ?_)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq, r, hr, h, -⟩ := hsym w (hDt hw)
    rw [h]; exact (Susp.continuousAt_dir (a := Susp.mk (q, r)) hr).continuousWithinAt
  have hcone : ∀ q ∈ N, q ∉ K → ∀ r, Real.sin (rad (col Ψ (Susp.mk (q, r))).2) ≤ T * Real.sin |(col Ψ (Susp.mk (q, r))).1 - t₀| := fun q hq hqK r => by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨a, b, φ, hb, -, h⟩ := hray q hq
    have s1 := ray_sin (h r) hb (hstrip q hq r)
    have hs0 : 0 ≤ T * Real.sin |(col Ψ (Susp.mk (q, r))).1 - t₀| := mul_nonneg hTpos.le (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (hstrip q hq r).le)
    have hb0 : 0 < b := hb.lt_of_ne fun h2 => by
      have := (h r).2.2.1
      rw [← h2, mul_zero, Real.tan_eq_sin_div_cos, div_eq_zero_iff] at this
      linarith [this.resolve_right (cos_rad_pos _).ne']
    have hTa : T * |a| ≤ b := by
      by_contra h3
      have h4 := hs0.trans_lt hlt
      have h5 : 0 ≤ Real.sin |(col Ψ (Susp.mk (q, r))).1 - t₀| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (hstrip q hq r).le
      nlinarith [mul_lt_mul_of_pos_left (not_le.1 h3) h4, mul_le_mul_of_nonneg_left hlt.le hb0.le]
    obtain ⟨r', hr', k1, k2⟩ := ray_reach h (hstrip q hq) hb0 one_pos (by linarith) ((mul_le_mul_of_nonneg_right hT1 (abs_nonneg _)).trans hTa)
    refine hqK (hKmem q hq r' hr' ⟨?_, k1⟩)
    have s2 := ray_sin (h r') hb (hstrip q hq r')
    rw [k1] at s2
    refine (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [abs_nonneg ((col Ψ (Susp.mk (q, r'))).1 - t₀)], k2⟩ ⟨by linarith, hs₁'.le⟩).1 ?_
    have : b * Real.sin |(col Ψ (Susp.mk (q, r'))).1 - t₀| ≤ b * Real.sin s₁ := by
      rw [← s2, ← hTs]; nlinarith
    exact le_of_mul_le_mul_left this hb0
  refine ⟨K, T, hc.isOpen, hKc, hKN, ?_, hzero, hinj, hray, hstrip, hside, fun q hqK => ?_, hcone, fun q hq r => by rw [hP q hq]; exact hm.value ω hω _, fun w hw1 hw2 => ?_, hTpos, hT'⟩
  · refine continuousOn_iff_continuous_restrict.2 ?_
    have : (N ×ˢ univ).restrict (fun p : S × ℝ≥0 => col Ψ (Susp.mk p)) = fun p : (N ×ˢ univ : Set (S × ℝ≥0)) => Ψ ⟨Susp.mk (p : S × ℝ≥0), hmem p.1.1 p.2.1 p.1.2⟩ := funext fun p => hP _ p.2.1 _
    rw [this]
    exact hc.emb.embedding.continuous.comp ((Susp.continuous_mk.comp continuous_subtype_val).subtype_mk _)
  · by_contra hq
    push Not at hq
    have h1 : Susp.mk (q, 1) ∈ offFutures B x := by
      rw [offFutures, LiftedSingularHSStructure.ownChronFuture_vertex hB hx, LiftedSingularHSStructure.ownChronPast_vertex hB hx]
      have k : ∀ b, Susp.mk (q, 1) ∈ suspCone (B.toSingular.hypPart b) → False := fun b h => hq b (by
        have := (LiftedSingularHSStructure.mem_suspCone_iff.1 h).2
        rwa [Susp.dir_mk_of_pos one_pos] at this)
      exact fun h => h.elim (k true) (k false)
    have hqN : q ∈ N := by
      have := (hc.subset h1).resolve_left fun h => one_ne_zero (show (1 : ℝ≥0) = 0 from (h ▸ hx : Susp.mk (q, (1 : ℝ≥0)) ∈ (Susp.O : Set (Susp S))))
      simpa [Susp.dir_mk_of_pos] using (LiftedSingularHSStructure.mem_suspCone_iff.1 this).2
    have k1 := hcone q hqN hqK 1
    have k2 := fun b => not_lt.1 (mt (hside q hqN 1 one_pos b).1 (hq b))
    have k3 : |(col Ψ (Susp.mk (q, 1))).1 - t₀| ≤ rad (col Ψ (Susp.mk (q, 1))).2 := by
      have k4 : (1 : ℝ) * _ ≤ _ := k2 true
      have k5 : (-1 : ℝ) * _ ≤ _ := k2 false
      rw [abs_le]; constructor <;> linarith
    have k6 : Real.sin |(col Ψ (Susp.mk (q, 1))).1 - t₀| ≤ Real.sin (rad (col Ψ (Susp.mk (q, 1))).2) := Real.strictMonoOn_sin.monotoneOn ⟨by linarith [abs_nonneg ((col Ψ (Susp.mk (q, 1))).1 - t₀)], by linarith [rad_lt (col Ψ (Susp.mk (q, 1))).2]⟩ ⟨by linarith [rad_nonneg (col Ψ (Susp.mk (q, 1))).2], (rad_lt _).le⟩ k3
    have k7 : Real.sin (rad (col Ψ (Susp.mk (q, 1))).2) = 0 := by nlinarith [sin_rad_nonneg (col Ψ (Susp.mk (q, 1))).2]
    have k8 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [rad_nonneg (col Ψ (Susp.mk (q, 1))).2]) (by linarith [rad_lt (col Ψ (Susp.mk (q, 1))).2])).1 k7
    rw [k8] at k3
    have k9 : col Ψ (Susp.mk (q, 1)) = col Ψ (Susp.mk (q, 0)) := by rw [hzero q hqN]; exact Prod.ext (by show _ = t₀; linarith [abs_nonpos_iff.1 k3]) (rad_eq_zero.1 k8)
    exact one_ne_zero (mk_injective_dir one_pos (hinj q hqN q hqN _ _ k9)).2
  · -- the ray of `w` meets `D`
    obtain ⟨t, y⟩ := w
    obtain ⟨p, rfl⟩ := SphHemiCone.mk_surjective y
    simp only [rad_mk] at hw1 hw2 ⊢
    have hσ0 : 0 < Real.sin p.σ := (mul_nonneg hTpos.le (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith))).trans_lt hw2
    have hσpos : 0 < p.σ := p.σ_nonneg.lt_of_ne fun h => by rw [← h, Real.sin_zero] at hσ0; exact lt_irrefl _ hσ0
    have hcs : |Real.sin 1 * Real.sin (t - t₀) / Real.sin p.σ| < Real.sin s₁ := by
      rw [abs_div, abs_mul, abs_of_pos hsin1, abs_of_pos hσ0, abs_sin (by linarith), div_lt_iff₀ hσ0, ← hTs]
      nlinarith
    set v : ℝ := Real.arcsin (Real.sin 1 * Real.sin (t - t₀) / Real.sin p.σ) with hv
    have hv1 := abs_lt.1 hcs
    have hvsin : Real.sin v = Real.sin 1 * Real.sin (t - t₀) / Real.sin p.σ := Real.sin_arcsin (by linarith [Real.sin_le_one s₁]) (by linarith [Real.sin_le_one s₁])
    have hvs : |v| ≤ s₁ := by
      have e : ∀ u : ℝ, |u| ≤ Real.pi / 2 → |Real.sin u| ≤ Real.sin s₁ → |u| ≤ s₁ := fun u hu h => by
        rw [abs_sin (by linarith)] at h
        exact (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [abs_nonneg u], hu⟩ ⟨by linarith, hs₁'.le⟩).1 h
      exact e v (abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩) (by rw [hvsin]; exact hcs.le)
    have hwD : ((t₀ + v, SphHemiCone.mk ⟨1, p.θ, zero_le_one, by linarith⟩) : ParticleSpace θ) ∈ D := ⟨by simpa using hvs, rad_mk _⟩
    obtain ⟨q, hq, r, hr, -, hqr⟩ := hsym _ (hDt hwD)
    obtain ⟨a, b, φ, hb, -, h⟩ := hray q hq
    have k1 := h r
    rw [hqr] at k1
    have k2 := k1.sin_eq
    simp only [rad_mk, add_sub_cancel_left] at k2
    have hb0 : 0 < b := hb.lt_of_ne fun h2 => by
      have := k1.2.2.1
      rw [← h2, mul_zero, rad_mk] at this
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos (by linarith)).ne' this
    have hφ : φ = p.θ := by
      obtain ⟨h', h'', h3⟩ := k1.2.2.2
      have h4 := (SurgeryKey.mk_eq_mk_iff_dir.1 h3).2
      exact (h4.resolve_left one_ne_zero).symm
    have k3 : b * Real.sin (t - t₀) = a * Real.sin p.σ := by
      rw [hvsin] at k2; field_simp at k2; nlinarith
    have k4 : Real.sin p.σ * |a| ≤ b := by
      rw [← abs_of_pos hσ0, ← abs_mul, mul_comm, ← k3, abs_mul, abs_of_pos hb0]
      exact mul_le_of_le_one_right hb0.le (Real.abs_sin_le_one _)
    obtain ⟨r', hr', l1, l2⟩ := ray_reach h (hstrip q hq) hb0 hσpos p.σ_lt k4
    refine ⟨q, hq, r', hr', Prod.ext ?_ ?_⟩
    · have l3 := (h r').sin_eq
      rw [l1, ← k3] at l3
      have := Real.injOn_sin (abs_le.1 l2) (abs_le.1 hw1) (mul_left_cancel₀ hb0.ne' l3)
      linarith
    · obtain ⟨h', h'', h3⟩ := (h r').2.2.2
      refine h3.trans (SurgeryKey.mk_eq_mk_iff_dir.2 ⟨l1, Or.inr hφ⟩)

end Frame

/-! ## 5. The slices and the ball -/

section Sets

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {θ : ℝ} {t₀ : ℝ} {ω : S → 𝕄} {N K : Set S} {P : S × ℝ≥0 → ParticleSpace θ} {T c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {b : Bool} {q : S} {r : ℝ≥0}

/-- The choices of the profile: `F` is the profile of a cap, and `sin σ / sin F(σ) > T` for `σ ≥ σ₁`. -/
structure IsCut (T c δ σ₁ σ₂ R : ℝ) (F : ℝ → ℝ) : Prop where
  profile : IsCapProfile c δ σ₁ σ₂ F
  c_pos : 0 < c
  c_lt : c < δ
  pos₁ : 0 < σ₁
  lt₁ : σ₁ < σ₂
  lt₂ : σ₂ < δ
  lt_R : δ < R
  R_lt : R < Real.pi / 2
  far : ∀ σ ∈ Icc σ₁ (Real.pi / 2), T < Real.sin σ / Real.sin (F σ)

theorem IsCut.F_zero (hc : IsCut T c δ σ₁ σ₂ R F) : F 0 = c := by
  rw [hc.profile.eq_level 0 hc.pos₁.le, levelAngle_zero hc.c_pos.le (by linarith [hc.c_lt, hc.lt_R, hc.R_lt, Real.pi_pos])]

theorem IsCut.F_pos (hc : IsCut T c δ σ₁ σ₂ R F) {σ : ℝ} (hσ : 0 ≤ σ) : 0 < F σ := by
  rcases lt_or_ge σ δ with h | h
  · linarith [hc.profile.lt σ h]
  · rw [hc.profile.eq_const σ (hc.lt₂.le.trans h)]; linarith [hc.c_pos, hc.c_lt]

theorem IsCut.F_lt_iff (hc : IsCut T c δ σ₁ σ₂ R F) {σ : ℝ} (hσ : 0 ≤ σ) : σ < F σ ↔ σ < δ :=
  ⟨fun h => h.trans_le (hc.profile.le_const σ hσ), hc.profile.lt σ⟩

/-- The distance to the vertex. -/
def dst (B : LiftedSingularHSStructure S) (ω : S → 𝕄) (z : Susp S) : ℝ := coneDist (B.valQ ω z)

theorem dst_zero (q : S) : dst B ω (Susp.mk (q, 0)) = 0 := by
  rw [dst, valQ_vertex ω (show Susp.mk (q, 0) ∈ (Susp.O : Set (Susp S)) from rfl)]; simp [coneDist]

theorem continuous_dst (hB : IsLiftedSingularHSSurface S B) (hω : B.IsRayDir ω) : Continuous fun p : S × ℝ≥0 => dst B ω (Susp.mk p) := by
  have h1 : (fun p : S × ℝ≥0 => dst B ω (Susp.mk p)) = fun p : S × ℝ≥0 => coneDist ((p.2 : ℝ) ^ 2 * B.valQ ω (Susp.mk (p.1, 1))) := funext fun p => by rw [dst, ← valQ_mk_mul, mul_one]
  have h2 : Continuous fun q : S => B.valQ ω (Susp.mk (q, 1)) := continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (f := fun q : S => Susp.mk (q, 1)) (LiftedSingularHSStructure.continuousAt_valQ hB hω (show (0 : ℝ≥0) < 1 from one_pos)) (Susp.continuous_mk_left 1).continuousAt
  rw [h1]
  exact continuous_const.mul (Real.continuous_arctan.comp ((((NNReal.continuous_coe.comp continuous_snd).pow 2).mul (h2.comp continuous_fst)).neg.sqrt.div_const 2))

theorem valQ_nonpos (hω : B.IsRayDir ω) (hq : q ∈ B.toSingular.hypPart b) (r : ℝ≥0) : B.valQ ω (Susp.mk (q, r)) ≤ 0 := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [valQ_vertex ω (show Susp.mk (q, 0) ∈ (Susp.O : Set (Susp S)) from rfl)]
  · exact (valQ_neg hω ⟨(q, r), ⟨hq, hr⟩, rfl⟩).le

theorem leafSign_mul_self (b : Bool) : leafSign b * leafSign b = 1 := by rw [← sq, GX.AnnulusNormalForm.leafSign_sq]

theorem leafSign_not (b : Bool) : leafSign (!b) = -leafSign b := by cases b <;> simp [leafSign]

theorem abs_leafSign_mul (b : Bool) (u : ℝ) : |leafSign b * u| = |u| := by cases b <;> simp [leafSign]

theorem hypPart_unique {b b' : Bool} (h : q ∈ B.toSingular.hypPart b) (h' : q ∈ B.toSingular.hypPart b') : b = b' := by
  have := Set.disjoint_left.1 B.toSingular.disjoint_hypPart
  cases b <;> cases b' <;> first | rfl | exact absurd h (this h') | exact absurd h' (this h)

namespace IsFrame

/-- Over `ℍ²±(Σ)` the time has the sign of the part, and `σ < |t - t₀|`. -/
theorem abs_eq (hf : IsFrame B t₀ ω N K P T) (hq : q ∈ N) (hqb : q ∈ B.toSingular.hypPart b) (r : ℝ≥0) : |(P (q, r)).1 - t₀| = leafSign b * ((P (q, r)).1 - t₀) ∧ rad (P (q, r)).2 ≤ |(P (q, r)).1 - t₀| ∧ (0 < r → rad (P (q, r)).2 < |(P (q, r)).1 - t₀|) := by
  rcases eq_zero_or_pos r with rfl | hr
  · rw [hf.zero q hq]; simp [rad_eq_zero.2 (rfl : (apex : SphHemiCone θ) = apex)]
  · have h1 := (hf.side q hq r hr b).2 hqb
    have h2 := rad_nonneg (P (q, r)).2
    have h3 : |(P (q, r)).1 - t₀| = leafSign b * ((P (q, r)).1 - t₀) := by rw [← abs_leafSign_mul b, abs_of_pos (h2.trans_lt h1)]
    rw [h3]; exact ⟨rfl, h1.le, fun _ => h1⟩

/-- **Over `N ∖ K` the profile and the level of the distance are the same.** -/
theorem compare (hf : IsFrame B t₀ ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F) (hq : q ∈ N) (hqK : q ∉ K) (r : ℝ≥0) :
    (|(P (q, r)).1 - t₀| < F (rad (P (q, r)).2) ↔ dst B ω (Susp.mk (q, r)) < c) ∧ (|(P (q, r)).1 - t₀| = F (rad (P (q, r)).2) ↔ dst B ω (Susp.mk (q, r)) = c) ∧ (σ₁ ≤ rad (P (q, r)).2 → F (rad (P (q, r)).2) < |(P (q, r)).1 - t₀|) := by
  obtain ⟨b, hb⟩ := hf.cover q hqK
  have := hc.c_lt; have := hc.lt_R; have := hc.R_lt
  exact profile_compare hc.profile hc.c_pos (by linarith) hc.pos₁ (hc.lt₁.trans hc.lt₂) hc.lt₂.le (by linarith) hf.T_pos hc.far (valQ_nonpos hω hb r) (abs_nonneg _) (hf.strip q hq r) (rad_nonneg _) (rad_lt _) (by rw [Real.cos_abs]; exact hf.value q hq r) (hf.cone q hq hqK r)

/-- Under the profile the distance is at most `c`, over all of `N ∩ ℍ²±(Σ)`. -/
theorem dst_le (hf : IsFrame B t₀ ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F) (hq : q ∈ N) (hqb : q ∈ B.toSingular.hypPart b) (r : ℝ≥0) (h : |(P (q, r)).1 - t₀| ≤ F (rad (P (q, r)).2)) : dst B ω (Susp.mk (q, r)) ≤ c := by
  have := hc.c_lt; have := hc.lt_R; have := hc.R_lt
  obtain ⟨k1, k2⟩ := level_compare hc.c_pos (by linarith) (valQ_nonpos hω hqb r) (abs_nonneg _) (hf.strip q hq r) (by rw [abs_of_nonneg (rad_nonneg _)]; exact rad_lt _) ((Real.cos_abs _).symm ▸ hf.value q hq r)
  rcases (h.trans (hc.profile.le_level _ (rad_lt _).le)).lt_or_eq with h | h
  · exact (k1.1 h).le
  · exact (k2.1 h).le

end IsFrame

/-- **The slice `S₊⁰` (`b = true`), `S₋⁰` (`b = false`)**: in the collar the graph `±(t - t₀) = F(σ)`, over the rest of `ℍ²±(Σ)` the level `{d = c}`. -/
def slice (B : LiftedSingularHSStructure S) (t₀ : ℝ) (ω : S → 𝕄) (N K : Set S) (P : S × ℝ≥0 → ParticleSpace θ) (c : ℝ) (F : ℝ → ℝ) (b : Bool) : Set (Susp S) :=
  {z | ∃ q r, z = Susp.mk (q, r) ∧ 0 < r ∧ ((q ∈ N ∧ leafSign b * ((P (q, r)).1 - t₀) = F (rad (P (q, r)).2)) ∨ (q ∉ K ∧ q ∈ B.toSingular.hypPart b ∧ dst B ω (Susp.mk (q, r)) = c))}

/-- **The ball `C₀`** (`l = (· < ·)`) and its closure (`l = (· ≤ ·)`): in the collar `|t - t₀| < F(σ)`, `σ < R`, over the rest `d < c`. -/
def core (B : LiftedSingularHSStructure S) (t₀ : ℝ) (ω : S → 𝕄) (N K : Set S) (P : S × ℝ≥0 → ParticleSpace θ) (c R : ℝ) (F : ℝ → ℝ) (l : ℝ → ℝ → Prop) : Set (Susp S) :=
  {z | ∃ q r, z = Susp.mk (q, r) ∧ ((q ∈ N ∧ l |(P (q, r)).1 - t₀| (F (rad (P (q, r)).2)) ∧ l (rad (P (q, r)).2) R) ∨ (q ∉ K ∧ l (dst B ω (Susp.mk (q, r))) c))}

variable (hf : IsFrame B t₀ ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F)
include hf hω hc

theorem slice_compat (hq : q ∈ N) (hqK : q ∉ K) (r : ℝ≥0) : leafSign b * ((P (q, r)).1 - t₀) = F (rad (P (q, r)).2) ↔ q ∈ B.toSingular.hypPart b ∧ dst B ω (Susp.mk (q, r)) = c := by
  obtain ⟨b', hb'⟩ := hf.cover q hqK
  have h1 := (hf.abs_eq hq hb' r).1
  have h2 := (hf.compare hω hc hq hqK r).2.1
  constructor
  · intro h
    have h3 : |(P (q, r)).1 - t₀| = F (rad (P (q, r)).2) := by rw [← abs_leafSign_mul b, h, abs_of_pos (hc.F_pos (rad_nonneg _))]
    refine ⟨?_, h2.1 h3⟩
    have hpos := hc.F_pos (rad_nonneg (P (q, r)).2)
    by_cases hbb : b' = b
    · exact hbb ▸ hb'
    · have : b' = !b := by cases b <;> cases b' <;> simp_all
      rw [this, leafSign_not, neg_mul, h] at h1
      linarith [abs_nonneg ((P (q, r)).1 - t₀)]
  · rintro ⟨h3, h4⟩
    obtain rfl := hypPart_unique h3 hb'
    rw [← h1]; exact h2.2 h4

theorem mem_slice_of_mem (hq : q ∈ N) : Susp.mk (q, r) ∈ slice B t₀ ω N K P c F b ↔ leafSign b * ((P (q, r)).1 - t₀) = F (rad (P (q, r)).2) := by
  constructor
  · rintro ⟨q', r', h, hr', h'⟩
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr' h.symm
    rcases h' with h' | ⟨h1, h2⟩
    · exact h'.2
    · exact (slice_compat hf hω hc hq h1 _).2 h2
  · intro h
    refine ⟨q, r, rfl, pos_iff_ne_zero.2 ?_, Or.inl ⟨hq, h⟩⟩
    rintro rfl
    rw [hf.zero q hq, rad_eq_zero.2 rfl, hc.F_zero] at h
    simp only [sub_self, mul_zero] at h
    exact hc.c_pos.ne h

theorem mem_slice_of_notMem (hq : q ∉ K) : Susp.mk (q, r) ∈ slice B t₀ ω N K P c F b ↔ q ∈ B.toSingular.hypPart b ∧ dst B ω (Susp.mk (q, r)) = c := by
  constructor
  · rintro ⟨q', r', h, hr', h'⟩
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr' h.symm
    rcases h' with h' | ⟨h1, h2⟩
    · exact (slice_compat hf hω hc h'.1 hq _).1 h'.2
    · exact h2
  · intro h
    refine ⟨q, r, rfl, pos_iff_ne_zero.2 ?_, Or.inr ⟨hq, h⟩⟩
    rintro rfl
    rw [dst_zero] at h
    exact hc.c_pos.ne h.2

theorem core_compat {l : ℝ → ℝ → Prop} (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∈ N) (hqK : q ∉ K) (r : ℝ≥0) : (l |(P (q, r)).1 - t₀| (F (rad (P (q, r)).2)) ∧ l (rad (P (q, r)).2) R) ↔ l (dst B ω (Susp.mk (q, r))) c := by
  obtain ⟨b, hb⟩ := hf.cover q hqK
  obtain ⟨h1, h2, -⟩ := hf.compare hω hc hq hqK r
  have h3 := (hf.abs_eq hq hb r).2.1
  have h4 := hc.profile.le_const _ (rad_nonneg (P (q, r)).2)
  have h5 := hc.lt_R
  rcases hl with rfl | rfl
  · exact ⟨fun h => h1.1 h.1, fun h => ⟨h1.2 h, by have := h1.2 h; show rad _ < R; linarith⟩⟩
  · simp only [le_iff_lt_or_eq (b := c), le_iff_lt_or_eq (b := F _), h1, h2]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := h.imp h1.2 h2.2
    rcases this with h | h <;> linarith

omit hω in
theorem core_zero {l : ℝ → ℝ → Prop} (hl : l = (· < ·) ∨ l = (· ≤ ·)) : (∀ q ∈ N, l |(P (q, 0)).1 - t₀| (F (rad (P (q, 0)).2)) ∧ l (rad (P (q, 0)).2) R) ∧ l (dst B ω (Susp.mk (q, 0))) c := by
  have h1 := hc.c_pos
  have h2 : 0 < R := by linarith [hc.c_lt, hc.lt_R]
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [hf.zero q hq, rad_eq_zero.2 rfl, hc.F_zero, sub_self, abs_zero]
    rcases hl with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h1.le, h2.le⟩
  · rw [dst_zero]
    rcases hl with rfl | rfl
    · exact h1
    · exact h1.le

theorem mem_core_of_mem {l : ℝ → ℝ → Prop} (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∈ N) : Susp.mk (q, r) ∈ core B t₀ ω N K P c R F l ↔ l |(P (q, r)).1 - t₀| (F (rad (P (q, r)).2)) ∧ l (rad (P (q, r)).2) R := by
  constructor
  · rintro ⟨q', r', h, h'⟩
    rcases eq_zero_or_pos r with rfl | hr
    · exact (core_zero (q := q) hf hc hl).1 q hq
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr h
    rcases h' with h' | ⟨h1, h2⟩
    · exact h'.2
    · exact (core_compat hf hω hc hl hq h1 _).2 h2
  · intro h
    exact ⟨q, r, rfl, Or.inl ⟨hq, h⟩⟩

theorem mem_core_of_notMem {l : ℝ → ℝ → Prop} (hl : l = (· < ·) ∨ l = (· ≤ ·)) (hq : q ∉ K) : Susp.mk (q, r) ∈ core B t₀ ω N K P c R F l ↔ l (dst B ω (Susp.mk (q, r))) c := by
  constructor
  · rintro ⟨q', r', h, h'⟩
    rcases eq_zero_or_pos r with rfl | hr
    · exact (core_zero (q := q) hf hc hl).2
    obtain ⟨rfl, rfl⟩ := mk_injective_dir hr h
    rcases h' with h' | ⟨h1, h2⟩
    · exact (core_compat hf hω hc hl h'.1 hq _).1 h'.2
    · exact h2
  · intro h
    exact ⟨q, r, rfl, Or.inr ⟨hq, h⟩⟩

omit hω hc in
theorem N_or (q : S) : q ∈ N ∨ q ∉ K := (em (q ∈ K)).imp (fun h => hf.subset h) id

theorem isClosed_slice [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (b : Bool) : IsClosed (slice B t₀ ω N K P c F b) := by
  rw [← (Susp.isQuotientMap_mk_of_compactSpace (S := S)).isClosed_preimage, ← isOpen_compl_iff]
  have hFc := hc.profile.contDiff.continuous
  have e : (Susp.mk ⁻¹' slice B t₀ ω N K P c F b)ᶜ = ((N ×ˢ univ) ∩ P ⁻¹' {w | leafSign b * (w.1 - t₀) ≠ F (rad w.2)}) ∪ (Kᶜ ×ˢ univ ∩ ((B.toSingular.hypPart (!b) ×ˢ univ) ∪ {p | dst B ω (Susp.mk p) ≠ c})) := by
    ext ⟨q, r⟩
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      rcases N_or hf q with hq | hq
      · exact Or.inl ⟨hq, fun h' => h ((mem_slice_of_mem hf hω hc hq).2 h')⟩
      · refine Or.inr ⟨hq, ?_⟩
        by_contra h'
        push Not at h'
        obtain ⟨b', hb'⟩ := hf.cover q hq
        refine h ((mem_slice_of_notMem hf hω hc hq).2 ⟨?_, h'.2⟩)
        have : b' = b := by
          by_contra h2
          have : b' = !b := by cases b <;> cases b' <;> simp_all
          exact h'.1 (this ▸ hb')
        exact this ▸ hb'
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩) h'
      · exact h ((mem_slice_of_mem hf hω hc hq).1 h')
      · obtain ⟨h1, h2⟩ := (mem_slice_of_notMem hf hω hc hq).1 h'
        rcases h with h | h
        · exact absurd (hypPart_unique h1 h) (by cases b <;> simp)
        · exact h h2
  rw [e]
  refine (hf.cont.isOpen_inter_preimage (hf.isOpen.prod isOpen_univ) (isOpen_ne_fun (by fun_prop) (hFc.comp (continuous_rad.comp continuous_snd)))).union ((hf.isClosed.isOpen_compl.prod isOpen_univ).inter (((B.toSingular.isOpen_hypPart _).prod isOpen_univ).union (isOpen_ne_fun (continuous_dst hB hω) continuous_const)))

theorem isOpen_core [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) : IsOpen (core B t₀ ω N K P c R F (· < ·)) := by
  rw [← (Susp.isQuotientMap_mk_of_compactSpace (S := S)).isOpen_preimage]
  have hFc := hc.profile.contDiff.continuous
  have e : (Susp.mk ⁻¹' core B t₀ ω N K P c R F (· < ·)) = ((N ×ˢ univ) ∩ P ⁻¹' ({w | |w.1 - t₀| < F (rad w.2)} ∩ {w | rad w.2 < R})) ∪ (Kᶜ ×ˢ univ ∩ {p | dst B ω (Susp.mk p) < c}) := by
    ext ⟨q, r⟩
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      rcases N_or hf q with hq | hq
      · exact Or.inl ⟨hq, (mem_core_of_mem hf hω hc (Or.inl rfl) hq).1 h⟩
      · exact Or.inr ⟨hq, (mem_core_of_notMem hf hω hc (Or.inl rfl) hq).1 h⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩)
      · exact (mem_core_of_mem hf hω hc (Or.inl rfl) hq).2 h
      · exact (mem_core_of_notMem hf hω hc (Or.inl rfl) hq).2 h
  rw [e]
  exact (hf.cont.isOpen_inter_preimage (hf.isOpen.prod isOpen_univ) ((isOpen_lt (by fun_prop) (hFc.comp (continuous_rad.comp continuous_snd))).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))).union ((hf.isClosed.isOpen_compl.prod isOpen_univ).inter (isOpen_lt (continuous_dst hB hω) continuous_const))

theorem isClosed_core [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) : IsClosed (core B t₀ ω N K P c R F (· ≤ ·)) := by
  rw [← (Susp.isQuotientMap_mk_of_compactSpace (S := S)).isClosed_preimage, ← isOpen_compl_iff]
  have hFc := hc.profile.contDiff.continuous
  have e : (Susp.mk ⁻¹' core B t₀ ω N K P c R F (· ≤ ·))ᶜ = ((N ×ˢ univ) ∩ P ⁻¹' ({w | |w.1 - t₀| ≤ F (rad w.2)} ∩ {w | rad w.2 ≤ R})ᶜ) ∪ (Kᶜ ×ˢ univ ∩ {p | c < dst B ω (Susp.mk p)}) := by
    ext ⟨q, r⟩
    simp only [mem_compl_iff, mem_preimage, mem_union, mem_inter_iff, mem_prod, mem_univ, and_true, mem_setOf_eq]
    constructor
    · intro h
      rcases N_or hf q with hq | hq
      · exact Or.inl ⟨hq, fun h' => h ((mem_core_of_mem hf hω hc (Or.inr rfl) hq).2 h')⟩
      · exact Or.inr ⟨hq, not_le.1 fun h' => h ((mem_core_of_notMem hf hω hc (Or.inr rfl) hq).2 h')⟩
    · rintro (⟨hq, h⟩ | ⟨hq, h⟩) h'
      · exact h ((mem_core_of_mem hf hω hc (Or.inr rfl) hq).1 h')
      · exact not_le.2 h ((mem_core_of_notMem hf hω hc (Or.inr rfl) hq).1 h')
  rw [e]
  exact (hf.cont.isOpen_inter_preimage (hf.isOpen.prod isOpen_univ) ((isClosed_le (by fun_prop) (hFc.comp (continuous_rad.comp continuous_snd))).inter (isClosed_le (continuous_rad.comp continuous_snd) continuous_const)).isOpen_compl).union ((hf.isClosed.isOpen_compl.prod isOpen_univ).inter (isOpen_lt continuous_const (continuous_dst hB hω)))

/-- **`C₀` is star-shaped**: its radius. -/
theorem exists_core_radius [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) : ∃ ρ₀ : S → ℝ≥0, Continuous ρ₀ ∧ (∀ q, 0 < ρ₀ q) ∧ (∀ q r, Susp.mk (q, r) ∈ core B t₀ ω N K P c R F (· < ·) ↔ r < ρ₀ q) ∧ ∀ q r, Susp.mk (q, r) ∈ core B t₀ ω N K P c R F (· ≤ ·) ↔ r ≤ ρ₀ q := by
  have hδ0 : 0 < δ := hc.c_pos.trans hc.c_lt
  have hδ1 : δ < Real.pi / 2 := hc.lt_R.trans hc.R_lt
  have hR0 := hδ0.trans hc.lt_R
  refine exists_radius (isOpen_core hf hω hc hB) (isClosed_core hf hω hc hB) ?_ (fun q => ?_) (fun q r r' hrr h => ?_) fun q => ?_
  · rintro _ ⟨q, r, rfl, h | h⟩
    · exact ⟨q, r, rfl, Or.inl ⟨h.1, h.2.1.le, h.2.2.le⟩⟩
    · exact ⟨q, r, rfl, Or.inr ⟨h.1, h.2.le⟩⟩
  · rcases N_or hf q with hq | hq
    · exact (mem_core_of_mem hf hω hc (Or.inl rfl) hq).2 ((core_zero (q := q) hf hc (Or.inl rfl)).1 q hq)
    · exact (mem_core_of_notMem hf hω hc (Or.inl rfl) hq).2 (core_zero (q := q) hf hc (Or.inl rfl)).2
  · rcases N_or hf q with hq | hq
    · obtain ⟨h1, h2⟩ := (mem_core_of_mem hf hω hc (Or.inr rfl) hq).1 h
      obtain ⟨a, b, φ, hb, -, hray⟩ := hf.ray q hq
      exact (mem_core_of_mem hf hω hc (Or.inl rfl) hq).2 (ray_star hc.profile hδ0 hδ1 hc.lt₂.le hR0 (hray r) (hray r') hb r.2 hrr (hf.strip q hq r) h1 h2)
    · obtain ⟨b, hb⟩ := hf.cover q hq
      have h1 := (mem_core_of_notMem hf hω hc (Or.inr rfl) hq).1 h
      exact (mem_core_of_notMem hf hω hc (Or.inl rfl) hq).2 ((strictMono_coneDist_ray hω hb hrr).trans_le h1)
  · rcases N_or hf q with hq | hq
    · obtain ⟨a, b, φ, hb, hne, hray⟩ := hf.ray q hq
      obtain ⟨r, hr⟩ := ray_exit hray (hf.strip q hq) hb hne hδ1 hR0 hc.R_lt
      refine ⟨r, fun h => hr ?_⟩
      obtain ⟨h1, h2⟩ := (mem_core_of_mem hf hω hc (Or.inr rfl) hq).1 h
      exact ⟨h1.trans (hc.profile.le_const _ (rad_nonneg _)), h2⟩
    · obtain ⟨b, hb⟩ := hf.cover q hq
      have hQ : B.valQ ω (Susp.mk (q, 1)) < 0 := valQ_neg hω ⟨(q, 1), ⟨hb, mem_Ioi.2 one_pos⟩, rfl⟩
      have hs : 0 < √(-B.valQ ω (Susp.mk (q, 1))) := Real.sqrt_pos.2 (by linarith)
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ≥0, (ρ : ℝ) = 2 / √(-B.valQ ω (Susp.mk (q, 1))) := ⟨⟨_, by positivity⟩, rfl⟩
      refine ⟨ρ, fun h => ?_⟩
      have h1 := (mem_core_of_notMem hf hω hc (Or.inr rfl) hq).1 h
      have h2 : dst B ω (Susp.mk (q, ρ)) = Real.pi / 2 := by
        rw [dst, ← mul_one ρ, valQ_mk_mul, coneDist, hρ, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), div_mul_cancel₀ _ hs.ne', div_self two_ne_zero, Real.arctan_one]; ring
      rw [h2] at h1
      linarith [show Real.pi / 2 ≤ c from h1, hc.c_lt]

end Sets

/-! ## 6. The slices are space-like surfaces of record -/

section Spacelike

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}

/-- Off the vertex `e(Σ)` has only time-like singular lines, if every singular point of `Σ` is in `ℍ²₊(Σ) ∪ ℍ²₋(Σ)`. -/
theorem isParticleStructure_compl (hB : IsLiftedSingularHSSurface S B) (hs : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b) (hx : x ∈ (Susp.O : Set (Susp S))) (W : TopologicalSpace.Opens (Susp S)) (hW : (W : Set (Susp S)) ⊆ {x}ᶜ) :
    ((B.kSuspStructure (-1)).restrictOpens W).IsParticleStructure := by
  rw [isParticleStructure_iff_hasTimelikeLines]
  intro z hz
  obtain ⟨⟨σ, r⟩, hσr⟩ := Susp.mk_surjective (z : Susp S)
  have hzW : (z : Susp S) ∈ (W : Set (Susp S)) := z.2
  have hr : 0 < r := pos_iff_ne_zero.2 fun h => hW hzW (Susp.eq_of_mem_O (by rw [← hσr]; exact h) hx)
  have hσ : σ ∈ B.sing := (B.mk_mem_kSuspSing_iff (q := (σ, r)) hr).1 (hσr ▸ hz)
  obtain ⟨b, hb⟩ := hs σ hσ
  obtain ⟨L, tL, C, Δ, φ, hp, h1, h2, -⟩ := exists_model_sing hB hb hσ
  have hne : Nonempty W := ⟨z⟩
  refine ⟨L, tL, C, Δ, (W.openPartialHomeomorphSubtypeCoe hne).trans (Susp.posChart φ), ?_, ((B.kSuspStructure (-1)).isIso_restrictOpens_incl W hne).trans (h2.kSusp_isIso (-1)), minkQ_lt_zero_of_mem_hypPiece (b := true) hp⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
  show W.openPartialHomeomorphSubtypeCoe hne z ∈ (Susp.posChart φ).source
  rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe, ← hσr]
  exact mem_image_of_mem Susp.mk (show (σ, r) ∈ φ.source ×ˢ Ioi (0 : ℝ≥0) from ⟨h1, hr⟩)

/-- **A radial graph has the clauses of record**, `M` a particle structure: `Θ` an isomorphism of record into `𝒫_α`, `X` the graph `t = G(σ)` in the whole chart, `G` of class `C¹`, `|G'| < 1`. At a point of the line only the strictness is used. -/
theorem clausesAt_radial {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) {α : ℝ} [Fact (0 < α)] {Θ : OpenPartialHomeomorph M (ParticleSpace α)} (hΘ : A.IsIso (particleStructure α) Θ) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG' : ∀ s, |deriv G s| < 1)
    {X : Set M} (hX : ∀ z ∈ Θ.source, z ∈ X ↔ (Θ z).1 = G (rad (Θ z).2)) {z : M} (hz : z ∈ Θ.source) (hzX : z ∈ X) : ClausesAt A X z := by
  have hchart := ParticleChart.isStaticChart_of_isIso hΘ
  have hC := A.adsParticleCausality_toPrecausality hA
  have hd : ∀ y : SphHemiCone α, dist y apex = rad y := fun y => dist_comm _ _
  have hT : ∀ p ∈ Θ.target, Θ.symm p ∈ X ↔ p.1 = G (dist p.2 apex) := fun p hp => by
    rw [hX _ (Θ.map_target hp), Θ.right_inv hp, hd]
  have hez : Θ z = (G (dist (Θ z).2 apex), (Θ z).2) := Prod.ext (by rw [hd]; exact (hX z hz).1 hzX) rfl
  have hzz : z = Θ.symm (G (dist (Θ z).2 apex), (Θ z).2) := by rw [← hez, Θ.left_inv hz]
  have ht := Θ.map_source hz
  by_cases hzs : z ∈ A.sing
  · obtain ⟨R, hR, hb⟩ := Metric.isOpen_iff.1 Θ.open_target _ ht
    rw [hzz]
    refine GraphReplace.clausesAt_of_strict (g := fun y => G (dist y apex)) (c := Θ z) (R := R) hchart hC hb (fun y _ y' _ hne => ?_) (fun p hp => hT p (hb hp)) (by rw [← hez]; exact mem_ball_self hR) fun h => absurd hzs (by rwa [← hzz] at h)
    exact abs_comp_dist_sub_lt (R := dist y apex + dist y' apex + 1) hG.continuous.continuousOn (fun s _ => ⟨(hG.differentiable one_ne_zero) s, hG' s⟩) (by rw [mem_ball]; linarith [dist_nonneg (x := y') (y := (apex : SphHemiCone α))]) (by rw [mem_ball]; linarith [dist_nonneg (x := y) (y := (apex : SphHemiCone α))]) hne
  · have hne : (Θ z).2 ≠ apex := fun h => hzs ((ParticleChart.mem_sing_iff_of_isIso hΘ hz).1 h)
    rw [hzz]
    exact GraphReplace.clausesAt_of_hasSlopeLT (g := fun y => G (dist y apex)) hchart hC Θ.open_target subset_rfl hT (by rw [← hez]; exact ht) (hasSlopeLT_radial_singular hchart hz hne hG.contDiffAt (hG' _))

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {ω : S → 𝕄} {N K : Set S} {P : S × ℝ≥0 → ParticleSpace θ} {T c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {b : Bool}

theorem abs_deriv_signed (b : Bool) (t₀ : ℝ) {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (hG' : ∀ s, |deriv G s| < 1) : ContDiff ℝ 1 (fun s => t₀ + leafSign b * G s) ∧ ∀ s, |deriv (fun s => t₀ + leafSign b * G s) s| < 1 := by
  refine ⟨contDiff_const.add (contDiff_const.mul hG), fun s => ?_⟩
  rw [deriv_const_add, deriv_const_mul _ ((hG.differentiable one_ne_zero) s), abs_leafSign_mul]; exact hG' s

theorem signed_iff (b : Bool) {t t₀ u : ℝ} : leafSign b * (t - t₀) = u ↔ t = t₀ + leafSign b * u := by
  have h := leafSign_mul_self b
  constructor
  · rintro rfl; rw [← mul_assoc, h]; ring
  · rintro rfl; rw [add_sub_cancel_left, ← mul_assoc, h, one_mul]

/-- **`S±⁰` is a space-like surface of record of `e(Σ)`.** -/
theorem isSpacelikeSurface_slice [CompactSpace S] (hf : IsFrame B t₀ ω N K P T) (hω : B.IsRayDir ω) (hc : IsCut T c δ σ₁ σ₂ R F) (hB : IsLiftedSingularHSSurface S B) (hs : ∀ σ ∈ B.sing, ∃ b, σ ∈ B.toSingular.hypPart b) (hx : x ∈ (Susp.O : Set (Susp S)))
    {Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} (e1 : Θ.source = suspCone N) (e2 : ∀ q ∈ N, ∀ r, 0 < r → Θ (Susp.mk (q, r)) = P (q, r)) (e3 : (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ) (hne : (slice B t₀ ω N K P c F b).Nonempty) :
    (B.kSuspStructure (-1)).IsSpacelikeSurface (slice B t₀ ω N K P c F b) := by
  haveI := hB.1.t2Space
  set X := slice B t₀ ω N K P c F b with hX
  have hcl : IsClosed X := isClosed_slice hf hω hc hB b
  let W : TopologicalSpace.Opens (Susp S) := ⟨{x}ᶜ, isOpen_compl_singleton⟩
  have hXW : X ⊆ W := fun z hz h => by
    obtain ⟨q, r, rfl, hr, -⟩ := hz
    exact hr.ne' (show r = 0 from ((show Susp.mk (q, r) = x from h) ▸ hx : Susp.mk (q, r) ∈ (Susp.O : Set (Susp S))))
  have hneW : Nonempty W := by obtain ⟨z, hz⟩ := hne; exact ⟨⟨z, hXW hz⟩⟩
  have hA' := isParticleStructure_compl hB hs hx W subset_rfl
  have himg : (Subtype.val : W → Susp S) '' (Subtype.val ⁻¹' X) = X := by
    ext y; exact ⟨fun ⟨y', h1, h2⟩ => h2 ▸ h1, fun h => ⟨⟨y, hXW h⟩, h, rfl⟩⟩
  rw [← himg]
  refine CylindricalRetract.isSpacelikeSurface_image_val (isSpacelikeSurface_of_clausesAt (hcl.preimage continuous_subtype_val) fun z hz => ?_) (himg.symm ▸ hcl) hneW
  -- one lemma for the two kinds of charts
  have key : ∀ {α : ℝ} [Fact (0 < α)] {Ξ : OpenPartialHomeomorph (Susp S) (ParticleSpace α)} {G : ℝ → ℝ}, (B.kSuspStructure (-1)).IsIso (particleStructure α) Ξ → ContDiff ℝ 1 G → (∀ s, |deriv G s| < 1) → (∀ y ∈ Ξ.source, y ∈ X ↔ leafSign b * ((Ξ y).1 - t₀) = G (rad (Ξ y).2)) → (z : Susp S) ∈ Ξ.source →
      ClausesAt ((B.kSuspStructure (-1)).restrictOpens W) (Subtype.val ⁻¹' X) z := by
    intro α _ Ξ G h1 h2 h3 h4 h5
    obtain ⟨g1, g2⟩ := abs_deriv_signed b t₀ h2 h3
    have hv : ∀ y : W, W.openPartialHomeomorphSubtypeCoe hneW y = y := fun y => by rw [TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_coe]
    have hsrc : ∀ y : W, y ∈ ((W.openPartialHomeomorphSubtypeCoe hneW).trans Ξ).source ↔ (y : Susp S) ∈ Ξ.source := fun y => by
      rw [OpenPartialHomeomorph.trans_source, TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter, mem_preimage, hv]
    refine clausesAt_radial hA' (((B.kSuspStructure (-1)).isIso_restrictOpens_incl W hneW).trans h1) g1 g2 (fun y hy => ?_) ((hsrc z).2 h5) hz
    rw [mem_preimage, h4 _ ((hsrc y).1 hy), signed_iff, OpenPartialHomeomorph.trans_apply, hv]
  obtain ⟨q, r, hqr, hr, h⟩ := id hz
  have hcase : q ∈ N ∨ q ∉ K := h.imp (fun h => h.1) fun h => h.1
  rcases hcase with hq | hq
  · refine key e3 hc.profile.contDiff hc.profile.abs_deriv_lt (fun y hy => ?_) (by rw [e1, hqr]; exact ⟨(q, r), ⟨hq, hr⟩, rfl⟩)
    obtain ⟨⟨q', r'⟩, ⟨hq', hr'⟩, rfl⟩ := e1 ▸ hy
    rw [e2 q' hq' r' hr']; exact mem_slice_of_mem hf hω hc hq'
  · have hqb : q ∈ B.toSingular.hypPart b := ((mem_slice_of_notMem hf hω hc hq).1 (show Susp.mk (q, r) ∈ X by rw [← hqr]; exact hz)).1
    obtain ⟨α, h0, -, -, hch⟩ := exists_cone_chart hB hx hqb
    haveI : Fact (0 < α) := ⟨h0⟩
    obtain ⟨V, Ψ, hV, hqV, hVK, hVb, -, -, hm, Ξ, x1, x2, x3, x4⟩ := hch t₀ Kᶜ hf.isClosed.isOpen_compl hq
    have hcπ : c < Real.pi / 2 := by linarith [hc.c_lt, hc.lt_R, hc.R_lt]
    refine key x4 (contDiff_levelAngle hc.c_pos hcπ) (abs_deriv_levelAngle_lt hc.c_pos hcπ) (fun y hy => ?_) (by rw [x1, hqr]; exact ⟨(q, r), ⟨hqV, hr⟩, rfl⟩)
    have hy' := x1 ▸ hy
    obtain ⟨⟨q', r'⟩, ⟨hq', hr'⟩, rfl⟩ := id hy'
    have hyx : Susp.mk (q', r') ≠ x := fun h => notMem_suspCone_of_mem_O hx V (h ▸ hy')
    have hy2 : Susp.mk (q', r') ∈ insert x (suspCone V) := Or.inr hy'
    have k1 := x3 ⟨_, hy2⟩ hyx
    have k2 : rad (Ξ (Susp.mk (q', r'))).2 < leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := x2 (Ξ.map_source hy)
    have k3 := hm.strip ⟨_, hy2⟩
    have k4 := hm.value ω hω ⟨_, hy2⟩
    rw [← k1] at k3 k4
    have k5 : 0 ≤ leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := (rad_nonneg _).trans k2.le
    have k6 : |(Ξ (Susp.mk (q', r'))).1 - t₀| = leafSign b * ((Ξ (Susp.mk (q', r'))).1 - t₀) := by rw [← abs_leafSign_mul b, abs_of_nonneg k5]
    have k7 := (level_compare hc.c_pos hcπ (valQ_nonpos hω (hVb hq') r') k5 (k6 ▸ k3) (by rw [abs_of_nonneg (rad_nonneg _)]; exact rad_lt (Ξ (Susp.mk (q', r'))).2) (by rw [← k6, Real.cos_abs]; exact k4)).2
    rw [k7]
    exact (mem_slice_of_notMem hf hω hc (hVK hq')).trans (and_iff_right (hVb hq'))

end Spacelike

/-! ## 7. The slices are discs -/

section Stretch

variable {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- The radial change of variable `(σ, φ) ↦ (f(σ), φ)` of `H_θ`, off the apex. -/
def rescale (f : ℝ → ℝ) (w : SphHemiCone θ) : SphHemiCone θ := polarHomeo.symm ((Real.tan (f (rad w)) / Real.tan (rad w)) • polarHomeo w)

omit hθ0 in
theorem tan_rad_pos {w : SphHemiCone θ} (h : 0 < rad w) : 0 < Real.tan (rad w) := Real.tan_pos_of_pos_of_lt_pi_div_two h (rad_lt w)

theorem rad_rescale {f : ℝ → ℝ} {w : SphHemiCone θ} (h : 0 < rad w) (h1 : 0 < f (rad w)) (h2 : f (rad w) < Real.pi / 2) : rad (rescale f w) = f (rad w) := by
  have h3 := Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2
  have h4 := tan_rad_pos h
  rw [rad_eq_arctan_norm_polarMap, ← polarHomeo_apply, rescale, Homeomorph.apply_symm_apply, norm_smul, norm_polarHomeo, Real.norm_of_nonneg (div_pos h3 h4).le, div_mul_cancel₀ _ h4.ne', Real.arctan_tan (by linarith [Real.pi_pos]) h2]

theorem rescale_eq_self {f : ℝ → ℝ} {w : SphHemiCone θ} (h : 0 < rad w) (h1 : f (rad w) = rad w) : rescale f w = w := by
  rw [rescale, h1, div_self (tan_rad_pos h).ne', one_smul, Homeomorph.symm_apply_apply]

theorem rescale_rescale {f g : ℝ → ℝ} {w : SphHemiCone θ} (h : 0 < rad w) (h1 : 0 < f (rad w)) (h2 : f (rad w) < Real.pi / 2) (h3 : g (f (rad w)) = rad w) : rescale g (rescale f w) = w := by
  have h4 := (Real.tan_pos_of_pos_of_lt_pi_div_two h1 h2).ne'
  have h5 := (tan_rad_pos h).ne'
  rw [rescale, rad_rescale h h1 h2, h3, rescale, Homeomorph.apply_symm_apply, smul_smul, div_mul_div_cancel₀ h4, div_self h5, one_smul, Homeomorph.symm_apply_apply]

theorem continuousAt_rescale {f : ℝ → ℝ} (hf : Continuous f) {w : SphHemiCone θ} (h : 0 < rad w) (h1 : 0 < f (rad w)) (h2 : f (rad w) < Real.pi / 2) : ContinuousAt (rescale f) w := by
  have ht : ∀ {g : SphHemiCone θ → ℝ}, Continuous g → 0 < g w → g w < Real.pi / 2 → ContinuousAt (fun w => Real.tan (g w)) w := fun {g} hg h1 h2 =>
    ContinuousAt.comp (f := g) (Real.continuousAt_tan.2 (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩).ne') hg.continuousAt
  exact ContinuousAt.comp (f := fun w : SphHemiCone θ => (Real.tan (f (rad w)) / Real.tan (rad w)) • polarHomeo w) polarHomeo.symm.continuous.continuousAt
    (((ht (hf.comp continuous_rad) h1 h2).div (ht continuous_rad h (rad_lt w)) (tan_rad_pos h).ne').smul polarHomeo.continuous.continuousAt)

/-- Two piecewise linear functions, inverse to each other, between `]0, π/2[` and `]0, δ[`, the identity up to `σ₂`. -/
theorem exists_stretch {σ₂ δ : ℝ} (h1 : σ₂ < δ) (h2 : δ < Real.pi / 2) : ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧ (∀ s ≤ σ₂, f s = s ∧ g s = s) ∧ (∀ s, σ₂ < s → s < Real.pi / 2 → σ₂ < f s ∧ f s < δ ∧ g (f s) = s) ∧ ∀ s, σ₂ < s → s < δ → σ₂ < g s ∧ g s < Real.pi / 2 ∧ f (g s) = s := by
  have hd : 0 < Real.pi / 2 - σ₂ := by linarith
  set k : ℝ := (δ - σ₂) / (Real.pi / 2 - σ₂) with hk
  have hk0 : 0 < k := div_pos (by linarith) hd
  have hk1 : k < 1 := (div_lt_one hd).2 (by linarith)
  have hkd : k * (Real.pi / 2 - σ₂) = δ - σ₂ := div_mul_cancel₀ _ hd.ne'
  have f1 : ∀ s, σ₂ < s → min s (σ₂ + k * (s - σ₂)) = σ₂ + k * (s - σ₂) := fun s hs => min_eq_right (by nlinarith)
  have g1 : ∀ s, σ₂ < s → max s (σ₂ + (s - σ₂) / k) = σ₂ + (s - σ₂) / k := fun s hs => max_eq_right (by
    have : s - σ₂ ≤ (s - σ₂) / k := by rw [le_div_iff₀ hk0]; nlinarith
    linarith)
  refine ⟨fun s => min s (σ₂ + k * (s - σ₂)), fun s => max s (σ₂ + (s - σ₂) / k), by fun_prop, by fun_prop, fun s hs => ⟨min_eq_left (by nlinarith), max_eq_left ?_⟩, fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · have : (s - σ₂) / k ≤ s - σ₂ := by rw [div_le_iff₀ hk0]; nlinarith
    linarith
  · have h3 : σ₂ < σ₂ + k * (s - σ₂) := by nlinarith
    simp only [f1 s hs, g1 _ h3]
    exact ⟨h3, by nlinarith, by field_simp; ring⟩
  · have h3 : σ₂ < σ₂ + (s - σ₂) / k := by have := div_pos (sub_pos.2 hs) hk0; linarith
    simp only [g1 s hs, f1 _ h3]
    refine ⟨h3, ?_, by field_simp; ring⟩
    have : (s - σ₂) / k < Real.pi / 2 - σ₂ := by rw [div_lt_iff₀ hk0]; linarith
    linarith

variable {M : Type*} [TopologicalSpace M] {Θ : OpenPartialHomeomorph M (ParticleSpace θ)} {X Y V : Set M} {G : ℝ → ℝ} {σ₂ δ : ℝ}

open Classical in
/-- The points of the graph of `G` moved along the graph. -/
def move (Θ : OpenPartialHomeomorph M (ParticleSpace θ)) (G f : ℝ → ℝ) (z : M) : M := if z ∈ Θ.source then Θ.symm (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) else z

/-- **A surface which is a graph `t = G(σ)` in a chart, over all of `{σ > σ₂}`, is homeomorphic to its part `Y`, which is all of it but `{σ ≥ δ}`**, `σ₂ < δ`: stretch along `σ`. -/
theorem nonempty_stretch (hG : Continuous G) (hX : ∀ z ∈ Θ.source, z ∈ X ↔ (Θ z).1 = G (rad (Θ z).2)) (hY : ∀ z ∈ Θ.source, z ∈ X → (z ∈ Y ↔ rad (Θ z).2 < δ)) (hpos : ∀ z ∈ Θ.source, 0 < rad (Θ z).2) (h0 : 0 < σ₂) (h1 : σ₂ < δ) (h2 : δ < Real.pi / 2)
    (htgt : ∀ w : SphHemiCone θ, σ₂ < rad w → (G (rad w), w) ∈ Θ.target) (hV : IsOpen V) (hcov : ∀ z ∈ X, z ∈ Θ.source ∨ z ∈ V) (hXV : ∀ z ∈ X, z ∈ V → z ∈ Θ.source → rad (Θ z).2 ≤ σ₂) (hYV : ∀ z ∈ X, z ∉ Θ.source → z ∈ Y) :
    Nonempty (X ≃ₜ (X ∩ Y : Set M)) := by
  obtain ⟨f, g, hfc, hgc, h3, h4, h5⟩ := exists_stretch h1 h2
  -- the hypothesis on `f` at a point of the chart
  let ok : (ℝ → ℝ) → ℝ → Prop := fun f s => (s ≤ σ₂ → f s = s) ∧ (σ₂ < s → σ₂ < f s ∧ f s < Real.pi / 2)
  have okp : ∀ {f : ℝ → ℝ} {w : SphHemiCone θ}, 0 < rad w → ok f (rad w) → 0 < f (rad w) ∧ f (rad w) < Real.pi / 2 := fun {f w} hw h => by
    rcases le_or_gt (rad w) σ₂ with h6 | h6
    · rw [h.1 h6]; exact ⟨hw, rad_lt w⟩
    · exact ⟨h0.trans (h.2 h6).1, (h.2 h6).2⟩
  have eq : ∀ z ∈ Θ.source, z ∈ X → Θ z = (G (rad (Θ z).2), (Θ z).2) := fun z hz hzX => Prod.ext ((hX z hz).1 hzX) rfl
  have tgt : ∀ {f : ℝ → ℝ}, ∀ z ∈ Θ.source, z ∈ X → ok f (rad (Θ z).2) → (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) ∈ Θ.target := fun {f} z hz hzX h => by
    rcases le_or_gt (rad (Θ z).2) σ₂ with h6 | h6
    · rw [rescale_eq_self (hpos z hz) (h.1 h6), ← eq z hz hzX]; exact Θ.map_source hz
    · obtain ⟨h7, h8⟩ := okp (hpos z hz) h
      exact htgt _ (by rw [rad_rescale (hpos z hz) h7 h8]; exact (h.2 h6).1)
  have mv : ∀ {f : ℝ → ℝ}, ∀ z ∈ Θ.source, z ∈ X → ok f (rad (Θ z).2) → move Θ G f z ∈ Θ.source ∧ move Θ G f z ∈ X ∧ Θ (move Θ G f z) = (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) := fun {f} z hz hzX h => by
    have h6 := tgt z hz hzX h
    have h7 : move Θ G f z = Θ.symm (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) := if_pos hz
    have h8 : Θ (move Θ G f z) = (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) := by rw [h7, Θ.right_inv h6]
    have h9 : move Θ G f z ∈ Θ.source := by rw [h7]; exact Θ.map_target h6
    exact ⟨h9, (hX _ h9).2 (by rw [h8]), h8⟩
  have mvn : ∀ {f : ℝ → ℝ} {z}, z ∉ Θ.source → move Θ G f z = z := fun hz => if_neg hz
  have cont : ∀ {f : ℝ → ℝ} {X' : Set M}, Continuous f → X' ⊆ X → (∀ z ∈ X', z ∈ Θ.source → ok f (rad (Θ z).2)) → ContinuousOn (move Θ G f) X' := fun {f X'} hf hX' h z hz => by
    rcases hcov z (hX' hz) with hzs | hzV
    · have k1 := hpos z hzs
      obtain ⟨k2, k3⟩ := okp k1 (h z hz hzs)
      have c1 : ContinuousAt (fun z => rescale f (Θ z).2) z := ContinuousAt.comp (f := fun z => (Θ z).2) (continuousAt_rescale hf k1 k2 k3) (continuousAt_snd.comp (Θ.continuousAt hzs))
      have c2 : ContinuousAt (fun z => ((G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) : ParticleSpace θ)) z := (ContinuousAt.comp (f := fun z => rescale f (Θ z).2) (hG.comp continuous_rad).continuousAt c1).prodMk c1
      have c3 : ContinuousAt (fun z => Θ.symm (G (rad (rescale f (Θ z).2)), rescale f (Θ z).2)) z := ContinuousAt.comp (f := fun z => ((G (rad (rescale f (Θ z).2)), rescale f (Θ z).2) : ParticleSpace θ)) (Θ.symm.continuousAt (tgt z hzs (hX' hz) (h z hz hzs))) c2
      refine (c3.congr ?_).continuousWithinAt
      filter_upwards [Θ.open_source.mem_nhds hzs] with y hy using (if_pos hy).symm
    · have hid : ∀ y ∈ X', y ∈ V → move Θ G f y = y := fun y hy hyV => by
        by_cases hys : y ∈ Θ.source
        · have k := h y hy hys
          rw [move, if_pos hys, rescale_eq_self (hpos y hys) (k.1 (hXV y (hX' hy) hyV hys)), ← eq y hys (hX' hy), Θ.left_inv hys]
        · exact mvn hys
      refine (continuousWithinAt_id (s := X') (x := z)).congr_of_eventuallyEq ?_ (hid z hz hzV)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV)] with y hy hyV using hid y hy hyV
  have okf : ∀ z ∈ X, z ∈ Θ.source → ok f (rad (Θ z).2) := fun z _ _ => ⟨fun h => (h3 _ h).1, fun h => ⟨(h4 _ h (rad_lt _)).1, (h4 _ h (rad_lt _)).2.1.trans h2⟩⟩
  have okg : ∀ z ∈ X ∩ Y, z ∈ Θ.source → ok g (rad (Θ z).2) := fun z hz hzs => ⟨fun h => (h3 _ h).2, fun h => by
    have := h5 _ h ((hY z hzs hz.1).1 hz.2); exact ⟨this.1, this.2.1⟩⟩
  have inv : ∀ {f g : ℝ → ℝ}, ∀ z ∈ Θ.source, z ∈ X → ok f (rad (Θ z).2) → g (f (rad (Θ z).2)) = rad (Θ z).2 → move Θ G g (move Θ G f z) = z := fun {f g} z hz hzX h h' => by
    obtain ⟨m1, m2, m3⟩ := mv z hz hzX h
    obtain ⟨k1, k2⟩ := okp (hpos z hz) h
    rw [move, if_pos m1, m3, rescale_rescale (hpos z hz) k1 k2 h', ← eq z hz hzX, Θ.left_inv hz]
  have hf' : ∀ z ∈ X, move Θ G f z ∈ X ∩ Y := fun z hz => by
    by_cases hzs : z ∈ Θ.source
    · obtain ⟨m1, m2, m3⟩ := mv z hzs hz (okf z hz hzs)
      obtain ⟨k1, k2⟩ := okp (hpos z hzs) (okf z hz hzs)
      refine ⟨m2, (hY _ m1 m2).2 ?_⟩
      rw [m3, rad_rescale (hpos z hzs) k1 k2]
      rcases le_or_gt (rad (Θ z).2) σ₂ with h6 | h6
      · rw [(h3 _ h6).1]; linarith
      · exact (h4 _ h6 (rad_lt _)).2.1
    · rw [mvn hzs]; exact ⟨hz, hYV z hz hzs⟩
  have hg' : ∀ z ∈ X ∩ Y, move Θ G g z ∈ X := fun z hz => by
    by_cases hzs : z ∈ Θ.source
    · exact (mv z hzs hz.1 (okg z hz hzs)).2.1
    · rw [mvn hzs]; exact hz.1
  refine ⟨{ toFun := fun z => ⟨move Θ G f z, hf' z z.2⟩, invFun := fun z => ⟨move Θ G g z, hg' z z.2⟩
            left_inv := fun ⟨z, hz⟩ => Subtype.ext ?_
            right_inv := fun ⟨z, hz⟩ => Subtype.ext ?_
            continuous_toFun := (continuousOn_iff_continuous_restrict.1 (cont hfc subset_rfl okf)).subtype_mk _
            continuous_invFun := (continuousOn_iff_continuous_restrict.1 (cont hgc inter_subset_left okg)).subtype_mk _ }⟩
  · by_cases hzs : z ∈ Θ.source
    · refine inv z hzs hz (okf z hz hzs) ?_
      rcases le_or_gt (rad (Θ z).2) σ₂ with h6 | h6
      · rw [(h3 _ h6).1, (h3 _ h6).2]
      · exact (h4 _ h6 (rad_lt _)).2.2
    · show move Θ G g (move Θ G f z) = z
      rw [mvn hzs, mvn hzs]
  · by_cases hzs : z ∈ Θ.source
    · refine inv z hzs hz.1 (okg z hz hzs) ?_
      rcases le_or_gt (rad (Θ z).2) σ₂ with h6 | h6
      · rw [(h3 _ h6).2, (h3 _ h6).1]
      · exact (h5 _ h6 ((hY z hzs hz.1).1 hz.2)).2.2
    · show move Θ G f (move Θ G g z) = z
      rw [mvn hzs, mvn hzs]

end Stretch

/-! ## 8. Own time-like curves -/

section Curves

variable {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S}

/-- Two own curves concatenate at the vertex, with no condition on the directions. -/
theorem isOwnCurve_concat {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} {Γ₁ Γ₂ : ℝ → Susp S} (h₁ : B.IsOwnCurve κ R Γ₁) (h₂ : B.IsOwnCurve κ R Γ₂) (hj : Γ₁ 1 = Γ₂ 0) (hO : Γ₁ 1 ∈ (Susp.O : Set (Susp S))) : B.IsOwnCurve κ R (concatPath Γ₁ Γ₂) := by
  have hm1 : ∀ u v : ℝ, u < v → 2 * u < 2 * v := fun u v h => by linarith
  have hm2 : ∀ u v : ℝ, u < v → 2 * u - 1 < 2 * v - 1 := fun u v h => by linarith
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have vt : ∀ {γ c : ℝ → Susp S} {f : ℝ → ℝ} {s t : ℝ}, (∀ ε > 0, ∃ ε' > 0, ∀ u ∈ parWin s ε', f u ∈ parWin t ε ∧ c u = γ (f u)) → (∀ u v, u < v → f u < f v) → B.VClause κ R γ t → B.VClause κ R c s := by
    intro γ c f s t hf hm ⟨ε, hε, hw⟩
    obtain ⟨ε', hε', hW⟩ := hf ε hε
    refine ⟨ε', hε', fun s₁ k₁ s₂ k₂ h12 ho q₁ q₂ hq₁ hq₂ => ?_⟩
    rw [(hW s₁ k₁).2, (hW s₂ k₂).2] at ho
    rw [(hW s₁ k₁).2] at hq₁
    rw [(hW s₂ k₂).2] at hq₂
    exact hw _ (hW s₁ k₁).1 _ (hW s₂ k₂).1 (hm _ _ h12) ho _ _ hq₁ hq₂
  refine ⟨continuousOn_concatPath h₁.1 h₂.1 hj, fun s hs => ?_⟩
  rcases lt_trichotomy s (1 / 2) with hlt | heq | hgt
  · obtain ⟨k1, k2, k3⟩ := h₁.2 (2 * s) ⟨by linarith [hs.1], by linarith⟩
    rw [concatPath_of_le hlt.le]
    exact ⟨fun h => regClause_transfer (concat_window_left hlt) hm1 (k1 h), fun h h' => lineClauseS_transfer (concat_window_left hlt) hm1 (k2 h h'), fun h => vt (concat_window_left hlt) hm1 (k3 h)⟩
  · subst heq
    rw [concatPath_half]
    refine ⟨fun h => absurd (Or.inl hO) h, fun h => absurd hO h, fun _ => ?_⟩
    obtain ⟨ε₁, hε₁, hw₁⟩ := (h₁.2 1 h1).2.2 hO
    obtain ⟨ε₂, hε₂, hw₂⟩ := (h₂.2 0 h0).2.2 (hj ▸ hO)
    have e1 : (1 : ℝ) ∈ parWin 1 ε₁ := ⟨⟨by linarith, by linarith⟩, h1⟩
    have e0 : (0 : ℝ) ∈ parWin 0 ε₂ := ⟨⟨by linarith, by linarith⟩, h0⟩
    have b1 : B.IsVDevVal κ (Γ₁ 1) (kBase 2) := Or.inr ⟨hO, rfl⟩
    have b0 : B.IsVDevVal κ (Γ₂ 0) (kBase 2) := Or.inr ⟨hj ▸ hO, rfl⟩
    have hb : ∀ {z : Susp S} {q}, z ∈ (Susp.O : Set (Susp S)) → B.IsVDevVal κ z q → q = kBase 2 := by
      intro z q hz hq
      rcases hq with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (Or.inl hz) h
      · exact h
    refine ⟨min (ε₁ / 2) (ε₂ / 2), lt_min (by linarith) (by linarith), fun s₁ k₁ s₂ k₂ h12 ho q₁ q₂ hq₁ hq₂ => ?_⟩
    have m1 := min_le_left (ε₁ / 2) (ε₂ / 2)
    have m2 := min_le_right (ε₁ / 2) (ε₂ / 2)
    have L : ∀ s ∈ parWin (1 / 2) (min (ε₁ / 2) (ε₂ / 2)), s ≤ 1 / 2 → 2 * s ∈ parWin 1 ε₁ := fun s h h' => ⟨⟨by linarith [h.1.1], by linarith⟩, by linarith [h.2.1], by linarith⟩
    have R' : ∀ s ∈ parWin (1 / 2) (min (ε₁ / 2) (ε₂ / 2)), 1 / 2 ≤ s → 2 * s - 1 ∈ parWin 0 ε₂ := fun s h h' => ⟨⟨by linarith, by linarith [h.1.2]⟩, by linarith, by linarith [h.2.2]⟩
    rcases le_or_gt s₂ (1 / 2) with c2 | c2
    · rw [concatPath_of_le (by linarith), concatPath_of_le c2] at ho
      rw [concatPath_of_le (by linarith)] at hq₁
      rw [concatPath_of_le c2] at hq₂
      exact hw₁ _ (L _ k₁ (by linarith)) _ (L _ k₂ c2) (by linarith) ho _ _ hq₁ hq₂
    rcases le_or_gt (1 / 2) s₁ with c1 | c1
    · rw [concatPath_of_ge hj c1, concatPath_of_ge hj c2.le] at ho
      rw [concatPath_of_ge hj c1] at hq₁
      rw [concatPath_of_ge hj c2.le] at hq₂
      exact hw₂ _ (R' _ k₁ c1) _ (R' _ k₂ c2.le) (by linarith) ho _ _ hq₁ hq₂
    · rw [concatPath_of_le c1.le, concatPath_of_ge hj c2.le] at ho
      rw [concatPath_of_le c1.le] at hq₁
      rw [concatPath_of_ge hj c2.le] at hq₂
      rcases ho with ho | ho
      · rw [hb ho hq₁]
        exact hw₂ _ e0 _ (R' _ k₂ c2.le) (by linarith) (Or.inl (hj ▸ hO)) _ _ b0 hq₂
      · rw [hb ho hq₂]
        exact hw₁ _ (L _ k₁ c1.le) _ e1 (by linarith) (Or.inr hO) _ _ hq₁ b1
  · obtain ⟨k1, k2, k3⟩ := h₂.2 (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
    rw [concatPath_of_lt hgt]
    exact ⟨fun h => regClause_transfer (concat_window_right hgt) hm2 (k1 h), fun h h' => lineClauseS_transfer (concat_window_right hgt) hm2 (k2 h h'), fun h => vt (concat_window_right hgt) hm2 (k3 h)⟩

/-- A point of the past of the vertex is joined to every point of its future, through the vertex. -/
theorem ownChronFuture_through (hx : x ∈ (Susp.O : Set (Susp S))) {y z : Susp S} (hy : y ∈ B.ownChronPast (-1) x) (hz : z ∈ B.ownChronFuture (-1) x) : z ∈ B.ownChronFuture (-1) y := by
  obtain ⟨Γ₁, h₁, rfl, e₁⟩ := hy
  obtain ⟨Γ₂, h₂, e₂, rfl⟩ := hz
  exact ⟨_, isOwnCurve_concat h₁ h₂ (e₁.trans e₂.symm) (e₁ ▸ hx), concatPath_zero _ _, concatPath_one _ _⟩

/-- **A vertical segment of a chart into `𝒫_θ` is an own time-like curve**, off the vertex. -/
theorem ownChronFuture_vertical {θ : ℝ} [Fact (0 < θ)] (hx : x ∈ (Susp.O : Set (Susp S))) {Θ : OpenPartialHomeomorph (Susp S) (ParticleSpace θ)} (hΘ : (B.kSuspStructure (-1)).IsIso (particleStructure θ) Θ) (hxΘ : x ∉ Θ.source) {t t' : ℝ} (h : t < t') {w : SphHemiCone θ} (hw : ∀ τ ∈ Icc t t', (τ, w) ∈ Θ.target) :
    Θ.symm (t', w) ∈ B.ownChronFuture (-1) (Θ.symm (t, w)) := by
  refine ⟨fun u => Θ.symm (t + (t' - t) * u, w), (LiftedSingularHSStructure.isOwnCurve_iff_isCurve fun u hu hO => ?_).2 ((ParticleChart.isStaticChart_of_isIso hΘ).vert w t t' h hw), by simp, by simp⟩
  exact hxΘ (Susp.eq_of_mem_O hO hx ▸ Θ.map_target (hw _ ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩))

end Curves

/-! ## 9. The cylindrical neighbourhoods of the interaction -/

section Main

universe u

variable {S : Type u} [TopologicalSpace S] {B : LiftedSingularHSStructure S} {x : Susp S} {θ : ℝ} [hθ0 : Fact (0 < θ)] {t₀ : ℝ} {N : Set S} {Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ} {ω : S → 𝕄}

/-- **A cylindrical neighbourhood of the vertex `x` of `e(Σ)`, matched to `{|t - t₀| < δ, σ < R}` of `𝒫_θ` by the collar `Ψ`.** `I^±(x)` are those of the own time-like curves, `ownChronFuture`, `ownChronPast`; `S₋ = Sm`, `S₊ = Sp`.
* `spacelike_past`, `spacelike_future`, `disjoint`, `homeo_past`, `homeo_future`: `S±` are disjoint space-like surfaces of record (closed, by definition) homeomorphic to `ℂ`; `joined`: every point of `S₋` is joined to a point of `S₊` by an own time-like curve;
* `past_diff`, `future_diff`: off `I⁺(x) ∪ I⁻(x)`, `S± = Ψ⁻¹{t = t₀ ± δ}`;
* `isOpen`, `mem`, `ball`: `C₀` is open, `x ∈ C₀`, `C₀ ≃ₜ ℝ³`;
* `cap_past`, `cap_future`, `cap_past_homeo`, `cap_future_homeo`: `∂C₀ ∩ I^±(x) = I^±(x) ∩ S±`, a disc;
* `diff_eq`: off `I⁺(x) ∪ I⁻(x)`, `C₀ = Ψ⁻¹{|t - t₀| < δ, σ < R}`; `emb`: `Ψ` restricted to `C₀ ∖ (I⁺(x) ∪ I⁻(x))` is an embedding of record, of range exactly `{|t - t₀| < δ, σ < R, |t - t₀| ≤ σ}`, `x ↦ (t₀, c)`. -/
structure IsConeSlice (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) (δ R : ℝ) (Sm Sp C₀ : Set (Susp S)) : Prop where
  spacelike_past : (B.kSuspStructure (-1)).IsSpacelikeSurface Sm
  spacelike_future : (B.kSuspStructure (-1)).IsSpacelikeSurface Sp
  disjoint : Disjoint Sm Sp
  homeo_past : Nonempty (Sm ≃ₜ ℂ)
  homeo_future : Nonempty (Sp ≃ₜ ℂ)
  joined : ∀ y ∈ Sm, ∃ z ∈ Sp, z ∈ B.ownChronFuture (-1) y
  past_diff : Sm \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = (Subtype.val '' (Ψ ⁻¹' {w | w.1 = t₀ - δ})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)
  future_diff : Sp \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = (Subtype.val '' (Ψ ⁻¹' {w | w.1 = t₀ + δ})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)
  isOpen : IsOpen C₀
  mem : x ∈ C₀
  ball : Nonempty (C₀ ≃ₜ EuclideanSpace ℝ (Fin 3))
  cap_past : B.ownChronPast (-1) x ∩ Sm = frontier C₀ ∩ B.ownChronPast (-1) x
  cap_future : B.ownChronFuture (-1) x ∩ Sp = frontier C₀ ∩ B.ownChronFuture (-1) x
  cap_past_homeo : Nonempty (↥(frontier C₀ ∩ B.ownChronPast (-1) x) ≃ₜ ℂ)
  cap_future_homeo : Nonempty (↥(frontier C₀ ∩ B.ownChronFuture (-1) x) ≃ₜ ℂ)
  diff_eq : C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = (Subtype.val '' (Ψ ⁻¹' {w | |w.1 - t₀| < δ ∧ rad w.2 < R})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)
  emb : ∃ (hsub : C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) ⊆ insert x (suspCone N)) (hx : x ∈ C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)),
    IsEmbeddingOn (B.kSuspStructure (-1)) (C₀ \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x)) (particleStructure θ) (Ψ ∘ inclusion hsub) ∧ range (Ψ ∘ inclusion hsub) = {w | |w.1 - t₀| < δ ∧ rad w.2 < R ∧ |w.1 - t₀| ≤ rad w.2} ∧ (Ψ ∘ inclusion hsub) ⟨x, hx⟩ = (t₀, apex)

variable {T : ℝ} {K : Set S} {c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ} {T' Hm Hp Cm Cp : Set S}

/-- The two parts `ℍ²±(Σ)` are discs. -/
theorem nonempty_hypPart_homeo (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) (b : Bool) : Nonempty (B.toSingular.hypPart b ≃ₜ ℂ) := by
  have e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  cases b
  · rw [← B.toSingular.sUnion_hypRegions, hP.past, sUnion_singleton]; exact hP.disc_past.2.map fun h => h.trans e
  · rw [← B.toSingular.sUnion_hypRegions, hP.future, sUnion_singleton]; exact hP.disc_future.2.map fun h => h.trans e

omit [TopologicalSpace S] in
theorem mem_suspCone_mk {H : Set S} {q : S} {r : ℝ≥0} (hr : 0 < r) : Susp.mk (q, r) ∈ suspCone H ↔ q ∈ H := by
  rw [LiftedSingularHSStructure.mem_suspCone_iff, Susp.dir_mk_of_pos hr]; exact and_iff_right hr

theorem isConeSlice_of_cut (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) (hx : x ∈ (Susp.O : Set (Susp S))) (hne : N.Nonempty) (hcol : IsKeyCollar B x t₀ N Ψ) (hω : B.IsRayDir ω)
    (hf : IsFrame B t₀ ω N K (fun p => col Ψ (Susp.mk p)) T) (hc : IsCut T c δ σ₁ σ₂ R F) :
    IsConeSlice B x t₀ N Ψ δ R (slice B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c F false) (slice B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c F true) (core B t₀ ω N K (fun p => col Ψ (Susp.mk p)) c R F (· < ·)) := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  set P : S × ℝ≥0 → ParticleSpace θ := fun p => col Ψ (Susp.mk p) with hPdef
  set X : Bool → Set (Susp S) := fun b => slice B t₀ ω N K P c F b with hX
  set U := core B t₀ ω N K P c R F (· < ·) with hU
  set H := B.toSingular.hypPart with hH
  have hδ0 : 0 < δ := hc.c_pos.trans hc.c_lt
  have hδ1 : δ < Real.pi / 2 := hc.lt_R.trans hc.R_lt
  have eF := LiftedSingularHSStructure.ownChronFuture_vertex hB hx
  have eP := LiftedSingularHSStructure.ownChronPast_vertex hB hx
  have hsing : ∀ σ ∈ B.sing, ∃ b, σ ∈ H b := fun σ hσ => (hA.timelike σ hσ).imp fun b h => Or.inr h
  obtain ⟨Θ, e1, -, e3, -, e5, e6, -⟩ := hcol.exists_isIso hx hne
  have hmem : ∀ q ∈ N, ∀ r : ℝ≥0, Susp.mk (q, r) ∈ insert x (suspCone N) := fun q hq r => by
    rcases eq_zero_or_pos r with rfl | hr
    · exact Or.inl (Susp.eq_of_mem_O rfl hx)
    · exact Or.inr ⟨(q, r), ⟨hq, hr⟩, rfl⟩
  have hPΨ : ∀ q (hq : q ∈ N) r, P (q, r) = Ψ ⟨_, hmem q hq r⟩ := fun q hq r => col_eq _
  have hxΘ : x ∉ Θ.source := by rw [e1]; exact notMem_suspCone_of_mem_O hx N
  have hΘ : ∀ q ∈ N, ∀ r : ℝ≥0, 0 < r → Θ (Susp.mk (q, r)) = P (q, r) := fun q hq r hr => by
    rw [hPΨ q hq]; exact e5 ⟨_, hmem q hq r⟩ fun h => hxΘ (e1 ▸ h ▸ ⟨(q, r), ⟨hq, hr⟩, rfl⟩)
  have hsrc : ∀ {q r}, 0 < r → (Susp.mk (q, r) ∈ Θ.source ↔ q ∈ N) := fun {q r} hr => by rw [e1]; exact mem_suspCone_mk hr
  -- the radius of `C₀`
  obtain ⟨ρ₀, r1, r2, r3, r4⟩ := exists_core_radius hf hω hc hB
  have hUo := isOpen_core hf hω hc hB
  obtain ⟨-, hfr⟩ := frontier_star hUo (isClosed_core hf hω hc hB) r2 r3 r4
  have hfr' : ∀ q r, Susp.mk (q, r) ∈ frontier U ↔ r = ρ₀ q := fun q r => by
    rw [hfr, Set.mem_sdiff, r3, r4, not_lt]; exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  -- the caps
  have cap : ∀ b, suspCone (H b) ∩ X b = frontier U ∩ suspCone (H b) := fun b => by
    ext z
    rw [inter_comm]
    refine and_congr_left ?_
    rintro ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩
    rw [hfr, Set.mem_sdiff]
    rcases N_or hf q with hqN | hqK
    · obtain ⟨k1, -, k2⟩ := hf.abs_eq hqN hq r
      have k2 := k2 hr
      have k3 := hc.profile.le_const _ (rad_nonneg (P (q, r)).2)
      have k4 := hc.lt_R
      rw [mem_slice_of_mem hf hω hc hqN, mem_core_of_mem hf hω hc (Or.inl rfl) hqN, mem_core_of_mem hf hω hc (Or.inr rfl) hqN, ← k1]
      constructor
      · intro h; exact ⟨⟨h.le, by linarith⟩, fun h' => h'.1.ne h⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact h1.antisymm (not_lt.1 fun h => h3 ⟨h, by show rad _ < R; linarith⟩)
    · rw [mem_slice_of_notMem hf hω hc hqK, mem_core_of_notMem hf hω hc (Or.inl rfl) hqK, mem_core_of_notMem hf hω hc (Or.inr rfl) hqK, not_lt]
      exact ⟨fun h => ⟨h.2.le, h.2.ge⟩, fun h => ⟨hq, le_antisymm h.1 h.2⟩⟩
  have capH : ∀ b, Nonempty (↥(frontier U ∩ suspCone (H b)) ≃ₜ ℂ) := fun b => by
    obtain ⟨h⟩ := nonempty_cap_homeo (H := H b) (X := frontier U ∩ suspCone (H b)) r1 r2 fun q r => by
      rw [mem_inter_iff, hfr', and_comm]
      refine and_congr_left fun h => mem_suspCone_mk (h ▸ r2 q)
    exact (nonempty_hypPart_homeo hP b).map h.trans
  have hXne : ∀ b, (X b ∩ suspCone (H b)).Nonempty := fun b => by
    obtain ⟨h⟩ := capH b
    rw [inter_comm, cap b]; exact ⟨_, (h.symm 0).2⟩
  have hXs : ∀ b, (B.kSuspStructure (-1)).IsSpacelikeSurface (X b) := fun b => isSpacelikeSurface_slice hf hω hc hB hsing hx e1 hΘ e6 ((hXne b).mono inter_subset_left)
  -- the discs
  have disc : ∀ b, Nonempty (X b ≃ₜ ℂ) := fun b => by
    have hFc : Continuous fun s => t₀ + leafSign b * F s := (abs_deriv_signed b t₀ hc.profile.contDiff hc.profile.abs_deriv_lt).1.continuous
    have rep : ∀ z ∈ Θ.source, ∃ q ∈ N, ∃ r, 0 < r ∧ z = Susp.mk (q, r) := fun z hz => by
      obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩ := e1 ▸ hz; exact ⟨q, hq, r, hr, rfl⟩
    obtain ⟨h⟩ := nonempty_stretch (Θ := Θ) (X := X b) (Y := suspCone (H b)) (V := suspCone Kᶜ) (σ₂ := σ₂) (δ := δ) hFc
      (fun z hz => by
        obtain ⟨q, hq, r, hr, rfl⟩ := rep z hz
        rw [hΘ q hq r hr, mem_slice_of_mem hf hω hc hq, signed_iff])
      (fun z hz hzX => by
        obtain ⟨q, hq, r, hr, rfl⟩ := rep z hz
        rw [mem_suspCone_mk hr, hΘ q hq r hr, ← hf.side q hq r hr b, (mem_slice_of_mem hf hω hc hq).1 hzX]
        exact hc.F_lt_iff (rad_nonneg _))
      (fun z hz => by
        obtain ⟨q, hq, r, hr, rfl⟩ := rep z hz
        refine (rad_nonneg _).lt_of_ne fun h => hcol.regular q hq ?_
        exact (B.mk_mem_kSuspSing_iff (q := (q, r)) hr).1 ((ParticleChart.mem_sing_iff_of_isIso e6 hz).1 (rad_eq_zero.1 h.symm)))
      (hc.pos₁.trans hc.lt₁) hc.lt₂ hδ1
      (fun w hw => by
        have h1 : F (rad w) = δ := hc.profile.eq_const _ hw.le
        have h2 : |t₀ + leafSign b * F (rad w) - t₀| = δ := by rw [add_sub_cancel_left, abs_leafSign_mul, h1, abs_of_pos hδ0]
        have h3 := hc.far (rad w) ⟨(hc.lt₁.trans hw).le, (rad_lt w).le⟩
        rw [h1, lt_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith))] at h3
        obtain ⟨q, hq, r, hr, h4⟩ := hf.reach (t₀ + leafSign b * F (rad w), w) (by show |_| ≤ _; rw [h2]; exact hδ1.le) (by show T * Real.sin |_| < _; rw [h2]; exact h3)
        rw [← h4]; show P (q, r) ∈ _
        rw [← hΘ q hq r hr]; exact Θ.map_source ((hsrc hr).2 hq))
      (SurgeryKey.isOpen_suspCone hf.isClosed.isOpen_compl)
      (fun z hz => by
        obtain ⟨q, r, rfl, hr, -⟩ := id hz
        exact (N_or hf q).imp (hsrc hr).2 (mem_suspCone_mk hr).2)
      (fun z hz hzV hzs => by
        obtain ⟨q, hq, r, hr, rfl⟩ := rep z hzs
        have hqK : q ∉ K := (mem_suspCone_mk hr).1 hzV
        rw [hΘ q hq r hr]
        by_contra h
        have h1 := (mem_slice_of_mem hf hω hc hq).1 hz
        have h2 := (hf.compare hω hc hq hqK r).2.2 (hc.lt₁.trans (not_le.1 h)).le
        rw [← abs_leafSign_mul b, h1, abs_of_pos (hc.F_pos (rad_nonneg _))] at h2
        exact lt_irrefl _ h2)
      (fun z hz hzs => by
        obtain ⟨q, r, rfl, hr, h⟩ := id hz
        have hqN : q ∉ N := fun h => hzs ((hsrc hr).2 h)
        exact (mem_suspCone_mk hr).2 (h.resolve_left fun h => hqN h.1).2.1)
    obtain ⟨g⟩ := capH b
    exact ⟨h.trans ((Homeomorph.setCongr (by rw [inter_comm, cap b])).trans g)⟩
  -- off the cones
  have off : ∀ z ∈ offFutures B x, ∃ q ∈ N, ∃ r, z = Susp.mk (q, r) ∧ |(P (q, r)).1 - t₀| ≤ rad (P (q, r)).2 := fun z hz => by
    by_cases hzx : z = x
    · obtain ⟨q, hq⟩ := hne
      exact ⟨q, hq, 0, hzx.trans (Susp.eq_of_mem_O hx rfl), by rw [hf.zero q hq]; simp [rad_nonneg]⟩
    · obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩ := (hcol.subset hz).resolve_left hzx
      refine ⟨q, hq, r, rfl, ?_⟩
      have h1 := (hcol.notMem_cones_iff ⟨_, hmem q hq r⟩).2 hz
      rw [← hPΨ q hq r] at h1
      exact not_lt.1 h1
  have hoff : ∀ X' : Set (Susp S), X' \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = X' ∩ offFutures B x := fun X' => rfl
  have offX : ∀ b, X b \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) = (Subtype.val '' (Ψ ⁻¹' {w | w.1 = t₀ + leafSign b * δ})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) := fun b => by
    rw [hoff, hoff]
    ext z
    refine and_congr_left fun hz => ?_
    obtain ⟨q, hq, r, rfl, h⟩ := off z hz
    have k : Susp.mk (q, r) ∈ Subtype.val '' (Ψ ⁻¹' {w | w.1 = t₀ + leafSign b * δ}) ↔ (P (q, r)).1 = t₀ + leafSign b * δ := by
      rw [hPΨ q hq]
      exact ⟨fun ⟨y, h1, h2⟩ => by obtain rfl : y = ⟨_, hmem q hq r⟩ := Subtype.ext h2; exact h1, fun h => ⟨⟨_, hmem q hq r⟩, h, rfl⟩⟩
    rw [k, mem_slice_of_mem hf hω hc hq, ← signed_iff]
    rw [← abs_leafSign_mul b] at h
    constructor
    · intro h1
      rw [h1, abs_of_pos (hc.F_pos (rad_nonneg _))] at h
      have h2 : δ ≤ rad (P (q, r)).2 := not_lt.1 fun h3 => absurd h (not_le.2 (hc.profile.lt _ h3))
      rw [h1, hc.profile.eq_const _ (hc.lt₂.le.trans h2)]
    · intro h1
      rw [h1, abs_of_pos hδ0] at h
      rw [h1, hc.profile.eq_const _ (hc.lt₂.le.trans h)]
  have offU : ∀ (z : (insert x (suspCone N) : Set (Susp S))), (z : Susp S) ∈ offFutures B x → ((z : Susp S) ∈ U ↔ |(Ψ z).1 - t₀| < δ ∧ rad (Ψ z).2 < R) := by
    rintro ⟨z, hz'⟩ hz
    obtain ⟨q, hq, r, rfl, h⟩ := off z hz
    show Susp.mk (q, r) ∈ U ↔ _
    rw [mem_core_of_mem hf hω hc (Or.inl rfl) hq, ← hPΨ q hq]
    refine and_congr_left fun _ => ⟨fun h1 => lt_of_lt_of_le h1 (hc.profile.le_const _ (rad_nonneg _)), fun h1 => ?_⟩
    show |_| < F _
    rcases lt_or_ge (rad (P (q, r)).2) δ with h2 | h2
    · exact h.trans_lt (hc.profile.lt _ h2)
    · rw [hc.profile.eq_const _ (hc.lt₂.le.trans h2)]; exact h1
  have hxU : x ∈ U := by
    obtain ⟨q, hq⟩ := hne
    rw [Susp.eq_of_mem_O hx (show Susp.mk (q, 0) ∈ (Susp.O : Set (Susp S)) from rfl), r3]; exact r2 q
  have hxo : x ∈ offFutures B x := vertex_mem_offFutures hB hx
  refine ⟨hXs false, hXs true, ?_, disc false, disc true, fun y hy => ?_, ?_, ?_, hUo, hxU, ?_, ?_, ?_, ?_, ?_, ?_, fun z hz => hcol.subset hz.2, ⟨hxU, hxo⟩, isEmbeddingOn_mono hcol.emb _, ?_, hcol.vertex _ rfl⟩
  · refine Set.disjoint_left.2 fun z h1 h2 => ?_
    obtain ⟨q, r, rfl, hr, -⟩ := id h1
    rcases N_or hf q with hq | hq
    · have k1 := (mem_slice_of_mem hf hω hc hq).1 h1
      have k2 := (mem_slice_of_mem hf hω hc hq).1 h2
      have k3 := hc.F_pos (rad_nonneg (P (q, r)).2)
      rw [show leafSign false = -1 from rfl] at k1
      rw [show leafSign true = 1 from rfl] at k2
      linarith
    · exact absurd (hypPart_unique ((mem_slice_of_notMem hf hω hc hq).1 h1).1 ((mem_slice_of_notMem hf hω hc hq).1 h2).1) (by decide)
  · by_cases hyP : y ∈ B.ownChronPast (-1) x
    · obtain ⟨z, hz, hz'⟩ := hXne true
      exact ⟨z, hz, ownChronFuture_through hx hyP (eF ▸ hz')⟩
    · -- a vertical segment under `S₊`, outside the cones
      have hyF : y ∉ B.ownChronFuture (-1) x := fun h => by
        obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, rfl⟩ := eF ▸ h
        have hq : q ∈ H true := hq
        rcases N_or hf q with hqN | hqK
        · have k1 := (mem_slice_of_mem hf hω hc hqN).1 hy
          have k2 := (hf.abs_eq hqN hq r).1
          have k3 := hc.F_pos (rad_nonneg (P (q, r)).2)
          rw [show leafSign false = -1 from rfl] at k1
          rw [show leafSign true = 1 from rfl] at k2
          linarith [abs_nonneg ((P (q, r)).1 - t₀)]
        · exact absurd (hypPart_unique hq ((mem_slice_of_notMem hf hω hc hqK).1 hy).1) (by decide)
      have hyo : y ∈ offFutures B x := fun h => h.elim hyF hyP
      obtain ⟨q, hq, r, rfl, h⟩ := off y hyo
      have hr : 0 < r := by obtain ⟨q', r', h1, h2, -⟩ := id hy; rwa [(mk_injective_dir h2 h1.symm).2] at h2
      have k1 : (P (q, r)).1 = t₀ - δ := by
        have : Susp.mk (q, r) ∈ (Subtype.val '' (Ψ ⁻¹' {w | w.1 = t₀ + leafSign false * δ})) \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) := offX false ▸ ⟨hy, hyo⟩
        obtain ⟨⟨y, h1, h2⟩, -⟩ := this
        obtain rfl : y = ⟨_, hmem q hq r⟩ := Subtype.ext h2
        rw [hPΨ q hq]
        have h3 : (Ψ ⟨_, hmem q hq r⟩).1 = t₀ + -1 * δ := h1
        linarith
      rw [k1, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0] at h
      have hw : ∀ τ ∈ Icc (t₀ - δ) (t₀ + δ), (τ, (P (q, r)).2) ∈ Θ.target := fun τ hτ => e3 ⟨show ¬ rad (P (q, r)).2 < |τ - t₀| from not_lt.2 (by rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]), fun h' => by
        have : rad (P (q, r)).2 = 0 := rad_eq_zero.2 (congrArg Prod.snd h')
        linarith⟩
      have k2 := ownChronFuture_vertical hx e6 hxΘ (by linarith : t₀ - δ < t₀ + δ) hw
      have k3 : Θ.symm (t₀ - δ, (P (q, r)).2) = Susp.mk (q, r) := by
        rw [← k1, show ((P (q, r)).1, (P (q, r)).2) = P (q, r) from rfl, ← hΘ q hq r hr]; exact Θ.left_inv ((hsrc hr).2 hq)
      rw [k3] at k2
      refine ⟨_, ?_, k2⟩
      have k4 := Θ.map_target (hw (t₀ + δ) ⟨by linarith, le_rfl⟩)
      have k5 := Θ.right_inv (hw (t₀ + δ) ⟨by linarith, le_rfl⟩)
      obtain ⟨⟨q', r'⟩, ⟨hq', hr'⟩, h3⟩ := e1 ▸ k4
      rw [← h3] at k5 ⊢
      rw [hΘ q' hq' r' hr'] at k5
      refine (mem_slice_of_mem hf hω hc hq').2 ?_
      rw [k5, show leafSign true = 1 from rfl, hc.profile.eq_const _ (hc.lt₂.le.trans h)]; ring
  · rw [offX false]; rw [show leafSign false = -1 from rfl, neg_one_mul, ← sub_eq_add_neg]
  · rw [offX true]; rw [show leafSign true = 1 from rfl, one_mul]
  · exact (nonempty_star_homeo hUo r1 r2 r3).map fun h => h.trans (suspHomeoR3 hA.sphere.some)
  · rw [eP]; exact cap false
  · rw [eF]; exact cap true
  · rw [eP]; exact capH false
  · rw [eF]; exact capH true
  · rw [hoff, hoff]
    ext z
    refine and_congr_left fun hz => ?_
    exact ⟨fun h => ⟨⟨z, hcol.subset hz⟩, (offU ⟨z, hcol.subset hz⟩ hz).1 h, rfl⟩, fun ⟨y, h1, h2⟩ => h2 ▸ (offU y (h2 ▸ hz)).2 h1⟩
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨h1, h2⟩ := (offU ⟨z, hcol.subset z.2.2⟩ z.2.2).1 z.2.1
      exact ⟨h1, h2, not_lt.1 ((hcol.notMem_cones_iff ⟨z, hcol.subset z.2.2⟩).2 z.2.2)⟩
    · rintro ⟨h1, h2, h3⟩
      have h4 : w ∈ (particleCones θ t₀)ᶜ := not_lt.2 h3
      obtain ⟨z, rfl⟩ := hcol.range h4
      have h5 := (hcol.notMem_cones_iff z).1 h4
      exact ⟨⟨z, (offU z h5).2 ⟨h1, h2⟩, h5⟩, rfl⟩

/-- Profiles exist, for every `0 < δ < R < π/2` and arbitrarily small `c`. -/
theorem exists_isCut (hT : T < 1) (hδ : 0 < δ) (hδR : δ < R) (hR : R < Real.pi / 2) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ (c σ₁ σ₂ : ℝ) (F : ℝ → ℝ), c < c₀ ∧ IsCut T c δ σ₁ σ₂ R F := by
  have h1 := eventually_exists_isCapProfile (half_pos hδ) (half_lt_self hδ) (hδR.trans hR) hT
  have h2 : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < c₀ := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc₀)
  obtain ⟨c, ⟨h3, h4, σ₂, F, h5, h6, h7, h8⟩, h9⟩ := (h1.and h2).exists
  exact ⟨c, _, σ₂, F, h9, h7, h3, h4, half_pos hδ, h5, h6, hδR, hR, h8⟩

omit hθ0 in
/-- **The closed ball is small** if `c`, `R` are: in any given neighbourhood of the vertex. -/
theorem exists_core_subset [CompactSpace S] (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (hω : B.IsRayDir ω) {P : S × ℝ≥0 → ParticleSpace θ} (hf : IsFrame B t₀ ω N K P T) {O : Set (Susp S)} (hO : O ∈ 𝓝 x) :
    ∃ c₀ > 0, ∃ r₀ > 0, ∀ {c δ σ₁ σ₂ R : ℝ} {F : ℝ → ℝ}, IsCut T c δ σ₁ σ₂ R F → c < c₀ → R ≤ r₀ → core B t₀ ω N K P c R F (· ≤ ·) ⊆ O := by
  haveI := hB.1.t2Space
  obtain ⟨ε, hε, hεO⟩ := (Susp.hasBasis_nhds_O hx).mem_iff.1 hO
  obtain ⟨N₁, hN₁, hKN₁, hN₁N⟩ := normal_exists_closure_subset hf.isClosed hf.isOpen hf.subset
  have hε2 : 0 < ε / 2 := half_pos hε
  have pos : ∀ (X : Set S) (h : S → ℝ), IsCompact X → ContinuousOn h X → (∀ q ∈ X, 0 < h q) → ∃ η > 0, ∀ q ∈ X, η ≤ h q := fun X h hX hh hp => by
    rcases X.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
    · obtain ⟨q₀, hq₀, h1⟩ := hX.exists_isMinOn hne hh
      exact ⟨h q₀, hp q₀ hq₀, fun q hq => h1 hq⟩
  obtain ⟨η, hη, h1⟩ := pos (closure N₁) (fun q => max |(P (q, ε / 2)).1 - t₀| (rad (P (q, ε / 2)).2)) isClosed_closure.isCompact
    (by
      have h2 : ContinuousOn (fun q : S => P (q, ε / 2)) (closure N₁) := hf.cont.comp (by fun_prop) fun q hq => ⟨hN₁N hq, trivial⟩
      exact ((continuous_fst.comp_continuousOn h2).sub continuousOn_const).abs.sup (continuous_rad.comp_continuousOn (continuous_snd.comp_continuousOn h2)))
    (fun q hq => by
      by_contra h3
      obtain ⟨h4, h5⟩ := max_le_iff.1 (not_lt.1 h3)
      have h6 : P (q, ε / 2) = P (q, 0) := by
        rw [hf.zero q (hN₁N hq)]
        exact Prod.ext (by show _ = t₀; linarith [abs_nonpos_iff.1 h4]) (rad_eq_zero.1 (le_antisymm h5 (rad_nonneg _)))
      exact hε2.ne' (mk_injective_dir hε2 (hf.inj q (hN₁N hq) q (hN₁N hq) _ _ h6)).2)
  obtain ⟨c₀, hc₀, h2⟩ := pos N₁ᶜ (fun q => dst B ω (Susp.mk (q, ε / 2))) hN₁.isClosed_compl.isCompact ((continuous_dst hB hω).comp (by fun_prop : Continuous fun q : S => (q, ε / 2))).continuousOn
    (fun q hq => by
      obtain ⟨b, hb⟩ := hf.cover q fun h => hq (hKN₁ h)
      exact coneDist_pos (valQ_neg hω ⟨(q, ε / 2), ⟨hb, hε2⟩, rfl⟩))
  refine ⟨c₀, hc₀, η / 2, half_pos hη, fun {c δ σ₁ σ₂ R F} hc hcc hR => ?_⟩
  obtain ⟨ρ₀, -, -, -, r4⟩ := exists_core_radius hf hω hc hB
  have key : ∀ q, Susp.mk (q, ε / 2) ∉ core B t₀ ω N K P c R F (· ≤ ·) := fun q h => by
    by_cases hq : q ∈ N₁
    · have hqN := hN₁N (subset_closure hq)
      obtain ⟨h3, h4⟩ := (mem_core_of_mem hf hω hc (Or.inr rfl) hqN).1 h
      have h5 : max |(P (q, ε / 2)).1 - t₀| (rad (P (q, ε / 2)).2) ≤ R := max_le ((le_trans h3 (hc.profile.le_const _ (rad_nonneg _))).trans hc.lt_R.le) h4
      linarith [h1 q (subset_closure hq)]
    · have h6 : q ∉ K := fun h => hq (hKN₁ h)
      have h7 : dst B ω (Susp.mk (q, ε / 2)) ≤ c := (mem_core_of_notMem hf hω hc (Or.inr rfl) h6).1 h
      linarith [h2 q hq]
  intro z hz
  obtain ⟨⟨q, r⟩, rfl⟩ := Susp.mk_surjective z
  refine hεO (show r < ε from ?_)
  by_contra h
  exact key q ((r4 q _).2 (((half_lt_self hε).le.trans (not_lt.1 h)).trans ((r4 q r).1 hz)))

/-- **The cylindrical neighbourhoods of the interaction, for every collar which is a cone map.** `Σ` as in `GX.SurgeryKey.surgery_key`, `x` the vertex of `e(Σ)`, `Ψ` a collar of `{x} ∪ e(N)`, `closure T ⊆ N`, as in `GX.ConeValue.surgery_key_collar_value`. For all `0 < δ < R < π/2` there are `S₋⁰`, `S₊⁰`, `C₀` as in `IsConeSlice`;
in any neighbourhood `O` of `x`, there is `r₀` such that for all `0 < δ < R ≤ r₀` they can be taken with `closure C₀ ⊆ O`. -/
theorem exists_isConeSlice (hB : IsLiftedSingularHSSurface S B) (hA : IsRegularSphere B.toSingular) (hP : Thierry.RegularPicture B.toSingular T' Hm Hp Cm Cp) (hx : x ∈ (Susp.O : Set (Susp S))) (hN : closure T' ⊆ N) (hcol : IsKeyCollar B x t₀ N Ψ) (hm : IsConeMap B x t₀ N Ψ) :
    (∀ δ R, 0 < δ → δ < R → R < Real.pi / 2 → ∃ Sm Sp C₀, IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀) ∧
      ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ Sm Sp C₀, IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀ ∧ closure C₀ ⊆ O := by
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  obtain ⟨ω, hω⟩ := LiftedSingularHSStructure.exists_isRayDir hB
  have H := (hA.annulus hP).1
  have hne : N.Nonempty := by obtain ⟨p, hp, h3⟩ := H.region; exact ⟨p, hN (subset_closure (h3 ▸ mem_connectedComponentIn hp))⟩
  obtain ⟨K, T, hf⟩ := exists_frame hB hx hne hcol hm hω
  refine ⟨fun δ R h1 h2 h3 => ?_, fun O hO => ?_⟩
  · obtain ⟨c, σ₁, σ₂, F, -, hc⟩ := exists_isCut hf.T_lt h1 h2 h3 one_pos
    exact ⟨_, _, _, isConeSlice_of_cut hB hA hP hx hne hcol hω hf hc⟩
  · obtain ⟨c₀, hc₀, r₀, hr₀, h⟩ := exists_core_subset hB hx hω hf hO
    refine ⟨min r₀ 1, lt_min hr₀ one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun δ R h1 h2 h3 => ?_⟩
    obtain ⟨c, σ₁, σ₂, F, hcc, hc⟩ := exists_isCut hf.T_lt h1 h2 ((h3.trans (min_le_right _ _)).trans_lt (by linarith [Real.pi_gt_three])) hc₀
    refine ⟨_, _, _, isConeSlice_of_cut hB hA hP hx hne hcol hω hf hc, (closure_minimal ?_ (isClosed_core hf hω hc hB)).trans (h hc hcc (h3.trans (min_le_left _ _)))⟩
    rintro _ ⟨q, r, rfl, h | h⟩
    · exact ⟨q, r, rfl, Or.inl ⟨h.1, h.2.1.le, h.2.2.le⟩⟩
    · exact ⟨q, r, rfl, Or.inr ⟨h.1, h.2.le⟩⟩

omit hθ0 in
/-- **The theorem, under the hypotheses of `GX.SurgeryKey.surgery_key`.** For every lifted structure `B` of `Σ` (they exist), every vertex `x` and every `t₀` there is one collar `Ψ`, that of `GX.ConeValue.surgery_key_collar_value`, for which the cylindrical neighbourhoods of `x` exist (`IsConeSlice`): for all `0 < δ < R < π/2`, and for all `0 < δ < R ≤ r₀` in a given neighbourhood of `x`. -/
theorem cone_slice {A : SingularHSStructure S} {f : GTilde} (hA : IsRegularSphere A) (hP : Thierry.RegularPicture A T' Hm Hp Cm Cp) (hf : HasHolonomy A Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A ∧ IsLiftedSingularHSSurface S B) ∧ ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A → IsLiftedSingularHSSurface S B → ∀ x ∈ (Susp.O : Set (Susp S)), ∀ t₀ : ℝ,
        ∃ (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ), closure T' ⊆ N ∧ IsKeyCollar B x t₀ N Ψ ∧ IsConeMap B x t₀ N Ψ ∧
          (∀ δ R, 0 < δ → δ < R → R < Real.pi / 2 → ∃ Sm Sp C₀, IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀) ∧
          ∀ O ∈ 𝓝 x, ∃ r₀, 0 < r₀ ∧ r₀ < Real.pi / 2 ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ → ∃ Sm Sp C₀, IsConeSlice B x t₀ N Ψ δ R Sm Sp C₀ ∧ closure C₀ ⊆ O := by
  obtain ⟨h1, h0, h2⟩ := surgery_key_collar_value hA hP hf he hθ
  refine ⟨h1, h0, ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  rintro B rfl hB x hx t₀
  obtain ⟨⟨N, Ψ, k1, k2, k3, -⟩, -⟩ := h2 B rfl hB x hx t₀
  exact ⟨N, Ψ, k1, k2, k3, exists_isConeSlice hB hA hP hx k1 k2 k3⟩

omit [TopologicalSpace S] hθ0 in
/-- **Instance**, every `θ > 0`: the sphere with three singular points of `GX.AnnulusCollar.instance_collar`, all the hypotheses of `exists_isConeSlice` at once, the vertex an interaction, and the neighbourhoods for `δ = 1/2`, `R = 1`. -/
theorem instance_cone_slice {θ : ℝ} (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (x : Susp S) (N : Set S) (Ψ : (insert x (suspCone N) : Set (Susp S)) → ParticleSpace θ) (Sm Sp C₀ : Set (Susp S)),
      IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧ Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ x ∈ (Susp.O : Set (Susp S)) ∧ (B.kSuspStructure (-1)).IsInteraction x ∧ (∃ a₁ ∈ B.sing, ∃ a₂ ∈ B.sing, ∃ a₃ ∈ B.sing, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) ∧
      closure T ⊆ N ∧ IsKeyCollar B x 0 N Ψ ∧ IsConeMap B x 0 N Ψ ∧ IsConeSlice B x 0 N Ψ (1 / 2) 1 Sm Sp C₀ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  obtain ⟨S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA, hP, hf, he, ha, hx, h3, hI, -⟩ := instance_collar hθ
  obtain ⟨N, Ψ, k1, k2, k3⟩ := exists_keyCollar_value hB hA hP hf he ha hx 0
  obtain ⟨Sm, Sp, C₀, h⟩ := (exists_isConeSlice hB hA hP hx k1 k2 k3).1 (1 / 2) 1 (by norm_num) (by norm_num) (by linarith [Real.pi_gt_three])
  exact ⟨S, inferInstance, B, T, Hm, Hp, Cm, Cp, x, N, Ψ, Sm, Sp, C₀, hB, hA, hP, hx, hI, h3, k1, k2, k3, h⟩

end Main

end GX.ConeSlice
