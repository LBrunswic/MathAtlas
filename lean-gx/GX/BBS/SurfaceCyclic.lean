import GX.BBS.SurfaceHolonomy
import GX.Topology.ThreeArcs

/-!
# Two hyperbolic metrics on one compact oriented surface give the attracting points one cyclic order; `bbsprop:pp` without a cited input (BBS § 7.3)

Target `T-bbs-s7-pp-cyclic` (`roadmap/roadmap.toml`, kind `research`), step 3 of `removal_plan` in
`campaign/T-bbs-s7-pp-surface/AUDIT-2.json`. It proves the last clause, `cyclicOrder`, of `GX.HyperbolicHolonomyInput`, which was a
hypothesis of the theorems of `GX.BBS.SurfacePair`. Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3182–3300. No ledger label is
marked here; `bbsprop:pp` is marked in `GX.BBS.SurfaceComplete`. 0 `sorry`, standard axioms only, no hypothesis that stands for a theorem of a textbook.

> Let us fix a surface $S$ with some boundary component and negative Euler characteristic. Consider on $S$ two
> hyperbolic metrics $\mu_l$ and $\mu_r$ with geodesic boundary such that each boundary component has the same length with
> respect to those metrics. (l.3182–3187)
>
> There exists a manifold with singularities $\hat M$ such that The regular part of $\hat M$ is $M$. There is a future
> BTZ-type singularity and a past BTZ-type singularity for each boundary component of $M$. (l.3243–3250)

## Main declarations

* **The clause**: **`GX.GeodesicBoundaryStructure.SameOrientation.cyclicOrder`**: `A`, `B` two metrics on `S`, compact, Hausdorff and
  connected, for one orientation, `h`, `h'` holonomies of them: `ξ₁, ξ₂, ξ₃`, the attracting points of `h(γ₁), h(γ₂), h(γ₃)`, are in the
  direct cyclic order iff those of `h'(γ₁), h'(γ₂), h'(γ₃)` are.
* **The input**: **`GX.hyperbolicHolonomyInput`**: `GX.HyperbolicHolonomyInput`, all six clauses, is a theorem.
* **The proposition**: **`GX.SurfacePair.exists_spacetime`**: for the data `GX.SurfacePair` and any holonomies `h_l`, `h_r`, there is `M̂`;
  `exists_spacetime_of_loops` with any loops for the boundary components, `exists_holonomy_spacetime` with the holonomies.
* **The boundary values**: `GX.GeodesicBoundaryStructure.IsDevelopingMap.radius`: for the developing maps `a`, `b` of `A`, `B`, the radius
  of the disc that ends at the attracting point of `h(γ)` is in the image of `a`, and `b ∘ a⁻¹` tends along it to that of `h'(γ)`.
  No orientation is used. In `ℍ`, for any `a`, `b`: `GX.HypSeg.ray_mem`, `GX.HypSeg.tendsto_along`, `GX.HypSeg.radius`.
* **The derivative**: `SameOrientation.exists_posDeriv`; `IsDevelopingMap.map_nhds`, `exists_notMem_bdry`.
* **Instances**: `GX.PantsSurface.exists_spacetime_pants`, with no hypothesis; `GX.PantsSurface.exists_cyclicOrder_pants`.

## The proof

Let `x₀` be over a point of `S` off the boundary; by an isometry on each side, `a x₀ = b x₀ = i`, the centre of the disc.
*The frame*: a rotation `R` about `i` sends `∞` to the attracting point of `k = h(γ)`; in this frame `k` fixes `∞`, so it is
`z ↦ c + μ (z − c)`, `c` real, `μ > 1` (`exists_frame`). *The ray*: `kⁿ i` is in the image `Y` of `a`, closed and convex; in the
coordinates `(Re z, |z|²)` where geodesics are affine, the point of second coordinate `y²` of the segment `[i, kⁿ i]` tends to `iy`; so the
vertical ray from `i` is in `Y`. *The limit*: for `μⁿ ≤ y < μⁿ⁺¹` the point `k⁻ⁿ (iy)` is in the compact set `|Re| ≤ |c|`, `1 ≤ Im ≤ μ`. So
`b ∘ a⁻¹` at `iy` is `h'(γ)ⁿ` of a point of a compact set of `ℍ`, and `n → ∞`: it tends to the attracting point of `h'(γ)`. No quasi-geodesic
and no lemma of Morse. *The three arcs*: `φ`, that is `b ∘ a⁻¹` read in the disc, is continuous and injective on the image of `a`. Its
derivative at the centre has a positive determinant, as `SameOrientation` gives a smooth map with positive Jacobian between
two charts, and isometries and the map of Cayley are conformal. If two limits of `φ` coincide the two radii do: this is the limit for `φ⁻¹`,
the same statement with `A` and `B` exchanged. Then `GX.ThreeArcs.cyclicDet_pos_iff_of_radii`.

## Hypothesis checklist

| text | here |
|---|---|
| `S` with some boundary component | ✓ `GX.SurfacePair.bdry_nonempty`; not needed for `cyclicOrder` |
| « negative Euler characteristic » | not a hypothesis; what is used of it is proved, `IsHolonomy.exists_three` |
| `S` compact, connected, Hausdorff; one orientation for `μ_l`, `μ_r` | (!) added: the text does not say them; without « compact » see `GX.BBS.SurfaceComplete` (DEC-349) |
| « geodesic boundary », « the same length » | ✓ `GX.GeodesicBoundaryStructure`, `length_eq`; not needed for `cyclicOrder` |
| `h_l`, `h_r` the holonomies | ✓ any, `IsHolonomy` |
| `Ω`, `M = Ω/π₁(S)` | ⚠ reading: `Ω` of l.3217 in the quadric, SCOPE (e) |
| `M̂`, its singular lines | ✓ `GX.HolonomyPair.SingularSpacetime`, see `GX.BBS.DualDomainEnds` |

## SCOPE (disclosed)

* **(a)** `S` compact: with a cusp `x⁺(h(c))` is not defined. For a complete `S` with ends of infinite area, the lengths being
  compared on the boundary components only, the proposition is `GX.CompleteSurfacePair.exists_spacetime`, in `GX.BBS.SurfaceComplete`. For opposite orientations the cyclic order is reversed (by hand).
* **(b)** The extension of `b ∘ a⁻¹` is given at the attracting points only, not as a homeomorphism of the limit sets.
* **(c)** The instance has `μ_l = μ_r`. For pairs that are not conjugate see `GX.BBS.HolonomyPairTorus`, at the level of the group.
* **(d)** `M ≅ S × ℝ` (l.3199), which the proposition does not state, is not proved. `M` strongly causal (l.3198): `GX.BBS.DualDomainCausal`.
* **(e)** `Ω` is `{B₋₁(x, λ) > 0 on Λ}` in the quadric `X₋₁`; that it is a copy of the set of l.3217, in `AdS_{3,+} = X₋₁/±1`, is
  argued by hand (`GX.BBS.DualDomain`, SCOPE (a)). The rays are open, without the vertex that l.3266 gives them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups UpperHalfPlane unitInterval ContDiff

namespace GX

open ThreeArcs (circlePt norm_circlePt circlePt_den_ne)

/-! ## 1. The frame of an attracting point -/

namespace HypSeg

/-- The homothety of `ℍ` of factor `m` and of centre `c ∈ ℝ`. -/
def dil (c m : ℝ) (hm : 0 < m) (z : ℍ) : ℍ := ⟨⟨c + m * (z.re - c), m * z.im⟩, mul_pos hm z.im_pos⟩

@[simp] theorem dil_re (c m : ℝ) (hm : 0 < m) (z : ℍ) : (dil c m hm z).re = c + m * (z.re - c) := rfl
@[simp] theorem dil_im (c m : ℝ) (hm : 0 < m) (z : ℍ) : (dil c m hm z).im = m * z.im := rfl

/-- **The frame of an attracting point**: a rotation `R` about `i` that sends `∞` to the point `ξ`; in the disc it is the
product by `circlePt ξ`. In this frame `k` is a homothety of factor `μ > 1` with its centre on `ℝ`. -/
theorem exists_frame {k : PSL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec k ξ) : ∃ (R : PSL(2, ℝ)) (c μ : ℝ) (hμ : 1 < μ),
    (∀ z : ℍ, cay (R • z : ℍ) = circlePt ξ * cay z) ∧
      ∀ (n : ℕ) (z : ℍ), k ^ n • R • z = R • dil c (μ ^ n) (pow_pos (zero_lt_one.trans hμ) n) z := by
  obtain ⟨h0, A, l, rfl, hl, he⟩ := h
  have hr : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
    rcases not_and_or.1 (fun q : ξ 0 = 0 ∧ ξ 1 = 0 => h0 (by ext i; fin_cases i <;> simp [q.1, q.2])) with q | q
    · have := sq_pos_of_ne_zero q; positivity
    · have := sq_pos_of_ne_zero q; positivity
  set r := √(ξ 0 ^ 2 + ξ 1 ^ 2) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.2 hr
  have hr2 : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := Real.sq_sqrt hr.le
  let R : SL(2, ℝ) := ⟨!![ξ 0 / r, -(ξ 1 / r); ξ 1 / r, ξ 0 / r], by
    rw [Matrix.det_fin_two_of]; field_simp; linarith⟩
  have hR : slVec R ![1, 0] = r⁻¹ • ξ := by
    ext i; fin_cases i <;> simp [slVec_zero_eq, slVec_one_eq, R, div_eq_inv_mul]
  set M : SL(2, ℝ) := R⁻¹ * A * R with hM
  have hMe : slVec M ![1, 0] = l • ![1, 0] := by
    rw [hM, slVec_mul, slVec_mul, hR, slVec_smul, he, smul_comm, slVec_smul, ← hR, slVec_inv_slVec]
  have m0 : M 0 0 = l := by have := congrFun hMe 0; rw [slVec_zero_eq] at this; simpa using this
  have m1 : M 1 0 = 0 := by have := congrFun hMe 1; rw [slVec_one_eq] at this; simpa using this
  have m2 : l * M 1 1 = 1 := by have := sl_det_entries M; rw [m0, m1] at this; linarith
  have hl0 : (0 : ℝ) < l := by linarith
  have hμ : 1 < l ^ 2 := by nlinarith
  have hstep : ∀ z : ℍ, pslMk M • z = dil (-(l * M 0 1) / (l ^ 2 - 1)) (l ^ 2) (by positivity) z := fun z => by
    have h1 : ((pslMk M • z : ℍ) : ℂ) = (l ^ 2 : ℝ) * (z : ℂ) + (l * M 0 1 : ℝ) := by
      rw [pslMk_smul_uhp, coe_sl_smul, m0, m1]
      have : ((M 1 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (m2.trans_ne one_ne_zero)
      have e : (l : ℂ) * ((M 1 1 : ℝ) : ℂ) = 1 := by exact_mod_cast m2
      rw [Complex.ofReal_zero, zero_mul, zero_add, div_eq_iff this]
      push_cast
      linear_combination -((l : ℂ) * z + (M 0 1 : ℝ)) * e
    refine UpperHalfPlane.ext_re_im ?_ ?_
    · have := congrArg Complex.re h1
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at this
      refine this.trans ?_
      rw [dil_re]
      have : l ^ 2 - 1 ≠ 0 := by linarith
      field_simp; ring_nf; rfl
    · have := congrArg Complex.im h1
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at this
      exact this
  refine ⟨pslMk R, -(l * M 0 1) / (l ^ 2 - 1), l ^ 2, hμ, fun z => ?_, fun n => ?_⟩
  · have h1 := coe_sl_smul R z
    have hc := circlePt_den_ne h0
    have hd := sl_denom_ne R z
    have hz := add_I_ne_zero z.im_pos
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hRz := add_I_ne_zero (R • z).im_pos
    simp only [R, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
      at hd h1
    push_cast at hd h1
    have hd' : (ξ 1 : ℂ) * z + ξ 0 ≠ 0 := fun e => hd (by field_simp; linear_combination e)
    rw [eq_div_iff hd] at h1
    have h2 : ((R • z : ℍ) : ℂ) * ((ξ 1 : ℂ) * z + ξ 0) = ξ 0 * z - ξ 1 := by
      field_simp at h1; linear_combination h1
    rw [pslMk_smul_uhp, cay, circlePt, cay, div_mul_div_comm, div_eq_div_iff hRz (mul_ne_zero hc hz)]
    refine mul_right_cancel₀ hd' ?_
    linear_combination ((ξ 0 + ξ 1 * Complex.I) * (z + Complex.I) - (ξ 0 - ξ 1 * Complex.I) * (z - Complex.I) : ℂ) * h2 -
      ξ 1 * ((ξ 0 + ξ 1 * Complex.I) * (z + Complex.I) - (ξ 0 - ξ 1 * Complex.I) * (z - Complex.I) : ℂ) * Complex.I_sq
  · have hc1 : ∀ z : ℍ, pslMk A • pslMk R • z = pslMk R • pslMk M • z := fun z => by
      rw [← mul_smul, ← mul_smul]
      congr 1
      change pslMk (A * R) = pslMk (R * M)
      rw [hM]; congr 1; group
    induction n with
    | zero => intro z; simp only [pow_zero, one_smul]; congr 1; exact UpperHalfPlane.ext_re_im (by simp) (by simp)
    | succ n ih =>
      intro z
      rw [pow_succ', mul_smul, ih, hc1, hstep]
      congr 1
      refine UpperHalfPlane.ext_re_im ?_ ?_
      · simp only [dil_re, pow_succ']; ring
      · simp only [dil_im, pow_succ']; ring

/-- A point of `ℍ` of height `→ ∞` tends to `1` in the disc. -/
theorem tendsto_cay {α : Type*} {F : Filter α} {w : α → ℍ} (h : Tendsto (fun x => (w x).im) F atTop) :
    Tendsto (fun x => cay (w x)) F (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) ((tendsto_inv_atTop_zero.comp h).const_mul 2 |>.trans (by simp))
  have h1 := (w x).im_pos
  rw [norm_sub_rev, one_sub_cay h1, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Function.comp_apply,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((inv_le_inv₀ (norm_pos_iff.2 (add_I_ne_zero h1)) h1).2 ?_) two_pos.le
  have := Complex.im_le_norm ((w x : ℂ) + Complex.I)
  rw [Complex.add_im, Complex.I_im] at this
  exact le_trans (by change (w x).im ≤ (w x).im + 1; linarith) this

theorem cay_imAxisPt (s : ℝ) : cay (imAxisPt s) = ((Real.exp s - 1) / (Real.exp s + 1) : ℝ) := by
  have : (Real.exp s + 1 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : Real.exp s + 1 ≠ 0)
  have e : ((imAxisPt s : ℍ) : ℂ) = Real.exp s * Complex.I := by apply Complex.ext <;> simp [imAxisPt, Complex.exp_ofReal_re]
  rw [cay, e]
  push_cast
  rw [show (Complex.exp s * Complex.I - Complex.I) = (Complex.exp s - 1) * Complex.I by ring,
    show (Complex.exp s * Complex.I + Complex.I) = (Complex.exp s + 1) * Complex.I by ring,
    mul_div_mul_right _ _ Complex.I_ne_zero]

theorem cay_injective {z w : ℍ} (h : cay z = cay w) : z = w := by
  have := congrArg cayInv h
  rw [cayInv_cay z.im_pos, cayInv_cay w.im_pos] at this
  exact UpperHalfPlane.ext this

/-- A rotation of the disc fixes the centre `i`. -/
theorem frame_I {R : PSL(2, ℝ)} {u : ℂ} (hR : ∀ z : ℍ, cay (R • z : ℍ) = u * cay z) : R • UpperHalfPlane.I = UpperHalfPlane.I :=
  cay_injective (by rw [hR]; simp [cay])

/-- **The ray to an attracting point is in a closed convex set**: it is a limit of the segments `[i, kⁿ i]`. -/
theorem ray_mem {Y : Set ℍ} (hY : IsClosed Y) (hc : GeodConvex Y) (h0 : UpperHalfPlane.I ∈ Y) {k R : PSL(2, ℝ)} {u : ℂ} {c μ : ℝ}
    (hμ : 1 < μ) (hk : ∀ n : ℕ, k ^ n • UpperHalfPlane.I ∈ Y) (hR : ∀ z : ℍ, cay (R • z : ℍ) = u * cay z)
    (hf : ∀ (n : ℕ) (z : ℍ), k ^ n • R • z = R • dil c (μ ^ n) (pow_pos (zero_lt_one.trans hμ) n) z) {s : ℝ} (hs : 0 ≤ s) :
    R • imAxisPt s ∈ Y := by
  set y := Real.exp s
  have hy : 1 ≤ y := Real.one_le_exp hs
  have hRI := frame_I hR
  have hcY : GeodConvex {z | R • z ∈ Y} := hc.smul R
  have hclY : IsClosed {z | R • z ∈ Y} := hY.preimage (continuous_const_smul R)
  set p : ℕ → ℍ := fun n => dil c (μ ^ n) (pow_pos (zero_lt_one.trans hμ) n) UpperHalfPlane.I with hp
  have hpY : ∀ n, R • p n ∈ Y := fun n => by rw [hp, ← hf, hRI]; exact hk n
  have hX : Tendsto (fun n : ℕ => μ ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hμ
  have pre : ∀ n, (p n).re = c - c * μ ^ n := fun n => by simp [p]; ring
  have pim : ∀ n, (p n).im = μ ^ n := fun n => by simp [p]
  have key : ∀ᶠ n in atTop, ∃ q : ℍ, R • q ∈ Y ∧ |q.re| ≤ 2 * (y ^ 2 - 1) * |c| * (μ ^ n)⁻¹ ∧ q.re ^ 2 + q.im ^ 2 = y ^ 2 := by
    filter_upwards [hX.eventually (eventually_ge_atTop (max 2 y))] with n hn
    have hX2 : 2 ≤ μ ^ n := (le_max_left _ _).trans hn
    have hXy : y ≤ μ ^ n := (le_max_right _ _).trans hn
    set X := μ ^ n
    set N₂ := (p n).re ^ 2 + (p n).im ^ 2 with hN₂
    have hN₂X : X ^ 2 ≤ N₂ := by rw [hN₂, pim]; nlinarith [sq_nonneg (p n).re]
    have hN₂1 : 0 < N₂ - 1 := by nlinarith
    have hy2 : 0 ≤ y ^ 2 - 1 := by nlinarith
    let τ : I := ⟨(y ^ 2 - 1) / (N₂ - 1), div_nonneg hy2 hN₂1.le, (div_le_one hN₂1).2 (by nlinarith)⟩
    refine ⟨segPt UpperHalfPlane.I (p n) τ, hcY _ (by rw [mem_setOf_eq, hRI]; exact h0) _ (hpY n) (segPt_mem _ _ _), ?_, ?_⟩
    · rw [segPt_re]
      have e1 : |(p n).re| ≤ |c| * X := by
        rw [pre, show c - c * X = -(c * (X - 1)) by ring, abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ X - 1)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have e2 : ((1 - τ : ℝ)) * UpperHalfPlane.I.re + τ * (p n).re = (y ^ 2 - 1) / (N₂ - 1) * (p n).re := by simp [τ]
      rw [e2, abs_mul, abs_of_nonneg (div_nonneg hy2 hN₂1.le)]
      have e3 : (y ^ 2 - 1) / (N₂ - 1) ≤ (y ^ 2 - 1) * (2 * (X ^ 2)⁻¹) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ hy2
        rw [← div_eq_mul_inv, inv_le_comm₀ hN₂1 (by positivity), inv_div]
        nlinarith
      calc _ ≤ (y ^ 2 - 1) * (2 * (X ^ 2)⁻¹) * (|c| * X) := mul_le_mul e3 e1 (abs_nonneg _) (by positivity)
        _ = _ := by field_simp
    · rw [segPt_nsq, ← hN₂]
      have : (τ : ℝ) * (N₂ - 1) = y ^ 2 - 1 := div_mul_cancel₀ _ hN₂1.ne'
      simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
      linear_combination this
  -- the limit
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  choose q hq1 hq2 hq3 using fun n => hN (N + n) (Nat.le_add_right _ _)
  have hX' : Tendsto (fun n : ℕ => μ ^ (N + n)) atTop atTop := hX.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id)
  have hre : Tendsto (fun n => (q n).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm hq2 ?_
    simpa using (tendsto_inv_atTop_zero.comp hX').const_mul (2 * (y ^ 2 - 1) * |c|)
  have hlim : Tendsto q atTop (𝓝 (imAxisPt s)) := by
    rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff]
    have hG : Continuous fun ε : ℝ => (ε : ℂ) + (√(y ^ 2 - ε ^ 2) : ℝ) * Complex.I := by fun_prop
    have h1 := (hG.tendsto 0).comp hre
    have e0 : ((0 : ℝ) : ℂ) + (√(y ^ 2 - 0 ^ 2) : ℝ) * Complex.I = (imAxisPt s : ℍ) := by
      rw [zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (by linarith)]
      apply Complex.ext <;> simp [imAxisPt, y, Complex.exp_ofReal_re]
    rw [e0] at h1
    refine h1.congr fun n => ?_
    have : √(y ^ 2 - (q n).re ^ 2) = (q n).im := by
      rw [← hq3 n, add_sub_cancel_left, Real.sqrt_sq (q n).im_pos.le]
    simp only [Function.comp, this]
    apply Complex.ext <;> simp
  exact hclY.mem_of_tendsto hlim (Eventually.of_forall hq1)

/-- **The limit along the ray.** `a`, `b : E → ℍ`, `a` a closed embedding; `k`, `k'` are the values on the two sides of one
transformation of `E`. Along the points of `E` over the ray from `i` to the attracting point of `k`, `b` tends to the attracting
point of `k'`: the ray comes back in a compact set by the powers of `k`. -/
theorem tendsto_along {E : Type*} [TopologicalSpace E] {a b : E → ℍ} (ha : IsClosedEmbedding a) (hb : Continuous b)
    {k k' R : PSL(2, ℝ)} {c μ : ℝ} (hμ : 1 < μ)
    (hf : ∀ (n : ℕ) (z : ℍ), k ^ n • R • z = R • dil c (μ ^ n) (pow_pos (zero_lt_one.trans hμ) n) z)
    (H : ∀ (n : ℕ) x, ∃ x', a x = k ^ n • a x' ∧ b x = k' ^ n • b x') {η : Fin 2 → ℝ} (hη : IsAttractingVec k' η)
    {e : ℝ → E} (he : ∀ s, 0 ≤ s → a (e s) = R • imAxisPt s) :
    Tendsto (fun s => cay (b (e s))) atTop (𝓝 (circlePt η)) := by
  obtain ⟨R', c', μ', hμ', hR', hf'⟩ := exists_frame hη
  have hμ0 : 0 < μ := by linarith
  -- the compact set
  set Q : Set ℍ := {z | z.re ∈ Icc (-|c|) |c| ∧ z.im ∈ Icc 1 μ} with hQ
  have hQc : IsCompact Q := by
    rw [UpperHalfPlane.isEmbedding_coe.isCompact_iff]
    have : UpperHalfPlane.coe '' Q = (Icc (-|c|) |c|) ×ℂ (Icc 1 μ) := by
      ext z
      constructor
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨z, lt_of_lt_of_le one_pos h2.1⟩, ⟨h1, h2⟩, rfl⟩
    rw [this]
    exact isCompact_Icc.reProdIm isCompact_Icc
  set K : Set ℍ := (R'⁻¹ • ·) '' (b '' (a ⁻¹' ((R • ·) '' Q))) with hK
  have hKc : IsCompact K :=
    ((ha.isCompact_preimage (hQc.image (continuous_const_smul R))).image hb).image (continuous_const_smul R'⁻¹)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > 0, ∀ z ∈ K, δ ≤ z.im := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z, -, hz⟩ := hKc.exists_isMinOn h UpperHalfPlane.continuous_im.continuousOn
      exact ⟨z.im, z.im_pos, hz⟩
  have key : ∀ s : ℝ, 0 ≤ s → ∃ (n : ℕ) (w : ℍ), Real.exp s < μ ^ (n + 1) ∧ b (e s) = R' • w ∧ μ' ^ n * δ ≤ w.im := fun s hs => by
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near (Real.one_le_exp hs) hμ
    have hp := pow_pos hμ0 n
    obtain ⟨x', hx1, hx2⟩ := H n (e s)
    let q : ℍ := ⟨⟨c - c * (μ ^ n)⁻¹, Real.exp s * (μ ^ n)⁻¹⟩, by positivity⟩
    have hq : dil c (μ ^ n) hp q = imAxisPt s := by
      refine UpperHalfPlane.ext_re_im ?_ ?_
      · change c + μ ^ n * (c - c * (μ ^ n)⁻¹ - c) = 0
        field_simp; ring
      · change μ ^ n * (Real.exp s * (μ ^ n)⁻¹) = Real.exp s
        field_simp
    have hqQ : q ∈ Q := by
      have hi1 : (μ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hμ.le)
      have hi0 : 0 < (μ ^ n)⁻¹ := by positivity
      refine ⟨abs_le.1 ?_, ?_, ?_⟩
      · change |c - c * (μ ^ n)⁻¹| ≤ |c|
        rw [show c - c * (μ ^ n)⁻¹ = c * (1 - (μ ^ n)⁻¹) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - (μ ^ n)⁻¹)]
        exact mul_le_of_le_one_right (abs_nonneg c) (by linarith)
      · change 1 ≤ Real.exp s * (μ ^ n)⁻¹
        rwa [← div_eq_mul_inv, one_le_div hp]
      · change Real.exp s * (μ ^ n)⁻¹ ≤ μ
        rw [← div_eq_mul_inv, div_le_iff₀ hp, ← pow_succ']; exact h2.le
    have hax : a x' = R • q := by
      have : k ^ n • a x' = k ^ n • R • q := by rw [← hx1, he s hs, hf, hq]
      exact smul_left_cancel _ this
    have hzK : R'⁻¹ • b x' ∈ K := ⟨_, ⟨x', ⟨q, hqQ, hax.symm⟩, rfl⟩, rfl⟩
    refine ⟨n, dil c' (μ' ^ n) (pow_pos (zero_lt_one.trans hμ') n) (R'⁻¹ • b x'), h2, ?_, ?_⟩
    · rw [← hf', smul_inv_smul, hx2]
    · rw [dil_im]
      exact mul_le_mul_of_nonneg_left (hδK _ hzK) (pow_pos (by linarith) n).le
  choose! n w hn hw hwi using key
  have hnt : Tendsto n atTop atTop := by
    rw [tendsto_atTop]
    intro N
    filter_upwards [(Real.tendsto_exp_atTop).eventually (eventually_ge_atTop (μ ^ N)), eventually_ge_atTop 0] with s h1 h2
    have := (pow_lt_pow_iff_right₀ hμ).1 (h1.trans_lt (hn s h2))
    omega
  have hwt : Tendsto (fun s => (w s).im) atTop atTop :=
    tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun s hs => hwi s hs)
      (((tendsto_pow_atTop_atTop_of_one_lt hμ').comp hnt).atTop_mul_const hδ)
  have h1 := (tendsto_cay hwt).const_mul (circlePt η)
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  rw [hw s hs, hR']

/-- The radius of the disc, as a ray of `ℍ`. -/
def rayTime (t : ℝ) : ℝ := Real.log ((1 + t) / (1 - t))

theorem cay_rayTime {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ rayTime t ∧ cay (imAxisPt (rayTime t)) = t := by
  have h1 : 0 < 1 - t := by linarith [ht.2]
  have h2 : 1 ≤ (1 + t) / (1 - t) := by rw [one_le_div h1]; linarith [ht.1]
  refine ⟨Real.log_nonneg h2, ?_⟩
  rw [cay_imAxisPt, rayTime, Real.exp_log (by linarith)]
  congr 1
  field_simp; ring

theorem tendsto_rayTime : Tendsto rayTime (𝓝[<] 1) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (mem_Iio.1 ht)
  have h2 : Tendsto (fun t : ℝ => 1 + t) (𝓝[<] 1) (𝓝 (1 + 1)) := by
    have : Tendsto (fun t : ℝ => 1 + t) (𝓝 1) (𝓝 (1 + 1)) := tendsto_const_nhds.add tendsto_id
    exact this.mono_left nhdsWithin_le_nhds
  exact h2.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp h1)

/-- **The radius of the disc to the attracting point of `k` is in the image of `a`, and `b` read in the disc along it tends to the
attracting point of `k'`.** -/
theorem radius {E : Type*} [TopologicalSpace E] [Nonempty E] {a b : E → ℍ} (ha : IsClosedEmbedding a) (hb : Continuous b)
    (hconv : GeodConvex (range a)) {x₀ : E} (h0 : a x₀ = UpperHalfPlane.I) {k k' : PSL(2, ℝ)}
    (hk : ∀ n : ℕ, k ^ n • a x₀ ∈ range a) (H : ∀ (n : ℕ) x, ∃ x', a x = k ^ n • a x' ∧ b x = k' ^ n • b x')
    {ξ η : Fin 2 → ℝ} (hξ : IsAttractingVec k ξ) (hη : IsAttractingVec k' η) :
    (∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ ∈ range fun x => cay (a x)) ∧
      Tendsto (fun t : ℝ => cay (b (Function.invFun (fun x => cay (a x)) (t • circlePt ξ)))) (𝓝[<] 1) (𝓝 (circlePt η)) := by
  obtain ⟨R, c, μ, hμ, hR, hf⟩ := exists_frame hξ
  have hmem : ∀ s : ℝ, 0 ≤ s → R • imAxisPt s ∈ range a := fun s hs =>
    ray_mem ha.isClosed_range hconv ⟨x₀, h0⟩ hμ (fun n => h0 ▸ hk n) hR hf hs
  choose! e he using hmem
  have hai : Function.Injective fun x => cay (a x) := fun x y h => ha.injective (cay_injective h)
  have hte : ∀ t ∈ Ico (0 : ℝ) 1, cay (a (e (rayTime t))) = t • circlePt ξ := fun t ht => by
    obtain ⟨h1, h2⟩ := cay_rayTime ht
    rw [he _ h1, hR, h2, Complex.real_smul, mul_comm]
  refine ⟨fun t ht => ⟨_, hte t ht⟩, ?_⟩
  refine ((tendsto_along ha hb hμ hf H hη he).comp tendsto_rayTime).congr' ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
  rw [← hte t ht, Function.leftInverse_invFun hai]
  rfl

end HypSeg

/-! ## 2. The change of developing map at an inner point -/

/-- The map of Cayley is an embedding of `ℍ` in `ℂ`. -/
theorem isEmbedding_cay : IsEmbedding fun z : ℍ => cay z := IsEmbedding.subtypeVal.comp toUHPHomeomorph.symm.isEmbedding

theorem map_cay_nhds (z : ℍ) : map (fun z : ℍ => cay z) (𝓝 z) = 𝓝 (cay z) := by
  refine isEmbedding_cay.map_nhds_of_mem _ ?_
  refine mem_of_superset (Metric.isOpen_ball.mem_nhds (normSq_lt_one_iff.1 (normSq_cay_lt z.im_pos))) fun w hw => ?_
  exact ⟨toUHP ⟨w, hw⟩, cay_cayInv (one_sub_ne_zero_of_normSq_lt (normSq_lt_one_iff.2 hw))⟩

/-- `F` has at `z` a derivative of positive determinant. -/
def PosDeriv (F : ℂ → ℂ) (z : ℂ) : Prop := ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt F L z ∧ 0 < L.det

/-- The rule of the chain. -/
theorem PosDeriv.comp {F G : ℂ → ℂ} {z : ℂ} (hG : PosDeriv G (F z)) (hF : PosDeriv F z) : PosDeriv (G ∘ F) z := by
  obtain ⟨M, hM, hM0⟩ := hG
  obtain ⟨L, hL, hL0⟩ := hF
  refine ⟨M.comp L, hM.comp z hL, ?_⟩
  have : (M.comp L).det = M.det * L.det := LinearMap.det_comp _ _
  rw [this]; exact mul_pos hM0 hL0

theorem posDeriv_of_hasDerivAt {F : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt F c z) (hc : c ≠ 0) : PosDeriv F z :=
  ⟨_, h.hasFDerivAt.restrictScalars ℝ, by rw [det_mul_complex]; exact Complex.normSq_pos.2 hc⟩

theorem posDeriv_cay {w : ℂ} (hw : 0 < w.im) : PosDeriv cay w := by
  have h := add_I_ne_zero hw
  refine posDeriv_of_hasDerivAt (((hasDerivAt_id w).sub_const Complex.I).div ((hasDerivAt_id w).add_const Complex.I) h) ?_
  refine div_ne_zero ?_ (pow_ne_zero _ h)
  simp only [id, one_mul, mul_one]
  rw [show w + Complex.I - (w - Complex.I) = 2 * Complex.I by ring]
  simp

theorem posDeriv_cayInv : PosDeriv cayInv 0 := by
  have h : (1 : ℂ) - 0 ≠ 0 := by simp
  refine posDeriv_of_hasDerivAt ((((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul Complex.I).div
    ((hasDerivAt_id (0 : ℂ)).const_sub 1) h) ?_
  simp only [id]
  norm_num

/-- An element of `PSL(2, ℝ)` is on `ℍ` a map of `ℂ` with positive Jacobian. -/
theorem exists_posDeriv_psl (g : PSL(2, ℝ)) (z : ℍ) : ∃ F : ℂ → ℂ, PosDeriv F z ∧ ∀ w : ℍ, F w = (g • w : ℍ) := by
  obtain ⟨g, rfl⟩ := pslMk_surjective g
  obtain ⟨h1, h2⟩ := sl_smooth g z
  exact ⟨_, ⟨_, (h1.differentiableAt (by simp)).hasFDerivAt, h2⟩, fun w => (coe_sl_smul g w).symm⟩

namespace GeodesicBoundaryStructure

universe u
variable {S : Type u} [TopologicalSpace S] {A B : GeodesicBoundaryStructure S} {s₀ : S} {a b : UniversalCover S s₀ → ℍ}

open HypSeg

/-- A developing map followed by an isometry. -/
theorem IsDevelopingMap.smul (ha : A.IsDevelopingMap s₀ a) (g : PSL(2, ℝ)) : A.IsDevelopingMap s₀ fun x => g • a x := by
  intro e he x hx
  obtain ⟨k, hk⟩ := ha e he x hx
  exact ⟨g * k, hk.mono fun y hy => by rw [mul_smul, ← hy]⟩

/-- At an inner point a developing map is a local homeomorphism to `ℍ`. -/
theorem IsDevelopingMap.map_nhds (ha : A.IsDevelopingMap s₀ a) {x : UniversalCover S s₀} (hx : x.pt ∉ A.bdry) :
    map a (𝓝 x) = 𝓝 (a x) := by
  haveI := A.locPathConnectedSpace
  have hx' := A.mem_chart x.pt
  obtain ⟨g, hg⟩ := ha _ (A.chart_mem x.pt) x hx'
  have h0 : 0 < (A.chart x.pt x.pt).1.re :=
    lt_of_le_of_ne (A.chart x.pt x.pt).2 fun h => hx ((mem_bdry_iff (A.chart_mem x.pt) hx').2 h.symm)
  have h1 : map (UniversalCover.proj S s₀) (𝓝 x) = 𝓝 x.pt :=
    UniversalCover.isOpenMap_proj.map_nhds_eq UniversalCover.continuous_proj.continuousAt
  have h2 : map Subtype.val (𝓝 (A.chart x.pt x.pt)) = 𝓝 (A.chart x.pt x.pt).1 := by
    refine IsEmbedding.subtypeVal.map_nhds_of_mem _ ?_
    filter_upwards [UpperHalfPlane.continuous_re.continuousAt.eventually (lt_mem_nhds h0)] with z hz
    exact ⟨⟨z, hz.le⟩, rfl⟩
  have h3 : a =ᶠ[𝓝 x] (g • ·) ∘ Subtype.val ∘ A.chart x.pt ∘ UniversalCover.proj S s₀ := hg
  rw [map_congr h3, ← map_map, ← map_map, ← map_map, h1, (A.chart x.pt).map_nhds_eq hx', h2, hg.self_of_nhds]
  exact (Homeomorph.smul g).map_nhds_eq _

/-- **The change of developing map has a positive Jacobian** at a point `x`, from `SameOrientation`. -/
theorem SameOrientation.exists_posDeriv (hAB : A.SameOrientation B) (ha : A.IsDevelopingMap s₀ a) (hb : B.IsDevelopingMap s₀ b)
    (x : UniversalCover S s₀) : ∃ G : ℂ → ℂ, PosDeriv G (a x) ∧ ∀ᶠ y in 𝓝 x, (b y : ℂ) = G (a y) := by
  have hx := A.mem_chart x.pt
  have hx' := B.mem_chart x.pt
  obtain ⟨g, hg⟩ := ha _ (A.chart_mem x.pt) x hx
  obtain ⟨g', hg'⟩ := hb _ (B.chart_mem x.pt) x hx'
  obtain ⟨F, hF, hF0, hFe⟩ := hAB _ (A.chart_mem x.pt) _ (B.chart_mem x.pt) x.pt hx hx'
  obtain ⟨F₁, h1, h1'⟩ := exists_posDeriv_psl g⁻¹ (a x)
  obtain ⟨F₂, h2, h2'⟩ := exists_posDeriv_psl g' (B.chart x.pt x.pt).1
  have e1 : F₁ (a x) = (A.chart x.pt x.pt).1 := by rw [h1', hg.self_of_nhds, inv_smul_smul]
  have hF' : PosDeriv F (F₁ (a x)) := by rw [e1]; exact ⟨_, (hF.differentiableAt (by simp)).hasFDerivAt, hF0⟩
  have e2 : (F ∘ F₁) (a x) = (B.chart x.pt x.pt).1 := by rw [Function.comp, e1, hFe.self_of_nhds]
  refine ⟨F₂ ∘ F ∘ F₁, PosDeriv.comp (by rw [e2]; exact h2) (hF'.comp h1), ?_⟩
  filter_upwards [hg, hg', UniversalCover.continuous_proj.continuousAt.eventually hFe] with y k1 k2 k3
  have k3' : ((B.chart x.pt y.pt).1 : ℂ) = F ((A.chart x.pt y.pt).1 : ℂ) := k3
  rw [Function.comp, Function.comp, h1', k1, inv_smul_smul, ← k3', h2', ← k2]

variable (A) in
/-- There is a point off the boundary. -/
theorem exists_notMem_bdry (s : S) : ∃ x, x ∉ A.bdry := by
  set e := A.chart s
  have hs := A.mem_chart s
  obtain ⟨ε, hε, h⟩ := (HypHalf.hasBasis (e s)).mem_iff.1 (e.open_target.mem_nhds (e.map_source hs))
  let w : HypHalf := ⟨⟨HypHalf.toC (e s) + (ε / 2 : ℝ), by simpa [HypHalf.toC] using (e s).1.im_pos⟩, by
    change 0 ≤ (HypHalf.toC (e s) + (ε / 2 : ℝ)).re
    rw [Complex.add_re, Complex.ofReal_re, HypHalf.toC_re]
    linarith [(e s).2, hε.1]⟩
  have hw : w ∈ e.target := h (by
    rw [mem_preimage, Metric.mem_ball, dist_eq_norm]
    change ‖HypHalf.toC (e s) + (ε / 2 : ℝ) - HypHalf.toC (e s)‖ < ε
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hε.1])]
    linarith [hε.1])
  refine ⟨e.symm w, fun hb => ?_⟩
  have h1 := (mem_bdry_iff (A.chart_mem s) (e.map_target hw)).1 hb
  change (e (e.symm w)).1.re = 0 at h1
  rw [e.right_inv hw] at h1
  have h2 : w.1.re = (e s).1.re + ε / 2 := by
    change (HypHalf.toC (e s) + (ε / 2 : ℝ)).re = _
    rw [Complex.add_re, Complex.ofReal_re, HypHalf.toC_re]
  linarith [(e s).2, hε.1]

/-! ## 3. The clause `cyclicOrder` -/

variable [CompactSpace S] [T2Space S] {h h' : FundamentalGroup S s₀ →* PSL(2, ℝ)}

/-- **The boundary values of `b ∘ a⁻¹`**, for the developing maps `a`, `b` of two metrics, `a x₀ = i`; no orientation is used. -/
theorem IsDevelopingMap.radius (ha : A.IsDevelopingMap s₀ a) (hb : B.IsDevelopingMap s₀ b)
    (hha : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x)
    (hhb : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), b ((UniversalCover.deckHom γ).1 x) = h' γ • b x)
    {x₀ : UniversalCover S s₀} (h0 : a x₀ = UpperHalfPlane.I) {γ : FundamentalGroup S s₀} {ξ η : Fin 2 → ℝ}
    (hξ : IsAttractingVec (h γ) ξ) (hη : IsAttractingVec (h' γ) η) :
    (∀ t ∈ Ico (0 : ℝ) 1, t • circlePt ξ ∈ range fun x => cay (a x)) ∧
      Tendsto (fun t : ℝ => cay (b (Function.invFun (fun x => cay (a x)) (t • circlePt ξ)))) (𝓝[<] 1) (𝓝 (circlePt η)) := by
  haveI : Nonempty (UniversalCover S s₀) := ⟨x₀⟩
  refine HypSeg.radius ha.isClosedEmbedding hb.continuous ha.geodConvex h0 (fun n => ⟨_, by rw [← map_pow]; exact hha (γ ^ n) x₀⟩)
    (fun n x => ⟨(UniversalCover.deckHom (γ ^ n)⁻¹).1 x, ?_, ?_⟩) hξ hη
  · rw [hha, map_inv, map_pow, smul_inv_smul]
  · rw [hhb, map_inv, map_pow, smul_inv_smul]

/-- The clause at a point `x₀` off the boundary that both developing maps send to `i`. -/
theorem SameOrientation.cyclicDet_iff_of_base (hAB : A.SameOrientation B) (ha : A.IsDevelopingMap s₀ a)
    (hb : B.IsDevelopingMap s₀ b)
    (hha : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x)
    (hhb : ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), b ((UniversalCover.deckHom γ).1 x) = h' γ • b x)
    {x₀ : UniversalCover S s₀} (hx : x₀.pt ∉ A.bdry) (h0 : a x₀ = UpperHalfPlane.I) (h0' : b x₀ = UpperHalfPlane.I)
    {γ : Fin 3 → FundamentalGroup S s₀} {ξ η : Fin 3 → Fin 2 → ℝ} (hξ : ∀ i, IsAttractingVec (h (γ i)) (ξ i))
    (hη : ∀ i, IsAttractingVec (h' (γ i)) (η i)) :
    0 < cyclicDet (ξ 0) (ξ 1) (ξ 2) ↔ 0 < cyclicDet (η 0) (η 1) (η 2) := by
  haveI : Nonempty (UniversalCover S s₀) := ⟨x₀⟩
  set f : UniversalCover S s₀ → ℂ := fun x => cay (a x) with hf
  have hemb : IsEmbedding f := isEmbedding_cay.comp ha.isClosedEmbedding.isEmbedding
  have hinv := Function.leftInverse_invFun hemb.injective
  set φ : ℂ → ℂ := fun z => cay (b (Function.invFun f z)) with hφ
  have hφf : ∀ x, φ (f x) = cay (b x) := fun x => by rw [hφ]; simp only [hinv x]
  have hf0 : f x₀ = 0 := by simp [hf, h0, cay]
  -- the derivative at the centre
  obtain ⟨L, hL, hL0⟩ : PosDeriv φ 0 := by
    obtain ⟨G, hG, hGe⟩ := hAB.exists_posDeriv ha hb x₀
    have e0 : cayInv 0 = a x₀ := by rw [h0]; simp [cayInv]
    have e1 : (G ∘ cayInv) 0 = b x₀ := by rw [Function.comp, e0, hGe.self_of_nhds]
    have h1 : PosDeriv (cay ∘ G ∘ cayInv) 0 :=
      PosDeriv.comp (by rw [e1]; exact posDeriv_cay (b x₀).im_pos) (PosDeriv.comp (by rw [e0]; exact hG) posDeriv_cayInv)
    obtain ⟨L, hL, hL0⟩ := h1
    refine ⟨L, hL.congr_of_eventuallyEq ?_, hL0⟩
    have hm : map f (𝓝 x₀) = 𝓝 0 := by
      have e : f = (fun z : ℍ => cay z) ∘ a := rfl
      rw [e, ← map_map, ha.map_nhds hx, h0, map_cay_nhds]
      simp [cay]
    rw [EventuallyEq, ← hm, eventually_map]
    filter_upwards [hGe] with y hy
    rw [hφf, Function.comp, Function.comp, cayInv_cay (a y).im_pos, hy]
  have hr := fun i => ha.radius hb hha hhb h0 (hξ i) (hη i)
  have hr' := fun i => hb.radius ha hhb hha h0' (hη i) (hξ i)
  have inj : ∀ i j, circlePt (η i) = circlePt (η j) → circlePt (ξ i) = circlePt (ξ j) := fun i j e =>
    tendsto_nhds_unique (hr' i).2 (by rw [e]; exact (hr' j).2)
  refine ThreeArcs.cyclicDet_pos_iff_of_radii (S := range f) hL hL0 ?_ ?_ ?_ (hξ 0).1 (hξ 1).1 (hξ 2).1 (hη 0).1 (hη 1).1 (hη 2).1
    (hr 0).1 (hr 1).1 (hr 2).1 (hr 0).2 (hr 1).2 (hr 2).2 (inj 0 1) (inj 1 2) (inj 0 2)
  · rw [continuousOn_iff_continuous_restrict]
    have : (range f).restrict φ = (fun x => cay (b x)) ∘ hemb.toHomeomorph.symm := by
      ext ⟨_, x, rfl⟩
      rw [restrict_apply, hφf, Function.comp]
      congr 2
      exact congrArg b (hemb.toHomeomorph.symm_apply_apply x).symm
    rw [this]
    exact (isEmbedding_cay.continuous.comp hb.continuous).comp hemb.toHomeomorph.symm.continuous
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    rw [hφf, hφf] at e
    rw [hb.injective (cay_injective e)]
  · rintro _ ⟨x, rfl⟩
    rw [hφf]
    have := normSq_cay_lt (b x).im_pos
    rwa [normSq_lt_one_iff, mem_ball_zero_iff] at this

/-- **Two metrics on one compact oriented surface give the attracting points one cyclic order.** It is the clause `cyclicOrder` of
`GX.HyperbolicHolonomyInput`: `h`, `h'` are holonomies of `A`, `B`, and `ξᵢ`, `ηᵢ` span the attracting points of `h(γᵢ)`, `h'(γᵢ)`. -/
theorem SameOrientation.cyclicOrder [ConnectedSpace S] (hAB : A.SameOrientation B) (H : A.IsHolonomy s₀ h) (H' : B.IsHolonomy s₀ h')
    {γ₁ γ₂ γ₃ : FundamentalGroup S s₀} {ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ} (h1 : IsAttractingVec (h γ₁) ξ₁)
    (h2 : IsAttractingVec (h γ₂) ξ₂) (h3 : IsAttractingVec (h γ₃) ξ₃) (k1 : IsAttractingVec (h' γ₁) η₁)
    (k2 : IsAttractingVec (h' γ₂) η₂) (k3 : IsAttractingVec (h' γ₃) η₃) :
    0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃ := by
  haveI := A.locPathConnectedSpace
  haveI : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨a, ha, hha⟩ := H
  obtain ⟨b, hb, hhb⟩ := H'
  obtain ⟨s, hs⟩ := A.exists_notMem_bdry s₀
  obtain ⟨x₀, rfl⟩ := UniversalCover.proj_surjective (Y := S) (y₀ := s₀) s
  obtain ⟨P, hP⟩ := MulAction.exists_smul_eq SL(2, ℝ) (a x₀) UpperHalfPlane.I
  obtain ⟨Q, hQ⟩ := MulAction.exists_smul_eq SL(2, ℝ) (b x₀) UpperHalfPlane.I
  have eq : ∀ {a : UniversalCover S s₀ → ℍ} {h : FundamentalGroup S s₀ →* PSL(2, ℝ)} (g : PSL(2, ℝ)),
      (∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀), a ((UniversalCover.deckHom γ).1 x) = h γ • a x) →
      ∀ (γ : FundamentalGroup S s₀) (x : UniversalCover S s₀),
        g • a ((UniversalCover.deckHom γ).1 x) = ((MulAut.conj g).toMonoidHom.comp h) γ • g • a x := fun g hh γ x => by
    change _ = (g * _ * g⁻¹) • g • _
    rw [hh, mul_smul, inv_smul_smul, mul_smul]
  have key := hAB.cyclicDet_iff_of_base (ha.smul (pslMk P)) (hb.smul (pslMk Q)) (eq _ hha) (eq _ hhb) hs hP hQ
    (γ := ![γ₁, γ₂, γ₃]) (ξ := ![slVec P ξ₁, slVec P ξ₂, slVec P ξ₃]) (η := ![slVec Q η₁, slVec Q η₂, slVec Q η₃])
    (by intro i; fin_cases i <;> [exact h1.conj P; exact h2.conj P; exact h3.conj P])
    (by intro i; fin_cases i <;> [exact k1.conj Q; exact k2.conj Q; exact k3.conj Q])
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Matrix.cons_val, cyclicDet_slVec] using key

end GeodesicBoundaryStructure

/-! ## 4. `bbsprop:pp` without the cited input -/

universe u

/-- **What `bbsprop:pp` uses of the textbooks on the holonomies of a compact hyperbolic surface with geodesic boundary is proved**:
the six clauses, for all surfaces, metrics, base points and holonomies. -/
theorem hyperbolicHolonomyInput : HyperbolicHolonomyInput.{u} :=
  hyperbolicHolonomyInput_of_cyclicOrder fun _ _ _ _ _ _ _ hAB _ _ _ H H' _ _ _ _ _ _ _ _ _ h1 h2 h3 k1 k2 k3 =>
    hAB.cyclicOrder H H' h1 h2 h3 k1 k2 k3

namespace SurfacePair

open GeodesicBoundaryStructure

variable {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] (P : SurfacePair S)

/-- **The proposition of l.3243–3250 for the surface of l.3182–3187, with no cited input.** `S` is a compact connected Hausdorff
surface with a boundary, `μ_l`, `μ_r` two hyperbolic metrics with geodesic boundary and equal boundary lengths, for one orientation
of `S`, `h_l`, `h_r` their holonomies. There are loops that represent the boundary components, and `M = Ω/π₁(S)`, `M̂` as in
`GX.HolonomyPair.SingularSpacetime`: a Hausdorff singular AdS spacetime, with regular part `M`, the singular lines of which are one
future and one past BTZ-type line for each boundary component of `S`; there is at least one. -/
theorem exists_spacetime {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧
      (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime :=
  P.exists_singularSpacetime hyperbolicHolonomyInput Hl Hr

/-- The same for loops given in advance: `c C` is any loop that represents the boundary component `C` (l.3252–3253). -/
theorem exists_spacetime_of_loops {s₀ : S} {hl hr : FundamentalGroup S s₀ →* PSL(2, ℝ)} (Hl : P.left.IsHolonomy s₀ hl)
    (Hr : P.right.IsHolonomy s₀ hr) (c : P.left.BoundaryComponent → FundamentalGroup S s₀) (hc : ∀ C, IsBoundaryLoop s₀ C.1 (c C)) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, D.hl = hl ∧ D.hr = hr ∧ D.c = c ∧
      Nonempty D.SingularSpacetime :=
  ⟨P.holonomyPair hyperbolicHolonomyInput Hl Hr c hc, rfl, rfl, rfl, HolonomyPair.nonempty_singularSpacetime _⟩

/-- The same, with the existence of the holonomies, at any base point. -/
theorem exists_holonomy_spacetime (s₀ : S) :
    ∃ D : HolonomyPair (FundamentalGroup S s₀) P.left.BoundaryComponent, P.left.IsHolonomy s₀ D.hl ∧
      P.right.IsHolonomy s₀ D.hr ∧ (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧ Nonempty P.left.BoundaryComponent ∧
      Nonempty D.SingularSpacetime :=
  P.exists_holonomy_singularSpacetime hyperbolicHolonomyInput s₀

end SurfacePair

namespace PantsSurface

open GeodesicBoundaryStructure

/-- **The theorem on the pair of pants**, `μ_l = μ_r`: `h_l`, `h_r` are holonomies, all the boundary components have a loop, and `M̂`
exists. No hypothesis is left. -/
theorem exists_spacetime_pants (s₀ : pants) :
    ∃ D : HolonomyPair (FundamentalGroup pants s₀) pantsSurfacePair.left.BoundaryComponent,
      pantsStructure.IsHolonomy s₀ D.hl ∧ pantsStructure.IsHolonomy s₀ D.hr ∧ (∀ C, IsBoundaryLoop s₀ C.1 (D.c C)) ∧
      Nonempty pantsSurfacePair.left.BoundaryComponent ∧ Nonempty D.SingularSpacetime :=
  pantsSurfacePair.exists_holonomy_spacetime s₀

/-- **An instance of the clause `cyclicOrder` with all its hypotheses, both sides true**: on the pair of pants, for any two holonomies
`h`, `h'`, there are three elements with attracting points in the direct order for both. -/
theorem exists_cyclicOrder_pants {s₀ : pants} {h h' : FundamentalGroup pants s₀ →* PSL(2, ℝ)} (H : pantsStructure.IsHolonomy s₀ h)
    (H' : pantsStructure.IsHolonomy s₀ h') : ∃ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃, IsAttractingVec (h γ₁) ξ₁ ∧ IsAttractingVec (h γ₂) ξ₂ ∧
      IsAttractingVec (h γ₃) ξ₃ ∧ IsAttractingVec (h' γ₁) η₁ ∧ IsAttractingVec (h' γ₂) η₂ ∧ IsAttractingVec (h' γ₃) η₃ ∧
      0 < cyclicDet ξ₁ ξ₂ ξ₃ ∧ 0 < cyclicDet η₁ η₂ η₃ := by
  obtain ⟨γ₁, γ₂, γ₃, ξ₁, ξ₂, ξ₃, h1, h2, h3, hd⟩ := H.exists_three
  have ex : ∀ {γ ξ}, IsAttractingVec (h γ) ξ → ∃ η, IsAttractingVec (h' γ) η := fun {γ ξ} hξ =>
    exists_isAttracting (H'.isHyperbolic fun e => by
      obtain ⟨h0, A, l, hA, hl, he⟩ := hξ
      rw [e, map_one] at hA
      have h4 := trSq_eq_of_eigen h0 (by linarith) he
      have h5 := PSL2.trSq_one
      rw [← hA] at h5
      change Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = 4 at h5
      rw [h4] at h5
      have h6 : l * l⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
      have h7 : (l - l⁻¹) ^ 2 = 0 := by linear_combination h5 - 4 * h6
      have h8 := pow_eq_zero_iff (two_ne_zero) |>.1 h7
      have h9 : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
      linarith)
  obtain ⟨η₁, k1⟩ := ex h1
  obtain ⟨η₂, k2⟩ := ex h2
  obtain ⟨η₃, k3⟩ := ex h3
  have hs := pantsStructure.sameOrientation_refl
  rcases lt_or_gt_of_ne hd with hd | hd
  · have hd' : 0 < cyclicDet ξ₂ ξ₁ ξ₃ := by rw [cyclicDet_swap]; linarith
    exact ⟨_, _, _, _, _, _, _, _, _, h2, h1, h3, k2, k1, k3, hd', (hs.cyclicOrder H H' h2 h1 h3 k2 k1 k3).1 hd'⟩
  · exact ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, k1, k2, k3, hd, (hs.cyclicOrder H H' h1 h2 h3 k1 k2 k3).1 hd⟩

end PantsSurface

end GX
