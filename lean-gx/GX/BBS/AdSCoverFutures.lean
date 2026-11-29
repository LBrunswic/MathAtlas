import GX.BBS.AdSConjugate
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

/-!
# The futures of `ũAdS₃` through the conformal hemisphere: `I⁺(z) = {w | d(Y_z, Y_w) < θ_w − θ_z}`, `J⁺(z) = {≤}`, the future of `p̃₀` and the domain `E(p̃₀)`, whose printed descriptions (l.473–478) miss the lifted planes `θ = ±π/2`

Target `T-bbs-ads-cover-futures` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214;
route `papers/bbs/NOTES-3+1.md` N17 § 3). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.472–478 (background prose, no ledger label). No label is marked. 0 `sorry`, standard axioms
only; imports the strict `GX.BBS.AdSConjugate` (with `GX.BBS.AdSCoverCausality`) and mathlib's
`Geometry.Euclidean.Angle.Unoriented.TriangleInequality` (the triangle inequality for angles and
its equality case).

> Finally, the future in ${\mathcal A}_0$ of $p$ is the interior of a convex cone based at $p$
> (more precisely, the interior of the convex hull in $\R P^3$ of the union of $p$ with the
> space-like 2-plane between ${\mathcal A}_0$ and ${\mathcal A}_1$). The future of $p$ in
> $\uAdS_3$ is the union of this cone with all the ${\mathcal A}_n$ with $n>0$. (l.472–474)
>
> In particular, one can give the following description of the domain $E(p)$, intersection
> between the future of $p^-$ and the past of $p^+$: its the union of ${\mathcal A}_0$, the past
> of $p^+$ in ${\mathcal A}_1$ and the future of $p^-$ in ${\mathcal A}_{-1}$. (l.476–478)

## Main declarations

* **The hemisphere** (every `d`). `GX.adsHemi z = Y(θ, y) = (1, y)/√(1 + |y|²)`, a unit vector
  (`GX.norm_adsHemi`) of the open hemisphere (`GX.adsHemi_fst_pos`) of `ℝ × ℝᵈ` with the `L²`
  product; `GX.adsSphDist z w = d(Y_z, Y_w)`, the angle, with `cos d = (1 + ⟨y, y'⟩)/(r r')`
  (`GX.cos_adsSphDist`), the triangle inequality (`GX.adsSphDist_triangle`), continuity.
* **The identity** (every `d`). **`GX.kPolar_adsCover`**: `⟨π z, π w⟩ = 1 + r r' (cos Δθ − cos d)`;
  so `⟨π z, π w⟩ ≤ 1 ↔ cos Δθ ≤ ⟨Y_z, Y_w⟩` (`GX.kPolar_adsCover_le_one_iff`, strict:
  `GX.kPolar_adsCover_lt_one_iff`). Near the diagonal (`−1 < ⟨π z, π w⟩`, `0 ≤ Δθ < π`):
  **`GX.kle_adsCover_iff`** `KLe ↔ d ≤ Δθ`, **`GX.klt_adsCover_iff`** `KLt ↔ d < Δθ`. The polar
  clause is not implied by the window: **`GX.adsCover_kle_needs_polar`** (`y = e₀`, `Δθ = π/2`,
  `d = 0`, `⟨π z, π w⟩ = −1`).
* **Monotonicity** (every `d`). **`GX.monotoneOn_angle_sub_adsSphDist`**: along a future causal
  curve `θ − d(Y_{z₀}, Y)` is non-decreasing, every `z₀`; strictly from end to end along a
  time-like one (`GX.angle_sub_adsSphDist_lt`); hence `d(Y_{γ 0}, Y_{γ 1}) ≤ Δθ` (`<`).
  Chains: `GX.angle_sub_adsSphDist_le_of_le`, `GX.angle_sub_adsSphDist_lt_of_lt`, so
  **`J⁺_U(z) ⊆ {d ≤ Δθ}`**, **`I⁺_U(z) ⊆ {d < Δθ}`** on every open `U`
  (`GX.jplus_adsCover_subset`, `GX.iplus_adsCover_subset`).
* **The converse** (every `d`). `GX.adsFutCurve z w`: the segment `y + u(y' − y)` (the minor
  great arc, in the gnomonic chart) with `θ(u) = θ_z + d(Y_z, Y(u)) + u(Δθ − d(Y_z, Y_w))`; the
  distances add along it (`GX.adsSphDist_adsFutCurve_add`), so it is a future causal curve when
  `d ≤ Δθ` (`GX.isCausalCurve_adsFutCurve`), time-like when `d < Δθ`
  (`GX.isCausalCurve_adsFutCurve_klt`), inside the slab `θ_z ≤ θ ≤ θ_w`.
* **The futures** (`d = 2`). **`GX.adsCoverCausality_lt_iff_adsSphDist`**,
  **`GX.adsCoverCausality_le_iff_adsSphDist`**: `z ≪_U w ↔ d < Δθ`, `z ≤_U w ↔ d ≤ Δθ`, for every
  open `U` containing the slab; **`GX.iplus_adsCover`** `I⁺(z) = {d(Y_z, ·) < Δθ}`,
  **`GX.jplus_adsCover`** `J⁺(z) = {d(Y_z, ·) ≤ Δθ}`.
* **At `p̃₀`.** `d(Y₀, ·) < π/2` (`GX.adsSphDist_adsCentre_lt`). **`GX.adsChart_subset_iplus_adsCentre`**:
  every point of `𝒜_m` is in `I⁺` of the centre of `𝒜_n`, `n < m`. **`GX.iplus_adsCentre_zero`**:
  `I⁺(p̃₀) = {w ∈ 𝒜₀ | d(Y₀, Y_w) < θ_w} ∪ {θ ≥ π/2}`. The cone:
  `GX.adsCoverCausality_lt_adsCentre_zero_iff_of_mem` (in `𝒜₀`, `p̃₀ ≪ w ↔ |y| < t` for
  `π w = (x₀, t, y)`), `GX.iplus_adsChartOpens_zero` (the same for `I⁺_{𝒜₀}`, equal to
  `I⁺(p̃₀) ∩ 𝒜₀`: `GX.iplus_adsChartOpens_zero_eq_inter`), `GX.cone_iff_hull` (`|y| < t`, `x₀ > 0`,
  iff `q = a p₀ + b P`, `a, b > 0`, `P` on the plane `{x₀ = 0, t > 0}` of `X₋₁`).
* **`E(p̃₀)`.** `GX.adsDomainE = I⁺(p̃₀⁻) ∩ I⁻(p̃₀⁺)`; **`GX.mem_adsDomainE_iff`**:
  `E(p̃₀) = {|θ| < π − d(Y₀, Y)}`; **`GX.adsDomainE_eq`** (corrected form of l.478).
* **Finding** (l.473–474, l.478). **`GX.not_iplus_adsCentre_zero_eq_printed`**,
  `GX.not_jplus_adsCentre_zero_eq_printed`: for every `C ⊆ 𝒜₀`, `I⁺(p̃₀)` and `J⁺(p̃₀)` differ
  from `C ∪ ⋃_{n>0} 𝒜_n`; **`GX.not_adsDomainE_eq_printed`**: for every `A ⊆ 𝒜₁`, `B ⊆ 𝒜₋₁`,
  `E(p̃₀) ≠ 𝒜₀ ∪ A ∪ B`. Both are omissions of the planes over `p^⊥`: the printed statements
  would hold with the `𝒜_n` taken with their closures, a reading the paper excludes (l.488–491
  lists the plane separately); the restatement is « add the plane(s) ». The witness: the lifted plane `θ = π/2` lies in `I⁺(p̃₀)` and in no `𝒜_n`
  (`GX.mem_iplus_adsCentre_zero_of_angle_eq`).
* **Instance** (`GX.adsCoverFutures_instance`): `p̃₀ ≪ p̃₀⁺` recovered from the identity, and
  `(π/2, 0) ∈ I⁺(p̃₀) ∩ E(p̃₀)`, in no `𝒜_n`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `ũAdS₃`, its causality | ✓ `AdSCover 2`, `adsCoverCausality` (AdSCoverCausality, DEC-213) |
| `p` | ⚠ normalised: `p̃₀ = adsCentre 0`; `p^± = adsConjPlus`, `adsConjMinus` (AdSCover). The general `z` is covered by `iplus_adsCover`, `jplus_adsCover` |
| « the future » | ⚠ reading: `I⁺` (chronological; « interior of a cone »); `J⁺` given too (`jplus_adsCover`), and the finding holds for both |
| « the future in `𝒜₀` of `p` » | ✓ both readings: `I⁺_{𝒜₀}(p̃₀)` and `I⁺(p̃₀) ∩ 𝒜₀`, equal (`iplus_adsChartOpens_zero_eq_inter`) |
| « the interior of a convex cone based at `p` … the convex hull in `ℝP³` of `p` and the space-like plane » | ⚠ reading: on the cone over the quadric, `{x₀ > 0, |y| < t}` = positive combinations `a p₀ + b P`, `P` on the plane `{x₀ = 0, t > 0}` (`cone_iff_hull`); `ℝP³` itself is not formalized |
| « the union of this cone with all the `𝒜_n`, `n > 0` » (l.473–474) | ✗ false as printed, an omission: the lifted plane `θ = π/2` over `p^⊥` is missing (true only with the `𝒜_n` closed, which l.488–491 excludes; restatement « add the plane ») (`not_iplus_adsCentre_zero_eq_printed`); corrected form `iplus_adsCentre_zero` |
| `E(p)` « intersection between the future of `p⁻` and the past of `p⁺` » (l.476–477) | ⚠ reading: `I⁺(p̃₀⁻) ∩ I⁻(p̃₀⁺)` (`adsDomainE`), at `U = ⊤` |
| « the past of `p⁺` in `𝒜₁` », « the future of `p⁻` in `𝒜₋₁` » (l.478) | ⚠ reading: `I⁻(p̃₀⁺) ∩ 𝒜₁`, `I⁺(p̃₀⁻) ∩ 𝒜₋₁` in `adsDomainE_eq`; the relative reading `I^∓_{𝒜_{±1}}` is not computed here (the two readings are proved equal for `𝒜₀` only, `iplus_adsChartOpens_zero_eq_inter`); the refutation covers every reading (`A ⊆ 𝒜₁`, `B ⊆ 𝒜₋₁`) |
| `E(p)` « the union of `𝒜₀`, the past of `p⁺` in `𝒜₁`, the future of `p⁻` in `𝒜₋₁` » (l.478) | ✗ false as printed, an omission: the planes `θ = ±π/2` over `p^⊥` are missing (`not_adsDomainE_eq_printed`; true only with the `𝒜_n` closed, which l.488–491 excludes); restatement « add the planes », `adsDomainE_eq` |
| the identity « near the diagonal » (N17 § 3) | ✓ with the polar clause as hypothesis, and it is needed (`adsCover_kle_needs_polar`) |

## SCOPE (disclosed)

* **(a) `d`.** The hemisphere, the identity, the monotonicity and the curve are at every `d`; the
  Causality statements at `d = 2` (`adsCoverCausality`).
* **(b) Relative futures.** The converse is proved inside every open `U` containing the closed
  slab `θ_z ≤ θ ≤ θ_w`; for an arbitrary open `U` only the inclusions `J⁺_U ⊆ {≤}`, `I⁺_U ⊆ {<}`.
* **(c) `p` arbitrary.** The description at `p̃₀` is not transported to an arbitrary centre by a
  lifted isometry (AdSConjugate SCOPE (d)); the general `I⁺(z)`, `J⁺(z)` are proved directly.
* **(d) Not here.** The futures of a lifted space-like geodesic `c̃` (l.488–491;
  T-bbs-ads-btz-lines) and the domain of T-bbs-ads-btz-domain.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace GX

open AdSCover

variable {d : ℕ}

/-! ## 1. The conformal hemisphere -/

/-- The vector `(1, y)` of `ℝ × ℝᵈ` (with the `L²` inner product). -/
def adsConfVec (z : AdSCover d) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (1, z.space)

/-- `Y(θ, y) = (1, y)/√(1 + |y|²)`. -/
def adsHemi (z : AdSCover d) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  (adsRad z.space)⁻¹ • adsConfVec z

/-- The spherical distance `d(Y_z, Y_w)`. -/
def adsSphDist (z w : AdSCover d) : ℝ := angle (adsHemi z) (adsHemi w)

theorem norm_adsConfVec (z : AdSCover d) : ‖adsConfVec z‖ = adsRad z.space := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [adsConfVec, adsRad]

theorem adsConfVec_ne_zero (z : AdSCover d) : adsConfVec z ≠ 0 := by
  intro h
  have := norm_adsConfVec z
  rw [h, norm_zero] at this
  exact (adsRad_pos z.space).ne this

theorem inner_adsConfVec (z w : AdSCover d) :
    ⟪adsConfVec z, adsConfVec w⟫ = 1 + ⟪z.space, w.space⟫ := by
  simp [adsConfVec]

theorem adsSphDist_eq_angle (z w : AdSCover d) :
    adsSphDist z w = angle (adsConfVec z) (adsConfVec w) := by
  unfold adsSphDist adsHemi
  rw [angle_smul_left_of_pos _ _ (inv_pos.2 (adsRad_pos _)),
    angle_smul_right_of_pos _ _ (inv_pos.2 (adsRad_pos _))]

theorem cos_adsSphDist (z w : AdSCover d) :
    Real.cos (adsSphDist z w) = (1 + ⟪z.space, w.space⟫) / (adsRad z.space * adsRad w.space) := by
  rw [adsSphDist_eq_angle, cos_angle, inner_adsConfVec, norm_adsConfVec, norm_adsConfVec]

/-- `Y_z` is a unit vector. -/
theorem norm_adsHemi (z : AdSCover d) : ‖adsHemi z‖ = 1 := by
  rw [adsHemi, norm_smul, norm_adsConfVec, Real.norm_eq_abs, abs_inv,
    abs_of_pos (adsRad_pos _), inv_mul_cancel₀ (adsRad_pos _).ne']

/-- `Y_z` lies in the **open hemisphere** `{Y₀ > 0}`. -/
theorem adsHemi_fst_pos (z : AdSCover d) : 0 < (WithLp.ofLp (adsHemi z)).1 := by
  simp [adsHemi, adsConfVec, adsRad_pos]

/-- `⟨Y_z, Y_w⟩ = (1 + ⟨y, y'⟩)/(r r')`, the cosine of `d(Y_z, Y_w)`. -/
theorem inner_adsHemi (z w : AdSCover d) :
    ⟪adsHemi z, adsHemi w⟫ = (1 + ⟪z.space, w.space⟫) / (adsRad z.space * adsRad w.space) := by
  rw [adsHemi, adsHemi, inner_smul_left, inner_smul_right, inner_adsConfVec]
  simp only [conj_trivial]
  field_simp

theorem cos_adsSphDist_eq_inner (z w : AdSCover d) :
    Real.cos (adsSphDist z w) = ⟪adsHemi z, adsHemi w⟫ := by
  rw [cos_adsSphDist, inner_adsHemi]

theorem kPolar_adsCover (z w : AdSCover d) :
    kPolar (-1) (adsCover z : KAmb d) (adsCover w : KAmb d) =
      1 + adsRad z.space * adsRad w.space *
        (Real.cos (w.angle - z.angle) - Real.cos (adsSphDist z w)) := by
  have hr := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
  rw [cos_adsSphDist, mul_sub, mul_div_cancel₀ _ hr.ne']
  simp only [kPolar, coe_adsCover, adsCoverMap, Causal.Flat.minkB, Real.cos_sub]
  ring

theorem adsSphDist_nonneg (z w : AdSCover d) : 0 ≤ adsSphDist z w := angle_nonneg _ _

theorem adsSphDist_le_pi (z w : AdSCover d) : adsSphDist z w ≤ π := angle_le_pi _ _

theorem adsSphDist_comm (z w : AdSCover d) : adsSphDist z w = adsSphDist w z := angle_comm _ _

theorem adsSphDist_self (z : AdSCover d) : adsSphDist z z = 0 := by
  rw [adsSphDist_eq_angle]; exact angle_self (adsConfVec_ne_zero z)

/-- **The triangle inequality on the hemisphere.** -/
theorem adsSphDist_triangle (x y z : AdSCover d) :
    adsSphDist x z ≤ adsSphDist x y + adsSphDist y z := angle_le_angle_add_angle _ _ _

theorem continuous_adsConfVec : Continuous (adsConfVec (d := d)) :=
  (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk continuous_space)

theorem continuous_adsSphDist :
    Continuous fun p : AdSCover d × AdSCover d => adsSphDist p.1 p.2 := by
  have hf : Continuous fun q : AdSCover d × AdSCover d => (adsConfVec q.1, adsConfVec q.2) :=
    (continuous_adsConfVec.comp continuous_fst).prodMk (continuous_adsConfVec.comp continuous_snd)
  have hg : ∀ q : AdSCover d × AdSCover d, ContinuousAt
      (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) =>
        angle y.1 y.2) (adsConfVec q.1, adsConfVec q.2) := fun q =>
    continuousAt_angle (adsConfVec_ne_zero _) (adsConfVec_ne_zero _)
  have e : (fun p : AdSCover d × AdSCover d => adsSphDist p.1 p.2) =
      (fun y : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) × WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) =>
        angle y.1 y.2) ∘ (fun q : AdSCover d × AdSCover d => (adsConfVec q.1, adsConfVec q.2)) := by
    funext q; exact adsSphDist_eq_angle q.1 q.2
  rw [e]
  exact continuous_iff_continuousAt.2 fun q =>
    ContinuousAt.comp (x := q) (f := fun q : AdSCover d × AdSCover d => (adsConfVec q.1, adsConfVec q.2))
      (hg q) hf.continuousAt

theorem continuous_adsSphDist_right (z : AdSCover d) : Continuous (adsSphDist z) := by
  have h : Continuous fun w : AdSCover d => ((z, w) : AdSCover d × AdSCover d) :=
    continuous_const.prodMk continuous_id
  exact Continuous.congr (continuous_adsSphDist.comp h) (fun w => rfl)

/-! ## 2. The identity on the quadric -/

/-- `cos` decides the order on `[0, π]`. -/
theorem cos_le_cos_iff_of_mem {a b : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π) (hb0 : 0 ≤ b) (hbπ : b ≤ π) :
    Real.cos a ≤ Real.cos b ↔ b ≤ a :=
  Real.strictAntiOn_cos.le_iff_ge ⟨ha0, haπ⟩ ⟨hb0, hbπ⟩

theorem cos_lt_cos_iff_of_mem {a b : ℝ} (ha0 : 0 ≤ a) (haπ : a ≤ π) (hb0 : 0 ≤ b) (hbπ : b ≤ π) :
    Real.cos a < Real.cos b ↔ b < a :=
  Real.strictAntiOn_cos.lt_iff_gt ⟨ha0, haπ⟩ ⟨hb0, hbπ⟩

/-- **The identity**: `⟨π z, π w⟩ ≤ 1` iff `cos(θ_w − θ_z) ≤ ⟨Y_z, Y_w⟩` (strict likewise). -/
theorem kPolar_adsCover_le_one_iff (z w : AdSCover d) :
    kPolar (-1) (adsCover z : KAmb d) (adsCover w : KAmb d) ≤ 1 ↔
      Real.cos (w.angle - z.angle) ≤ ⟪adsHemi z, adsHemi w⟫ := by
  have hr := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
  rw [kPolar_adsCover, ← cos_adsSphDist_eq_inner]
  constructor
  · intro h; by_contra hn; rw [not_le] at hn; nlinarith
  · intro h; nlinarith

theorem kPolar_adsCover_lt_one_iff (z w : AdSCover d) :
    kPolar (-1) (adsCover z : KAmb d) (adsCover w : KAmb d) < 1 ↔
      Real.cos (w.angle - z.angle) < ⟪adsHemi z, adsHemi w⟫ := by
  have hr := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
  rw [kPolar_adsCover, ← cos_adsSphDist_eq_inner]
  constructor
  · intro h; by_contra hn; rw [not_lt] at hn; nlinarith
  · intro h; nlinarith

/-- **The causal relation near the diagonal, through the hemisphere**: for `−1 < ⟨π z, π w⟩` and
`0 ≤ θ_w − θ_z < π`, `KLe (−1) (π z) (π w)` iff `d(Y_z, Y_w) ≤ θ_w − θ_z`. -/
theorem kle_adsCover_iff {z w : AdSCover d}
    (hP : -1 < kPolar (-1) (adsCover z : KAmb d) (adsCover w : KAmb d))
    (h0 : 0 ≤ w.angle - z.angle) (hπ : w.angle - z.angle < π) :
    KLe (-1) (adsCover z : KAmb d) (adsCover w : KAmb d) ↔ adsSphDist z w ≤ w.angle - z.angle := by
  have hr := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
  have hsin : 0 ≤ Real.sin (w.angle - z.angle) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ.le
  have hc := cos_le_cos_iff_of_mem h0 hπ.le (adsSphDist_nonneg z w) (adsSphDist_le_pi z w)
  rw [kle_neg_one_iff (adsCover _).2 (adsCover _).2, adsTime_adsCover, kPolar_adsCover]
  rw [kPolar_adsCover] at hP
  constructor
  · rintro ⟨-, h1, -⟩
    refine hc.1 ?_
    by_contra hn
    rw [not_le] at hn
    nlinarith
  · intro h
    refine ⟨hP, ?_, mul_nonneg hr.le hsin⟩
    nlinarith [hc.2 h]

/-- **The chronological relation near the diagonal**: `KLt (−1) (π z) (π w)` iff
`d(Y_z, Y_w) < θ_w − θ_z`, under the same window. -/
theorem klt_adsCover_iff {z w : AdSCover d}
    (hP : -1 < kPolar (-1) (adsCover z : KAmb d) (adsCover w : KAmb d))
    (h0 : 0 ≤ w.angle - z.angle) (hπ : w.angle - z.angle < π) :
    KLt (-1) (adsCover z : KAmb d) (adsCover w : KAmb d) ↔ adsSphDist z w < w.angle - z.angle := by
  have hr := mul_pos (adsRad_pos z.space) (adsRad_pos w.space)
  have hc := cos_lt_cos_iff_of_mem h0 hπ.le (adsSphDist_nonneg z w) (adsSphDist_le_pi z w)
  rw [klt_neg_one_iff (adsCover _).2 (adsCover _).2, adsTime_adsCover, kPolar_adsCover]
  rw [kPolar_adsCover] at hP
  constructor
  · rintro ⟨-, h1, -⟩
    refine hc.1 ?_
    by_contra hn
    rw [not_lt] at hn
    nlinarith
  · intro h
    have hΔ : 0 < w.angle - z.angle := lt_of_le_of_lt (adsSphDist_nonneg z w) h
    refine ⟨hP, ?_, mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hΔ hπ)⟩
    nlinarith [hc.2 h]

/-- **The clause `−1 < ⟨π z, π w⟩` is not implied by the window**: `y = e₀`, `z = (0, y)`,
`w = (π/2, y)` have `d(Y_z, Y_w) = 0 ≤ θ_w − θ_z = π/2 < π`, but `⟨π z, π w⟩ = −1`, so
`¬ KLe (−1) (π z) (π w)`: the identity is a statement near the diagonal. -/
theorem adsCover_kle_needs_polar :
    ∃ z w : AdSCover 2, adsSphDist z w = 0 ∧ 0 ≤ w.angle - z.angle ∧ w.angle - z.angle < π ∧
      ¬ KLe (-1) (adsCover z : KAmb 2) (adsCover w : KAmb 2) := by
  set y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  refine ⟨mk 0 y, mk (π / 2) y, ?_, ?_, ?_, ?_⟩
  · rw [adsSphDist_eq_angle]; exact angle_self (adsConfVec_ne_zero _)
  · simp only [angle_mk]; linarith [pi_pos]
  · simp only [angle_mk]; linarith [pi_pos]
  · rintro ⟨h, -⟩
    have hD : adsSphDist (mk (d := 2) 0 y) (mk (π / 2) y) = 0 := by
      rw [adsSphDist_eq_angle]; exact angle_self (adsConfVec_ne_zero _)
    rw [kPolar_adsCover, hD] at h
    simp only [angle_mk, space_mk, sub_zero, Real.cos_pi_div_two, Real.cos_zero] at h
    have hy : adsRad y * adsRad y = 2 := by
      rw [← sq, adsRad_sq]; simp [y]; norm_num
    nlinarith

/-! ## 3. Monotonicity of `θ − d(Y_{z₀}, Y)` along causal curves -/

/-- **A continuous function on `[0, 1]`, locally non-decreasing to the right, is
non-decreasing.** -/
theorem monotoneOn_Icc_of_local_right {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (key : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → s' < s + δ →
      f s ≤ f s') :
    MonotoneOn f (Icc 0 1) := by
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha.1 hb.2
  have hcl : IsClosed ({x | f a ≤ f x} ∩ Icc a b) := by
    rw [inter_comm]
    exact (hfc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have := hcl.Icc_subset_of_forall_mem_nhdsWithin (show a ∈ {x | f a ≤ f x} from le_refl (f a))
    (fun x hx => by
      obtain ⟨δ, hδ, hδ'⟩ := key x (hsub ⟨hx.2.1, hx.2.2.le⟩)
      have hlt : x < min (x + δ) b := lt_min (by linarith) hx.2.2
      refine mem_of_superset (Ioo_mem_nhdsGT hlt) fun s' hs' => ?_
      have hs'b : s' < b := lt_of_lt_of_le hs'.2 (min_le_right _ _)
      have hs'δ : s' < x + δ := lt_of_lt_of_le hs'.2 (min_le_left _ _)
      exact le_trans hx.1 (hδ' s' (hsub ⟨by linarith [hx.2.1, hs'.1], hs'b.le⟩) hs'.1 hs'δ))
  exact this ⟨hab, le_rfl⟩

/-- Near a parameter of a causal curve, two later parameters have angles `π`-close. -/
theorem exists_angle_window {γ : ℝ → AdSCover d} (hγ : AdSCover.IsCausalCurve (KLe (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → s' < s + δ →
      KLe (-1) (adsCover (γ s) : KAmb d) (adsCover (γ s') : KAmb d) ∧
        0 ≤ (γ s').angle - (γ s).angle ∧ (γ s').angle - (γ s).angle < π := by
  obtain ⟨hc, hloc⟩ := hγ
  obtain ⟨ε, hε, hR⟩ := hloc s hs
  have hfc : ContinuousOn (fun t => (γ t).angle) (Icc 0 1) := continuous_angle.comp_continuousOn hc
  obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.1 hfc s hs π pi_pos
  refine ⟨min ε η, lt_min hε hη, fun s' hs' h1 h2 => ?_⟩
  have hm1 := min_le_left ε η
  have hm2 := min_le_right ε η
  have hsw : s ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs⟩
  have hs'w : s' ∈ parWin s ε := ⟨⟨by linarith, by linarith⟩, hs'⟩
  have hd : dist (γ s').angle (γ s).angle < π := hcont s' hs' (by
    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  rw [Real.dist_eq] at hd
  refine ⟨hR s hsw s' hs'w h1, ?_, (abs_lt.1 hd).2⟩
  exact sub_nonneg.2 (monotoneOn_angle_of_isCausalCurve ⟨hc, hloc⟩ hs hs' h1.le)

/-- **Along a future causal curve, `θ − d(Y_{z₀}, Y)` is non-decreasing**, for every `z₀`. -/
theorem monotoneOn_angle_sub_adsSphDist (z₀ : AdSCover d) {γ : ℝ → AdSCover d}
    (hγ : AdSCover.IsCausalCurve (KLe (-1)) γ) :
    MonotoneOn (fun s => (γ s).angle - adsSphDist z₀ (γ s)) (Icc 0 1) := by
  refine monotoneOn_Icc_of_local_right ?_ fun s hs => ?_
  · exact (continuous_angle.comp_continuousOn hγ.1).sub
      ((continuous_adsSphDist_right z₀).comp_continuousOn hγ.1)
  obtain ⟨δ, hδ, h⟩ := exists_angle_window hγ hs
  refine ⟨δ, hδ, fun s' hs' h1 h2 => ?_⟩
  obtain ⟨hK, h0, hπ⟩ := h s' hs' h1 h2
  have hP := ((kle_neg_one_iff (adsCover _).2 (adsCover _).2).1 hK).1
  have hD := (kle_adsCover_iff hP h0 hπ).1 hK
  have := adsSphDist_triangle z₀ (γ s) (γ s')
  linarith

/-- **Along a future time-like curve, `θ − d(Y_{z₀}, Y)` increases strictly from end to end.** -/
theorem angle_sub_adsSphDist_lt (z₀ : AdSCover d) {γ : ℝ → AdSCover d}
    (hγ : AdSCover.IsCausalCurve (KLt (-1)) γ) :
    (γ 0).angle - adsSphDist z₀ (γ 0) < (γ 1).angle - adsSphDist z₀ (γ 1) := by
  have hle : AdSCover.IsCausalCurve (KLe (-1)) γ := ⟨hγ.1, fun s hs => by
    obtain ⟨ε, hε, h⟩ := hγ.2 s hs
    exact ⟨ε, hε, fun a ha b hb hab => KLt.kle (h a ha b hb hab)⟩⟩
  have hmono := monotoneOn_angle_sub_adsSphDist z₀ hle
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hw⟩ := exists_angle_window hle h0I
  obtain ⟨ε, hε, hR⟩ := hγ.2 0 h0I
  set t := min (min (ε / 2) (δ / 2)) 1 with ht_def
  have ht : 0 < t := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htε : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have htδ : t ≤ δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have h0w : (0 : ℝ) ∈ parWin 0 ε := ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩
  have htw : t ∈ parWin 0 ε := ⟨⟨by linarith, by linarith⟩, ht.le, ht1⟩
  have hK := hR 0 h0w t htw ht
  obtain ⟨-, h0, hπ⟩ := hw t ⟨ht.le, ht1⟩ ht (by linarith)
  have hP := ((klt_neg_one_iff (adsCover _).2 (adsCover _).2).1 hK).1
  have hD := (klt_adsCover_iff hP h0 hπ).1 hK
  have htri := adsSphDist_triangle z₀ (γ 0) (γ t)
  have h1 := hmono ⟨ht.le, ht1⟩ ⟨zero_le_one, le_rfl⟩ ht1
  simp only at h1
  linarith

/-- **A future causal curve has `d(Y_{γ 0}, Y_{γ 1}) ≤ θ(γ 1) − θ(γ 0)`.** -/
theorem adsSphDist_le_of_isCausalCurve {γ : ℝ → AdSCover d}
    (hγ : AdSCover.IsCausalCurve (KLe (-1)) γ) :
    adsSphDist (γ 0) (γ 1) ≤ (γ 1).angle - (γ 0).angle := by
  have := monotoneOn_angle_sub_adsSphDist (γ 0) hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    zero_le_one
  simp only [adsSphDist_self] at this
  linarith

/-- **A future time-like curve has `d(Y_{γ 0}, Y_{γ 1}) < θ(γ 1) − θ(γ 0)`.** -/
theorem adsSphDist_lt_of_isCausalCurve {γ : ℝ → AdSCover d}
    (hγ : AdSCover.IsCausalCurve (KLt (-1)) γ) :
    adsSphDist (γ 0) (γ 1) < (γ 1).angle - (γ 0).angle := by
  have := angle_sub_adsSphDist_lt (γ 0) hγ
  simp only [adsSphDist_self] at this
  linarith

/-! ## 4. Chains: `J⁺_U(z) ⊆ {d(Y_z, ·) ≤ Δθ}`, `I⁺_U(z) ⊆ {d(Y_z, ·) < Δθ}` -/

open Relation in
/-- `θ − d(Y_{z₀}, ·)` is non-decreasing for `≤_U`, every open `U`, every `z₀`. -/
theorem angle_sub_adsSphDist_le_of_le (z₀ : AdSCover 2) {U : TopologicalSpace.Opens (AdSCover 2)}
    {x y : AdSCover 2} (h : adsCoverCausality.le U x y) :
    x.angle - adsSphDist z₀ x ≤ y.angle - adsSphDist z₀ y := by
  have key : ∀ a b : AdSCover 2, CurveJoin (AdSCover.IsCausalCurve (KLe (-1)))
      (U : Set (AdSCover 2)) a b → a.angle - adsSphDist z₀ a ≤ b.angle - adsSphDist z₀ b := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩
    exact monotoneOn_angle_sub_adsSphDist z₀ hγ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      zero_le_one
  rw [adsCoverCausality_le_iff] at h
  induction h with
  | single hab => exact key _ _ hab
  | tail _ hbc ih => exact ih.trans (key _ _ hbc)

open Relation in
/-- `θ − d(Y_{z₀}, ·)` is increasing for `≪_U`, every open `U`, every `z₀`. -/
theorem angle_sub_adsSphDist_lt_of_lt (z₀ : AdSCover 2) {U : TopologicalSpace.Opens (AdSCover 2)}
    {x y : AdSCover 2} (h : adsCoverCausality.lt U x y) :
    x.angle - adsSphDist z₀ x < y.angle - adsSphDist z₀ y := by
  have key : ∀ a b : AdSCover 2, CurveJoin (AdSCover.IsCausalCurve (KLt (-1)))
      (U : Set (AdSCover 2)) a b → a.angle - adsSphDist z₀ a < b.angle - adsSphDist z₀ b := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩
    exact angle_sub_adsSphDist_lt z₀ hγ
  rw [adsCoverCausality_lt_iff] at h
  induction h with
  | single hab => exact key _ _ hab
  | tail _ hbc ih => exact ih.trans (key _ _ hbc)

/-- **`J⁺_U(z) ⊆ {w | d(Y_z, Y_w) ≤ θ_w − θ_z}`**, every open `U`. -/
theorem adsSphDist_le_of_adsCoverCausality_le {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (h : adsCoverCausality.le U z w) :
    adsSphDist z w ≤ w.angle - z.angle := by
  have := angle_sub_adsSphDist_le_of_le z h
  rw [adsSphDist_self] at this
  linarith

/-- **`I⁺_U(z) ⊆ {w | d(Y_z, Y_w) < θ_w − θ_z}`**, every open `U`. -/
theorem adsSphDist_lt_of_adsCoverCausality_lt {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (h : adsCoverCausality.lt U z w) :
    adsSphDist z w < w.angle - z.angle := by
  have := angle_sub_adsSphDist_lt_of_lt z h
  rw [adsSphDist_self] at this
  linarith

/-! ## 5. The converse: the great-arc curve -/

/-- The straight segment `y + u (y' − y)`: in the hemisphere, the minor great arc from `Y_z` to
`Y_w` (the gnomonic chart sends great circles to lines). -/
def adsSegSpace (z w : AdSCover d) (u : ℝ) : EuclideanSpace ℝ (Fin d) :=
  z.space + u • (w.space - z.space)

/-- **The curve of record from `z` to `w`**: `u ↦ (θ_z + d(Y_z, Y(u)) + u (Δθ − d(Y_z, Y_w)), y(u))`
along the great arc `y(u) = adsSegSpace z w u`. -/
def adsFutCurve (z w : AdSCover d) (u : ℝ) : AdSCover d :=
  mk (z.angle + adsSphDist z (mk 0 (adsSegSpace z w u)) +
    u * (w.angle - z.angle - adsSphDist z w)) (adsSegSpace z w u)

theorem adsSphDist_mk_left (z w : AdSCover d) (θ : ℝ) :
    adsSphDist (mk θ z.space) w = adsSphDist z w := rfl

theorem adsSphDist_mk_right (z w : AdSCover d) (θ : ℝ) :
    adsSphDist z (mk θ w.space) = adsSphDist z w := rfl

theorem adsFutCurve_zero (z w : AdSCover d) : adsFutCurve z w 0 = z := by
  have h : adsSegSpace z w 0 = z.space := by simp [adsSegSpace]
  rw [AdSCover.ext_iff']
  simp only [adsFutCurve, angle_mk, space_mk, h, zero_mul, add_zero]
  refine ⟨?_, trivial⟩
  rw [adsSphDist_mk_right z z, adsSphDist_self, add_zero]

theorem adsFutCurve_one (z w : AdSCover d) : adsFutCurve z w 1 = w := by
  have h : adsSegSpace z w 1 = w.space := by simp [adsSegSpace]
  rw [AdSCover.ext_iff']
  simp only [adsFutCurve, angle_mk, space_mk, h, one_mul]
  refine ⟨?_, trivial⟩
  rw [adsSphDist_mk_right z w]
  ring

theorem space_adsFutCurve (z w : AdSCover d) (u : ℝ) :
    (adsFutCurve z w u).space = adsSegSpace z w u := rfl

theorem adsSphDist_adsFutCurve_left (z w : AdSCover d) (u : ℝ) :
    adsSphDist z (adsFutCurve z w u) = adsSphDist z (mk 0 (adsSegSpace z w u)) := rfl

theorem continuous_adsFutCurve (z w : AdSCover d) : Continuous (adsFutCurve z w) := by
  have hseg : Continuous (adsSegSpace z w) := by unfold adsSegSpace; fun_prop
  have hD : Continuous fun u => adsSphDist z (mk 0 (adsSegSpace z w u)) :=
    (continuous_adsSphDist_right z).comp (continuous_mk.comp (continuous_const.prodMk hseg))
  exact continuous_mk.comp (((continuous_const.add hD).add (continuous_id.mul continuous_const)).prodMk
    hseg)

/-- **The distances add up along the great arc**: for `0 ≤ u₁ ≤ u₂`,
`d(Y_z, Y(u₂)) = d(Y_z, Y(u₁)) + d(Y(u₁), Y(u₂))`. -/
theorem adsSphDist_adsFutCurve_add (z w : AdSCover d) {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    adsSphDist z (adsFutCurve z w u₂) =
      adsSphDist z (adsFutCurve z w u₁) + adsSphDist (adsFutCurve z w u₁) (adsFutCurve z w u₂) := by
  rcases h12.lt_or_eq with hlt | heq
  swap
  · subst heq; rw [adsSphDist_self, add_zero]
  have hu₂ : 0 < u₂ := lt_of_le_of_lt h0 hlt
  simp only [adsSphDist_eq_angle]
  refine angle_eq_angle_add_add_angle_add_of_mem_span (adsConfVec_ne_zero _) ?_
  rw [Submodule.mem_span_pair]
  obtain ⟨c, hc0, hc1, hcu⟩ : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c * u₂ = u₁ :=
    ⟨u₁ / u₂, div_nonneg h0 hu₂.le, (div_le_one hu₂).2 h12, div_mul_cancel₀ _ hu₂.ne'⟩
  subst hcu
  let a : NNReal := ⟨1 - c, by linarith⟩
  let b : NNReal := ⟨c, hc0⟩
  have ha : (a : ℝ) = 1 - c := rfl
  have hb : (b : ℝ) = c := rfl
  refine ⟨a, b, ?_⟩
  simp only [NNReal.smul_def, ha, hb]
  apply WithLp.ofLp_injective
  simp only [adsConfVec, adsFutCurve, adsSegSpace, space_mk, WithLp.ofLp_add, WithLp.ofLp_smul,
    WithLp.ofLp_toLp, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, Prod.mk.injEq]
  refine ⟨by ring, ?_⟩
  module

theorem angle_adsFutCurve (z w : AdSCover d) (u : ℝ) :
    (adsFutCurve z w u).angle = z.angle + adsSphDist z (adsFutCurve z w u) +
      u * (w.angle - z.angle - adsSphDist z w) := rfl

/-- **The time gain along the arc**: for `0 ≤ u₁ ≤ u₂`,
`θ(u₂) − θ(u₁) = d(Y(u₁), Y(u₂)) + (u₂ − u₁)(Δθ − d(Y_z, Y_w))`. -/
theorem angle_adsFutCurve_sub (z w : AdSCover d) {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    (adsFutCurve z w u₂).angle - (adsFutCurve z w u₁).angle =
      adsSphDist (adsFutCurve z w u₁) (adsFutCurve z w u₂) +
        (u₂ - u₁) * (w.angle - z.angle - adsSphDist z w) := by
  have h := adsSphDist_adsFutCurve_add z w h0 h12
  rw [angle_adsFutCurve z w u₂, angle_adsFutCurve z w u₁, h]
  ring

/-- **The curve stays in the closed slab `θ_z ≤ θ ≤ θ_w`** when `d(Y_z, Y_w) ≤ θ_w − θ_z`. -/
theorem angle_adsFutCurve_mem {z w : AdSCover d} (h : adsSphDist z w ≤ w.angle - z.angle)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    z.angle ≤ (adsFutCurve z w u).angle ∧ (adsFutCurve z w u).angle ≤ w.angle := by
  have h1 := angle_adsFutCurve_sub z w le_rfl hu.1
  have h2 := angle_adsFutCurve_sub z w hu.1 hu.2
  rw [adsFutCurve_zero] at h1
  rw [adsFutCurve_one] at h2
  have := adsSphDist_nonneg z (adsFutCurve z w u)
  have := adsSphDist_nonneg (adsFutCurve z w u) w
  constructor
  · nlinarith [hu.1]
  · nlinarith [hu.2]

theorem continuous_kPolar_adsCover :
    Continuous fun p : AdSCover d × AdSCover d =>
      kPolar (-1) (adsCover p.1 : KAmb d) (adsCover p.2 : KAmb d) := by
  simp only [kPolar_adsCover]
  have hr : Continuous fun p : AdSCover d × AdSCover d => adsRad p.1.space * adsRad p.2.space :=
    (continuous_adsRad.comp (continuous_space.comp continuous_fst)).mul
      (continuous_adsRad.comp (continuous_space.comp continuous_snd))
  have ha : Continuous fun p : AdSCover d × AdSCover d => p.2.angle - p.1.angle :=
    (continuous_angle.comp continuous_snd).sub (continuous_angle.comp continuous_fst)
  exact continuous_const.add (hr.mul ((Real.continuous_cos.comp ha).sub
    (Real.continuous_cos.comp continuous_adsSphDist)))

/-- **Near the diagonal**: a curve continuous on `[0, 1]` has, on a window of every parameter,
`⟨π γ s₁, π γ s₂⟩ > −1` and `|θ(γ s₂) − θ(γ s₁)| < π`. -/
theorem exists_parWin_near_diag {γ : ℝ → AdSCover d} (hc : ContinuousOn γ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ s₁ ∈ parWin s δ, ∀ s₂ ∈ parWin s δ,
      -1 < kPolar (-1) (adsCover (γ s₁) : KAmb d) (adsCover (γ s₂) : KAmb d) ∧
        |(γ s₂).angle - (γ s₁).angle| < π := by
  set W : Set (AdSCover d × AdSCover d) :=
    {p | -1 < kPolar (-1) (adsCover p.1 : KAmb d) (adsCover p.2 : KAmb d) ∧
      |p.2.angle - p.1.angle| < π}
  have hW : IsOpen W := (isOpen_lt continuous_const continuous_kPolar_adsCover).inter
    (isOpen_lt ((continuous_angle.comp continuous_snd).sub
      (continuous_angle.comp continuous_fst)).abs continuous_const)
  have hmem : (γ s, γ s) ∈ W := by
    refine ⟨?_, by simp [pi_pos]⟩
    show -1 < kPolar (-1) (adsCover (γ s) : KAmb d) (adsCover (γ s) : KAmb d)
    rw [kPolar_adsCover, sub_self, adsSphDist_self]
    norm_num
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (hW.mem_nhds hmem)
  obtain ⟨δ, hδ, hδU⟩ := exists_parWin_mapsTo hc hs (inter_mem hu hv)
  refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ => ?_⟩
  have : (γ s₁, γ s₂) ∈ W := huv ⟨(hδU s₁ h₁).1, (hδU s₂ h₂).2⟩
  exact this

/-- **The arc curve is a future causal curve** when `d(Y_z, Y_w) ≤ θ_w − θ_z`. -/
theorem isCausalCurve_adsFutCurve {z w : AdSCover d} (h : adsSphDist z w ≤ w.angle - z.angle) :
    AdSCover.IsCausalCurve (KLe (-1)) (adsFutCurve z w) := by
  refine ⟨(continuous_adsFutCurve z w).continuousOn, fun s hs => ?_⟩
  obtain ⟨δ, hδ, hW⟩ := exists_parWin_near_diag (continuous_adsFutCurve z w).continuousOn hs
  refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  obtain ⟨hP, habs⟩ := hW s₁ h₁ s₂ h₂
  have hΔ := angle_adsFutCurve_sub z w h₁.2.1 h12.le
  have hD := adsSphDist_nonneg (adsFutCurve z w s₁) (adsFutCurve z w s₂)
  have hsl : 0 ≤ (s₂ - s₁) * (w.angle - z.angle - adsSphDist z w) :=
    mul_nonneg (by linarith) (by linarith)
  refine (kle_adsCover_iff hP (by linarith) (abs_lt.1 habs).2).2 (by linarith)

/-- **The arc curve is a future time-like curve** when `d(Y_z, Y_w) < θ_w − θ_z`. -/
theorem isCausalCurve_adsFutCurve_klt {z w : AdSCover d}
    (h : adsSphDist z w < w.angle - z.angle) :
    AdSCover.IsCausalCurve (KLt (-1)) (adsFutCurve z w) := by
  refine ⟨(continuous_adsFutCurve z w).continuousOn, fun s hs => ?_⟩
  obtain ⟨δ, hδ, hW⟩ := exists_parWin_near_diag (continuous_adsFutCurve z w).continuousOn hs
  refine ⟨δ, hδ, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  obtain ⟨hP, habs⟩ := hW s₁ h₁ s₂ h₂
  have hΔ := angle_adsFutCurve_sub z w h₁.2.1 h12.le
  have hD := adsSphDist_nonneg (adsFutCurve z w s₁) (adsFutCurve z w s₂)
  have hsl : 0 < (s₂ - s₁) * (w.angle - z.angle - adsSphDist z w) :=
    mul_pos (by linarith) (by linarith)
  refine (klt_adsCover_iff hP (by linarith) (abs_lt.1 habs).2).2 (by linarith)

/-! ## 6. The futures of `ũAdS₃` -/

open Relation in
/-- **`d(Y_z, Y_w) ≤ θ_w − θ_z` gives `z ≤_U w`** for every open `U` containing the closed slab
`θ_z ≤ θ ≤ θ_w`. -/
theorem adsCoverCausality_le_of_adsSphDist_le {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ x : AdSCover 2, z.angle ≤ x.angle → x.angle ≤ w.angle → x ∈ U)
    (h : adsSphDist z w ≤ w.angle - z.angle) : adsCoverCausality.le U z w := by
  rw [adsCoverCausality_le_iff]
  exact TransGen.single ⟨_, isCausalCurve_adsFutCurve h,
    fun u hu => hU _ (angle_adsFutCurve_mem h hu).1 (angle_adsFutCurve_mem h hu).2,
    adsFutCurve_zero z w, adsFutCurve_one z w⟩

open Relation in
/-- **`d(Y_z, Y_w) < θ_w − θ_z` gives `z ≪_U w`** for every open `U` containing the closed slab
`θ_z ≤ θ ≤ θ_w`. -/
theorem adsCoverCausality_lt_of_adsSphDist_lt {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ x : AdSCover 2, z.angle ≤ x.angle → x.angle ≤ w.angle → x ∈ U)
    (h : adsSphDist z w < w.angle - z.angle) : adsCoverCausality.lt U z w := by
  rw [adsCoverCausality_lt_iff]
  exact TransGen.single ⟨_, isCausalCurve_adsFutCurve_klt h,
    fun u hu => hU _ (angle_adsFutCurve_mem h.le hu).1 (angle_adsFutCurve_mem h.le hu).2,
    adsFutCurve_zero z w, adsFutCurve_one z w⟩

/-- **The chronological relation of `ũAdS₃`**: `z ≪_U w` iff `d(Y_z, Y_w) < θ_w − θ_z`, for every
open `U` containing the closed slab `θ_z ≤ θ ≤ θ_w` (`U = ⊤` among them). -/
theorem adsCoverCausality_lt_iff_adsSphDist {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ x : AdSCover 2, z.angle ≤ x.angle → x.angle ≤ w.angle → x ∈ U) :
    adsCoverCausality.lt U z w ↔ adsSphDist z w < w.angle - z.angle :=
  ⟨adsSphDist_lt_of_adsCoverCausality_lt, adsCoverCausality_lt_of_adsSphDist_lt hU⟩

/-- **The causal relation of `ũAdS₃`**: `z ≤_U w` iff `d(Y_z, Y_w) ≤ θ_w − θ_z`, same `U`. -/
theorem adsCoverCausality_le_iff_adsSphDist {U : TopologicalSpace.Opens (AdSCover 2)}
    {z w : AdSCover 2} (hU : ∀ x : AdSCover 2, z.angle ≤ x.angle → x.angle ≤ w.angle → x ∈ U) :
    adsCoverCausality.le U z w ↔ adsSphDist z w ≤ w.angle - z.angle :=
  ⟨adsSphDist_le_of_adsCoverCausality_le, adsCoverCausality_le_of_adsSphDist_le hU⟩

/-- **`I⁺(z) = {w | d(Y_z, Y_w) < θ_w − θ_z}`** in `ũAdS₃`. -/
theorem iplus_adsCover (z : AdSCover 2) :
    adsCoverCausality.Iplus ⊤ {z} = {w | adsSphDist z w < w.angle - z.angle} := by
  ext w
  simp only [Causal.Precausality.Iplus, mem_singleton_iff, exists_eq_left, mem_setOf_eq]
  exact adsCoverCausality_lt_iff_adsSphDist fun _ _ _ => trivial

/-- **`J⁺(z) = {w | d(Y_z, Y_w) ≤ θ_w − θ_z}`** in `ũAdS₃`. -/
theorem jplus_adsCover (z : AdSCover 2) :
    adsCoverCausality.Jplus ⊤ {z} = {w | adsSphDist z w ≤ w.angle - z.angle} := by
  ext w
  simp only [Causal.Precausality.Jplus, mem_singleton_iff, exists_eq_left, mem_setOf_eq]
  exact adsCoverCausality_le_iff_adsSphDist fun _ _ _ => trivial

/-- **`J⁺_U(z) ⊆ {d(Y_z, ·) ≤ Δθ}`** on every open `U`. -/
theorem jplus_adsCover_subset (U : TopologicalSpace.Opens (AdSCover 2)) (z : AdSCover 2) :
    adsCoverCausality.Jplus U {z} ⊆ {w | adsSphDist z w ≤ w.angle - z.angle} := by
  rintro w ⟨x, rfl, h⟩
  exact adsSphDist_le_of_adsCoverCausality_le h

/-- **`I⁺_U(z) ⊆ {d(Y_z, ·) < Δθ}`** on every open `U`. -/
theorem iplus_adsCover_subset (U : TopologicalSpace.Opens (AdSCover 2)) (z : AdSCover 2) :
    adsCoverCausality.Iplus U {z} ⊆ {w | adsSphDist z w < w.angle - z.angle} := by
  rintro w ⟨x, rfl, h⟩
  exact adsSphDist_lt_of_adsCoverCausality_lt h

/-! ## 7. At `p̃₀ = adsCentre 0`: the future, the cone, the domain `E(p̃₀)` -/

theorem adsRad_zero : adsRad (0 : EuclideanSpace ℝ (Fin d)) = 1 := by simp [adsRad]

/-- `d(Y_{p̃ₙ}, ·)` does not depend on `n` (every centre lies over `y = 0`). -/
theorem adsSphDist_adsCentre (n m : ℤ) (w : AdSCover d) :
    adsSphDist (adsCentre n) w = adsSphDist (adsCentre m) w := rfl

theorem cos_adsSphDist_adsCentre (n : ℤ) (w : AdSCover d) :
    Real.cos (adsSphDist (adsCentre n) w) = (adsRad w.space)⁻¹ := by
  rw [cos_adsSphDist]
  simp [adsCentre, adsRad_zero]

/-- **`d(Y₀, ·) < π/2`**: the hemisphere is open. -/
theorem adsSphDist_adsCentre_lt (n : ℤ) (w : AdSCover d) :
    adsSphDist (adsCentre n) w < π / 2 := by
  have hc : 0 < Real.cos (adsSphDist (adsCentre n) w) := by
    rw [cos_adsSphDist_adsCentre]; exact inv_pos.2 (adsRad_pos _)
  by_contra h
  rw [not_lt] at h
  have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [adsSphDist_le_pi (adsCentre n) w, pi_pos])
  linarith

/-- **`p̃ₙ ≪ w` iff `d(Y₀, Y_w) < θ_w − nπ`.** -/
theorem adsCoverCausality_lt_adsCentre_iff (n : ℤ) (w : AdSCover 2) :
    adsCoverCausality.lt ⊤ (adsCentre n) w ↔ adsSphDist (adsCentre 0) w < w.angle - n * π := by
  rw [adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial,
    adsSphDist_adsCentre n 0]
  simp [adsCentre]

/-- **Every point of `𝒜_m` is in the chronological future of the centre of `𝒜_n`**, `n < m`
(AdSCoverCausality SCOPE (b), first item, at every point). -/
theorem adsChart_subset_iplus_adsCentre {n m : ℤ} (h : n < m) :
    adsChart (d := 2) m ⊆ adsCoverCausality.Iplus ⊤ {adsCentre n} := by
  intro w hw
  refine ⟨_, rfl, (adsCoverCausality_lt_adsCentre_iff n w).2 ?_⟩
  have hD := adsSphDist_adsCentre_lt 0 w
  have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  have hpi := pi_pos
  have := hw.1
  nlinarith

/-- **`I⁺(p̃₀)` (corrected form of l.473–474)**: the cone `{w ∈ 𝒜₀ | d(Y₀, Y_w) < θ_w}` and the
closed half-space `θ ≥ π/2`, the lifted plane `θ = π/2` included. -/
theorem iplus_adsCentre_zero :
    adsCoverCausality.Iplus ⊤ {adsCentre 0} =
      {w | w ∈ adsChart 0 ∧ adsSphDist (adsCentre 0) w < w.angle} ∪ {w | π / 2 ≤ w.angle} := by
  ext w
  have hpi := pi_pos
  have hD := adsSphDist_adsCentre_lt 0 w
  have hD0 := adsSphDist_nonneg (adsCentre (d := 2) 0) w
  have key : w ∈ adsCoverCausality.Iplus ⊤ {adsCentre 0} ↔
      adsSphDist (adsCentre 0) w < w.angle := by
    constructor
    · rintro ⟨x, rfl, hx⟩
      have := (adsCoverCausality_lt_adsCentre_iff 0 w).1 hx
      simpa using this
    · intro h
      exact ⟨_, rfl, (adsCoverCausality_lt_adsCentre_iff 0 w).2 (by simpa using h)⟩
  rw [key]
  simp only [mem_union, mem_setOf_eq, adsChart, Int.cast_zero, zero_sub, zero_add]
  constructor
  · intro h
    by_cases hθ : π / 2 ≤ w.angle
    · exact Or.inr hθ
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, h⟩
  · rintro (⟨-, h⟩ | h)
    · exact h
    · linarith

/-- **The future in `𝒜₀` is the round cone `|y| < t`** of the quadric (l.472, « the interior of
a convex cone based at `p` »): for `w ∈ 𝒜₀`, `p̃₀ ≪ w` iff `π w = (x₀, t, y)` has `|y| < t`. -/
theorem adsCoverCausality_lt_adsCentre_zero_iff_of_mem {w : AdSCover 2} (hw : w ∈ adsChart 0) :
    adsCoverCausality.lt ⊤ (adsCentre 0) w ↔
      ‖(adsCover w : KAmb 2).2.2‖ < (adsCover w : KAmb 2).2.1 := by
  rw [adsCoverCausality_lt_adsCentre_iff 0 w]
  simp only [Int.cast_zero, zero_mul, sub_zero, coe_adsCover, adsCoverMap]
  simp only [adsChart, Int.cast_zero, zero_sub, zero_add, mem_setOf_eq] at hw
  have hpi := pi_pos
  set θ := w.angle
  set r := adsRad w.space
  have hr := adsRad_pos w.space
  have hr2 : r ^ 2 = 1 + ‖w.space‖ ^ 2 := adsRad_sq w.space
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsc := Real.sin_sq_add_cos_sq θ
  have hD := adsSphDist_adsCentre_lt 0 w
  have hD0 := adsSphDist_nonneg (adsCentre (d := 2) 0) w
  have hcD := cos_adsSphDist_adsCentre 0 w
  have hy := norm_nonneg w.space
  constructor
  · intro h
    have hθ0 : 0 < θ := lt_of_le_of_lt hD0 h
    have hlt : Real.cos θ < Real.cos (adsSphDist (adsCentre 0) w) :=
      (cos_lt_cos_iff_of_mem hθ0.le (by linarith) hD0 (by linarith)).2 h
    rw [hcD] at hlt
    have hrc : r * Real.cos θ < 1 := by
      have := mul_lt_mul_of_pos_left hlt hr
      rwa [mul_inv_cancel₀ hr.ne'] at this
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
    have hrs : 0 < r * Real.sin θ := mul_pos hr hsin
    have hsq : ‖w.space‖ ^ 2 < (r * Real.sin θ) ^ 2 := by
      have : (r * Real.cos θ) ^ 2 < 1 := by nlinarith [mul_pos hr hcos]
      nlinarith
    exact (pow_lt_pow_iff_left₀ hy hrs.le two_ne_zero).1 hsq
  · intro h
    have hrs : 0 < r * Real.sin θ := lt_of_le_of_lt hy h
    have hsin : 0 < Real.sin θ := pos_of_mul_pos_right hrs hr.le
    have hθ0 : 0 < θ := by
      by_contra hn
      rw [not_lt] at hn
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le hn (by linarith)
      linarith
    have hsq : ‖w.space‖ ^ 2 < (r * Real.sin θ) ^ 2 := by
      have := pow_lt_pow_left₀ h hy two_ne_zero
      exact this
    have hrc : r * Real.cos θ < 1 := by
      have h1 : (r * Real.cos θ) ^ 2 < 1 := by nlinarith
      nlinarith [mul_pos hr hcos]
    have hlt : Real.cos θ < (adsRad w.space)⁻¹ := by
      have hr' : r ≠ 0 := hr.ne'
      calc Real.cos θ = (r * Real.cos θ) * r⁻¹ := by field_simp
        _ < 1 * r⁻¹ := mul_lt_mul_of_pos_right hrc (inv_pos.2 hr)
        _ = r⁻¹ := one_mul _
    rw [← hcD] at hlt
    exact (cos_lt_cos_iff_of_mem hθ0.le (by linarith) hD0 (by linarith)).1 hlt

/-- The affine chart `𝒜_n` as an open set. -/
def adsChartOpens (n : ℤ) : TopologicalSpace.Opens (AdSCover 2) := ⟨adsChart n, isOpen_adsChart n⟩

/-- **The future of `p̃₀` relative to `𝒜₀`** (l.472, « the future in `𝒜₀` of `p` », read as
`I⁺_{𝒜₀}`) is the same cone: `I⁺_{𝒜₀}(p̃₀) = {w ∈ 𝒜₀ | |y| < t}`, and equals `I⁺(p̃₀) ∩ 𝒜₀`. -/
theorem iplus_adsChartOpens_zero :
    adsCoverCausality.Iplus (adsChartOpens 0) {adsCentre 0} =
      {w | w ∈ adsChart 0 ∧ ‖(adsCover w : KAmb 2).2.2‖ < (adsCover w : KAmb 2).2.1} := by
  ext w
  constructor
  · rintro ⟨x, rfl, h⟩
    have hw : w ∈ adsChart 0 := adsCoverCausality.lt_mem_right h
    exact ⟨hw, (adsCoverCausality_lt_adsCentre_zero_iff_of_mem hw).1
      (adsCoverCausality.lt_mono le_top h)⟩
  · rintro ⟨hw, hc⟩
    have h := (adsCoverCausality_lt_adsCentre_zero_iff_of_mem hw).2 hc
    have hD := adsSphDist_lt_of_adsCoverCausality_lt h
    refine ⟨_, rfl, adsCoverCausality_lt_of_adsSphDist_lt (fun x h1 h2 => ?_) hD⟩
    simp only [adsCentre, Int.cast_zero, zero_mul, angle_mk] at h1
    have hpi := pi_pos
    have := hw.2
    simp only [Int.cast_zero, zero_add] at this
    show x ∈ adsChart 0
    simp only [adsChart, Int.cast_zero, zero_sub, zero_add, mem_setOf_eq]
    constructor <;> linarith

theorem iplus_adsChartOpens_zero_eq_inter :
    adsCoverCausality.Iplus (adsChartOpens 0) {adsCentre 0} =
      adsCoverCausality.Iplus ⊤ {adsCentre 0} ∩ adsChart 0 := by
  rw [iplus_adsChartOpens_zero]
  ext w
  simp only [mem_setOf_eq, mem_inter_iff, Causal.Precausality.Iplus, mem_singleton_iff,
    exists_eq_left]
  constructor
  · rintro ⟨hw, hc⟩
    exact ⟨(adsCoverCausality_lt_adsCentre_zero_iff_of_mem hw).2 hc, hw⟩
  · rintro ⟨h, hw⟩
    exact ⟨hw, (adsCoverCausality_lt_adsCentre_zero_iff_of_mem hw).1 h⟩

/-- **The cone is the interior of the convex hull of `p₀` and the space-like plane between `𝒜₀`
and `𝒜₁`** (l.472–473, read on the cone over the quadric): for `x₀ > 0`, `|y| < t` iff
`q = a p₀ + b P` with `a, b > 0` and `P` on the plane `{x₀ = 0, t > 0}` of `X₋₁`. -/
theorem cone_iff_hull {q : KAmb 2} (hq : 0 < q.1) :
    ‖q.2.2‖ < q.2.1 ↔ ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ P ∈ kModel (-1) 2, P.1 = 0 ∧ 0 < P.2.1 ∧
      q = a • kBase 2 + b • P := by
  constructor
  · intro h
    have hy := norm_nonneg q.2.2
    have hpos : 0 < q.2.1 ^ 2 - ‖q.2.2‖ ^ 2 := by nlinarith
    set b := √(q.2.1 ^ 2 - ‖q.2.2‖ ^ 2)
    have hb : 0 < b := Real.sqrt_pos.2 hpos
    have hb2 : b ^ 2 = q.2.1 ^ 2 - ‖q.2.2‖ ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨q.1, hq, b, hb, (0, b⁻¹ • q.2), ?_, rfl, ?_, ?_⟩
    · show kForm (-1) ((0 : ℝ), b⁻¹ • q.2) = 1
      have e : Causal.Flat.minkQ q.2 = -b ^ 2 := by
        simp only [Causal.Flat.minkQ]; linarith
      rw [kForm, Causal.Flat.minkQ_smul, e]
      field_simp
      ring
    · simp only [Prod.smul_fst, smul_eq_mul]
      exact mul_pos (inv_pos.2 hb) (by linarith)
    · ext
      · simp [kBase]
      · simp [kBase, smul_smul, mul_inv_cancel₀ hb.ne']
      · simp [kBase, smul_smul, mul_inv_cancel₀ hb.ne']
  · rintro ⟨a, ha, b, hb, P, hP, hP0, hPt, rfl⟩
    have hP' : kForm (-1) P = 1 := hP
    simp only [kForm, hP0, Causal.Flat.minkQ] at hP'
    have hn : ‖P.2.2‖ < P.2.1 := by
      have hy := norm_nonneg P.2.2
      nlinarith
    simp only [kBase, Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.smul_fst,
      smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
    exact mul_lt_mul_of_pos_left hn hb

/-! ### The finding on l.473–474: the lifted plane `θ = π/2` -/

/-- **The lifted plane `θ = π/2` lies in `I⁺(p̃₀)` and in no `𝒜_n`.** -/
theorem mem_iplus_adsCentre_zero_of_angle_eq (y : EuclideanSpace ℝ (Fin 2)) :
    mk (π / 2) y ∈ adsCoverCausality.Iplus ⊤ {adsCentre 0} ∧ mk (π / 2) y ∉ ⋃ n, adsChart n := by
  refine ⟨⟨_, rfl, (adsCoverCausality_lt_adsCentre_iff 0 _).2 ?_⟩, ?_⟩
  · simpa using adsSphDist_adsCentre_lt 0 (mk (π / 2) y)
  · rw [not_mem_iUnion_adsChart_iff]
    simp [adsCoverMap]

/-- **The printed union of l.473–474 is not the future of `p̃₀`**: whatever the cone `C ⊆ 𝒜₀`,
`I⁺(p̃₀) ≠ C ∪ ⋃_{n > 0} 𝒜_n` (it misses the lifted plane `θ = π/2`). -/
theorem not_iplus_adsCentre_zero_eq_printed (C : Set (AdSCover 2)) (hC : C ⊆ adsChart 0) :
    adsCoverCausality.Iplus ⊤ {adsCentre 0} ≠ C ∪ ⋃ (n : ℤ) (_ : 0 < n), adsChart n := by
  intro h
  obtain ⟨hI, hn⟩ := mem_iplus_adsCentre_zero_of_angle_eq 0
  rw [h] at hI
  rcases hI with hc | hc
  · exact hn (mem_iUnion.2 ⟨0, hC hc⟩)
  · obtain ⟨n, hc⟩ := mem_iUnion.1 hc
    obtain ⟨-, hc⟩ := mem_iUnion.1 hc
    exact hn (mem_iUnion.2 ⟨n, hc⟩)

/-- **The same for the causal future `J⁺(p̃₀)`.** -/
theorem not_jplus_adsCentre_zero_eq_printed (C : Set (AdSCover 2)) (hC : C ⊆ adsChart 0) :
    adsCoverCausality.Jplus ⊤ {adsCentre 0} ≠ C ∪ ⋃ (n : ℤ) (_ : 0 < n), adsChart n := by
  intro h
  obtain ⟨⟨x, hx, hI⟩, hn⟩ := mem_iplus_adsCentre_zero_of_angle_eq 0
  have hJ : mk (π / 2) 0 ∈ adsCoverCausality.Jplus ⊤ {adsCentre 0} :=
    ⟨x, hx, adsCoverCausality.le_of_lt hI⟩
  rw [h] at hJ
  rcases hJ with hc | hc
  · exact hn (mem_iUnion.2 ⟨0, hC hc⟩)
  · obtain ⟨n, hc⟩ := mem_iUnion.1 hc
    obtain ⟨-, hc⟩ := mem_iUnion.1 hc
    exact hn (mem_iUnion.2 ⟨n, hc⟩)

/-! ### The domain `E(p̃₀)` (l.476–478) -/

/-- **`E(p̃₀) = I⁺(p̃₀⁻) ∩ I⁻(p̃₀⁺)`** (l.476–477). -/
def adsDomainE : Set (AdSCover 2) :=
  adsCoverCausality.Iplus ⊤ {adsConjMinus} ∩ adsCoverCausality.Iminus ⊤ {adsConjPlus}

theorem mem_iplus_adsConjMinus_iff (x : AdSCover 2) :
    x ∈ adsCoverCausality.Iplus ⊤ {adsConjMinus} ↔
      adsSphDist (adsCentre 0) x < x.angle + π := by
  simp only [Causal.Precausality.Iplus, mem_singleton_iff, exists_eq_left, mem_setOf_eq,
    adsConjMinus, adsCoverCausality_lt_adsCentre_iff]
  push_cast
  constructor <;> intro h <;> linarith

theorem mem_iminus_adsConjPlus_iff (x : AdSCover 2) :
    x ∈ adsCoverCausality.Iminus ⊤ {adsConjPlus} ↔
      adsSphDist (adsCentre 0) x < π - x.angle := by
  simp only [Causal.Precausality.Iminus, mem_singleton_iff, exists_eq_left, mem_setOf_eq,
    adsConjPlus]
  rw [adsCoverCausality_lt_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial, adsSphDist_comm,
    adsSphDist_adsCentre 1 0]
  simp [adsCentre]

/-- **`E(p̃₀) = {|θ| < π − d(Y₀, Y)}`.** -/
theorem mem_adsDomainE_iff (x : AdSCover 2) :
    x ∈ adsDomainE ↔ |x.angle| < π - adsSphDist (adsCentre 0) x := by
  rw [adsDomainE, mem_inter_iff, mem_iplus_adsConjMinus_iff, mem_iminus_adsConjPlus_iff, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **`E(p̃₀)` (corrected form of l.478)**: `𝒜₀`, the past of `p̃₀⁺` in `𝒜₁`, the future of
`p̃₀⁻` in `𝒜₋₁`, **and the two lifted planes `θ = ±π/2`**. -/
theorem adsDomainE_eq :
    adsDomainE = adsChart 0 ∪ (adsCoverCausality.Iminus ⊤ {adsConjPlus} ∩ adsChart 1) ∪
      (adsCoverCausality.Iplus ⊤ {adsConjMinus} ∩ adsChart (-1)) ∪
        {x | x.angle = π / 2} ∪ {x | x.angle = -(π / 2)} := by
  ext x
  have hpi := pi_pos
  have hD := adsSphDist_adsCentre_lt 0 x
  have hD0 := adsSphDist_nonneg (adsCentre (d := 2) 0) x
  rw [mem_adsDomainE_iff]
  simp only [mem_union, mem_inter_iff, mem_iminus_adsConjPlus_iff, mem_iplus_adsConjMinus_iff,
    mem_setOf_eq, adsChart, Int.cast_zero, Int.cast_one, Int.cast_neg, zero_sub, zero_add]
  constructor
  · intro h
    rw [abs_lt] at h
    obtain ⟨h1, h2⟩ := h
    rcases lt_trichotomy x.angle (-(π / 2)) with h3 | h3 | h3
    · left; left; right; refine ⟨by linarith, by linarith, by linarith⟩
    · right; exact h3
    rcases lt_trichotomy x.angle (π / 2) with h4 | h4 | h4
    · left; left; left; left; constructor <;> linarith
    · left; right; exact h4
    · left; left; left; right; refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ((((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) | h) | h) <;> rw [abs_lt] <;>
      constructor <;> linarith

/-- **The printed description of `E(p)` (l.478) omits the lifted planes over `p^⊥`**: whatever
the pieces `A ⊆ 𝒜₁` (« the past of `p⁺` in `𝒜₁` ») and `B ⊆ 𝒜₋₁` (« the future of `p⁻` in
`𝒜₋₁` »), in every reading, `E(p̃₀) ≠ 𝒜₀ ∪ A ∪ B`. -/
theorem not_adsDomainE_eq_printed (A B : Set (AdSCover 2)) (hA : A ⊆ adsChart 1)
    (hB : B ⊆ adsChart (-1)) : adsDomainE ≠ adsChart 0 ∪ A ∪ B := by
  intro h
  have hpi := pi_pos
  have hn := (mem_iplus_adsCentre_zero_of_angle_eq 0).2
  have hE : mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)) ∈ adsDomainE := by
    rw [mem_adsDomainE_iff, angle_mk, abs_of_pos (by linarith)]
    have := adsSphDist_adsCentre_lt 0 (mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)))
    linarith
  rw [h] at hE
  rcases hE with (hc | hc) | hc
  · exact hn (mem_iUnion.2 ⟨_, hc⟩)
  · exact hn (mem_iUnion.2 ⟨_, hA hc⟩)
  · exact hn (mem_iUnion.2 ⟨_, hB hc⟩)

/-! ## 8. Instance -/

/-- **Instance.** `p̃₀ ≪ p̃₀⁺` is recovered from the identity (`d(Y₀, Y₀) = 0 < π`); the point
`(π/2, 0)` of the lifted plane is in `I⁺(p̃₀)` and in `E(p̃₀)` and in no `𝒜_n`; and the polar
clause is needed (`adsCover_kle_needs_polar`). -/
theorem adsCoverFutures_instance :
    adsCoverCausality.lt ⊤ (adsCentre 0) (adsCentre 1) ∧
      mk (π / 2) 0 ∈ adsCoverCausality.Iplus ⊤ {adsCentre 0} ∧
      mk (π / 2) 0 ∈ adsDomainE ∧ mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)) ∉ ⋃ n, adsChart n := by
  have hpi := pi_pos
  refine ⟨(adsCoverCausality_lt_adsCentre_iff 0 _).2 ?_,
    (mem_iplus_adsCentre_zero_of_angle_eq 0).1, ?_, (mem_iplus_adsCentre_zero_of_angle_eq 0).2⟩
  · rw [adsSphDist_adsCentre 0 1, adsSphDist_self]; simp [adsCentre, hpi]
  · rw [mem_adsDomainE_iff, angle_mk, abs_of_pos (by linarith)]
    have := adsSphDist_adsCentre_lt 0 (mk (π / 2) (0 : EuclideanSpace ℝ (Fin 2)))
    linarith

end GX
