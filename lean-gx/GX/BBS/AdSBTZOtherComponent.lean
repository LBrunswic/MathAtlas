import GX.BBS.AdSBTZFundamental

/-!
# The other component `D` of the tachyon cut `c̃ ∪ c̃₊ ∪ P₁ ∪ P₂` (BBS § 3.7): `D = ũAdS₃ ∖ (W̄ ∪ cut)` is open and connected, the complement of the cut is `W ⊔ D`, so the cut has exactly two complementary components; `D ⊇ I⁺(c̃₊) ∪ I⁻(c̃)`, `D ∩ E = {φ < φ₁} ∪ {φ > φ₁ + ζ}`, `P₁ ∪ P₂ ⊆ D̄`

Target `T-bbs-ads-btz-other-component` (`roadmap/roadmap.toml`, kind `research`, no ledger label
of its own; route `papers/bbs/NOTES-3+1.md` N28 § 4; SCOPE (a) of `GX.BBS.AdSBTZFundamental`).
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1216–1219. No label is marked (the sentence is
part of the construction of `bbsrem:open_domain_intersection_future`, which also asserts the
homeomorphism type of `ℬ`, not built here). 0 `sorry`, standard axioms only; imports the strict
`GX.BBS.AdSBTZFundamental` only.

> The union $c \cup c_+ \cup P_1 \cup P_2$ disconnects $\uAdS_3$. One of these components,
> denoted $W$, is contained in the future of $c$ and the past of $c_+$. Let $D$ be the other
> component, containing the future of $c_+$ and the past of $c$. (l.1216–1219)

## Main declarations

* **The closure of `W`.** `c̃ ∪ c̃₊ ⊆ W̄` (`GX.adsBTZEdge_mem_closure_adsBTZW`: `(0, b e₁)` and
  `(π, b e₁)` are the limits of `((±s√(1 + b²), b), φ₁ + ζ/2)`, `s → 1`), hence the cut lies in
  `W̄` (`GX.adsBTZCut_subset_closure`) and `W̄` is exactly the closed hull `GX.adsBTZWHull`
  (**`GX.closure_adsBTZW_eq_hull`**).
* **`D`.** `GX.adsBTZOther φ₁ ζ = (W̄ ∪ c̃ ∪ c̃₊ ∪ P₁ ∪ P₂)ᶜ`, `W̄` the closure in `ũAdS₃`; it is
  `W̄ᶜ` (`GX.adsBTZOther_eq`), open (`GX.isOpen_adsBTZOther`), and in coordinates it is
  `{θ < 0} ∪ {θ > π} ∪ {t + y₂ < e^{2φ₁}(t − y₂)} ∪ {e^{2(φ₁+ζ)}(t − y₂) < t + y₂}`
  (`GX.mem_adsBTZOther_iff`, the last two written `GX.adsBTZSide c d σ`).
* **`D` is connected** (**`GX.isConnected_adsBTZOther`**). A point below `P₁` (resp. above `P₂`)
  with `0 ≤ θ ≤ π` stays there when `y₂` moves away from `E` (resp. towards `+∞`), because
  `u ↦ c u + d √(1 + x² + u²) sin θ` is increasing for `|d| < c` (`GX.adsBTZOther_side_mono`), and
  for `y₂` far enough the whole segment `θ' ∈ [0, θ]` stays there (`GX.adsBTZOther_side_far`), so it
  joins the slab `{θ < 0}` (`GX.adsBTZSide_connect`); the slabs `{θ < 0}` and `{θ > π}` are joined
  by the line `{y = (0, N)}`, `N` far below `P₁`. The route of N28 § 4 (through the light-like
  frontier of `E`) is not the one taken; the conclusion is the same.
* **Two components.** The complement of the cut is `W ⊔ D` (`GX.compl_adsBTZCut_eq`, every `ζ`);
  `D` is the connected component in it of each of its points
  (**`GX.connectedComponentIn_adsBTZCut_other`**), and the set of components is exactly `{W, D}`,
  `W ≠ D` (**`GX.components_compl_adsBTZCut`**, the reading of kb/0058).
* **« containing the future of `c₊` and the past of `c` ».** `I⁺(c̃₊) ∪ I⁻(c̃) ⊆ D`
  (**`GX.iplus_iminus_subset_adsBTZOther`**): along a chronological relation the angle increases
  strictly (`adsSphDist_lt_of_adsCoverCausality_lt`), so `I⁺(c̃₊) ⊆ {θ > π}`, `I⁻(c̃) ⊆ {θ < 0}`.
* **In `E`.** `D ∩ E = {φ < φ₁} ∪ {φ > φ₁ + ζ}` (**`GX.adsBTZOther_inter_domain`**);
  `P₁ ∪ P₂ ⊆ D̄` (**`GX.adsBTZHalfPlane_subset_closure_other`**), the faces glued at l.1222–1223;
  the frontier of `D` lies in the cut (`GX.frontier_adsBTZOther_subset`).
* All of it in one theorem: **`GX.adsBTZOtherComponent_printed`**. **Instance**
  (`GX.adsBTZOther_instance`, `φ₁ = 0`, `ζ = 1`): `(4, 0)` lies in `I⁺(c̃₊)` (above `(π, 0)`) and in
  `D`; the points of `E` of coordinates `((0, 0), 2)` and `((0, 0), −1)` lie in `D`, the first not
  in `I⁺(c̃₊) ∪ I⁻(c̃)` (`GX.adsGeodDomain_disjoint_iplus_iminus`), the point
  `((0, 0), 1/2)` of `W` does not; `D` is the component of `((0, 0), 2)`.

## Hypothesis checklist

| BBS / roadmap | here |
|---|---|
| `c`, `c₊`, `P₁`, `P₂`, `W` (l.1211–1218) | ✓ as in `GX.BBS.AdSBTZFundamental`: `c̃ = adsInstLift` (DEC-275 (b)), `c̃₊ = adsConjGeod c̃`, `P_i` the rapidity half-planes `P(φ₁)`, `P(φ₁ + ζ)` (N27 § 3 reading), `W = E ∩ {φ₁ < φ < φ₁ + ζ}` |
| « the other component `D` » (l.1218) | ✓ `D = (W̄ ∪ cut)ᶜ`; proved to be a connected component of the complement of the cut, the only one besides `W` |
| « disconnects », « these components » | ✓ exactly two components, `{W, D}` (kb/0058 reading of « has two components ») |
| « containing the future of `c₊` and the past of `c` » | ✓ `I⁺(c̃₊) ∪ I⁻(c̃) ⊆ D`, `I^±` of `adsCoverCausality` on `⊤` |
| `ζ` | ⚠ strengthened: `ζ > 0`, as in `GX.BBS.AdSBTZFundamental` (`ζ < 0` is the same with `γ₀⁻¹`) |

## SCOPE (disclosed)

* **(a) Not here**: the gluing of `D̄` along `P₁ ~ P₂` into the tachyon spacetime (l.1220–1226;
  `GX.BBS.AdSTachyonGlue`, `GX.BBS.AdSTachyonSpace`); the homeomorphism type of `ℬ` (`GX.BBS.AdSBTZSpace`).
* **(b)** `ζ > 0`; everything at the geodesic of record `c̃ = adsInstLift` (DEC-275 (b)). The two components for a
  general `c` and `γ₀`: `GX.AdSBTZData.isComponent_W_iff`, `GX.AdSBTZData.isComponent_other`
  (`GX.BBS.AdSGeneralGeodesic`).
* **(c)** The equality `I⁺(c̃₊) ∪ I⁻(c̃) = D` is not claimed and does not hold: `D` also contains
  the points of `E` outside `W̄`, and `E` misses `I⁺(c̃₊) ∪ I⁻(c̃)`
  (`GX.adsGeodDomain_disjoint_iplus_iminus`); the point `((0, 0), 2)` lies in `D` and not in
  `I⁺(c̃₊) ∪ I⁻(c̃)` (`GX.adsBTZOther_instance`). The paper only says « containing ».

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`isPreconnected_of_forall`, `IsPreconnected.subset_left_of_subset_union`, `frontier_closure_subset`,
`Real.cos_eq_one_iff_of_lt_of_lt`.
-/

noncomputable section
open Set Real

namespace GX

open AdSCover

/-! ## 1. Points `(θ, x e₁ + v e₂)` and the two sides `c (σ y₂) + d t < 0` -/

/-- The point `(θ, x e₁ + v e₂)` of `ũAdS₃`. -/
def adsBTZOtherPt (θ x v : ℝ) : AdSCover 2 := mk θ (x • eSp 0 + v • eSp 1)

@[simp] theorem adsBTZOtherPt_angle (θ x v : ℝ) : (adsBTZOtherPt θ x v).angle = θ := rfl

@[simp] theorem adsBTZOtherPt_space_zero (θ x v : ℝ) : (adsBTZOtherPt θ x v).space 0 = x := by
  simp [adsBTZOtherPt, eSp]

@[simp] theorem adsBTZOtherPt_space_one (θ x v : ℝ) : (adsBTZOtherPt θ x v).space 1 = v := by
  simp [adsBTZOtherPt, eSp]

/-- The time coordinate at `(θ, x e₁ + v e₂)` is `√(1 + x² + v²) sin θ`. -/
theorem adsBTZOtherPt_time (θ x v : ℝ) :
    (adsCoverMap (adsBTZOtherPt θ x v)).2.1 = √(1 + x ^ 2 + v ^ 2) * Real.sin θ := by
  have h := adsRad_sq_two (adsBTZOtherPt θ x v).space
  simp only [adsBTZOtherPt_space_zero, adsBTZOtherPt_space_one] at h
  have hr : adsRad (adsBTZOtherPt θ x v).space = √(1 + x ^ 2 + v ^ 2) := by
    rw [← h, Real.sqrt_sq (adsRad_pos _).le]
  show adsRad (adsBTZOtherPt θ x v).space * Real.sin (adsBTZOtherPt θ x v).angle = _
  rw [hr]; rfl

theorem adsBTZOtherPt_eta (w : AdSCover 2) : adsBTZOtherPt w.angle (w.space 0) (w.space 1) = w := by
  refine ext_iff'.2 ⟨rfl, ?_⟩
  ext i; fin_cases i <;> simp [adsBTZOtherPt, eSp]

theorem continuous_adsBTZOtherPt_angle (x v : ℝ) : Continuous fun θ => adsBTZOtherPt θ x v :=
  continuous_mk.comp (continuous_id.prodMk continuous_const)

theorem continuous_adsBTZOtherPt_space (θ x : ℝ) : Continuous fun v => adsBTZOtherPt θ x v :=
  continuous_mk.comp (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const)))

/-- The side `c (σ y₂) + d t < 0` (`t` the time coordinate of `π w`): below `P₁` for
`(c, d, σ) = (1 + e^{2φ₁}, 1 − e^{2φ₁}, 1)`, above `P₂` for `(1 + e^{2(φ₁+ζ)}, e^{2(φ₁+ζ)} − 1, −1)`. -/
def adsBTZSide (c d σ : ℝ) (w : AdSCover 2) : Prop :=
  c * (σ * w.space 1) + d * (adsCoverMap w).2.1 < 0

/-- The slab `θ < 0` is preconnected. -/
theorem isPreconnected_adsCover_angle_neg : IsPreconnected {w : AdSCover 2 | w.angle < 0} := by
  have : {w : AdSCover 2 | w.angle < 0} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => mk p.1 p.2) '' (Iio 0 ×ˢ univ) := by
    ext w; constructor
    · intro hw; exact ⟨(w.angle, w.space), ⟨hw, trivial⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩; exact hp
  rw [this]
  exact ((convex_Iio 0).prod convex_univ).isPreconnected.image _ continuous_mk.continuousOn

/-- The slab `θ > a` is preconnected. -/
theorem isPreconnected_adsCover_angle_gt (a : ℝ) : IsPreconnected {w : AdSCover 2 | a < w.angle} := by
  have : {w : AdSCover 2 | a < w.angle} =
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => mk p.1 p.2) '' (Ioi a ×ˢ univ) := by
    ext w; constructor
    · intro hw; exact ⟨(w.angle, w.space), ⟨hw, trivial⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩; exact hp
  rw [this]
  exact ((convex_Ioi a).prod convex_univ).isPreconnected.image _ continuous_mk.continuousOn

/-! ## 2. Two real inequalities -/

/-- `u ↦ √(1 + x² + u²)` is `1`-Lipschitz. -/
theorem adsBTZOther_sqrt_sub_le (x u u' : ℝ) :
    |√(1 + x ^ 2 + u ^ 2) - √(1 + x ^ 2 + u' ^ 2)| ≤ |u - u'| := by
  have ha : 0 ≤ 1 + x ^ 2 + u ^ 2 := by positivity
  have hb : 0 ≤ 1 + x ^ 2 + u' ^ 2 := by positivity
  have hR := Real.sq_sqrt ha
  have hR' := Real.sq_sqrt hb
  have h0 := Real.sqrt_nonneg (1 + x ^ 2 + u ^ 2)
  have h0' := Real.sqrt_nonneg (1 + x ^ 2 + u' ^ 2)
  set R := √(1 + x ^ 2 + u ^ 2)
  set R' := √(1 + x ^ 2 + u' ^ 2)
  have hp : (1 + x ^ 2 + u * u') ^ 2 ≤ (R * R') ^ 2 := by
    rw [mul_pow, hR, hR']; nlinarith [sq_nonneg (u - u'), sq_nonneg x]
  have hp' : 1 + x ^ 2 + u * u' ≤ R * R' := by
    exact le_of_sq_le_sq hp (mul_nonneg h0 h0')
  rw [← sq_le_sq]
  nlinarith

/-- **The side is kept when `u` decreases** (`|d| < c`, `0 ≤ s ≤ 1`). -/
theorem adsBTZOther_side_mono {c d s x u u' : ℝ} (hc : |d| < c) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hu : u' ≤ u) (h : c * u + d * (√(1 + x ^ 2 + u ^ 2) * s) < 0) :
    c * u' + d * (√(1 + x ^ 2 + u' ^ 2) * s) < 0 := by
  have hΔ := adsBTZOther_sqrt_sub_le x u' u
  rw [abs_of_nonpos (by linarith : u' - u ≤ 0)] at hΔ
  have h1 : d * (s * (√(1 + x ^ 2 + u' ^ 2) - √(1 + x ^ 2 + u ^ 2))) ≤ |d| * (u - u') := by
    calc d * (s * (√(1 + x ^ 2 + u' ^ 2) - √(1 + x ^ 2 + u ^ 2)))
        ≤ |d * (s * (√(1 + x ^ 2 + u' ^ 2) - √(1 + x ^ 2 + u ^ 2)))| := le_abs_self _
      _ = |d| * (s * |√(1 + x ^ 2 + u' ^ 2) - √(1 + x ^ 2 + u ^ 2)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hs0]
      _ ≤ |d| * (1 * (u - u')) := by
          gcongr; linarith
      _ = |d| * (u - u') := by ring
  have hd := abs_nonneg d
  nlinarith

/-- **Far enough, the side holds for every `s ∈ [0, 1]`.** -/
theorem adsBTZOther_side_far {c d : ℝ} (hc : |d| < c) (x : ℝ) :
    ∃ N : ℝ, N ≤ 0 ∧ ∀ u ≤ N, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      c * u + d * (√(1 + x ^ 2 + u ^ 2) * s) < 0 := by
  have hcd : 0 < c - |d| := by linarith
  refine ⟨-(|d| * (1 + |x|)) / (c - |d|) - 1, ?_, fun u hu s hs0 hs1 => ?_⟩
  · have : 0 ≤ |d| * (1 + |x|) / (c - |d|) := by positivity
    rw [neg_div]; linarith
  have hN : (c - |d|) * u ≤ -(|d| * (1 + |x|)) - (c - |d|) := by
    have := mul_le_mul_of_nonneg_left hu hcd.le
    rw [mul_sub, mul_div_cancel₀ _ hcd.ne'] at this; linarith
  have hx := abs_nonneg x
  have hd := abs_nonneg d
  have hu0 : u ≤ 0 := by
    have : 0 ≤ |d| * (1 + |x|) / (c - |d|) := by positivity
    rw [neg_div] at hu; linarith
  have hR : √(1 + x ^ 2 + u ^ 2) ≤ 1 + |x| - u := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_abs x]
  have hR0 := Real.sqrt_nonneg (1 + x ^ 2 + u ^ 2)
  have h1 : d * (√(1 + x ^ 2 + u ^ 2) * s) ≤ |d| * (1 + |x| - u) := by
    calc d * (√(1 + x ^ 2 + u ^ 2) * s) ≤ |d * (√(1 + x ^ 2 + u ^ 2) * s)| := le_abs_self _
      _ = |d| * (√(1 + x ^ 2 + u ^ 2) * s) := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hR0 hs0)]
      _ ≤ |d| * ((1 + |x| - u) * 1) := by gcongr; linarith
      _ = _ := by ring
  nlinarith
/-- The side at `(θ, x e₁ + σ u e₂)`. -/
theorem adsBTZSide_otherPt {c d σ : ℝ} (hσ : σ * σ = 1) (θ x u : ℝ) :
    adsBTZSide c d σ (adsBTZOtherPt θ x (σ * u)) ↔
      c * u + d * (√(1 + x ^ 2 + u ^ 2) * Real.sin θ) < 0 := by
  unfold adsBTZSide
  rw [adsBTZOtherPt_time, adsBTZOtherPt_space_one,
    show σ * (σ * u) = u by rw [← mul_assoc, hσ, one_mul],
    show (σ * u) ^ 2 = u ^ 2 by rw [mul_pow, sq σ, hσ, one_mul]]

/-- **A point of a side with `0 ≤ θ ≤ π` is joined to `θ < 0` inside `{θ < 0} ∪` side.** -/
theorem adsBTZSide_connect {c d σ : ℝ} (hc : |d| < c) (hσ : σ * σ = 1) {w : AdSCover 2}
    (h0 : 0 ≤ w.angle) (hπ : w.angle ≤ π) (hw : adsBTZSide c d σ w) :
    ∃ T : Set (AdSCover 2), IsPreconnected T ∧ w ∈ T ∧ (T ∩ {v | v.angle < 0}).Nonempty ∧
      T ⊆ {v | v.angle < 0} ∪ {v | adsBTZSide c d σ v} := by
  set θ := w.angle
  set x := w.space 0
  set u₀ := σ * w.space 1
  have hw' : adsBTZOtherPt θ x (σ * u₀) = w := by
    rw [show σ * u₀ = w.space 1 by simp only [u₀]; rw [← mul_assoc, hσ, one_mul]]
    exact adsBTZOtherPt_eta w
  obtain ⟨N, -, hN⟩ := adsBTZOther_side_far hc x
  set M := min u₀ N
  have hs0 : ∀ θ', 0 ≤ θ' → θ' ≤ π → 0 ≤ Real.sin θ' := fun θ' h1 h2 =>
    Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
  rw [← hw', adsBTZSide_otherPt hσ] at hw
  refine ⟨((fun u => adsBTZOtherPt θ x (σ * u)) '' Icc M u₀) ∪
      ((fun θ' => adsBTZOtherPt θ' x (σ * M)) '' Icc (-1) θ), ?_, ?_, ?_, ?_⟩
  · refine IsPreconnected.union (adsBTZOtherPt θ x (σ * M)) ⟨M, ⟨le_rfl, min_le_left _ _⟩, rfl⟩
      ⟨θ, ⟨by linarith, le_rfl⟩, rfl⟩ ?_ ?_
    · exact isPreconnected_Icc.image _
        ((continuous_adsBTZOtherPt_space θ x).comp (continuous_const.mul continuous_id)).continuousOn
    · exact isPreconnected_Icc.image _ (continuous_adsBTZOtherPt_angle x _).continuousOn
  · exact Or.inl ⟨u₀, ⟨min_le_left _ _, le_rfl⟩, hw'⟩
  · exact ⟨_, Or.inr ⟨-1, ⟨le_rfl, by linarith⟩, rfl⟩, show (-1 : ℝ) < 0 by norm_num⟩
  · rintro v (⟨u, ⟨hu1, hu2⟩, rfl⟩ | ⟨θ', ⟨h1, h2⟩, rfl⟩)
    · right
      show adsBTZSide c d σ (adsBTZOtherPt θ x (σ * u))
      rw [adsBTZSide_otherPt hσ]
      exact adsBTZOther_side_mono hc (hs0 θ h0 hπ) (Real.sin_le_one θ) hu2 hw
    · rcases lt_or_ge θ' 0 with h | h
      · exact Or.inl h
      · right
        show adsBTZSide c d σ (adsBTZOtherPt θ' x (σ * M))
        rw [adsBTZSide_otherPt hσ]
        exact hN M (min_le_right _ _) _ (hs0 θ' h (h2.trans hπ)) (Real.sin_le_one θ')

/-! ## 3. `W̄` and `D` -/

/-- `adsBTZLift ((±√(1 + b²), b), φ)` is the point `(0 or π, b e₁)`. -/
theorem adsBTZLift_edge (b φ : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    adsBTZLift ((ε * √(1 + b ^ 2), b), φ) = mk (Real.arccos ε) (b • eSp 0) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hb : 0 ≤ 1 + b ^ 2 := by positivity
  have hρ : adsBTZRho (ε * √(1 + b ^ 2), b) = 0 := by
    unfold adsBTZRho
    rw [mul_pow, hε2, one_mul, Real.sq_sqrt hb]; simp
  have hsp : (adsBTZAmb ((ε * √(1 + b ^ 2), b), φ)).2.2 = b • eSp 0 := by
    simp only [adsBTZAmb, hρ, zero_mul]
    ext i; fin_cases i <;> simp [eSp]
  have hr : adsRad (b • eSp 0 : EuclideanSpace ℝ (Fin 2)) = √(1 + b ^ 2) := by
    have h := adsRad_sq_two (b • eSp 0 : EuclideanSpace ℝ (Fin 2))
    have e0 : (b • eSp 0 : EuclideanSpace ℝ (Fin 2)) 0 = b := by simp [eSp]
    have e1 : (b • eSp 0 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [eSp]
    rw [e0, e1] at h
    rw [show 1 + b ^ 2 = 1 + b ^ 2 + 0 ^ 2 by ring, ← h, Real.sqrt_sq (adsRad_pos _).le]
  have hpos : 0 < √(1 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
  unfold adsBTZLift adsLiftE
  rw [hsp, hr]
  congr 1
  rw [show (adsBTZAmb ((ε * √(1 + b ^ 2), b), φ)).1 = ε * √(1 + b ^ 2) from rfl,
    mul_div_assoc, div_self hpos.ne', mul_one]

/-- **`c̃ ∪ c̃₊ ⊆ W̄`**: the points `(0, b e₁)` and `(π, b e₁)` are limits of points of `W`. -/
theorem adsBTZEdge_mem_closure_adsBTZW (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (b : ℝ) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) : mk (Real.arccos ε) (b • eSp 0) ∈ closure (adsBTZW φ₁ ζ) := by
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  set g : ℝ → AdSCover 2 := fun s => adsBTZLift ((s * (ε * √(1 + b ^ 2)), b), φ₁ + ζ / 2)
  have hg : Continuous g :=
    continuous_adsBTZLift.comp (((continuous_id.mul continuous_const).prodMk continuous_const).prodMk
      continuous_const)
  have hb : 0 ≤ 1 + b ^ 2 := by positivity
  have hmaps : MapsTo g (Ioo 0 1) (adsBTZW φ₁ ζ) := by
    intro s hs
    rw [adsBTZW_eq_image]
    refine ⟨((s * (ε * √(1 + b ^ 2)), b), φ₁ + ζ / 2), ⟨?_, ?_⟩, rfl⟩
    · show (s * (ε * √(1 + b ^ 2))) ^ 2 - b ^ 2 < 1
      rw [mul_pow, mul_pow, hε2, Real.sq_sqrt hb]
      have : s ^ 2 < 1 := by nlinarith [hs.1, hs.2]
      nlinarith
    · exact ⟨by linarith, by linarith⟩
  have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩
  have hg1 : g 1 = mk (Real.arccos ε) (b • eSp 0) := by
    simp only [g, one_mul]; exact adsBTZLift_edge b _ hε
  exact hg1 ▸ map_mem_closure hg h1 hmaps

/-- **The cut lies in `W̄`** (`ζ > 0`). -/
theorem adsBTZCut_subset_closure (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsBTZCut φ₁ ζ ⊆ closure (adsBTZW φ₁ ζ) := by
  have hP : ∀ φ, φ = φ₁ ∨ φ = φ₁ + ζ → adsBTZHalfPlane φ ⊆ closure (adsBTZW φ₁ ζ) := by
    rintro φ hφ w ⟨hw, hr⟩
    have := (closure_adsBTZW_inter φ₁ hζ).symm.subset ⟨hw, by
      rcases hφ with rfl | rfl <;> rw [hr] <;> constructor <;> linarith⟩
    exact this.1
  rintro w (((hc | hc) | hc) | hc)
  · rw [adsInstLift_eq_range] at hc
    obtain ⟨b, rfl⟩ := hc
    have := adsBTZEdge_mem_closure_adsBTZW φ₁ hζ b (Or.inl rfl)
    rwa [Real.arccos_one] at this
  · rw [adsConjGeod_adsInstLift_eq_range] at hc
    obtain ⟨b, rfl⟩ := hc
    have := adsBTZEdge_mem_closure_adsBTZW φ₁ hζ b (Or.inr rfl)
    rwa [Real.arccos_neg_one] at this
  · exact hP φ₁ (Or.inl rfl) hc
  · exact hP _ (Or.inr rfl) hc

/-- **`W̄` is the closed hull** (`ζ > 0`). -/
theorem closure_adsBTZW_eq_hull (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    closure (adsBTZW φ₁ ζ) = adsBTZWHull φ₁ ζ := by
  refine Subset.antisymm (closure_minimal (adsBTZW_subset_hull φ₁ ζ) (isClosed_adsBTZWHull φ₁ ζ))
    fun w hw => ?_
  by_cases hW : w ∈ adsBTZW φ₁ ζ
  · exact subset_closure hW
  · exact adsBTZCut_subset_closure φ₁ hζ (adsBTZWHull_diff_subset φ₁ ζ ⟨hw, hW⟩)

/-- **The other component `D := ũAdS₃ ∖ (W̄ ∪ c̃ ∪ c̃₊ ∪ P₁ ∪ P₂)`** (BBS l.1218), `W̄` the closure
of `W` in `ũAdS₃`. -/
def adsBTZOther (φ₁ ζ : ℝ) : Set (AdSCover 2) := (closure (adsBTZW φ₁ ζ) ∪ adsBTZCut φ₁ ζ)ᶜ

/-- `D = W̄ᶜ` (`ζ > 0`). -/
theorem adsBTZOther_eq (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsBTZOther φ₁ ζ = (closure (adsBTZW φ₁ ζ))ᶜ := by
  rw [adsBTZOther, union_eq_left.2 (adsBTZCut_subset_closure φ₁ hζ)]

/-- **`D` is open.** -/
theorem isOpen_adsBTZOther (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : IsOpen (adsBTZOther φ₁ ζ) := by
  rw [adsBTZOther_eq φ₁ hζ]; exact isClosed_closure.isOpen_compl

/-- **`D` in coordinates**: `θ < 0`, or `θ > π`, or below `P₁` (`t + y₂ < e^{2φ₁}(t − y₂)`), or
above `P₂` (`e^{2(φ₁+ζ)}(t − y₂) < t + y₂`). -/
theorem mem_adsBTZOther_iff (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (w : AdSCover 2) :
    w ∈ adsBTZOther φ₁ ζ ↔ w.angle < 0 ∨ π < w.angle ∨
      adsBTZSide (1 + Real.exp (2 * φ₁)) (1 - Real.exp (2 * φ₁)) 1 w ∨
      adsBTZSide (1 + Real.exp (2 * (φ₁ + ζ))) (Real.exp (2 * (φ₁ + ζ)) - 1) (-1) w := by
  rw [adsBTZOther_eq φ₁ hζ, closure_adsBTZW_eq_hull φ₁ hζ, mem_compl_iff, adsBTZWHull,
    mem_setOf_eq]
  unfold adsBTZSide
  constructor
  · intro h
    by_contra hn; push Not at hn
    exact h ⟨hn.1, hn.2.1, by linarith [hn.2.2.1], by linarith [hn.2.2.2]⟩
  · rintro (h | h | h | h) ⟨h1, h2, h3, h4⟩ <;> linarith

/-! ## 4. `D` is connected; the two components -/

/-- `|1 − k|, |k − 1| < 1 + k` for `k > 0`. -/
theorem adsBTZOther_abs_lt {k : ℝ} (hk : 0 < k) : |1 - k| < 1 + k ∧ |k - 1| < 1 + k := by
  refine ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

/-- **`D` is connected** (`ζ > 0`): the slabs `θ < 0` and `θ > π` are joined by a line
`{y = (0, N)}` below `P₁`, and every point below `P₁` or above `P₂` is joined to `θ < 0` by moving
`y₂` away from `E`, then `θ` down. -/
theorem isConnected_adsBTZOther (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) : IsConnected (adsBTZOther φ₁ ζ) := by
  have hk₁ := adsBTZOther_abs_lt (Real.exp_pos (2 * φ₁))
  have hk₂ := adsBTZOther_abs_lt (Real.exp_pos (2 * (φ₁ + ζ)))
  have hA : {w : AdSCover 2 | w.angle < 0} ⊆ adsBTZOther φ₁ ζ := fun w hw =>
    (mem_adsBTZOther_iff φ₁ hζ w).2 (Or.inl hw)
  have hB : {w : AdSCover 2 | π < w.angle} ⊆ adsBTZOther φ₁ ζ := fun w hw =>
    (mem_adsBTZOther_iff φ₁ hζ w).2 (Or.inr (Or.inl hw))
  obtain ⟨N, -, hN⟩ := adsBTZOther_side_far hk₁.1 0
  set L := range fun θ : ℝ => adsBTZOtherPt θ 0 (1 * N)
  have hL : L ⊆ adsBTZOther φ₁ ζ := by
    rintro _ ⟨θ, rfl⟩
    rcases lt_or_ge θ 0 with h | h
    · exact hA h
    rcases lt_or_ge π θ with h' | h'
    · exact hB h'
    refine (mem_adsBTZOther_iff φ₁ hζ _).2 (Or.inr (Or.inr (Or.inl ?_)))
    rw [adsBTZSide_otherPt (by norm_num)]
    exact hN N le_rfl _ (Real.sin_nonneg_of_nonneg_of_le_pi h h') (Real.sin_le_one θ)
  set C := ({w : AdSCover 2 | w.angle < 0} ∪ L) ∪ {w : AdSCover 2 | π < w.angle}
  have hCD : C ⊆ adsBTZOther φ₁ ζ := union_subset (union_subset hA hL) hB
  have hC : IsPreconnected C := by
    refine IsPreconnected.union (adsBTZOtherPt (π + 1) 0 (1 * N)) (Or.inr ⟨π + 1, rfl⟩)
      (show π < π + 1 by linarith) ?_ (isPreconnected_adsCover_angle_gt π)
    exact IsPreconnected.union (adsBTZOtherPt (-1) 0 (1 * N)) (show (-1 : ℝ) < 0 by norm_num)
      ⟨-1, rfl⟩ isPreconnected_adsCover_angle_neg
      (isPreconnected_range (continuous_adsBTZOtherPt_angle 0 _))
  set x₀ : AdSCover 2 := adsBTZOtherPt (-1) 0 0
  have hx₀ : x₀ ∈ C := Or.inl (Or.inl (show (-1 : ℝ) < 0 by norm_num))
  refine ⟨⟨x₀, hCD hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
  have key : ∀ T : Set (AdSCover 2), IsPreconnected T → y ∈ T →
      (T ∩ {v | v.angle < 0}).Nonempty → T ⊆ adsBTZOther φ₁ ζ →
      ∃ t ⊆ adsBTZOther φ₁ ζ, x₀ ∈ t ∧ y ∈ t ∧ IsPreconnected t := by
    rintro T hT hyT ⟨v, hvT, hv⟩ hTD
    exact ⟨T ∪ C, union_subset hTD hCD, Or.inr hx₀, Or.inl hyT,
      IsPreconnected.union v hvT (Or.inl (Or.inl hv)) hT hC⟩
  rcases lt_or_ge y.angle 0 with h0 | h0
  · exact ⟨C, hCD, hx₀, Or.inl (Or.inl h0), hC⟩
  rcases lt_or_ge π y.angle with hπ | hπ
  · exact ⟨C, hCD, hx₀, Or.inr hπ, hC⟩
  rcases (mem_adsBTZOther_iff φ₁ hζ y).1 hy with h | h | h | h
  · exact absurd h (not_lt.2 h0)
  · exact absurd h (not_lt.2 hπ)
  · obtain ⟨T, hT, hyT, hTn, hTs⟩ := adsBTZSide_connect hk₁.1 (by norm_num) h0 hπ h
    refine key T hT hyT hTn (hTs.trans (union_subset hA fun v hv => ?_))
    exact (mem_adsBTZOther_iff φ₁ hζ v).2 (Or.inr (Or.inr (Or.inl hv)))
  · obtain ⟨T, hT, hyT, hTn, hTs⟩ := adsBTZSide_connect hk₂.2 (by norm_num) h0 hπ h
    refine key T hT hyT hTn (hTs.trans (union_subset hA fun v hv => ?_))
    exact (mem_adsBTZOther_iff φ₁ hζ v).2 (Or.inr (Or.inr (Or.inr hv)))

/-- **The complement of the cut is `W ⊔ D`.** -/
theorem compl_adsBTZCut_eq (φ₁ ζ : ℝ) :
    (adsBTZCut φ₁ ζ)ᶜ = adsBTZW φ₁ ζ ∪ adsBTZOther φ₁ ζ ∧
      Disjoint (adsBTZW φ₁ ζ) (adsBTZOther φ₁ ζ) := by
  refine ⟨Subset.antisymm (fun x hx => ?_) (union_subset (adsBTZW_subset_compl_cut φ₁ ζ)
    fun x hx => fun h => hx (Or.inr h)), ?_⟩
  · by_cases hxc : x ∈ closure (adsBTZW φ₁ ζ)
    · by_cases hxW : x ∈ adsBTZW φ₁ ζ
      · exact Or.inl hxW
      · exact absurd (frontier_adsBTZW_subset φ₁ ζ
          (by rw [(isOpen_adsBTZW φ₁ ζ).frontier_eq]; exact ⟨hxc, hxW⟩)) hx
    · exact Or.inr fun h => h.elim hxc hx
  · rw [Set.disjoint_left]
    exact fun x hx hD => hD (Or.inl (subset_closure hx))

/-- **`D` is the connected component in the complement of the cut of each of its points.** -/
theorem connectedComponentIn_adsBTZCut_other {φ₁ ζ : ℝ} (hζ : 0 < ζ) {w : AdSCover 2}
    (hw : w ∈ adsBTZOther φ₁ ζ) :
    connectedComponentIn (adsBTZCut φ₁ ζ)ᶜ w = adsBTZOther φ₁ ζ := by
  obtain ⟨hc, hdisj⟩ := compl_adsBTZCut_eq φ₁ ζ
  have hsub : adsBTZOther φ₁ ζ ⊆ (adsBTZCut φ₁ ζ)ᶜ := by rw [hc]; exact subset_union_right
  refine Subset.antisymm ?_ ((isConnected_adsBTZOther φ₁ hζ).isPreconnected.subset_connectedComponentIn
    hw hsub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_adsBTZOther φ₁ hζ) (isOpen_adsBTZW φ₁ ζ) hdisj.symm ?_
    ⟨w, mem_connectedComponentIn (hsub hw), hw⟩
  rw [union_comm, ← hc]; exact connectedComponentIn_subset _ _

/-- **The cut has exactly two complementary components, `W` and `D`.** -/
theorem components_compl_adsBTZCut (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    (fun x => connectedComponentIn (adsBTZCut φ₁ ζ)ᶜ x) '' (adsBTZCut φ₁ ζ)ᶜ =
      {adsBTZW φ₁ ζ, adsBTZOther φ₁ ζ} ∧ adsBTZW φ₁ ζ ≠ adsBTZOther φ₁ ζ := by
  obtain ⟨hc, hdisj⟩ := compl_adsBTZCut_eq φ₁ ζ
  obtain ⟨w, hw⟩ := (isConnected_adsBTZW φ₁ hζ).nonempty
  obtain ⟨v, hv⟩ := (isConnected_adsBTZOther φ₁ hζ).nonempty
  refine ⟨Subset.antisymm ?_ ?_, fun h => hdisj.ne_of_mem hw (h ▸ hw) rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hc] at hx
    rcases hx with hx | hx
    · exact Or.inl (connectedComponentIn_adsBTZCut hx)
    · exact Or.inr (connectedComponentIn_adsBTZCut_other hζ hx)
  · rintro _ (rfl | rfl)
    · exact ⟨w, adsBTZW_subset_compl_cut φ₁ ζ hw, connectedComponentIn_adsBTZCut hw⟩
    · exact ⟨v, by rw [hc]; exact Or.inr hv, connectedComponentIn_adsBTZCut_other hζ hv⟩

/-! ## 5. The futures, `D ∩ E`, the faces -/

/-- **`D ⊇ I⁺(c̃₊) ∪ I⁻(c̃)`** (l.1218–1219, « containing the future of `c₊` and the past of `c` »):
the angle increases strictly along a chronological relation, so `I⁺(c̃₊) ⊆ {θ > π}` and
`I⁻(c̃) ⊆ {θ < 0}`. -/
theorem iplus_iminus_subset_adsBTZOther (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) ∪
        adsCoverCausality.Iminus ⊤ adsInstLift ⊆ adsBTZOther φ₁ ζ := by
  rintro w (⟨x, hx, hlt⟩ | ⟨x, hx, hlt⟩)
  · rw [adsConjGeod_adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := adsSphDist_lt_of_adsCoverCausality_lt hlt
    have h0 := adsSphDist_nonneg (mk π (b • eSp 0) : AdSCover 2) w
    refine (mem_adsBTZOther_iff φ₁ hζ w).2 (Or.inr (Or.inl ?_))
    have : (mk π (b • eSp 0) : AdSCover 2).angle = π := rfl
    linarith
  · rw [adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := adsSphDist_lt_of_adsCoverCausality_lt hlt
    have h0 := adsSphDist_nonneg w (adsGeodPt b)
    refine (mem_adsBTZOther_iff φ₁ hζ w).2 (Or.inl ?_)
    have : (adsGeodPt b).angle = 0 := rfl
    linarith

/-- **`D ∩ E = {φ < φ₁} ∪ {φ > φ₁ + ζ}`** in the rapidity coordinate. -/
theorem adsBTZOther_inter_domain (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsBTZOther φ₁ ζ ∩ adsGeodDomain =
      {w | w ∈ adsGeodDomain ∧ (adsRapidity w < φ₁ ∨ φ₁ + ζ < adsRapidity w)} := by
  ext w
  have hc := Set.ext_iff.1 (closure_adsBTZW_inter φ₁ hζ) w
  simp only [mem_inter_iff, mem_setOf_eq, mem_Icc] at hc
  rw [adsBTZOther_eq φ₁ hζ, mem_inter_iff, mem_compl_iff, mem_setOf_eq]
  constructor
  · rintro ⟨hn, hw⟩
    refine ⟨hw, ?_⟩
    by_contra h; push Not at h
    exact hn (hc.2 ⟨hw, h⟩).1
  · rintro ⟨hw, h⟩
    refine ⟨fun hcl => ?_, hw⟩
    have := (hc.1 ⟨hcl, hw⟩).2
    rcases h with h | h <;> linarith [this.1, this.2]

/-- **`P₁ ∪ P₂ ⊆ D̄`**: the faces the gluing of l.1222–1223 identifies lie in the closure of `D`. -/
theorem adsBTZHalfPlane_subset_closure_other (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsBTZHalfPlane φ₁ ∪ adsBTZHalfPlane (φ₁ + ζ) ⊆ closure (adsBTZOther φ₁ ζ) := by
  have hD : ∀ p : (ℝ × ℝ) × ℝ, p.1 ∈ adsBTZStrip → (p.2 < φ₁ ∨ φ₁ + ζ < p.2) →
      adsBTZLift p ∈ adsBTZOther φ₁ ζ := by
    intro p hp hr
    have h := adsBTZLift_spec hp
    have hrap : adsRapidity (adsBTZLift p) = p.2 := congrArg Prod.snd h.2
    have := (adsBTZOther_inter_domain φ₁ hζ).symm.subset ⟨h.1, by rw [hrap]; exact hr⟩
    exact this.1
  rintro w (⟨hw, hr⟩ | ⟨hw, hr⟩)
  · set g : ℝ → AdSCover 2 := fun s => adsBTZLift ((adsBTZCoord w).1, s)
    have hg : Continuous g := continuous_adsBTZLift.comp (continuous_const.prodMk continuous_id)
    have hgw : g (adsRapidity w) = w := adsBTZLift_adsBTZCoord hw
    have hmaps : MapsTo g (Iio φ₁) (adsBTZOther φ₁ ζ) := fun s hs =>
      hD _ (adsBTZCoord_mem hw) (Or.inl hs)
    have hcl : adsRapidity w ∈ closure (Iio φ₁) := by rw [closure_Iio' (nonempty_Iio (a := φ₁)), hr]; exact (le_refl φ₁ : φ₁ ≤ φ₁)
    rw [← hgw]; exact map_mem_closure hg hcl hmaps
  · set g : ℝ → AdSCover 2 := fun s => adsBTZLift ((adsBTZCoord w).1, s)
    have hg : Continuous g := continuous_adsBTZLift.comp (continuous_const.prodMk continuous_id)
    have hgw : g (adsRapidity w) = w := adsBTZLift_adsBTZCoord hw
    have hmaps : MapsTo g (Ioi (φ₁ + ζ)) (adsBTZOther φ₁ ζ) := fun s hs =>
      hD _ (adsBTZCoord_mem hw) (Or.inr hs)
    have hcl : adsRapidity w ∈ closure (Ioi (φ₁ + ζ)) := by
      rw [closure_Ioi, hr]; exact (le_refl (φ₁ + ζ) : φ₁ + ζ ≤ φ₁ + ζ)
    rw [← hgw]; exact map_mem_closure hg hcl hmaps

/-- **The frontier of `D` lies in the cut.** -/
theorem frontier_adsBTZOther_subset (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    frontier (adsBTZOther φ₁ ζ) ⊆ adsBTZCut φ₁ ζ := by
  rw [adsBTZOther_eq φ₁ hζ, frontier_compl]
  exact frontier_closure_subset.trans (frontier_adsBTZW_subset φ₁ ζ)

/-- **`I⁺(c̃₊) ∪ I⁻(c̃)` misses `E`**: there `0 < θ < π`, while `I⁺(c̃₊) ⊆ {θ > π}` and
`I⁻(c̃) ⊆ {θ < 0}`. With `GX.adsBTZOther_inter_domain`, `D` is strictly larger than
`I⁺(c̃₊) ∪ I⁻(c̃)` (`GX.adsBTZOther_instance`). -/
theorem adsGeodDomain_disjoint_iplus_iminus :
    Disjoint adsGeodDomain (adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) ∪
        adsCoverCausality.Iminus ⊤ adsInstLift) := by
  rw [Set.disjoint_left]
  intro w hw hI
  have hθ := (mem_adsGeodDomain_iff w).1 hw
  rcases hI with ⟨x, hx, hlt⟩ | ⟨x, hx, hlt⟩
  · rw [adsConjGeod_adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := adsSphDist_lt_of_adsCoverCausality_lt hlt
    have h0 := adsSphDist_nonneg (mk π (b • eSp 0) : AdSCover 2) w
    have : (mk π (b • eSp 0) : AdSCover 2).angle = π := rfl
    linarith [hθ.2.1]
  · rw [adsInstLift_eq_range] at hx
    obtain ⟨b, rfl⟩ := hx
    have h := adsSphDist_lt_of_adsCoverCausality_lt hlt
    have h0 := adsSphDist_nonneg w (adsGeodPt b)
    have : (adsGeodPt b).angle = 0 := rfl
    linarith [hθ.1]

/-! ## 6. An instance and the statement in one piece -/

/-- **Instance** (`φ₁ = 0`, `ζ = 1`): the point `(4, 0)` lies in `I⁺(c̃₊)` (above `(π, 0) ∈ c̃₊`)
and in `D`; the points of `E` of coordinates `((0, 0), 2)` (above `P₂`) and `((0, 0), −1)` (below
`P₁`) lie in `D`, the first outside `I⁺(c̃₊) ∪ I⁻(c̃)`, the point `((0, 0), 1/2)` of `W` does not, and `D` is the component of
`((0, 0), 2)` in the complement of the cut. -/
theorem adsBTZOther_instance :
    (mk 4 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) ∧
      (mk 4 0 : AdSCover 2) ∈ adsBTZOther 0 1 ∧
      adsBTZLift ((0, 0), 2) ∈ adsBTZOther 0 1 ∧
      adsBTZLift ((0, 0), 2) ∉ adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) ∪
        adsCoverCausality.Iminus ⊤ adsInstLift ∧
      adsBTZLift ((0, 0), -1) ∈ adsBTZOther 0 1 ∧
      adsBTZLift ((0, 0), 1 / 2) ∉ adsBTZOther 0 1 ∧
      connectedComponentIn (adsBTZCut 0 1)ᶜ (adsBTZLift ((0, 0), 2)) = adsBTZOther 0 1 := by
  have h4 : (mk 4 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) := by
    have hz : (mk π 0 : AdSCover 2) ∈ adsConjGeod adsInstLift := by
      rw [adsConjGeod_adsInstLift_eq_range]; exact ⟨0, by simp⟩
    have hd : adsSphDist (mk π 0 : AdSCover 2) (mk 4 0) = 0 := by
      have hc := cos_adsSphDist_adsCentre 1 (mk 4 0 : AdSCover 2)
      have he : adsCentre (d := 2) 1 = mk π 0 := by simp [adsCentre]
      rw [he, show (mk 4 0 : AdSCover 2).space = 0 from rfl, adsRad_zero, inv_one] at hc
      have h0 := adsSphDist_nonneg (mk π 0 : AdSCover 2) (mk 4 0)
      have h1 := adsSphDist_le_pi (mk π 0 : AdSCover 2) (mk 4 0)
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 hc
    have hm : (mk 4 0 : AdSCover 2) ∈ adsCoverCausality.Iplus ⊤ {(mk π 0 : AdSCover 2)} := by
      rw [iplus_adsCover]
      show adsSphDist (mk π 0 : AdSCover 2) (mk 4 0) < (4 : ℝ) - π
      rw [hd]; linarith [Real.pi_lt_d2]
    obtain ⟨x, hx, hlt⟩ := hm
    rw [mem_singleton_iff] at hx
    exact ⟨x, hx ▸ hz, hlt⟩
  have hE : ∀ φ : ℝ, φ < 0 ∨ 0 + 1 < φ → adsBTZLift ((0, 0), φ) ∈ adsBTZOther 0 1 := by
    intro φ hφ
    obtain ⟨hvE, hvr⟩ := adsBTZLift_mem_halfPlane φ
    exact ((adsBTZOther_inter_domain 0 one_pos).symm.subset ⟨hvE, by rw [hvr]; exact hφ⟩).1
  have h2 := hE 2 (Or.inr (by norm_num))
  refine ⟨h4, iplus_iminus_subset_adsBTZOther 0 one_pos (Or.inl h4), h2,
    Set.disjoint_left.1 adsGeodDomain_disjoint_iplus_iminus (adsBTZLift_mem_halfPlane 2).1,
    hE (-1) (Or.inl (by norm_num)), fun h => ?_, connectedComponentIn_adsBTZCut_other one_pos h2⟩
  have hW : adsBTZLift ((0, 0), 1 / 2) ∈ adsBTZW 0 1 := by
    rw [adsBTZW_eq_image]
    exact ⟨_, ⟨by simp [adsBTZStrip], by norm_num, by norm_num⟩, rfl⟩
  exact (compl_adsBTZCut_eq 0 1).2.ne_of_mem hW h rfl

/-- **BBS § 3.7, l.1216–1219, the other component `D`**, at the geodesic of record, `ζ > 0`:
`D = ũAdS₃ ∖ (W̄ ∪ c̃ ∪ c̃₊ ∪ P₁ ∪ P₂)` is open and connected; the complement of the cut is
`W ⊔ D`, so its connected components are exactly `W` and `D`, two distinct sets, and `D` is the
component of each of its points; `D ⊇ I⁺(c̃₊) ∪ I⁻(c̃)`; `D ∩ E = {φ < φ₁} ∪ {φ > φ₁ + ζ}`;
`P₁ ∪ P₂ ⊆ D̄`; the frontier of `D` lies in the cut; and `W̄` is the closed hull. -/
theorem adsBTZOtherComponent_printed (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    IsOpen (adsBTZOther φ₁ ζ) ∧ IsConnected (adsBTZOther φ₁ ζ) ∧
    (adsBTZCut φ₁ ζ)ᶜ = adsBTZW φ₁ ζ ∪ adsBTZOther φ₁ ζ ∧
    Disjoint (adsBTZW φ₁ ζ) (adsBTZOther φ₁ ζ) ∧
    (fun x => connectedComponentIn (adsBTZCut φ₁ ζ)ᶜ x) '' (adsBTZCut φ₁ ζ)ᶜ =
      {adsBTZW φ₁ ζ, adsBTZOther φ₁ ζ} ∧
    adsBTZW φ₁ ζ ≠ adsBTZOther φ₁ ζ ∧
    (∀ w ∈ adsBTZOther φ₁ ζ, connectedComponentIn (adsBTZCut φ₁ ζ)ᶜ w = adsBTZOther φ₁ ζ) ∧
    adsCoverCausality.Iplus ⊤ (adsConjGeod adsInstLift) ∪
      adsCoverCausality.Iminus ⊤ adsInstLift ⊆ adsBTZOther φ₁ ζ ∧
    adsBTZOther φ₁ ζ ∩ adsGeodDomain =
      {w | w ∈ adsGeodDomain ∧ (adsRapidity w < φ₁ ∨ φ₁ + ζ < adsRapidity w)} ∧
    adsBTZHalfPlane φ₁ ∪ adsBTZHalfPlane (φ₁ + ζ) ⊆ closure (adsBTZOther φ₁ ζ) ∧
    frontier (adsBTZOther φ₁ ζ) ⊆ adsBTZCut φ₁ ζ ∧
    closure (adsBTZW φ₁ ζ) = adsBTZWHull φ₁ ζ :=
  ⟨isOpen_adsBTZOther φ₁ hζ, isConnected_adsBTZOther φ₁ hζ, (compl_adsBTZCut_eq φ₁ ζ).1,
    (compl_adsBTZCut_eq φ₁ ζ).2, (components_compl_adsBTZCut φ₁ hζ).1,
    (components_compl_adsBTZCut φ₁ hζ).2, fun _ hw => connectedComponentIn_adsBTZCut_other hζ hw,
    iplus_iminus_subset_adsBTZOther φ₁ hζ, adsBTZOther_inter_domain φ₁ hζ,
    adsBTZHalfPlane_subset_closure_other φ₁ hζ, frontier_adsBTZOther_subset φ₁ hζ,
    closure_adsBTZW_eq_hull φ₁ hζ⟩

end GX
