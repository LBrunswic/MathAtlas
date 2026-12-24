import Lorentz.FlrwHyperbolicModel.Cone
import Lorentz.FlrwHyperbolicModel.OneConnected
import Lorentz.ChronalPolygons

/-!
# The causality of the FLRW spacetimes with `K = -1`

Programme target T-loc-flrw-hyperbolic-model (`programme/roadmap.toml`; layer 3, model `flrw`), part 4. **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`, a text extraction.

> (`:117–119`) Clearly, FLRW spacetimes as defined above are globally hyperbolic.

For `J` an open interval and `a > 0` **continuous** on `J`:

* `flrw_hyp_le_iff_image`, `flrw_hyp_lt_iff_image`: `≤_U`, `≪_U` are Minkowski's in the image of `U`, for every open `U` (`exists_opens_image`); `flrw_hyp_le_iff_minkowski`, `flrw_hyp_lt_iff_minkowski`: for the whole
  spacetime they are Minkowski's `≤`, `≪` of the image points.
* **`flrw_hyp_le_iff`**, **`flrw_hyp_lt_iff`**: `(s, p) ≪ (t, q)` if and only if `s < t` and `C(p, q) < cosh ∫_s^t dt'/a`, `C = hypCosh` the `cosh` of the distance; `≤` with large inequalities.
* **`flrw_hyp_globallyHyperbolic`**; **`flrw_hyp_isCauchySurface`**, `flrw_hyp_isCauchyHypersurface`: every slice is a Cauchy surface, for ETT and in the sense of Definition 2.12 of 1507.00601; `image_slice`: they are the hyperboloids
  `|X| = ρ(t)`.
* **`flrw_hyp_futureOneConnected`**: future one-connected in ETT's sense; `coneBand_futureOneConnected`: so is a band of the light cone. (Sbierski's sense: `FlrwHyperbolicModel.OneConnected`.)
* `isBoundedEmbedding_hyp`: `x ↦ (log √(1 + |x|²), x/√(1 + |x|²))` is a closed embedding of hyperbolic space in a Euclidean space that does not increase lengths.
* `IsLocallyClosedLE.of_isCausalIso`: the local closedness of `≤` is carried by a causal isomorphism.

## The proofs

Diamonds are Minkowski's, by causal convexity. For the slices, `HasBoundedFibres.isCauchySurface` with the closed embedding above; the local closedness of `≤`, which `flrwTime_isCauchySurface` takes from a metric of class
C², comes here from the light cone. For ETT's one-connectedness the spacetime is compared with the one of scale factor `t` on `ρ(J)`, smooth, by the same band.

## Hypothesis checklist

| paper | here |
|---|---|
| `a` of class C² on `]0, ∞[` | ⚠ weakened: continuous on an open interval |
| `a → 0` | ⚠ weakened: not used |
| dimension `d ≥ 2` | ⚠ weakened: finite, for global hyperbolicity, the slices and ETT's one-connectedness, and `d ≥ 1` for `flrw_hyp_isCauchyHypersurface`; any for the relations |

## SCOPE (disclosed)

* `J` is an interval. `flrw_hyp_futureOneConnected_of_c2` is for any open set of times, `a` of class C².
* The relations are proved with `hypCosh`. That it is `cosh` of the Riemannian distance `d` is not proved; around any point it is `cosh r`, `r` the radial coordinate (`hypCosh_hypPolarMap`).
* For the whole light cone of `ℝ^{1+d}`, `d ≥ 1`, lean-causal has the global hyperbolicity and the hyperboloid as a Cauchy surface: `Causal.Flat.rem22_cone`. The bands are not there.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Function Filter
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-- The local closedness of `≤` is carried by a causal isomorphism. -/
theorem IsLocallyClosedLE.of_isCausalIso {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N] {C : Causal.Causality M} {D : Causal.Causality N} {e : M ≃ₜ N}
    (h : Causal.IsCausalIso C D e) (hD : IsLocallyClosedLE D) : IsLocallyClosedLE C := fun x ↦ by
  obtain ⟨V, hx, hV⟩ := hD (e x)
  have hU : e.opensCongr (e.symm.opensCongr V) = V := Causal.opensCongr_symm_opensCongr e V
  have hmem : ∀ z, z ∈ e.symm.opensCongr V ↔ e z ∈ V := fun z ↦ by rw [← Causal.mem_opensCongr e, hU]
  have hle : ∀ y z, C.le (e.symm.opensCongr V) y z ↔ D.le V (e y) (e z) := fun y z ↦ by rw [(Causal.isCausalIso_iff.1 h _ y z).1, hU]
  refine ⟨e.symm.opensCongr V, (hmem x).2 hx, fun a ha b hb hab ↦ (hle a b).2 (hV _ ((hmem a).1 ha) _ ((hmem b).1 hb) ?_)⟩
  exact map_mem_closure (f := fun p : M × M ↦ (e p.1, e p.2)) (by fun_prop) hab fun p hp ↦ (hle _ _).1 hp

namespace WarpedProduct

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ### The light cones in polar coordinates -/

theorem sq_sub_sq_smul_hypPoint (r s : ℝ) (x y : V) : (s * hypW y - r * hypW x) ^ 2 - ‖s • y - r • x‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * hypCosh x y := by
  have h1 := hypW_sq x
  have h2 := hypW_sq y
  rw [← real_inner_self_eq_norm_sq, inner_sub_sub_self]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm x y, hypCosh]
  linear_combination r ^ 2 * h1 + s ^ 2 * h2

theorem le_of_norm_smul_sub_le {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {x y : V} (h : ‖s • y - r • x‖ ≤ s * hypW y - r * hypW x) : r ≤ s := by
  have h1 := (coneNorm_le (X := r • hypPoint x) (Y := s • hypPoint y) (smul_hypPoint_mem_cone hr x) h).2
  rwa [coneNorm_smul_hypPoint hr, coneNorm_smul_hypPoint hs] at h1

/-- `s ι(y)` is in the closed future cone of `r ι(x)`: `r ≤ s` and `2 r s C(x, y) ≤ r² + s²`. -/
theorem norm_smul_sub_le_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : V) :
    ‖s • y - r • x‖ ≤ s * hypW y - r * hypW x ↔ r ≤ s ∧ 2 * r * s * hypCosh x y ≤ r ^ 2 + s ^ 2 := by
  have h0 := sq_sub_sq_smul_hypPoint r s x y
  constructor
  · intro h
    exact ⟨le_of_norm_smul_sub_le hr hs h, by linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]⟩
  · rintro ⟨h1, h2⟩
    have h3 : ‖s • y - r • x‖ ≤ |s * hypW y - r * hypW x| := by
      rw [← abs_of_nonneg (norm_nonneg (s • y - r • x))]
      exact sq_le_sq.1 (by linarith)
    rcases le_total 0 (s * hypW y - r * hypW x) with h4 | h4
    · rwa [abs_of_nonneg h4] at h3
    · rw [abs_of_nonpos h4, neg_sub, norm_sub_rev] at h3
      obtain rfl : r = s := h1.antisymm (le_of_norm_smul_sub_le hs hr h3)
      have h5 : hypCosh x y ≤ 1 := by
        have := mul_pos hr hr
        nlinarith
      obtain rfl := hypCosh_eq_one_iff.1 (h5.antisymm (one_le_hypCosh x y))
      simp

theorem norm_smul_sub_lt_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : V) :
    ‖s • y - r • x‖ < s * hypW y - r * hypW x ↔ r < s ∧ 2 * r * s * hypCosh x y < r ^ 2 + s ^ 2 := by
  have h0 := sq_sub_sq_smul_hypPoint r s x y
  have hC := one_le_hypCosh x y
  have hrs := mul_pos hr hs
  constructor
  · intro h
    have h1 := le_of_norm_smul_sub_le hr hs h.le
    have h2 : 2 * r * s * hypCosh x y < r ^ 2 + s ^ 2 := by linarith [pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero]
    refine ⟨lt_of_le_of_ne h1 ?_, h2⟩
    rintro rfl
    nlinarith
  · rintro ⟨h1, h2⟩
    refine lt_of_le_of_ne ((norm_smul_sub_le_iff hr hs x y).2 ⟨h1.le, h2.le⟩) fun h ↦ ?_
    rw [h, sub_self] at h0
    linarith

/-! ### The relations of the FLRW spacetime -/

section Flrw

variable {J : Opens ℝ} {a : ℝ → ℝ} {t₀ : ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t} (h₀ : t₀ ∈ J)

include hJ h₀

omit h₀ in
/-- The image of an open set is open. -/
theorem exists_opens_image (h₀ : t₀ ∈ J) (ha : ContinuousOn a J) (ha0 : ∀ t ∈ J, 0 < a t) (U : Opens (J × V)) : ∃ W : Opens (ℝ × V), (W : Set (ℝ × V)) = coneMap a t₀ '' (U : Set (J × V)) := by
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  refine ⟨Causal.imageOpens ((coneDiffeo V hJ ha ha0 h₀ h0).toHomeomorph.opensCongr U), ?_⟩
  refine (congrArg (Subtype.val '' ·) (Causal.coe_opensCongr (coneDiffeo V hJ ha ha0 h₀ h0).toHomeomorph U)).trans ?_
  exact image_image _ _ _

/-- **`≤_U` is Minkowski's `≤` in the image of `U`**, for every open `U`, by `(t, x) ↦ ρ(t) (√(1 + |x|²), x)`; `a` continuous. -/
theorem flrw_hyp_le_iff_image {U : Opens (J × V)} {W : Opens (ℝ × V)} (hW : (W : Set (ℝ × V)) = coneMap a t₀ '' (U : Set (J × V))) (x y : J × V) :
    (flrwTime J (hypMetric V) ha ha0).causality.le U x y ↔ (minkowskiTime V).causality.le W (coneMap a t₀ x) (coneMap a t₀ y) := by
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  rw [(Causal.isCausalIso_iff.1 (coneDiffeo_isCausalIso (V := V) (hJ := hJ) (ha := ha) (ha0 := ha0) (h₀ := h₀) h0) U x y).1]
  refine ((minkowskiTime V).restrict_precausality_le_iff _ _ _).trans (iff_of_eq (congrArg (fun O ↦ (minkowskiTime V).precausality.le O (coneMap a t₀ x) (coneMap a t₀ y)) (Opens.ext ?_)))
  rw [hW]
  refine (congrArg (Subtype.val '' ·) (Causal.coe_opensCongr (coneDiffeo V hJ ha ha0 h₀ h0).toHomeomorph U)).trans ?_
  exact image_image _ _ _

/-- **`≪_U` is Minkowski's `≪` in the image of `U`.** -/
theorem flrw_hyp_lt_iff_image {U : Opens (J × V)} {W : Opens (ℝ × V)} (hW : (W : Set (ℝ × V)) = coneMap a t₀ '' (U : Set (J × V))) (x y : J × V) :
    (flrwTime J (hypMetric V) ha ha0).causality.lt U x y ↔ (minkowskiTime V).causality.lt W (coneMap a t₀ x) (coneMap a t₀ y) := by
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  rw [(Causal.isCausalIso_iff.1 (coneDiffeo_isCausalIso (V := V) (hJ := hJ) (ha := ha) (ha0 := ha0) (h₀ := h₀) h0) U x y).2]
  refine ((minkowskiTime V).restrict_precausality_lt_iff _ _ _).trans (iff_of_eq (congrArg (fun O ↦ (minkowskiTime V).precausality.lt O (coneMap a t₀ x) (coneMap a t₀ y)) (Opens.ext ?_)))
  rw [hW]
  refine (congrArg (Subtype.val '' ·) (Causal.coe_opensCongr (coneDiffeo V hJ ha ha0 h₀ h0).toHomeomorph U)).trans ?_
  exact image_image _ _ _

theorem image_coneMap : (coneBand V (radiusInterval hJ ha ha0 h₀) : Set (ℝ × V)) = coneMap a t₀ '' ((⊤ : Opens (J × V)) : Set (J × V)) := by
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  ext X
  constructor
  · intro hX
    obtain ⟨z, hz⟩ := (coneDiffeo V hJ ha ha0 h₀ h0).surjective ⟨X, hX⟩
    exact ⟨z, trivial, congrArg Subtype.val hz⟩
  · rintro ⟨z, -, rfl⟩
    exact (coneDiffeo V hJ ha ha0 h₀ h0 z).2

theorem coneMap_mem_band (z : J × V) : coneMap a t₀ z ∈ (coneBand V (radiusInterval hJ ha ha0 h₀) : Set (ℝ × V)) := by
  rw [image_coneMap (V := V) (ha := ha) (ha0 := ha0) hJ h₀]
  exact mem_image_of_mem _ trivial

/-- **`≤` of the FLRW spacetime is `≤` of Minkowski space** at the image points: the band is causally convex. -/
theorem flrw_hyp_le_iff_minkowski (x y : J × V) :
    (flrwTime J (hypMetric V) ha ha0).causality.le ⊤ x y ↔ (minkowskiTime V).causality.le ⊤ (coneMap a t₀ x) (coneMap a t₀ y) := by
  have h1 := image_coneMap (V := V) (ha := ha) (ha0 := ha0) hJ h₀
  rw [flrw_hyp_le_iff_image hJ h₀ h1]
  exact ⟨fun h ↦ (minkowskiTime V).causality.le_mono le_top h, fun h ↦ Causal.Causality.le_of_causallyConvexIn
    (minkowskiTime V).causality_causallyArcConnected (coneBand_causallyConvexIn (V := V) ordConnected_radiusInterval) subset_rfl (coneMap_mem_band hJ h₀ x) (coneMap_mem_band hJ h₀ y) h⟩

/-- **`≪` of the FLRW spacetime is `≪` of Minkowski space** at the image points. -/
theorem flrw_hyp_lt_iff_minkowski (x y : J × V) :
    (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ x y ↔ (minkowskiTime V).causality.lt ⊤ (coneMap a t₀ x) (coneMap a t₀ y) := by
  have h1 := image_coneMap (V := V) (ha := ha) (ha0 := ha0) hJ h₀
  rw [flrw_hyp_lt_iff_image hJ h₀ h1]
  exact ⟨fun h ↦ (minkowskiTime V).causality.lt_mono le_top h, fun h ↦ Causal.Causality.lt_of_causallyConvexIn (minkowskiTime V).causality_causallyArcConnected
    (coneBand_causallyConvexIn (V := V) ordConnected_radiusInterval) (coneMap_mem_band hJ h₀ x) (coneMap_mem_band hJ h₀ y) h⟩

omit hJ h₀ in
theorem radius_sq_add_sq {r T : ℝ} : r ^ 2 + (r * Real.exp T) ^ 2 = 2 * r * (r * Real.exp T) * Real.cosh T := by
  rw [Real.cosh_eq, Real.exp_neg]
  have := (Real.exp_pos T).ne'
  field_simp
  ring

include ha ha0 in
theorem flrwRadius_eq_mul {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : flrwRadius a t₀ t = flrwRadius a t₀ s * Real.exp (flrwConformalTime a s t) := by
  rw [flrwRadius, flrwRadius, ← Real.exp_add, ← flrwConformalTime_sub hJ ha ha0 h₀ hs ht]; congr 1; ring

omit h₀ in
/-- **`(s, p) ≤ (t, q)` if and only if `s ≤ t` and `C(p, q) ≤ cosh ∫_s^t dt'/a`**, `C = hypCosh`, the `cosh` of the distance. -/
theorem flrw_hyp_le_iff (x y : J × V) : (flrwTime J (hypMetric V) ha ha0).causality.le ⊤ x y ↔ x.1 ≤ y.1 ∧ hypCosh x.2 y.2 ≤ Real.cosh (flrwConformalTime a x.1 y.1) := by
  have hr := flrwRadius_pos (a := a) (t₀ := x.1) x.1
  have hs := flrwRadius_pos (a := a) (t₀ := x.1) y.1
  rw [flrw_hyp_le_iff_minkowski hJ x.1.2, minkowskiTime_le_iff]
  refine (norm_smul_sub_le_iff hr hs x.2 y.2).trans (and_congr ((flrwRadius_strictMonoOn hJ ha ha0 x.1.2).le_iff_le x.1.2 y.1.2) ?_)
  rw [flrwRadius_eq_mul hJ (ha := ha) (ha0 := ha0) x.1.2 x.1.2 y.1.2, radius_sq_add_sq]
  exact mul_le_mul_iff_of_pos_left (mul_pos (mul_pos two_pos hr) (mul_pos hr (Real.exp_pos _)))

omit h₀ in
/-- **`(s, p) ≪ (t, q)` if and only if `s < t` and `C(p, q) < cosh ∫_s^t dt'/a`**, `C = hypCosh`: the distance of `p` and `q` is less than `∫_s^t dt'/a`. -/
theorem flrw_hyp_lt_iff (x y : J × V) : (flrwTime J (hypMetric V) ha ha0).causality.lt ⊤ x y ↔ x.1 < y.1 ∧ hypCosh x.2 y.2 < Real.cosh (flrwConformalTime a x.1 y.1) := by
  have hr := flrwRadius_pos (a := a) (t₀ := x.1) x.1
  have hs := flrwRadius_pos (a := a) (t₀ := x.1) y.1
  rw [flrw_hyp_lt_iff_minkowski hJ x.1.2, minkowskiTime_lt_iff]
  refine (norm_smul_sub_lt_iff hr hs x.2 y.2).trans (and_congr ((flrwRadius_strictMonoOn hJ ha ha0 x.1.2).lt_iff_lt x.1.2 y.1.2) ?_)
  rw [flrwRadius_eq_mul hJ (ha := ha) (ha0 := ha0) x.1.2 x.1.2 y.1.2, radius_sq_add_sq]
  exact mul_lt_mul_iff_of_pos_left (mul_pos (mul_pos two_pos hr) (mul_pos hr (Real.exp_pos _)))

omit hJ h₀ in
/-- **The slices are the hyperboloids** `{|X| = ρ(t)}` of the light cone. -/
theorem image_slice (t : J) : coneMap a t₀ '' {x : J × V | x.1 = t} = {X | ‖X.2‖ < X.1 ∧ coneNorm X = flrwRadius a t₀ t} := by
  ext X
  constructor
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨coneMap_mem_cone z, coneNorm_coneMap z⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(t, (coneNorm X)⁻¹ • X.2), rfl, ?_⟩
    change flrwRadius a t₀ t • hypPoint ((coneNorm X)⁻¹ • X.2) = X
    rw [← h2, hypPoint_inv_smul h1]

end Flrw

/-! ### A closed embedding in a Euclidean space -/

/-- The map `x ↦ (log √(1 + |x|²), x/√(1 + |x|²))`. -/
def hypEmb (x : V) : WithLp 2 (ℝ × V) := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm (Real.log (hypW x), (hypW x)⁻¹ • x)

theorem contDiff_hypEmb {n : ℕ∞ω} : ContDiff ℝ n (hypEmb (V := V)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm.contDiff.comp
    ((contDiff_hypW.log fun x ↦ (hypW_pos x).ne').prodMk ((contDiff_hypW.inv fun x ↦ (hypW_pos x).ne').smul contDiff_id))

theorem isClosedEmbedding_hypEmb : IsClosedEmbedding (hypEmb (V := V)) := by
  have hc : Continuous fun z : WithLp 2 (ℝ × V) ↦ Real.exp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V z).1 • (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V z).2 := by fun_prop
  refine LeftInverse.isClosedEmbedding (f := fun z : WithLp 2 (ℝ × V) ↦ Real.exp (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V z).1 • (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V z).2)
    (fun x ↦ ?_) hc (contDiff_hypEmb (n := 0)).continuous
  simp only [hypEmb, ContinuousLinearEquiv.apply_symm_apply, Real.exp_log (hypW_pos x)]
  rw [smul_inv_smul₀ (hypW_pos x).ne']

theorem norm_fderiv_hypEmb_le (x b : V) : ‖fderiv ℝ (hypEmb (V := V)) x b‖ ^ 2 ≤ hypForm x b b := by
  have hW := hypW_pos x
  have hW' := hW.ne'
  have d1 : HasFDerivAt (fun x : V ↦ (Real.log (hypW x), (hypW x)⁻¹ • x)) _ x :=
    ((hasFDerivAt_hypW x).log hW').prodMk (((hasDerivAt_inv hW').comp_hasFDerivAt x (hasFDerivAt_hypW x)).fun_smul (hasFDerivAt_id x))
  have d2 := ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm : (ℝ × V) →L[ℝ] WithLp 2 (ℝ × V)).hasFDerivAt.comp x d1
  have h1 : fderiv ℝ (hypEmb (V := V)) x b = (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ V).symm
      ((hypW x)⁻¹ * ((hypW x)⁻¹ * inner ℝ x b), (hypW x)⁻¹ • b + (-(hypW x ^ 2)⁻¹ * ((hypW x)⁻¹ * inner ℝ x b)) • x) := by
    rw [show fderiv ℝ (hypEmb (V := V)) x = _ from d2.fderiv]
    rfl
  have h2 : ‖x‖ ^ 2 = hypW x ^ 2 - 1 := by linarith [hypW_sq x]
  rw [h1, WithLp.prod_norm_sq_eq_of_L2]
  change ‖(hypW x)⁻¹ * ((hypW x)⁻¹ * inner ℝ x b)‖ ^ 2 + ‖(hypW x)⁻¹ • b + (-(hypW x ^ 2)⁻¹ * ((hypW x)⁻¹ * inner ℝ x b)) • x‖ ^ 2 ≤ _
  rw [Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, inner_add_add_self]
  simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm x b, h2]
  rw [hypForm_apply, ← hypW_sq, real_inner_self_eq_norm_sq]
  have h3 : inner ℝ x b ^ 2 ≤ (hypW x ^ 2 - 1) * ‖b‖ ^ 2 := by
    rw [← h2, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x b) 2
  have h4 := one_le_hypW x
  rw [← sub_nonneg]
  set W := hypW x
  set c := inner ℝ x b
  have h5 : 0 ≤ (W ^ 4 * ((W ^ 2 - 1) * ‖b‖ ^ 2 - c ^ 2) + c ^ 2) / W ^ 6 := by
    have := sub_nonneg.2 h3
    positivity
  refine h5.trans (le_of_eq ?_)
  field_simp
  ring

/-- **Hyperbolic space has a closed embedding in a Euclidean space that does not increase lengths.** -/
theorem isBoundedEmbedding_hyp : IsBoundedEmbedding (hypMetric V) (hypEmb (V := V)) 1 where
  isClosedEmbedding := isClosedEmbedding_hypEmb
  contMDiff := contDiff_hypEmb.contMDiff
  pos := one_pos
  bound q b := by
    rw [one_pow, one_mul]
    have h : diffAt (WithLp 2 (ℝ × V)) V (hypEmb (V := V)) q b = fderiv ℝ (hypEmb (V := V)) q b := congrArg (fun L : V →L[ℝ] WithLp 2 (ℝ × V) ↦ L b) mfderiv_eq_fderiv
    rw [h]; exact norm_fderiv_hypEmb_le q b

/-! ### Global hyperbolicity, Cauchy surfaces, ETT's one-connectedness -/

section Global

variable [FiniteDimensional ℝ V] {J : Opens ℝ} {a : ℝ → ℝ} (hJ : (J : Set ℝ).OrdConnected) {ha : ContinuousOn a J} {ha0 : ∀ t ∈ J, 0 < a t}

/-- A band of the light cone is globally hyperbolic. -/
theorem coneBand_globallyHyperbolic {K : Opens ℝ} (hK : (K : Set ℝ).OrdConnected) : ((minkowskiTime V).restrict (coneBand V K)).causality.GloballyHyperbolic := by
  rw [TimeOrientation.restrict_causality]
  exact Causal.Causality.globallyHyperbolic_toSubtype (.of_causallyConvexIn (minkowskiTime V).causality_causallyArcConnected
    (Causal.Causality.globallyHyperbolicOn_top.2 (minkowskiTime_globallyHyperbolic (F := V))) (coneBand_causallyConvexIn hK))

include hJ

/-- **`(J × ℍ, -dt² + a(t)² h)` is globally hyperbolic** in ETT's sense, which is O'Neill's; `a` continuous. -/
theorem flrw_hyp_globallyHyperbolic : (flrwTime J (hypMetric V) ha ha0).causality.GloballyHyperbolic := by
  rcases isEmpty_or_nonempty J with hE | ⟨⟨t₀, h₀⟩⟩
  · exact ⟨fun x ↦ (hE.false x.1).elim, fun x ↦ (hE.false x.1).elim⟩
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  exact (coneDiffeo_isCausalIso (V := V) (hJ := hJ) (ha := ha) (ha0 := ha0) (h₀ := h₀) h0).globallyHyperbolic_iff.2 (coneBand_globallyHyperbolic ordConnected_radiusInterval)

theorem flrw_hyp_isLocallyClosedLE : IsLocallyClosedLE (flrwTime J (hypMetric V) ha ha0).causality := by
  rcases isEmpty_or_nonempty J with hE | ⟨⟨t₀, h₀⟩⟩
  · exact fun x ↦ (hE.false x.1).elim
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  exact .of_isCausalIso (coneDiffeo_isCausalIso (V := V) (hJ := hJ) (ha := ha) (ha0 := ha0) (h₀ := h₀) h0)
    (isLocallyClosedLE_causality ((minkowski_isCkMetric V 2).restrict _) _)

/-- **Every slice `{t₀} × ℍ` is a Cauchy surface**, for the continuous causal curves (ETT's notion); `a` continuous. -/
theorem flrw_hyp_isCauchySurface (t₀ : J) : (flrwTime J (hypMetric V) ha ha0).causality.IsCauchySurface {x | x.1 = t₀} := by
  haveI : ProperSpace (WithLp 2 (ℝ × V)) := FiniteDimensional.proper ℝ _
  have hc := (flrw_hyp_globallyHyperbolic (V := V) (ha := ha) (ha0 := ha0) hJ).1
  exact (hasBoundedFibres_flrw isBoundedEmbedding_hyp hJ).isCauchySurface (flrwTime J (hypMetric V) ha ha0).causality_causallyArcConnected (lineTime.restrict J).causality_tarentin
    (lineTime_restrict_globallyHyperbolic hJ) (flrw_hyp_isLocallyClosedLE hJ) (lineTime.restrict J).causality_causallyArcConnected
    (fun x ↦ (Jplus_Jminus_ne_singleton hc x).1) (fun x ↦ (Jplus_Jminus_ne_singleton hc x).2) (flrwTime J (hypMetric V) ha ha0).causality_tarentin (lineTime_restrict_isCauchySurface hJ t₀)

/-- **Every slice is a Cauchy hypersurface in Sbierski's sense** (1507.00601, Definition 2.12), `d ≥ 1`; `a` continuous. -/
theorem flrw_hyp_isCauchyHypersurface (hd : 1 ≤ finrank ℝ V) (t₀ : J) : (flrwTime J (hypMetric V) ha ha0).IsCauchyHypersurface V (timeSlice (F := V) t₀) := by
  refine TimeOrientation.isCauchyHypersurface_of_isCauchySurface (by rw [finrank_prod, finrank_self]; omega) ?_
    (by rw [range_timeSlice]; exact flrw_hyp_isCauchySurface hJ t₀)
  exact (isSpacelikeHypersurface_timeSlice (h := hypMetric V) (ha := ha) (ha0 := ha0) t₀).isEmbeddedHypersurface (contMDiff_prodMk contMDiff_const contMDiff_id)
    (.of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (by unfold timeSlice; fun_prop))

omit hJ in
/-- **ETT's future one-connectedness for `a` of class C²**, `J` any open set of times. -/
theorem flrw_hyp_futureOneConnected_of_c2 (haC : ContDiffOn ℝ 2 a J) : (flrwTime J (hypMetric V) ha ha0).causality.FutureOneConnected :=
  flrwTime_futureOneConnected haC (isCkForm_hypMetric 2) (flrw_hyp_isFutureOneConnected _ _ one_ne_zero V)

omit [FiniteDimensional ℝ V] hJ in
/-- For `a(t) = t` and `t₀ = 1` the radius is `t`. -/
theorem flrwRadius_id {t : ℝ} (ht : 0 < t) : flrwRadius id 1 t = t := by
  simp only [flrwRadius, flrwConformalTime, id]
  rw [integral_inv_of_pos one_pos ht, div_one, Real.exp_log ht]

omit hJ in
/-- **A band `{|X| ∈ K}` of the light cone is future one-connected** in ETT's sense; `K` is an open interval of `]0, ∞[` that contains `1`. -/
theorem coneBand_futureOneConnected {K : Opens ℝ} (hK : (K : Set ℝ).OrdConnected) (hK0 : ∀ r ∈ K, 0 < r) (h1 : (1 : ℝ) ∈ K) :
    ((minkowskiTime V).restrict (coneBand V K)).causality.FutureOneConnected := by
  have ha : ContinuousOn (id : ℝ → ℝ) K := continuousOn_id
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) (id : ℝ → ℝ) K := contDiffOn_id
  have e : radiusInterval hK ha hK0 h1 = K := by
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩; rwa [flrwRadius_id (hK0 t ht)]
    · exact fun hr ↦ ⟨r, hr, flrwRadius_id (hK0 r hr)⟩
  have h2 := (coneDiffeo_isCausalIso (V := V) (hJ := hK) (ha := ha) (ha0 := hK0) (h₀ := h1) h0).futureOneConnected_iff.1 (flrw_hyp_futureOneConnected_of_c2 contDiffOn_id)
  rwa [e] at h2

/-- **`(J × ℍ, -dt² + a(t)² h)` is future one-connected in ETT's sense**, for every positive **continuous** `a` on the interval `J`. -/
theorem flrw_hyp_futureOneConnected : (flrwTime J (hypMetric V) ha ha0).causality.FutureOneConnected := by
  rcases isEmpty_or_nonempty J with hE | ⟨⟨t₀, h₀⟩⟩
  · exact fun x ↦ (hE.false x.1).elim
  have h0 : ContDiffOn ℝ ((0 : ℕ∞) : ℕ∞ω) a J := by simpa using ha
  exact (coneDiffeo_isCausalIso (V := V) (hJ := hJ) (ha := ha) (ha0 := ha0) (h₀ := h₀) h0).futureOneConnected_iff.2
    (coneBand_futureOneConnected ordConnected_radiusInterval (fun _ hr ↦ radiusInterval_pos hr) one_mem_radiusInterval)

end Global

end WarpedProduct

end Lorentz
