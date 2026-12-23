import Lorentz.Hypersurface.TimelikeCauchy
import Lorentz.Hypersurface.LocallyAcausal
import Lorentz.IsometryRigid.Examples

/-!
# Spacelike hyperplanes of Minkowski space, and what the time orientation is for

Target T-lor-hypersurfaces (`programme/roadmap.toml`), instances. No label is marked. `F` is a
finite-dimensional inner product space.

* `minkowski_graph_isSpacelikeHypersurface`: **the boosted slices** `{t = ⟨a, x⟩}`, `|a| < 1`, embedded by
  `x ↦ (⟨a, x⟩, x)`, are spacelike hypersurfaces of `ℝ × F`; `a = 0` is **`{t = 0}`**
  (`minkowski_slice_isSpacelikeHypersurface`).
* `minkowski_graph_unitNormal`: the future unit normal is `(1 - |a|²)^{-1/2} (1, a)`; it is **`∂_t`** for
  `{t = 0}` (`minkowski_slice_unitNormal`).
* `minkowski_slice_inner`: the induced metric of `{t = 0}` is the inner product of `F`.
* `minkowskiLevel`: the same slice `{t = c}` as a `RegularLevel` of the function `t`, a spacelike
  hypersurface (`minkowskiLevel_isSpacelikeHypersurface`), of unit normal `∂_t`
  (`minkowskiLevel_unitNormal`), acausal (`minkowskiLevel_isAcausalOn`).
* `hyperboloidLevel`: the hyperboloid `{t² - |x|² = 1, t > 0}`, a curved slice given by its equation, a
  spacelike hypersurface whose future unit normal is the position (`hyperboloidLevel_unitNormal`).
* `minkowski_eq_of_eqOn_slice`: a morphism of Minkowski space which is the identity on `{t = 0}` is the
  identity: an instance of Cor 3.2 with all its hypotheses discharged.
* `kink_cauchy`: the cone `{t = |x|/2}`, not smooth at `0` (`not_differentiableAt_kink`), is a Cauchy
  surface; `minkowski_eq_of_eqOn_kink`: Cor 3.2 along it, for the piecewise smooth timelike curves.
* `timeReflection_isometry_eqOn_ne`: `(t, x) ↦ (-t, x)` is isometric, is the identity on `{t = 0}`, and
  is not the identity: **the time orientation cannot be dropped** from the first-order step.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `F` finite-dimensional | ✓ carried where the unit normal or the rigidity is used, and by the dimension count |

## SCOPE (disclosed)

* The boosted slices are given as graphs, not as images of `{t = 0}` by `Lorentz.boost`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module ContinuousLinearMap
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The map `x ↦ (⟨a, x⟩, x)`, whose image is `{t = ⟨a, x⟩}`. -/
def graphMap (a : F) : F →L[ℝ] ℝ × F := (innerForm F a).prod (.id ℝ F)

@[simp] theorem graphMap_apply (a x : F) : graphMap a x = (inner ℝ a x, x) := rfl

theorem diffAt_graphMap (a x v : F) : diffAt (ℝ × F) F (graphMap a) x v = graphMap a v := by
  unfold diffAt
  rw [mfderiv_eq_fderiv, (graphMap a).fderiv]

/-- The time function `t` of Minkowski space. -/
theorem minkowski_hasGradient (z : ℝ × F) :
    (minkowski F).HasGradient (fun z : ℝ × F ↦ -z.1) z ((1, 0) : ℝ × F) := fun v ↦ by
  have h1 : HasFDerivAt (fun z : ℝ × F ↦ -z.1) (-(fst ℝ ℝ F)) z := hasFDerivAt_fst.neg
  rw [mfderiv_eq_fderiv, h1.fderiv]
  change minkowskiForm F (1, 0) v = -(v : ℝ × F).1
  simp

/-- `⟨a, v⟩² < |v|²` for `|a| < 1`. -/
theorem graph_pos {a v : F} (ha : ‖a‖ < 1) (hv : v ≠ 0) :
    0 < -(inner ℝ a v * inner ℝ a v) + inner ℝ v v := by
  rw [real_inner_self_eq_norm_sq]
  have h1 := abs_real_inner_le_norm a v
  have h2 : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h3 : |inner ℝ a v| < ‖v‖ := h1.trans_lt (by nlinarith)
  have h4 := sq_lt_sq' (neg_lt_of_abs_lt h3) (lt_of_abs_lt h3)
  nlinarith

section Finite

variable [FiniteDimensional ℝ F]

/-- **The boosted slice `{t = ⟨a, x⟩}`, `|a| < 1`, is a spacelike hypersurface.** -/
theorem minkowski_graph_isSpacelikeHypersurface {a : F} (ha : ‖a‖ < 1) :
    (minkowski F).IsSpacelikeHypersurface F (graphMap a) where
  contMDiff := (graphMap a).contDiff.contMDiff
  injective x y h := congrArg Prod.snd h
  finrank_add_one := by rw [finrank_prod, finrank_self, add_comm]
  val_pos x v hv := by
    change 0 < minkowskiForm F (diffAt (ℝ × F) F (graphMap a) x v) (diffAt (ℝ × F) F (graphMap a) x v)
    rw [diffAt_graphMap, minkowskiForm_apply, graphMap_apply]
    exact graph_pos ha hv

/-- **The future unit normal of the boosted slice** is `(1 - |a|²)^{-1/2} (1, a)`. -/
theorem minkowski_graph_unitNormal {a : F} (ha : ‖a‖ < 1) (x : F) :
    (minkowski_graph_isSpacelikeHypersurface ha).unitNormal (minkowskiTime F) x =
      ((√(1 - ‖a‖ ^ 2))⁻¹ • ((1 : ℝ), a) : ℝ × F) := by
  have h1 : minkowskiForm F (1, a) (1, a) = -(1 - ‖a‖ ^ 2) := by
    rw [minkowskiForm_apply, real_inner_self_eq_norm_sq]; ring
  have h2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h3 := isFutureUnitNormal_smul (B := minkowskiForm F) (T := ((1, 0) : ℝ × F))
    (H := tangentHyperplane (ℝ × F) F (graphMap a) x) (n := ((1, a) : ℝ × F)) (by
      rintro _ ⟨v, rfl⟩
      change minkowskiForm F (1, a) (diffAt (ℝ × F) F (graphMap a) x v) = 0
      rw [diffAt_graphMap]
      simp) (by rw [h1]; linarith) (by simp)
  rw [h1, neg_neg] at h3
  exact ((minkowski_graph_isSpacelikeHypersurface ha).eq_unitNormal (minkowskiTime F)
    (fun v ↦ h3.orthogonal _ ⟨v, rfl⟩) h3.val_self h3.future).symm

variable (F) in
/-- **The slice `{t = 0}` of Minkowski space is a spacelike hypersurface.** -/
theorem minkowski_slice_isSpacelikeHypersurface :
    (minkowski F).IsSpacelikeHypersurface F (graphMap (0 : F)) :=
  minkowski_graph_isSpacelikeHypersurface (by simp)

omit [FiniteDimensional ℝ F] in
theorem range_graphMap_zero : range (graphMap (0 : F)) = {z : ℝ × F | z.1 = 0} := by
  ext ⟨t, x⟩
  constructor
  · rintro ⟨y, hy⟩
    have := congrArg Prod.fst hy
    simpa using this.symm
  · intro h
    exact ⟨x, Prod.ext (by simpa using h.symm) rfl⟩

/-- **The future unit normal of `{t = 0}` is `∂_t`.** -/
theorem minkowski_slice_unitNormal (x : F) :
    (minkowski_slice_isSpacelikeHypersurface F).unitNormal (minkowskiTime F) x =
      ((1, 0) : ℝ × F) := by
  refine (minkowski_graph_unitNormal (a := (0 : F)) (by simp) x).trans ?_
  simp

/-- **The induced metric of `{t = 0}` is the inner product of `F`.** -/
theorem minkowski_slice_inner (x v w : F) :
    (minkowski_slice_isSpacelikeHypersurface F).inducedMetric₀.inner x v w = inner ℝ v w := by
  change minkowskiForm F (diffAt (ℝ × F) F (graphMap 0) x v) (diffAt (ℝ × F) F (graphMap 0) x w) = _
  rw [diffAt_graphMap, diffAt_graphMap]
  simp

/-! ### The slices as level sets -/

variable (F) in
/-- The slice `{t = c}` as the level set `{-t = -c}`; the gradient of `-t` is `∂_t`. -/
def minkowskiLevel (c : ℝ) (m : ℕ∞ω) (hm : m ≠ 0) : RegularLevel (ℝ × F) (ℝ × F) F m :=
  .ofTimelikeGradient (minkowski F) ⊤ (fun z ↦ -z.1) (-c) hm
    (by rw [finrank_prod, finrank_self, add_comm])
    (contDiff_fst.neg.contMDiff.contMDiffOn) fun z _ _ ↦
      ⟨((1, 0) : ℝ × F), (minkowskiTime F).timelike z, minkowski_hasGradient z⟩

theorem minkowskiLevel_isSpacelikeHypersurface (c : ℝ) {m : ℕ∞ω} (hm : m ≠ 0) :
    (minkowski F).IsSpacelikeHypersurface F (minkowskiLevel F c m hm).val :=
  (minkowskiLevel F c m hm).isSpacelikeHypersurface (minkowski F) fun z _ _ ↦
    ⟨((1, 0) : ℝ × F), (minkowskiTime F).timelike z, minkowski_hasGradient z⟩

theorem minkowskiLevel_unitNormal (c : ℝ) {m : ℕ∞ω} (hm : m ≠ 0) (p : (minkowskiLevel F c m hm).Carrier) :
    (minkowskiLevel_isSpacelikeHypersurface c hm).unitNormal (minkowskiTime F) p =
      ((1, 0) : ℝ × F) := by
  refine ((minkowskiLevel F c m hm).unitNormal_eq (minkowskiTime F)
    (minkowskiLevel_isSpacelikeHypersurface c hm) p
    ((minkowskiTime F).isFutureTimelike_field _) (minkowski_hasGradient _)).trans ?_
  change (√(-minkowskiForm F (1, 0) (1, 0)))⁻¹ • ((1, 0) : ℝ × F) = _
  simp

omit [FiniteDimensional ℝ F] in
theorem minkowskiLevel_isAcausalOn (c : ℝ) :
    (minkowskiTime F).causality.IsAcausalOn ⊤ {z : ℝ × F | z ∈ (⊤ : Opens (ℝ × F)) ∧ z.1 = c} := by
  have hd : ∀ z : ℝ × F, HasFDerivAt (fun z : ℝ × F ↦ z.1) (fst ℝ ℝ F) z := fun z ↦ hasFDerivAt_fst
  refine (minkowskiTime F).isAcausalOn_level_of_gradient
    (fun z _ ↦ (hd z).differentiableAt.mdifferentiableAt) (fun z _ ↦ ⟨((-1, 0) : ℝ × F), ?_, fun v ↦ ?_⟩) c
  · have h1 : (-((-1, 0) : ℝ × F)) = (1, 0) := by simp
    exact h1 ▸ (minkowskiTime F).isFutureTimelike_field z
  · rw [mfderiv_eq_fderiv, (hd z).fderiv]
    change minkowskiForm F (-1, 0) v = (v : ℝ × F).1
    simp

/-! ### A curved slice -/

omit [FiniteDimensional ℝ F] in
/-- The gradient of `|x|² - t²` is twice the position. -/
theorem minkowski_hasGradient_sq (z : ℝ × F) :
    (minkowski F).HasGradient (fun z : ℝ × F ↦ inner ℝ z.2 z.2 - z.1 * z.1) z
      ((2 : ℝ) • z : ℝ × F) := fun v ↦ by
  have h1 : HasFDerivAt (fun z : ℝ × F ↦ inner ℝ z.2 z.2 - z.1 * z.1)
      ((fderivInnerCLM ℝ (z.2, z.2)).comp ((snd ℝ ℝ F).prod (snd ℝ ℝ F)) -
        (z.1 • fst ℝ ℝ F + z.1 • fst ℝ ℝ F)) z :=
    ((hasFDerivAt_snd (p := z)).inner ℝ (hasFDerivAt_snd (p := z))).sub
      ((hasFDerivAt_fst (p := z)).mul (hasFDerivAt_fst (p := z)))
  rw [mfderiv_eq_fderiv, h1.fderiv]
  change minkowskiForm F ((2 : ℝ) • z) v =
    (inner ℝ z.2 (v : ℝ × F).2 + inner ℝ (v : ℝ × F).2 z.2) -
      (z.1 * (v : ℝ × F).1 + z.1 * (v : ℝ × F).1)
  rw [real_inner_comm z.2]
  simp only [map_smul, _root_.smul_apply, minkowskiForm_apply, smul_eq_mul]
  ring

omit [FiniteDimensional ℝ F] in
/-- On the hyperboloid the position is a future timelike vector. -/
theorem hyperboloid_isFutureTimelike {z : ℝ × F} (hz : 0 < z.1)
    (h : inner ℝ z.2 z.2 - z.1 * z.1 = -1) :
    (minkowskiTime F).IsFutureTimelike (x := z) ((2 : ℝ) • z : ℝ × F) := by
  constructor
  · change minkowskiForm F ((2 : ℝ) • z) ((2 : ℝ) • z) < 0
    simp only [map_smul, _root_.smul_apply, minkowskiForm_apply, smul_eq_mul]
    linarith
  · change minkowskiForm F (1, 0) ((2 : ℝ) • z) < 0
    simp only [map_smul, minkowskiForm_apply, smul_eq_mul, inner_zero_left]
    linarith

variable (F) in
/-- **The unit hyperboloid** `{t² - |x|² = 1, t > 0}`, a curved slice. -/
def hyperboloidLevel (m : ℕ∞ω) (hm : m ≠ 0) : RegularLevel (ℝ × F) (ℝ × F) F m :=
  .ofTimelikeGradient (minkowski F) ⟨{z | 0 < z.1}, isOpen_lt continuous_const continuous_fst⟩
    (fun z ↦ inner ℝ z.2 z.2 - z.1 * z.1) (-1) hm
    (by rw [finrank_prod, finrank_self, add_comm])
    ((contDiff_snd.inner ℝ contDiff_snd).sub (contDiff_fst.mul contDiff_fst)).contMDiff.contMDiffOn
    fun z hz h ↦ ⟨((2 : ℝ) • z : ℝ × F), (hyperboloid_isFutureTimelike hz h).1,
      minkowski_hasGradient_sq z⟩

theorem hyperboloidLevel_isSpacelikeHypersurface {m : ℕ∞ω} (hm : m ≠ 0) :
    (minkowski F).IsSpacelikeHypersurface F (hyperboloidLevel F m hm).val :=
  (hyperboloidLevel F m hm).isSpacelikeHypersurface (minkowski F) fun z hz h ↦
    ⟨((2 : ℝ) • z : ℝ × F), (hyperboloid_isFutureTimelike hz h).1, minkowski_hasGradient_sq z⟩

/-- **The future unit normal of the hyperboloid is the position vector.** -/
theorem hyperboloidLevel_unitNormal {m : ℕ∞ω} (hm : m ≠ 0) (p : (hyperboloidLevel F m hm).Carrier) :
    (hyperboloidLevel_isSpacelikeHypersurface hm).unitNormal (minkowskiTime F) p =
      (hyperboloidLevel F m hm).val p := by
  have h1 : 0 < ((hyperboloidLevel F m hm).val p).1 := (hyperboloidLevel F m hm).mem_U p
  have h2 : inner ℝ ((hyperboloidLevel F m hm).val p).2 ((hyperboloidLevel F m hm).val p).2 -
    ((hyperboloidLevel F m hm).val p).1 * ((hyperboloidLevel F m hm).val p).1 = -1 :=
      (hyperboloidLevel F m hm).f_val p
  refine ((hyperboloidLevel F m hm).unitNormal_eq (minkowskiTime F)
    (hyperboloidLevel_isSpacelikeHypersurface hm) p (hyperboloid_isFutureTimelike h1 h2)
    (minkowski_hasGradient_sq _)).trans ?_
  generalize (hyperboloidLevel F m hm).val p = z at h1 h2
  change (√(-minkowskiForm F ((2 : ℝ) • z) ((2 : ℝ) • z)))⁻¹ • ((2 : ℝ) • z) = z
  have h3 : -minkowskiForm F ((2 : ℝ) • z) ((2 : ℝ) • z) = 2 ^ 2 := by
    simp only [map_smul, _root_.smul_apply, minkowskiForm_apply, smul_eq_mul]
    linarith
  rw [h3, Real.sqrt_sq (by norm_num), smul_smul]
  norm_num

/-! ### Rigidity along the slice -/

/-- **A morphism of Minkowski space that is the identity on `{t = 0}` is the identity.** Cor 3.2 with
`U₁ = U₂ = M`. -/
theorem minkowski_eq_of_eqOn_slice {ψ : ℝ × F → ℝ × F}
    (hψ : (minkowskiTime F).IsMorOn (minkowskiTime F) 2 ⊤ ψ) (h : ∀ x : F, ψ (0, x) = (0, x)) :
    ψ = id := by
  have hS := minkowskiTime_isCauchySurface (F := F)
  have h1 := TimeOrientation.eqOn_inf_of_eqOn_isCauchySurface rfl (minkowski_isCkMetric F 2)
    (minkowski_isCkMetric F 2) le_rfl minkowskiTime_globallyHyperbolic.1 hS (U₁ := ⊤) (U₂ := ⊤) hS hS hψ
    (.id (minkowskiTime F) 2 ⊤) (by rintro ⟨t, x⟩ rfl; exact h x)
  exact funext fun z ↦ h1 ⟨trivial, trivial⟩

/-! ### A Cauchy surface that is not smooth -/

/-- **The cone `{t = |x|/2}` is a Cauchy surface**, in ETT's sense. It is not smooth at the vertex. -/
theorem kink_cauchy :
    (minkowskiTime F).causality.IsCauchySurface {z : ℝ × F | z.1 = ‖z.2‖ / 2} := by
  intro I c hc
  obtain ⟨h1, h2⟩ :=
    TimeOrientation.not_forall_le_of_inextensible minkowskiTime_globallyHyperbolic hc
  have hle' : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖(c t).2 - (c s).2‖ ≤ (c t).1 - (c s).1 :=
    fun s hs t ht h ↦ minkowskiTime_norm_le_of_le (hc.1.le_of_le hs ht h)
  have tri : ∀ a b : F, |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le
  have hpos : ∃ t ∈ I, ‖(c t).2‖ / 2 ≤ (c t).1 := by
    by_contra hn
    push Not at hn
    obtain ⟨s, hs⟩ := hc.1.nonempty
    refine h1 ((c s).1 + 2 * (‖(c s).2‖ - 2 * (c s).1), (c s).2) fun t ht ↦ minkowskiTime_le_iff.2 ?_
    have h3 := hn s hs
    have h4 := hn t ht
    have h5 := abs_le.1 (tri (c t).2 (c s).2)
    change ‖(c s).2 - (c t).2‖ ≤ (c s).1 + 2 * (‖(c s).2‖ - 2 * (c s).1) - (c t).1
    rw [norm_sub_rev]
    rcases le_total s t with h | h
    · have := hle' s hs t ht h
      linarith [h5.1, h5.2]
    · have := hle' t ht s hs h
      rw [norm_sub_rev] at this
      linarith [h5.1, h5.2]
  have hneg : ∃ t ∈ I, (c t).1 ≤ ‖(c t).2‖ / 2 := by
    by_contra hn
    push Not at hn
    obtain ⟨s, hs⟩ := hc.1.nonempty
    refine h2 (-(c s).1, (c s).2) fun t ht ↦ minkowskiTime_le_iff.2 ?_
    have h3 := hn s hs
    have h4 := hn t ht
    have h5 := norm_nonneg (c s).2
    have h6 := norm_nonneg (c t).2
    change ‖(c t).2 - (c s).2‖ ≤ (c t).1 - -(c s).1
    rcases le_total s t with h | h
    · have := hle' s hs t ht h
      linarith
    · have := hle' t ht s hs h
      rw [norm_sub_rev] at this
      linarith
  obtain ⟨a, ha, ha0⟩ := hneg
  obtain ⟨b, hb, hb0⟩ := hpos
  have hex : ∃ t ∈ I, (c t).1 = ‖(c t).2‖ / 2 := by
    rcases le_total a b with h | h
    · have hcc := (hc.1.curve a ha b hb).continuousOn (minkowskiTime F).causality.isRelFamily_le
      have hcont : ContinuousOn (fun t ↦ (c t).1 - ‖(c t).2‖ / 2) (Icc a b) :=
        (by fun_prop : Continuous fun z : ℝ × F ↦ z.1 - ‖z.2‖ / 2).comp_continuousOn hcc
      obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc h hcont
        (show (0 : ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
      exact ⟨t, hc.1.ordConnected.out ha hb ht, by simp only at ht0; linarith⟩
    · have h7 := hle' b hb a ha h
      have h5 := abs_le.1 (tri (c a).2 (c b).2)
      have := norm_nonneg ((c a).2 - (c b).2)
      exact ⟨a, ha, by linarith [h5.1, h5.2]⟩
  obtain ⟨t, ht, ht0⟩ := hex
  refine ⟨c t, ⟨mem_image_of_mem c ht, ht0⟩, ?_⟩
  have key : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (c s).1 = ‖(c s).2‖ / 2 → (c t).1 = ‖(c t).2‖ / 2 → c s = c t := by
    intro s hs t ht h e1 e2
    have h7 := hle' s hs t ht h
    have h5 := abs_le.1 (tri (c t).2 (c s).2)
    have h8 := norm_nonneg ((c t).2 - (c s).2)
    have h9 : ‖(c t).2 - (c s).2‖ = 0 := by linarith [h5.1, h5.2]
    exact Prod.ext (by linarith [h5.1, h5.2]) (sub_eq_zero.1 (norm_eq_zero.1 h9)).symm
  rintro _ ⟨⟨s, hs, rfl⟩, hs0⟩
  rcases le_total s t with h | h
  · exact key s hs t ht h hs0 ht0
  · exact (key t ht s hs h ht0 hs0).symm

/-- `x ↦ |x|/2` is not differentiable at `0`. -/
theorem not_differentiableAt_kink : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ ‖x‖ / 2) 0 := fun h ↦ by
  have := h.mul_const 2
  simp only [div_mul_cancel₀ _ (two_ne_zero' ℝ), Real.norm_eq_abs] at this
  exact not_differentiableAt_abs_zero this

/-- **Cor 3.2 along `{t = |x|/2}`**: a morphism of Minkowski space that is the identity on the cone is the
identity. The cone is a Cauchy surface for the timelike curves, piecewise smooth. -/
theorem minkowski_eq_of_eqOn_kink {ψ : ℝ × F → ℝ × F}
    (hψ : (minkowskiTime F).IsMorOn (minkowskiTime F) 2 ⊤ ψ)
    (h : ∀ x : F, ψ (‖x‖ / 2, x) = (‖x‖ / 2, x)) : ψ = id := by
  have hS : (minkowskiTime F).IsTimelikeCauchyOn ((⊤ : ℕ∞) : ℕ∞ω) ⊤ {z : ℝ × F | z.1 = ‖z.2‖ / 2} :=
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) kink_cauchy
  have h1 := TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn rfl (m := ⊤) (by simp) (n := ∞) le_rfl
    (k := ∞) le_rfl (minkowski_isCkMetric F ∞) (minkowski_isCkMetric F 2) le_rfl
    minkowskiTime_globallyHyperbolic.1 hS (U₁ := ⊤) (U₂ := ⊤) hS hS hψ (.id (minkowskiTime F) 2 ⊤)
    (by rintro ⟨t, x⟩ hx; have hx : t = ‖x‖ / 2 := hx; subst hx; exact h x)
  exact funext fun z ↦ h1 ⟨trivial, trivial⟩

end Finite

variable (F) in
/-- The time reflection `(t, x) ↦ (-t, x)`. -/
def timeReflection : (ℝ × F) →L[ℝ] (ℝ × F) := (-fst ℝ ℝ F).prod (snd ℝ ℝ F)

/-- **The time orientation cannot be dropped**: the time reflection is isometric, is the identity on
`{t = 0}`, and differs from the identity to first order at every point of the slice. -/
theorem timeReflection_isometry_eqOn_ne :
    (minkowski F).IsIsometricMap (minkowski F) (timeReflection F) ∧
      (∀ x : F, timeReflection F (0, x) = (0, x)) ∧
      ∀ x : F, ¬ FirstOrderEqAt (ℝ × F) (ℝ × F) (timeReflection F) id (0, x) := by
  have hd : ∀ z v : ℝ × F, (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeReflection F) z v : ℝ × F) =
      (-v.1, v.2) := fun z v ↦ by
    rw [mfderiv_eq_fderiv, (timeReflection F).fderiv]; rfl
  refine ⟨⟨(timeReflection F).contDiff.contMDiff, fun z v w ↦ ?_⟩, fun x ↦ by simp [timeReflection],
    fun x h ↦ ?_⟩
  · change minkowskiForm F (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeReflection F) z v : ℝ × F)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (timeReflection F) z w : ℝ × F) = minkowskiForm F v w
    rw [hd, hd]
    simp
  · have h1 := (firstOrderEqAt_iff.1 h).2 ((1, 0) : ℝ × F)
    rw [hd, mfderiv_id] at h1
    have h2 : (-1 : ℝ) = 1 := congrArg Prod.fst h1
    norm_num at h2

end Lorentz
