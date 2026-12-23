import Lorentz.SecondFundamentalForm.Uniqueness

/-!
# Second fundamental forms in Minkowski space

Target T-lor-second-fundamental-form (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`), part 7: tests. No label is
marked.

* `minkowski_secondFundamentalForm`: in Minkowski space `k(v, w) = ⟨dN(v), dι(w)⟩`, the usual derivative of the normal.
* `minkowski_graph_secondFundamentalForm`: `k = 0` for the slices `{t = ⟨a, x⟩}`, `|a| < 1`, the flat slice `{t = 0}` and the boosted
  ones.
* `hyperboloid_secondFundamentalForm`: **`k = ḡ` for the unit hyperboloid** `{t² - |x|² = 1, t > 0}`: the sign of the convention, `k > 0` where the
  hypersurface expands to the future.
* `hyperboloid_not_sameDataAt_reverse`: for the reversed time orientation `k = -ḡ`: the data differ, `ḡ` being the same.
* `secondFundamentalForm_linear`: for a linear hypersurface of a vector space with any C¹ metric `B`,
  `2 k(v, w) = D_N B(v, w) - D_v B(w, N) - D_w B(v, N)`.
* `conformal_slice_secondFundamentalForm`: **`k = e^f ∂_t f ⟨·, ·⟩` for the slice `{t = 0}` of `e^{2 f} (-dt² + |dx|²)`**, in every dimension:
  not zero in a curved metric, and not constant along the slice.
* `bump_secondFundamentalForm`: `k = 0` for `{t = 0}` in the curved metric `e^{2 t²}(-dt² + dx²)`, by `FirstJetAgree.sameDataAt`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u w

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **In Minkowski space `k(v, w) = ⟨dN(v), dι(w)⟩`**, `dN` the derivative of the future unit normal as a map to `ℝ × F`. -/
theorem minkowski_secondFundamentalForm {S : Type w} [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ, F) 2 S]
    {ι : S → ℝ × F} (h : (minkowski F).IsSpacelikeHypersurface F ι) (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) 2 ι)
    {n : S → ℝ × F} (hn : ∀ x, h.unitNormal (minkowskiTime F) x = n x) (x : S) (v w : TangentSpace 𝓘(ℝ, F) x) :
    h.secondFundamentalForm (minkowskiTime F) x v w =
      minkowskiForm F (diffAt (ℝ × F) F n x v) (diffAt (ℝ × F) F ι x w) := by
  haveI : IsManifold 𝓘(ℝ, F) 1 S := .of_le (n := 2) (by norm_num)
  have hg := minkowski_isCkMetric F 1
  rw [h.secondFundamentalForm_eq_deriv_normal (minkowskiTime F) hg hι]
  have hnc : h.normalCoord (minkowskiTime F) x = n := funext fun y ↦ by
    unfold Metric.IsSpacelikeHypersurface.normalCoord toCoord
    rw [tangentBundleCore_coordChange_model_space]
    exact hn y
  have hnd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) n x := by
    rw [← hnc]
    exact (h.contMDiffAt_normalCoord (minkowskiTime F) hg hι (by norm_num) x).mdifferentiableAt one_ne_zero
  have hΓ : (minkowski F).christoffelIn (chartAt (ℝ × F) (ι x)) (chartAt (ℝ × F) (ι x) (ι x)) = 0 :=
    Metric.christoffelIn_eq_zero (fun y _ ↦ minkowski_coordIn_refl F y) (mem_univ _)
  have h1 : (h.covDerivNormal (minkowskiTime F) x v : ℝ × F) = diffAt (ℝ × F) F n x v := by
    have h2 := fderiv_readIn (e := chartAt (ℝ × F) (n x)) hnd (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source F x) (mem_chart_source (ℝ × F) (n x)) v
    rw [Metric.dchart_chartAt, Metric.dchart_chartAt] at h2
    unfold Metric.IsSpacelikeHypersurface.covDerivNormal
    rw [hnc, hΓ]
    refine Eq.trans ?_ h2
    exact add_zero _
  exact congrArg (fun a : ℝ × F ↦ minkowskiForm F a (diffAt (ℝ × F) F ι x w)) h1

/-- **The slices `{t = ⟨a, x⟩}`, `|a| < 1`, have `k = 0`**: the slice `{t = 0}`, and the boosted ones. -/
theorem minkowski_graph_secondFundamentalForm {a : F} (ha : ‖a‖ < 1) (x : F) (v w : F) :
    (minkowski_graph_isSpacelikeHypersurface ha).secondFundamentalForm (minkowskiTime F) x v w = 0 := by
  refine (minkowski_secondFundamentalForm _ (graphMap a).contDiff.contMDiff (minkowski_graph_unitNormal ha) x v w).trans ?_
  have h1 : diffAt (ℝ × F) F (fun _ : F ↦ ((√(1 - ‖a‖ ^ 2))⁻¹ • ((1 : ℝ), a) : ℝ × F)) x v = 0 := by
    unfold diffAt
    rw [mfderiv_const]; rfl
  rw [h1, map_zero]; rfl

/-- **The unit hyperboloid has `k = ḡ`**: its future unit normal is the position vector. -/
theorem hyperboloid_secondFundamentalForm (p : (hyperboloidLevel F ∞ (by simp)).Carrier) (v w : TangentSpace 𝓘(ℝ, F) p) :
    (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).secondFundamentalForm (minkowskiTime F) p v w =
      (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).inducedMetric₀.inner p v w := by
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, F) 2 (hyperboloidLevel F ∞ (by simp)).Carrier := .of_le h2i
  exact minkowski_secondFundamentalForm _ ((hyperboloidLevel F ∞ _).contMDiff_val.of_le h2i)
    (hyperboloidLevel_unitNormal _) p v w

/-- `k ≠ 0` on the hyperboloid: `k(v, v) > 0` for `v ≠ 0`. -/
theorem hyperboloid_secondFundamentalForm_pos (p : (hyperboloidLevel F ∞ (by simp)).Carrier) {v : TangentSpace 𝓘(ℝ, F) p}
    (hv : v ≠ 0) : 0 < (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).secondFundamentalForm
      (minkowskiTime F) p v v := by
  rw [hyperboloid_secondFundamentalForm]
  exact (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).val_pos p v hv

/-- **`k` sees the time orientation**: for the two time orientations of Minkowski space the hyperboloid has the same induced metric,
and not the same data. -/
theorem hyperboloid_not_sameDataAt_reverse [Nontrivial F] (p : (hyperboloidLevel F ∞ (by simp)).Carrier) :
    ¬ (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)).SameDataAt (minkowskiTime F)
      (hyperboloidLevel_isSpacelikeHypersurface (F := F) (m := ∞) (by simp)) (minkowskiTime F).reverse p := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have h1 := h.second_eq v v
  rw [Metric.IsSpacelikeHypersurface.secondFundamentalForm_reverse] at h1
  have h2 := hyperboloid_secondFundamentalForm_pos (F := F) p (v := v) hv
  linarith

/-! ### Curved metrics -/

/-- **The second fundamental form of a linear hypersurface** `x ↦ A x` of a vector space with any C¹ metric, from the first
derivatives of the coefficients. -/
theorem secondFundamentalForm_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Metric E E} (A : F →L[ℝ] E)
    (h : g.IsSpacelikeHypersurface F A) (τ : TimeOrientation g) {B : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hB : g.coordIn (OpenPartialHomeomorph.refl E) = B) {n : E} {x : F} (hn : h.unitNormal τ x = n) (v w : F) :
    h.secondFundamentalForm τ x v w = 1 / 2 * (fderiv ℝ B (A x) n (A v) (A w) -
      fderiv ℝ B (A x) (A v) (A w) n - fderiv ℝ B (A x) (A w) (A v) n) := by
  have hs : ∀ y a b, B y a b = B y b a := fun y a b ↦ by rw [← hB]; exact g.coordIn_symm _ y a b
  have he : OpenPartialHomeomorph.refl E ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 E :=
    IsManifold.subset_maximalAtlas (by simp)
  have hi : (B (A x)).IsInvertible := by rw [← hB]; exact g.isInvertible_coordIn he (mem_univ _)
  have hform : ∀ a b : E, g.form (A x) a b = B (A x) a b := fun a b ↦ by
    have h1 : Metric.dsymm (OpenPartialHomeomorph.refl E) (A x) = .id ℝ E := mfderiv_id
    rw [← hB, Metric.coordIn, h1]; rfl
  have hread : readIn (OpenPartialHomeomorph.refl F) (OpenPartialHomeomorph.refl E) A = A := rfl
  have hD : fderiv ℝ (A : F → E) = fun _ ↦ A := funext fun y ↦ A.fderiv
  have h1 : h.secondFundamentalForm τ x v w = -B (A x) n (christoffel B (A x) (A v) (A w)) := by
    rw [h.secondFundamentalForm_apply τ x v w, hn]
    have h2 : (hessIn g A (chartAt F x) (chartAt E (A x)) x v w : E) = christoffel B (A x) (A v) (A w) := by
      rw [chartAt_self_eq, chartAt_self_eq, hessIn, hread, hB]
      change covHess B A x v w = _
      rw [covHess_apply, hD]; simp
    rw [h2]
    exact congrArg Neg.neg (hform _ _)
  rw [h1, hs, christoffel_koszul hi]; ring

theorem hasFDerivAt_exp_smul {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → ℝ} {y : E} (hf : DifferentiableAt ℝ f y) (η : G) : HasFDerivAt (fun z ↦ Real.exp (2 * f z) • η)
      ((Real.exp (2 * f y) • (2 : ℝ) • fderiv ℝ f y).smulRight η) y :=
  ((hf.hasFDerivAt.const_mul 2).exp).smul_const η

/-- The slice `{t = 0}` is a spacelike hypersurface of `e^{2 f} (-dt² + |dx|²)`. -/
theorem conformal_slice_isSpacelikeHypersurface {f : ℝ × F → ℝ} (hf : Continuous f) :
    (conformalMinkowski F f hf).IsSpacelikeHypersurface F (graphMap (0 : F)) where
  contMDiff := (graphMap (0 : F)).contDiff.contMDiff
  injective _ _ h := congrArg Prod.snd h
  finrank_add_one := (minkowski_slice_isSpacelikeHypersurface F).finrank_add_one
  val_pos x v hv := mul_pos (Real.exp_pos _) ((minkowski_slice_isSpacelikeHypersurface F).val_pos x v hv)

/-- **`k = e^f ∂_t f ⟨·, ·⟩` for the slice `{t = 0}` of `e^{2 f} (-dt² + |dx|²)`**, `f` any C¹ function on `ℝ × F`, `F` of any
dimension. With `f = log a(t)`, `t` the conformal time, it is `a a' ⟨·, ·⟩` for the proper time: positive where the slices expand. -/
theorem conformal_slice_secondFundamentalForm {f : ℝ × F → ℝ} (hf : Continuous f) (hd : Differentiable ℝ f) (x v w : F) :
    (conformal_slice_isSpacelikeHypersurface hf).secondFundamentalForm (conformalTime F f hf) x v w =
      Real.exp (f (0, x)) * fderiv ℝ f (0, x) (1, 0) * inner ℝ v w := by
  have hx : graphMap (0 : F) x = (0, x) := by simp
  have hn : (conformal_slice_isSpacelikeHypersurface hf).unitNormal (conformalTime F f hf) x =
      (Real.exp (-f (0, x)) • ((1 : ℝ), (0 : F)) : ℝ × F) := by
    refine ((conformal_slice_isSpacelikeHypersurface hf).eq_unitNormal _ (fun u ↦ ?_) ?_ ?_).symm
    · change Real.exp (2 * f (graphMap 0 x)) * minkowskiForm F _ (diffAt (ℝ × F) F (graphMap 0) x u) = 0
      rw [diffAt_graphMap, minkowskiForm_apply]; simp
    · change Real.exp (2 * f (graphMap 0 x)) * minkowskiForm F _ _ = -1
      rw [hx, minkowskiForm_apply]
      have : Real.exp (2 * f (0, x)) * (Real.exp (-f (0, x)) * Real.exp (-f (0, x))) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; simp; ring
      simp; linarith
    · change Real.exp (2 * f (graphMap 0 x)) * minkowskiForm F ((1 : ℝ), (0 : F)) _ < 0
      rw [minkowskiForm_apply]; simp; positivity
  have hD : HasFDerivAt (fun y : ℝ × F ↦ Real.exp (2 * f y) • minkowskiForm F)
      ((Real.exp (2 * f (0, x)) • (2 : ℝ) • fderiv ℝ f (0, x)).smulRight (minkowskiForm F)) (0, x) :=
    hasFDerivAt_exp_smul (hd (0, x)) (minkowskiForm F)
  refine (secondFundamentalForm_linear (graphMap (0 : F)) _ _ (conformalMinkowski_coordIn_refl hf) hn v w).trans ?_
  rw [hx, hD.fderiv]
  have e : Real.exp (2 * f (0, x)) * Real.exp (-f (0, x)) = Real.exp (f (0, x)) := by rw [← Real.exp_add]; ring_nf
  have e' : fderiv ℝ f (0, x) (Real.exp (-f (0, x)), 0) = Real.exp (-f (0, x)) * fderiv ℝ f (0, x) (1, 0) := by
    rw [← smul_eq_mul, ← map_smul]; simp
  simp [minkowskiForm_apply, e']
  rw [← e]; ring

/-- The slice `{t = 0}` is a spacelike hypersurface of the curved metric `e^{2 t²}(-dt² + dx²)`. -/
theorem bump_slice_isSpacelikeHypersurface : bumpMetric.IsSpacelikeHypersurface ℝ (graphMap (0 : ℝ)) :=
  conformal_slice_isSpacelikeHypersurface _

/-- **`k = 0` for the slice `{t = 0}` of the curved metric `e^{2 t²}(-dt² + dx²)`**, which has there the first jet of Minkowski's metric:
an instance of `FirstJetAgree.sameDataAt`. -/
theorem bump_secondFundamentalForm (x v w : ℝ) :
    bump_slice_isSpacelikeHypersurface.secondFundamentalForm bumpTime x v w = 0 := by
  have h1 := bump_firstJetAgree.sameDataAt (minkowski_slice_isSpacelikeHypersurface ℝ) bump_slice_isSpacelikeHypersurface
    (minkowski_isCkMetric ℝ 1) (conformalMinkowski_isCkMetric _ (by fun_prop)) (graphMap (0 : ℝ)).contDiff.contMDiff
    (graphMap (0 : ℝ)).contDiff.contMDiff (x := x) (by simp) contMDiffAt_id .rfl
  exact (h1.second_eq v w).trans (minkowski_graph_secondFundamentalForm (by simp) x v w)

/-- **An instance of `exists_firstJetAgree_of_sameData_of_connected`** between two different metrics: the
data of `{t = 0}` are the same in Minkowski space and for `e^{2 t²}(-dt² + dx²)`. -/
theorem bump_exists_firstJetAgree : ∃ φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ φ.symm φ.target ∧
      range (graphMap (0 : ℝ)) ⊆ φ.source ∧ φ ∘ graphMap (0 : ℝ) = graphMap (0 : ℝ) ∧
        FirstJetAgree (minkowskiTime ℝ) bumpTime φ (range (graphMap (0 : ℝ))) := by
  have he : IsEmbedding (graphMap (0 : ℝ)) :=
    .of_comp (graphMap (0 : ℝ)).continuous continuous_snd (IsEmbedding.id : IsEmbedding (id : ℝ → ℝ))
  refine exists_firstJetAgree_of_sameData_of_connected (minkowski_slice_isSpacelikeHypersurface ℝ) (minkowskiTime ℝ)
    bump_slice_isSpacelikeHypersurface bumpTime (minkowski_isCkMetric ℝ ∞) (conformalMinkowski_isCkMetric _ (by fun_prop))
    (graphMap (0 : ℝ)).contDiff.contMDiff (graphMap (0 : ℝ)).contDiff.contMDiff he he fun x ↦ ?_
  exact bump_firstJetAgree.sameDataAt (minkowski_slice_isSpacelikeHypersurface ℝ) bump_slice_isSpacelikeHypersurface
    (minkowski_isCkMetric ℝ 1) (conformalMinkowski_isCkMetric _ (by fun_prop)) (graphMap (0 : ℝ)).contDiff.contMDiff
    (graphMap (0 : ℝ)).contDiff.contMDiff (x := x) (by simp) contMDiffAt_id .rfl

end Lorentz
