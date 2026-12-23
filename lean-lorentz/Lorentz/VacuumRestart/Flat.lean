import Lorentz.VacuumRestart.Restart

/-!
# Local uniqueness for flat metrics is a theorem

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `IsFlatMetric F M g`: every point of `M` has a neighbourhood with a smooth isometric map to Minkowski space `ℝ × F`, of the
  same dimension. It is the local class `isLocalClass_isLocallyIsometricTo` of the strict library.
* `IsFlatMetric.exists_chart`: inertial charts, in the smooth atlas.
* `localUniqueness_flat`: **`LocalUniqueness` holds for the flat metrics.** The restart and Theorem 3.6 then have no
  hypothesis on local uniqueness left (`VacuumRestart/Examples`).

**The proof.** In inertial charts of `M` and `N` the diffeomorphism `φ` is a map `Φ` between open sets of `ℝ × F`. The equality
of the first jets says that along the hypersurface `dΦ` is a Lorentz map, and that the first derivatives of `Φ^* η` vanish.
Then `D²Φ = 0` there, by the algebra of Koszul's formula (`eq_zero_of_symm_of_antisymm`). So along the hypersurface `dΦ` is
constant and `Φ` is an affine isometry, which is the map `f`, near each point.

## Hypothesis checklist

| hypothesis of `LocalUniqueness` | here |
|---|---|
| `A`, `B` globally hyperbolic, with the Cauchy surface `ι(Sig)` | ⚠ weakened: not used |
| `ι` spacelike, `Sig` connected, `M` and `N` Hausdorff | ⚠ weakened: not used |
| `ι` a smooth embedding, `φ` smooth, the first jets, the time orientation | ✓ used |

## SCOPE (disclosed)

* Flat is « locally isometric to Minkowski space »; the equivalence with a zero curvature tensor is not in the package.
* The model space is `ℝ × F`, `F` a Euclidean space of finite dimension.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-! ### A partial diffeomorphism with values in the model space is a chart -/

section Atlas

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-- A homeomorphism between open sets of `M` and of the model space, of class C^n in both directions, is in the maximal
C^n atlas. -/
theorem mem_maximalAtlas_of_contMDiffOn {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] {e : OpenPartialHomeomorph M E}
    (he : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e e.source) (he' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm e.target) :
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
  have key : ∀ f : OpenPartialHomeomorph E E, ContDiffOn ℝ n f f.source → ContDiffOn ℝ n f.symm f.target →
      f ∈ contDiffGroupoid n 𝓘(ℝ, E) := fun f h1 h2 ↦ by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id, range_id, inter_univ]
    exact ⟨h1, h2⟩
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e' he'a
  have he'm : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := IsManifold.subset_maximalAtlas he'a
  have h1 := contMDiffOn_of_mem_maximalAtlas he'm
  have h2 := contMDiffOn_symm_of_mem_maximalAtlas he'm
  have h3 : ContDiffOn ℝ n (e.symm.trans e') (e.symm.trans e').source :=
    contMDiffOn_iff_contDiffOn.1 (h1.comp (he'.mono fun x hx ↦ hx.1) fun x hx ↦ hx.2)
  have h4 : ContDiffOn ℝ n (e'.symm.trans e) (e'.symm.trans e).source :=
    contMDiffOn_iff_contDiffOn.1 (he.comp (h2.mono fun x hx ↦ hx.1) fun x hx ↦ hx.2)
  have h5 : ContDiffOn ℝ n (e.symm.trans e').symm (e.symm.trans e').target := h4
  have h6 : ContDiffOn ℝ n (e'.symm.trans e).symm (e'.symm.trans e).target := h3
  exact ⟨key _ h3 h5, key _ h4 h6⟩

end Atlas

/-! ### The algebra: a map isometric to first order along a set has no second derivative there -/

/-- The Koszul trick: `T(v, a, b) = B(D(v, a), A b)` is symmetric in `(v, a)` and antisymmetric in `(a, b)`. -/
theorem eq_zero_of_symm_of_antisymm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {B : X →L[ℝ] X →L[ℝ] ℝ} (hB : IsLorentzForm B) {A : X →L[ℝ] X}
    (hA : ∀ a b, B (A a) (A b) = B a b) {D : X →L[ℝ] X →L[ℝ] X} (hs : ∀ v a, D v a = D a v)
    (h : ∀ v a b, B (D v a) (A b) + B (A a) (D v b) = 0) : D = 0 := by
  have hsurj : Surjective A :=
    (LinearMap.injective_iff_surjective (f := (A : X →ₗ[ℝ] X))).1 (hB.injective_of_isometry hA)
  have h1 : ∀ v a b, B (D v a) (A b) = -B (D v b) (A a) := fun v a b ↦ by
    have := h v a b; rw [hB.symm (A a)] at this; linarith
  have h2 : ∀ v a b, B (D v a) (A b) = 0 := fun v a b ↦ by
    have e1 := h1 a v b
    have e2 := h1 b a v
    have e3 := h1 v b a
    rw [hs a v, hs a b] at e1
    rw [hs b v] at e2
    linarith
  ext v a
  refine hB.eq_zero_of_forall fun w ↦ ?_
  obtain ⟨b, rfl⟩ := hsurj w
  exact h2 v a b

section Flat

variable (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type v} [TopologicalSpace M] [ChartedSpace (ℝ × F) M] [IsManifold 𝓘(ℝ, ℝ × F) 1 M]

/-- **The flat metrics** modelled on `ℝ × F`: every point has a neighbourhood with a smooth isometric map to Minkowski
space, of the same dimension. -/
def IsFlatMetric (M : Type v) [TopologicalSpace M] [ChartedSpace (ℝ × F) M] [IsManifold 𝓘(ℝ, ℝ × F) 1 M]
    (g : Metric (ℝ × F) M) : Prop := (minkowski F).IsLocallyIsometricTo ∞ M g

variable {F}

omit [FiniteDimensional ℝ F] in
theorem isLorentzForm_minkowskiForm : IsLorentzForm (minkowskiForm F) :=
  (minkowski F).isLorentzForm_form 0

/-- **A flat metric has inertial charts**: near every point a chart of the smooth atlas in which the coefficients of the
metric are those of Minkowski space. -/
theorem IsFlatMetric.exists_chart [IsManifold 𝓘(ℝ, ℝ × F) ∞ M] {g : Metric (ℝ × F) M} (h : IsFlatMetric F M g) (x : M) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × F) ∞ M, x ∈ e.source ∧
      (∀ z ∈ e.source, ∀ v w : ℝ × F, minkowskiForm F (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e z v : ℝ × F)
        (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e z w : ℝ × F) = g.form z v w) ∧
      ∀ y ∈ e.target, g.coordIn e y = minkowskiForm F := by
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  obtain ⟨W, a, hxW, ha⟩ := h x
  have hL : ∀ z ∈ W, ∃ L : (ℝ × F) ≃L[ℝ] (ℝ × F),
      (L : (ℝ × F) →L[ℝ] (ℝ × F)) = mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) a z := fun z hz ↦ by
    let A : (ℝ × F) →L[ℝ] (ℝ × F) := mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) a z
    have hA : Injective (A : (ℝ × F) →ₗ[ℝ] (ℝ × F)) := ha.mfderiv_injective hz
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq (A : (ℝ × F) →ₗ[ℝ] (ℝ × F)) hA rfl).toContinuousLinearEquiv,
      by ext v <;> rfl⟩
  obtain ⟨L, hL₀⟩ := hL x hxW
  obtain ⟨Ψ, hxΨ, haΨ⟩ := isLocalDiffeomorphAt_of_mfderiv
    ((ha.contMDiffAt hxW).of_le (ENat.one_le_iff_ne_zero_withTop.2 hi)) L hL₀
  let e : OpenPartialHomeomorph M (ℝ × F) := Ψ.toOpenPartialHomeomorph.restrOpen W W.isOpen
  have hes : ∀ z, z ∈ e.source ↔ z ∈ Ψ.source ∧ z ∈ W := fun z ↦ by
    simp only [e, OpenPartialHomeomorph.restrOpen_source]; rfl
  have hea : EqOn e a e.source := fun z hz ↦ (haΨ ((hes z).1 hz).1).symm
  have hc : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ e e.source :=
    (ha.contMDiffOn.mono fun z hz ↦ ((hes z).1 hz).2).congr hea
  let W' : Opens M := ⟨e.source, e.open_source⟩
  have hd : ∀ z ∈ e.source, mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e z = mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) a z :=
    fun z hz ↦ Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (e.open_source.mem_nhds hz) hea)
  have hc' : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ e.symm e.target := fun y hy ↦ by
    have hz := e.map_target hy
    obtain ⟨L', hL'⟩ := hL _ ((hes _).1 hz).2
    have h1 := contMDiffAt_of_leftInvOn (W := W') (n := ∞) hi hz ((hc _ hz).contMDiffAt (e.open_source.mem_nhds hz)) L'
      (hL'.trans (hd _ hz).symm) (s := e.symm) fun z hz ↦ e.left_inv hz
    rw [e.right_inv hy] at h1
    exact h1.contMDiffWithinAt
  have hem := mem_maximalAtlas_of_contMDiffOn hc hc'
  have hiso : ∀ z ∈ e.source, ∀ v w : ℝ × F, minkowskiForm F (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e z v : ℝ × F)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e z w : ℝ × F) = g.form z v w := fun z hz v w ↦ by
    rw [hd z hz]; exact ha.val_mfderiv z ((hes z).1 hz).2 v w
  refine ⟨e, hem, (hes x).2 ⟨hxΨ, hxW⟩, hiso, fun y hy ↦ ?_⟩
  have hem1 := IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hi) hem
  have h2 : ∀ u : ℝ × F, (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e (e.symm y) (Metric.dsymm e y u) : ℝ × F) = u := fun u ↦
    congrArg (fun L : (ℝ × F) →L[ℝ] (ℝ × F) ↦ L u) (Metric.dchart_comp_dsymm hem1 hy)
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  have h1 := hiso _ (e.map_target hy) (Metric.dsymm e y v) (Metric.dsymm e y w)
  rw [h2, h2] at h1
  exact h1.symm

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- **Local uniqueness for flat metrics**, a theorem: the class of the metrics locally isometric to Minkowski space `ℝ × F`.
The global hyperbolicity and the Cauchy surfaces of `LocalUniqueness` are not used. -/
theorem localUniqueness_flat : LocalUniqueness.{u, v, w} (ℝ × F) K (fun M _ _ _ g ↦ IsFlatMetric F M g) := by
  intro M N Sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ gM gN hgM hgN hPM hPN τM τN A B ι φ hφ hφ' hιφ hjet hA hB x
  have hi : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h1i : (1 : ℕ∞ω) ≤ ∞ := ENat.one_le_iff_ne_zero_withTop.2 hi
  have h2i : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top
  have h11 : (1 : ℕ∞ω) + 1 ≤ ∞ := by rw [one_add_one_eq_two]; exact h2i
  obtain ⟨e₁, he₁, hx₁, hi₁, hc₁⟩ := hPM.exists_chart (ι x)
  obtain ⟨e₂, he₂, hx₂, hi₂, hc₂⟩ := hPN.exists_chart (φ (ι x))
  have he₁' := IsManifold.maximalAtlas_subset_of_le h1i he₁
  have he₂' := IsManifold.maximalAtlas_subset_of_le h1i he₂
  -- `φ` in the inertial charts, on the open set `D`
  let Φ : ℝ × F → ℝ × F := fun y ↦ e₂ (φ (e₁.symm y))
  let D : Set (ℝ × F) := (e₁.symm.trans (φ.trans e₂)).source
  have hDo : IsOpen D := (e₁.symm.trans (φ.trans e₂)).open_source
  have hD : ∀ y, y ∈ D ↔ y ∈ e₁.target ∧ e₁.symm y ∈ φ.source ∧ φ (e₁.symm y) ∈ e₂.source := fun y ↦ by
    simp [D]
  have hΦ : ContDiffOn ℝ ∞ Φ D := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_of_mem_maximalAtlas he₂).comp (hφ.comp
      ((contMDiffOn_symm_of_mem_maximalAtlas he₁).mono fun y hy ↦ ((hD y).1 hy).1) fun y hy ↦ ((hD y).1 hy).2.1)
      fun y hy ↦ ((hD y).1 hy).2.2)
  have hΦa : ∀ y ∈ D, ContDiffAt ℝ ∞ Φ y := fun y hy ↦ hΦ.contDiffAt (hDo.mem_nhds hy)
  -- the coefficients of `φ^* gN`
  have hpull : ∀ y ∈ D, gN.pullCoordIn φ e₁ y = (minkowskiForm F).bilinearComp (fderiv ℝ Φ y) (fderiv ℝ Φ y) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := (hD y).1 hy
    rw [Metric.pullCoordIn_eq_bilinearComp he₁' he₂' h1 h3
      (((hφ _ h2).contMDiffAt (φ.open_source.mem_nhds h2)).mdifferentiableAt hi), hc₂ _ (e₂.map_source h3)]
  -- on the slice: `dΦ` is a Lorentz map with derivative `0`
  have hslice : ∀ s : Sig, ι s ∈ e₁.source → e₁ (ι s) ∈ D →
      (∀ a b, minkowskiForm F (fderiv ℝ Φ (e₁ (ι s)) a) (fderiv ℝ Φ (e₁ (ι s)) b) = minkowskiForm F a b) ∧
        fderiv ℝ (fderiv ℝ Φ) (e₁ (ι s)) = 0 := by
    intro s hs hsD
    set y := e₁ (ι s) with hy
    have hyt : y ∈ e₁.target := e₁.map_source hs
    have h1 := hjet.coordIn_eq _ (mem_range_self s) e₁ he₁ hs
    have h2 := hjet.fderiv_eq _ (mem_range_self s) e₁ he₁ hs
    rw [← hy, hpull y hsD, hc₁ y hyt] at h1
    have h3 : gN.pullCoordIn φ e₁ =ᶠ[𝓝 y]
        fun y ↦ (minkowskiForm F).bilinearComp (fderiv ℝ Φ y) (fderiv ℝ Φ y) :=
      eventually_of_mem (hDo.mem_nhds hsD) hpull
    have h4 : gM.coordIn e₁ =ᶠ[𝓝 y] fun _ ↦ minkowskiForm F :=
      eventually_of_mem (e₁.open_target.mem_nhds hyt) hc₁
    have hd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) y) y :=
      (((hΦa y hsD).fderiv_right (m := 1) h11).differentiableAt one_ne_zero).hasFDerivAt
    have hQ : HasFDerivAt (fun y ↦ (minkowskiForm F).bilinearComp (fderiv ℝ Φ y) (fderiv ℝ Φ y)) (0 : _ →L[ℝ] _) y := by
      have h5 : DifferentiableAt ℝ (fun y ↦ (minkowskiForm F).bilinearComp (fderiv ℝ Φ y) (fderiv ℝ Φ y)) y := by
        have h6 : ContDiffAt ℝ 1 (fun y ↦ (minkowskiForm F, fderiv ℝ Φ y)) y :=
          contDiffAt_const.prodMk ((hΦa y hsD).fderiv_right (m := 1) h11)
        exact (contDiff_bilinearComp_self.contDiffAt.comp y h6).differentiableAt one_ne_zero
      have h6 := h5.hasFDerivAt
      rwa [← h3.fderiv_eq, h2, h4.fderiv_eq, fderiv_const_apply] at h6
    have hab : ∀ a b, minkowskiForm F (fderiv ℝ Φ y a) (fderiv ℝ Φ y b) = minkowskiForm F a b := fun a b ↦
      congrArg (fun T : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ ↦ T a b) h1
    refine ⟨hab, eq_zero_of_symm_of_antisymm isLorentzForm_minkowskiForm hab ?_ fun v a b ↦ ?_⟩
    · have h5 := (hΦa y hsD).isSymmSndFDerivAt (by simpa using h2i)
      exact fun v a ↦ h5 v a
    · have ha : ∀ a, HasFDerivAt (fun y ↦ fderiv ℝ Φ y a) ((fderiv ℝ (fderiv ℝ Φ) y).flip a) y := fun a ↦ by
        simpa using hd.clm_apply (hasFDerivAt_const a y)
      have h5 : HasFDerivAt (fun y ↦ minkowskiForm F (fderiv ℝ Φ y a) (fderiv ℝ Φ y b)) _ y :=
        ((minkowskiForm F).hasFDerivAt.comp y (ha a)).clm_apply (ha b)
      have h6 : HasFDerivAt (fun y ↦ minkowskiForm F (fderiv ℝ Φ y a) (fderiv ℝ Φ y b))
          (0 : (ℝ × F) →L[ℝ] ℝ) y := by
        simpa using (hQ.clm_apply (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
      have h7 := congrArg (fun T : (ℝ × F) →L[ℝ] ℝ ↦ T v) (h5.unique h6)
      have h8 : minkowskiForm F (fderiv ℝ Φ y a) (fderiv ℝ (fderiv ℝ Φ) y v b) +
          minkowskiForm F (fderiv ℝ (fderiv ℝ Φ) y v a) (fderiv ℝ Φ y b) = 0 := by
        simpa [-minkowskiForm_apply] using h7
      linarith
  -- along the slice `dΦ` is constant and `Φ` is affine
  set y₀ := e₁ (ι x) with hy₀
  have hx₀D : y₀ ∈ D := by
    rw [hD, hy₀, e₁.left_inv hx₁]
    exact ⟨e₁.map_source hx₁, hιφ (mem_range_self x), hx₂⟩
  let κ := chartAt K x
  have hκ := contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, K)) (n := ∞) x)
  let j : K → ℝ × F := fun k ↦ e₁ (ι (κ.symm k))
  let G₁ : Set M := e₁.source ∩ e₁ ⁻¹' D
  have hG₁ : IsOpen G₁ := e₁.isOpen_inter_preimage hDo
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, _root_.Metric.ball (κ x) δ ⊆ κ.target ∩ κ.symm ⁻¹' (ι ⁻¹' G₁) := by
    have h1 := κ.isOpen_inter_preimage_symm (hG₁.preimage hA.contMDiff.continuous)
    refine _root_.Metric.isOpen_iff.1 h1 (κ x) ⟨κ.map_source (mem_chart_source K x), ?_⟩
    rw [mem_preimage, κ.left_inv (mem_chart_source K x)]
    exact ⟨hx₁, hx₀D⟩
  set Q := _root_.Metric.ball (κ x) δ with hQ
  have hjx : j (κ x) = y₀ := by simp only [j]; rw [κ.left_inv (mem_chart_source K x)]
  have hjd : ∀ k ∈ Q, DifferentiableAt ℝ j k := fun k hk ↦ by
    have h1 : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ∞ j k :=
      (contMDiffAt_of_mem_maximalAtlas he₁ (hball hk).2.1).comp k ((hA.contMDiff _).comp k
        ((hκ k (hball hk).1).contMDiffAt (κ.open_target.mem_nhds (hball hk).1)))
    exact (contMDiffAt_iff_contDiffAt.1 h1).differentiableAt hi
  have hQc : IsPreconnected Q := (convex_ball _ _).isPreconnected
  have hxQ : κ x ∈ Q := _root_.Metric.mem_ball_self hδ
  set L := fderiv ℝ Φ y₀ with hL
  have hAd : ∀ k ∈ Q, HasFDerivAt (fun k ↦ fderiv ℝ Φ (j k)) (0 : K →L[ℝ] _) k := fun k hk ↦ by
    have h1 := (hslice (κ.symm k) (hball hk).2.1 (hball hk).2.2).2
    have hd : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (j k)) (j k) :=
      (((hΦa _ (hball hk).2.2).fderiv_right (m := 1) h11).differentiableAt one_ne_zero).hasFDerivAt
    have h2 := hd.comp k (hjd k hk).hasFDerivAt
    rw [show fderiv ℝ (fderiv ℝ Φ) (j k) = 0 from h1, ContinuousLinearMap.zero_comp] at h2
    exact h2
  have hAc : ∀ k ∈ Q, fderiv ℝ Φ (j k) = L := fun k hk ↦ by
    have h1 := _root_.Metric.isOpen_ball.is_const_of_fderiv_eq_zero hQc
      (fun k hk ↦ (hAd k hk).differentiableAt.differentiableWithinAt) (fun k hk ↦ (hAd k hk).fderiv) hk hxQ
    rwa [hjx] at h1
  have hGd : ∀ k ∈ Q, HasFDerivAt (fun k ↦ Φ (j k) - L (j k)) (0 : K →L[ℝ] _) k := fun k hk ↦ by
    have h1 := ((hΦa _ (hball hk).2.2).differentiableAt hi).hasFDerivAt.comp k (hjd k hk).hasFDerivAt
    have h2 := L.hasFDerivAt.comp k (hjd k hk).hasFDerivAt
    have h3 := h1.sub h2
    rw [show fderiv ℝ Φ (j k) = L from hAc k hk, sub_self] at h3
    exact h3
  set d := Φ y₀ - L y₀ with hd
  have hΦj : ∀ k ∈ Q, Φ (j k) = L (j k) + d := fun k hk ↦ by
    have h1 := _root_.Metric.isOpen_ball.is_const_of_fderiv_eq_zero hQc
      (fun k hk ↦ (hGd k hk).differentiableAt.differentiableWithinAt) (fun k hk ↦ (hGd k hk).fderiv) hk hxQ
    simp only [hjx] at h1
    rw [hd, ← h1, add_sub_cancel]
  -- the isometry
  let α : ℝ × F → ℝ × F := fun y ↦ L y + d
  have hα : ContDiff ℝ ∞ α := L.contDiff.add contDiff_const
  let f : M → N := fun z ↦ e₂.symm (α (e₁ z))
  obtain ⟨G, hGo, hG⟩ := hA.isEmbedding.isInducing.isOpen_iff.1 (κ.isOpen_inter_preimage
    (_root_.Metric.isOpen_ball (x := κ x) (ε := δ)))
  let O₀ : Opens M := ⟨e₁.source ∩ e₁ ⁻¹' (α ⁻¹' e₂.target),
    e₁.isOpen_inter_preimage (e₂.open_target.preimage hα.continuous)⟩
  have hαy : α y₀ = e₂ (φ (ι x)) := by
    change L y₀ + d = _
    rw [hd, add_sub_cancel]
    change e₂ (φ (e₁.symm (e₁ (ι x)))) = _
    rw [e₁.left_inv hx₁]
  have hxO₀ : ι x ∈ O₀ := ⟨hx₁, by rw [mem_preimage, mem_preimage, ← hy₀, hαy]; exact e₂.map_source hx₂⟩
  have hαe : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ (fun z ↦ α (e₁ z)) e₁.source :=
    hα.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he₁)
  have hf : ContMDiffOn 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ f O₀ :=
    (contMDiffOn_symm_of_mem_maximalAtlas he₂).comp (hαe.mono fun z hz ↦ hz.1) fun z hz ↦ hz.2
  have hfe : ∀ z ∈ O₀, f z ∈ e₂.source := fun z hz ↦ e₂.map_target hz.2
  have hed : ∀ z ∈ e₁.source, MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₁ z := fun z hz ↦
    (contMDiffAt_of_mem_maximalAtlas he₁ hz).mdifferentiableAt hi
  have hed₂ : ∀ z ∈ e₂.source, MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ z := fun z hz ↦
    (contMDiffAt_of_mem_maximalAtlas he₂ hz).mdifferentiableAt hi
  -- `de₂ ∘ df = L ∘ de₁`
  have hdf : ∀ z ∈ O₀, ∀ v : ℝ × F, (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ (f z)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) f z v : ℝ × F) : ℝ × F) =
        L (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₁ z v : ℝ × F) := fun z hz v ↦ by
    have h1 := (hed₂ _ (hfe z hz)).hasMFDerivAt.comp z
      (((hf z hz).contMDiffAt (O₀.isOpen.mem_nhds hz)).mdifferentiableAt hi).hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun z ↦ α (e₁ z)) z _ :=
      (L.hasFDerivAt.add_const d).hasMFDerivAt.comp z (hed z hz.1).hasMFDerivAt
    have h3 : (fun z ↦ α (e₁ z)) =ᶠ[𝓝 z] e₂ ∘ f :=
      eventually_of_mem (O₀.isOpen.mem_nhds hz) fun z hz ↦ (e₂.right_inv hz.2).symm
    have h4 := (h1.congr_of_eventuallyEq h3).mfderiv.symm.trans h2.mfderiv
    exact congrArg (fun T : (ℝ × F) →L[ℝ] (ℝ × F) ↦ T v) h4
  have hiso : gM.IsIsometricOn gN ∞ O₀ f := by
    refine ⟨hf, fun z hz v w ↦ ?_⟩
    have h1 := hi₂ _ (hfe z hz) (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) f z v : ℝ × F)
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) f z w : ℝ × F)
    rw [hdf z hz, hdf z hz, (hslice x hx₁ hx₀D).1, hi₁ z hz.1] at h1
    exact h1.symm
  -- `df = dφ` at `ι x`
  have hφx : f (ι x) = φ (ι x) := by
    change e₂.symm (α y₀) = _
    rw [hαy, e₂.left_inv hx₂]
  have hfut : gN.val (f (ι x)) (τN.field (f (ι x)))
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) f (ι x) (τM.field (ι x))) < 0 := by
    have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) φ (ι x) :=
      ((hφ _ (hιφ (mem_range_self x))).contMDiffAt
        (φ.open_source.mem_nhds (hιφ (mem_range_self x)))).mdifferentiableAt hi
    have h1 := (hed₂ _ hx₂).hasMFDerivAt.comp (ι x) hφd.hasMFDerivAt
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) (fun z ↦ Φ (e₁ z)) (ι x) _ :=
      ((hΦa y₀ hx₀D).differentiableAt hi).hasFDerivAt.hasMFDerivAt.comp (ι x) (hed _ hx₁).hasMFDerivAt
    have h3 : (e₂ ∘ φ) =ᶠ[𝓝 (ι x)] fun z ↦ Φ (e₁ z) := by
      filter_upwards [e₁.open_source.mem_nhds hx₁] with z hz
      change _ = e₂ (φ (e₁.symm (e₁ z)))
      rw [e₁.left_inv hz]; rfl
    have h4 := h1.mfderiv.symm.trans (h2.congr_of_eventuallyEq h3).mfderiv
    have h5 : ∀ v : ℝ × F, (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ (φ (ι x))
        (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) φ (ι x) v : ℝ × F) : ℝ × F) =
          L (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₁ (ι x) v : ℝ × F) := fun v ↦
      congrArg (fun T : (ℝ × F) →L[ℝ] (ℝ × F) ↦ T v) h4
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ (φ (ι x))) :=
      (Metric.mdifferentiable_of_mem_maximalAtlas he₂').mfderiv_injective hx₂
    have key : ∀ (a b : N) (v w : ℝ × F), a = b → (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ a v : ℝ × F) =
        mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) e₂ b w → b = φ (ι x) →
          gN.form b (τN.field b) w < 0 → gN.form a (τN.field a) v < 0 := by
      rintro a _ v w rfl h6 rfl h7
      rw [hinj h6]; exact h7
    exact key _ _ _ _ hφx ((hdf _ hxO₀ _).trans (h5 _).symm) rfl (hjet.isFutureTimelike _ (mem_range_self x)).2
  have hcont := TimeOrientation.continuousOn_val_field_mfderiv τM τN O₀.isOpen (hf.of_le h1i)
  have hOf : IsOpen (O₀ ∩ {z | gN.val (f z) (τN.field (f z))
      (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) f z (τM.field z)) < 0} : Set M) :=
    hcont.isOpen_inter_preimage O₀.isOpen isOpen_Iio
  refine ⟨⟨_, hOf⟩ ⊓ ⟨G, hGo⟩, f, ⟨⟨hxO₀, hfut⟩, ?_⟩, ⟨⟨hf.mono fun z hz ↦ hz.1.1, fun z hz ↦
    hiso.val_mfderiv z hz.1.1⟩, fun z hz ↦ hz.1.2⟩, fun s hs ↦ ?_⟩
  · have : x ∈ ι ⁻¹' G := by rw [hG]; exact ⟨mem_chart_source K x, hxQ⟩
    exact this
  · have h1 : s ∈ ι ⁻¹' G := hs.2
    rw [hG] at h1
    have h2 := hΦj _ h1.2
    have h3 : j (κ s) = e₁ (ι s) := by simp only [j]; rw [κ.left_inv h1.1]
    rw [h3] at h2
    have h4 := hball h1.2
    rw [mem_inter_iff, mem_preimage, mem_preimage, κ.left_inv h1.1] at h4
    have h5 := ((hD _).1 h4.2.2).2.2
    change e₂.symm (L (e₁ (ι s)) + d) = _
    rw [← h2]
    change e₂.symm (e₂ (φ (e₁.symm (e₁ (ι s))))) = _
    rw [e₂.left_inv h5, e₁.left_inv h4.2.1]

end Flat

end Lorentz
