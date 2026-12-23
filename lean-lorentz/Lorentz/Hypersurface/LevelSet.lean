import Lorentz.Hypersurface.Basic
import Lorentz.MetricRegularity
import Causal.ErsUniqueness

/-!
# Level sets with a timelike gradient are spacelike hypersurfaces

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 2, for the
consumers T-lor-time-separation (`{τ_q = c}`) and T-loc-vacuum-slice. No label is marked.

mathlib has no regular value theorem at the pin, so the manifold structure of a level set is built here.

* `RegularLevel E M K m`: an open set `U` of `M`, a function `f` of class C^m on `U`, `m ≥ 1`, and a
  value `c` with `df ≠ 0` at the points of `U` where `f = c`; `K` is a model space with
  `dim K + 1 = dim E`.
* `RegularLevel.Carrier`: the subtype `{x ∈ U | f x = c}`, with instances `ChartedSpace K` and
  `IsManifold 𝓘(ℝ, K) m`. The inclusion is of class C^m (`contMDiff_val`), an immersion
  (`mfderiv_val_injective`) and a topological embedding (`isEmbedding_val`).
* `Metric.HasGradient g f x w`: `w` is the gradient of `f` at `x`, `g(w, ·) = df_x`.
* `RegularLevel.isSpacelikeHypersurface`: **if the gradient is timelike along the level set, the
  inclusion is a spacelike hypersurface**; `RegularLevel.ofTimelikeGradient`: then `df ≠ 0` is
  automatic; `RegularLevel.unitNormal_eq`: the future unit normal is the normalised gradient, when the
  gradient is future-directed.
* `TimeOrientation.isAcausalOn_level`: **a level set of a function that increases along the future
  causal vectors of `U` is acausal in `U`.** `TimeOrientation.isAcausalOn_level_of_gradient`: for a
  past-directed timelike gradient.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `f` of class C^m, `m ≥ 1`, on a C^m manifold | ✓ carried, on the open `U` only |
| `E` finite-dimensional | ✓ carried by the structure theorem; not used by the acausality |
| the gradient timelike | on the level set for the hypersurface; on `U` for the acausality |

## SCOPE (disclosed)

* The signature being `(-, +, …, +)`, a function that increases to the future has a **past-directed**
  gradient. For `τ_q`, which decreases to the future, apply `unitNormal_eq` to `τ_q` and the
  acausality statements to `-τ_q` (`Hypersurface/TimeLevel.lean`).
* The charted space depends on a choice of charts; two choices give the same C^m structure, the one for
  which the inclusion is an embedding. This is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K] {m : ℕ∞ω}

/-! ### Straightening a function -/

/-- A nonzero functional is the first coordinate of an isomorphism `E ≃ ℝ × K`. -/
theorem exists_equiv_fst_eq [FiniteDimensional ℝ E] [FiniteDimensional ℝ K]
    (hK : finrank ℝ K + 1 = finrank ℝ E) {l : E →L[ℝ] ℝ} (hl : l ≠ 0) :
    ∃ L : E ≃L[ℝ] ℝ × K, ∀ v, (L v).1 = l v := by
  obtain ⟨s, hs⟩ : ∃ s, l s = 1 := by
    obtain ⟨s, hs⟩ : ∃ s, l s ≠ 0 := by
      by_contra hn
      push Not at hn
      exact hl (ContinuousLinearMap.ext hn)
    exact ⟨(l s)⁻¹ • s, by simp [hs]⟩
  have hker : finrank ℝ (LinearMap.ker (l : E →ₗ[ℝ] ℝ)) = finrank ℝ K := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (l : E →ₗ[ℝ] ℝ)
    have h2 : LinearMap.range (l : E →ₗ[ℝ] ℝ) = ⊤ :=
      LinearMap.range_eq_top.2 fun r ↦ ⟨r • s, by simp [hs]⟩
    rw [h2, finrank_top, finrank_self] at h1
    omega
  let ψ := LinearEquiv.ofFinrankEq _ _ hker
  let P : E →ₗ[ℝ] LinearMap.ker (l : E →ₗ[ℝ] ℝ) :=
    LinearMap.codRestrict _ (LinearMap.id - (l : E →ₗ[ℝ] ℝ).smulRight s) fun v ↦ by
      simp [LinearMap.mem_ker, hs]
  let A : E →ₗ[ℝ] ℝ × K := (l : E →ₗ[ℝ] ℝ).prod (ψ.toLinearMap ∘ₗ P)
  have hA : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun v hv ↦ ?_
    have h1 : l v = 0 := congrArg Prod.fst hv
    have h2 : ψ (P v) = 0 := congrArg Prod.snd hv
    have h3 : v - l v • s = 0 := congrArg Subtype.val ((map_eq_zero_iff ψ ψ.injective).1 h2)
    simpa [h1] using h3
  have hd : finrank ℝ E = finrank ℝ (ℝ × K) := by
    rw [finrank_prod, finrank_self]; omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq A hA hd).toContinuousLinearEquiv, fun _ ↦ rfl⟩

/-- **Straightening**: near a point where `df ≠ 0`, `f - c` is the first coordinate of a C^m chart with
values in `ℝ × K`. -/
theorem exists_straightening [IsManifold 𝓘(ℝ, E) m M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ K]
    (hm : m ≠ 0) (hK : finrank ℝ K + 1 = finrank ℝ E) {U : Opens M} {f : M → ℝ} (c : ℝ)
    (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m f U) {p : M} (hp : p ∈ U)
    (hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph M (ℝ × K), p ∈ Θ.source ∧ Θ.source ⊆ U ∧
      (∀ x ∈ Θ.source, (Θ x).1 = f x - c) ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) m Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × K) 𝓘(ℝ, E) m Θ.symm Θ.target := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
  set e := chartAt E p with he
  have hps : p ∈ e.source := mem_chart_source E p
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) m M := IsManifold.chart_mem_maximalAtlas p
  have hfp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m f p := (hf p hp).contMDiffAt (U.isOpen.mem_nhds hp)
  let l : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f p
  have hl : l ≠ 0 := hd
  have hD : HasFDerivAt (f ∘ e.symm) l (e p) := by
    have h1 := (hfp.mdifferentiableAt hm).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ] at h1
    exact h1
  obtain ⟨L, hL⟩ := exists_equiv_fst_eq hK hl
  let P : E →L[ℝ] K := (ContinuousLinearMap.snd ℝ ℝ K).comp (L : E →L[ℝ] ℝ × K)
  let H : E → ℝ × K := fun y ↦ (f (e.symm y) - c, P y)
  set V₀ : Set E := e.target ∩ e.symm ⁻¹' U with hV₀
  have hV₀o : IsOpen V₀ := e.isOpen_inter_preimage_symm U.isOpen
  have hpV₀ : e p ∈ V₀ := ⟨e.map_source hps, by rw [mem_preimage, e.left_inv hps]; exact hp⟩
  have hfV : ContDiffOn ℝ m (f ∘ e.symm) V₀ := contMDiffOn_iff_contDiffOn.1
    (hf.comp ((contMDiffOn_symm_of_mem_maximalAtlas hea).mono inter_subset_left) fun y hy ↦ hy.2)
  have hHV : ContDiffOn ℝ m H V₀ := (hfV.sub contDiffOn_const).prodMk P.contDiff.contDiffOn
  have hHat : ∀ y ∈ V₀, ContDiffAt ℝ m H y := fun y hy ↦ hHV.contDiffAt (hV₀o.mem_nhds hy)
  have hHD : HasFDerivAt H (L : E →L[ℝ] ℝ × K) (e p) := by
    have h1 := (hD.sub_const c).prodMk (P.hasFDerivAt (x := e p))
    refine h1.congr_fderiv ?_
    ext v
    · exact (hL v).symm
    · rfl
  -- the open set where the derivative is invertible
  set V : Set E := V₀ ∩ fderiv ℝ H ⁻¹' range ((↑) : (E ≃L[ℝ] ℝ × K) → E →L[ℝ] ℝ × K) with hV
  have hVo : IsOpen V := (hHV.continuousOn_fderiv_of_isOpen hV₀o
    (ENat.one_le_iff_ne_zero_withTop.2 hm)).isOpen_inter_preimage hV₀o ContinuousLinearEquiv.isOpen
  have hpV : e p ∈ V := ⟨hpV₀, L, hHD.fderiv.symm⟩
  let Ψ := (hHat _ hpV₀).toOpenPartialHomeomorph H hHD hm
  let Φ := Ψ.restrOpen V hVo
  have hΦs : ∀ y, y ∈ Φ.source ↔ y ∈ Ψ.source ∧ y ∈ V := fun y ↦ by
    simp [Φ]
  have hΦsymm : ∀ z ∈ Φ.target, ContDiffAt ℝ m Φ.symm z := fun z hz ↦ by
    have h1 := ((hΦs _).1 (Φ.map_target hz)).2
    obtain ⟨L', hL'⟩ := h1.2
    refine Φ.contDiffAt_symm (f₀' := L') hz ?_ (hHat _ h1.1)
    rw [hL']
    exact ((hHat _ h1.1).differentiableAt hm).hasFDerivAt
  refine ⟨e.trans Φ, ?_, ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hps, (hΦs _).2 ⟨(hHat _ hpV₀).mem_toOpenPartialHomeomorph_source hHD hm, hpV⟩⟩
  · intro x hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    have h1 := ((hΦs _).1 hx.2).2.1.2
    rwa [mem_preimage, e.left_inv hx.1] at h1
  · rw [OpenPartialHomeomorph.trans_source] at hx
    change f (e.symm (e x)) - c = f x - c
    rw [e.left_inv hx.1]
  · rw [OpenPartialHomeomorph.trans_source]
    refine ContMDiffOn.comp (t := V₀) hHV.contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hea).mono inter_subset_left) fun x hx ↦ ((hΦs _).1 hx.2).2.1
  · rw [OpenPartialHomeomorph.trans_target]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hea).comp
      (fun z hz ↦ (hΦsymm z hz.1).contMDiffAt.contMDiffWithinAt) fun z hz ↦ hz.2

/-! ### The manifold structure of a level set -/

variable (E M K m) in
/-- **A regular level set**: a function `f` of class C^m, `m ≥ 1`, on an open set `U` of `M`, and a value
`c` such that `df ≠ 0` at the points of `U` where `f = c`. `K` is a model space of dimension
`dim E - 1`, for instance `EuclideanSpace ℝ (Fin d)`. -/
structure RegularLevel where
  /-- The open set where the function is studied. -/
  U : Opens M
  /-- The function. -/
  f : M → ℝ
  /-- The value. -/
  c : ℝ
  ne_zero : m ≠ 0
  finrank_add_one : finrank ℝ K + 1 = finrank ℝ E
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m f U
  mfderiv_ne_zero : ∀ x ∈ U, f x = c → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0

namespace RegularLevel

variable (R : RegularLevel E M K m)

/-- The level set `{x ∈ U | f x = c}`, as a type. -/
def Carrier : Type v := {x : M // x ∈ R.U ∧ R.f x = R.c}

instance : TopologicalSpace R.Carrier := inferInstanceAs (TopologicalSpace {x : M // x ∈ R.U ∧ R.f x = R.c})

/-- The inclusion of the level set. -/
def val : R.Carrier → M := Subtype.val

theorem mem_U (x : R.Carrier) : R.val x ∈ R.U := x.2.1

theorem f_val (x : R.Carrier) : R.f (R.val x) = R.c := x.2.2

theorem range_val : range R.val = {x | x ∈ R.U ∧ R.f x = R.c} := Subtype.range_coe

theorem isEmbedding_val : IsEmbedding R.val := IsEmbedding.subtypeVal

theorem injective_val : Function.Injective R.val := Subtype.val_injective

variable [IsManifold 𝓘(ℝ, E) m M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ K]

/-- A chart of `M` near `p` in which `f - c` is the first coordinate. -/
def straight (p : R.Carrier) : OpenPartialHomeomorph M (ℝ × K) :=
  (exists_straightening R.ne_zero R.finrank_add_one R.c R.contMDiffOn (R.mem_U p)
    (R.mfderiv_ne_zero _ (R.mem_U p) (R.f_val p))).choose

theorem straight_spec (p : R.Carrier) : R.val p ∈ (R.straight p).source ∧ (R.straight p).source ⊆ R.U ∧
    (∀ x ∈ (R.straight p).source, (R.straight p x).1 = R.f x - R.c) ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × K) m (R.straight p) (R.straight p).source ∧
      ContMDiffOn 𝓘(ℝ, ℝ × K) 𝓘(ℝ, E) m (R.straight p).symm (R.straight p).target :=
  (exists_straightening R.ne_zero R.finrank_add_one R.c R.contMDiffOn (R.mem_U p)
    (R.mfderiv_ne_zero _ (R.mem_U p) (R.f_val p))).choose_spec

theorem straight_apply (p x : R.Carrier) (hx : R.val x ∈ (R.straight p).source) :
    R.straight p (R.val x) = (0, (R.straight p (R.val x)).2) :=
  Prod.ext (by rw [(R.straight_spec p).2.2.1 _ hx, R.f_val, sub_self]) rfl

theorem straight_symm_mem (p : R.Carrier) {k : K} (hk : ((0 : ℝ), k) ∈ (R.straight p).target) :
    (R.straight p).symm (0, k) ∈ R.U ∧ R.f ((R.straight p).symm (0, k)) = R.c := by
  have h1 := (R.straight p).map_target hk
  refine ⟨(R.straight_spec p).2.1 h1, ?_⟩
  have h2 := (R.straight_spec p).2.2.1 _ h1
  rw [(R.straight p).right_inv hk] at h2
  exact (sub_eq_zero.1 h2.symm)

open Classical in
/-- The inverse of `slice`: `k ↦ straight⁻¹ (0, k)`. -/
def sliceInv (p : R.Carrier) (k : K) : R.Carrier :=
  if hk : ((0 : ℝ), k) ∈ (R.straight p).target then
    ⟨(R.straight p).symm (0, k), R.straight_symm_mem p hk⟩ else p

theorem val_sliceInv (p : R.Carrier) {k : K} (hk : ((0 : ℝ), k) ∈ (R.straight p).target) :
    R.val (R.sliceInv p k) = (R.straight p).symm (0, k) := by
  unfold sliceInv
  rw [dif_pos hk]
  rfl

/-- The chart of the level set given by the second coordinate of `straight`. -/
def slice (p : R.Carrier) : OpenPartialHomeomorph R.Carrier K where
  toFun x := (R.straight p (R.val x)).2
  invFun := R.sliceInv p
  source := R.val ⁻¹' (R.straight p).source
  target := {k | ((0 : ℝ), k) ∈ (R.straight p).target}
  map_source' x hx := by
    change ((0 : ℝ), (R.straight p (R.val x)).2) ∈ (R.straight p).target
    rw [← R.straight_apply p x hx]
    exact (R.straight p).map_source hx
  map_target' k hk := by
    rw [mem_preimage, R.val_sliceInv p hk]
    exact (R.straight p).map_target hk
  left_inv' x hx := by
    have h1 : ((0 : ℝ), (R.straight p (R.val x)).2) ∈ (R.straight p).target := by
      rw [← R.straight_apply p x hx]
      exact (R.straight p).map_source hx
    refine R.injective_val ?_
    rw [R.val_sliceInv p h1, ← R.straight_apply p x hx, (R.straight p).left_inv hx]
  right_inv' k hk := by
    rw [R.val_sliceInv p hk, (R.straight p).right_inv hk]
  open_source := (R.straight p).open_source.preimage R.isEmbedding_val.continuous
  open_target := (R.straight p).open_target.preimage (by fun_prop : Continuous fun k : K ↦ ((0 : ℝ), k))
  continuousOn_toFun := continuous_snd.comp_continuousOn
    ((R.straight p).continuousOn.comp R.isEmbedding_val.continuous.continuousOn fun _ hx ↦ hx)
  continuousOn_invFun := by
    rw [R.isEmbedding_val.continuousOn_iff]
    exact ((R.straight p).continuousOn_symm.comp
      (by fun_prop : Continuous fun k : K ↦ ((0 : ℝ), k)).continuousOn fun k hk ↦ hk).congr
        fun k hk ↦ R.val_sliceInv p hk

theorem val_slice_symm (p : R.Carrier) {k : K} (hk : k ∈ (R.slice p).target) :
    R.val ((R.slice p).symm k) = (R.straight p).symm (0, k) := R.val_sliceInv p hk

instance : ChartedSpace K R.Carrier where
  atlas := range R.slice
  chartAt := R.slice
  mem_chart_source p := (R.straight_spec p).1
  chart_mem_atlas p := mem_range_self p

omit [FiniteDimensional ℝ K] in
theorem contMDiff_const_prod : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, ℝ × K) m fun k : K ↦ ((0 : ℝ), k) :=
  (contDiff_const.prodMk contDiff_id).contMDiff

instance isManifold : IsManifold 𝓘(ℝ, K) m R.Carrier := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, K) m R.Carrier ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  have h1 : ContMDiffOn 𝓘(ℝ, K) 𝓘(ℝ, ℝ × K) m
      (fun k ↦ R.straight q ((R.straight p).symm (0, k))) ((R.slice p).symm.trans (R.slice q)).source := by
    refine (R.straight_spec q).2.2.2.1.comp ((R.straight_spec p).2.2.2.2.comp
      contMDiff_const_prod.contMDiffOn fun k hk ↦ ?_) fun k hk ↦ ?_
    · rw [OpenPartialHomeomorph.trans_source] at hk
      exact hk.1
    · rw [OpenPartialHomeomorph.trans_source] at hk
      have h2 : R.val ((R.slice p).symm k) ∈ (R.straight q).source := hk.2
      rwa [R.val_slice_symm p hk.1] at h2
  refine (contMDiffOn_iff_contDiffOn.1 h1).snd.congr fun k hk ↦ ?_
  rw [OpenPartialHomeomorph.trans_source] at hk
  change (R.straight q (R.val ((R.slice p).symm k))).2 = _
  rw [R.val_slice_symm p hk.1]

/-- The inclusion of a regular level set is of class C^m. -/
theorem contMDiff_val : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) m R.val := fun p ↦ by
  have hps : p ∈ (R.slice p).source := mem_chart_source K p
  have h1 : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, K) m (R.slice p) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hps
  have h2 : ContMDiffAt 𝓘(ℝ, K) 𝓘(ℝ, E) m (fun k ↦ (R.straight p).symm ((0 : ℝ), k)) (R.slice p p) := by
    refine ContMDiffAt.comp (g := (R.straight p).symm) _ ?_ contMDiff_const_prod.contMDiffAt
    exact (R.straight_spec p).2.2.2.2.contMDiffAt
      ((R.straight p).open_target.mem_nhds ((R.slice p).map_source hps))
  refine (h2.comp p h1).congr_of_eventuallyEq ?_
  filter_upwards [(R.slice p).open_source.mem_nhds hps] with x hx
  change _ = (R.straight p).symm (0, R.slice p x)
  rw [← R.val_slice_symm p ((R.slice p).map_source hx), (R.slice p).left_inv hx]

/-- The inclusion of a regular level set is an immersion. -/
theorem mfderiv_val_injective (p : R.Carrier) :
    Function.Injective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) R.val p) := by
  have hps : p ∈ (R.slice p).source := mem_chart_source K p
  haveI : IsManifold 𝓘(ℝ, K) 1 R.Carrier := .of_le (ENat.one_le_iff_ne_zero_withTop.2 R.ne_zero)
  have h1 : Function.Injective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, K) (R.slice p) p) :=
    (mdifferentiable_chart (I := 𝓘(ℝ, K)) p).mfderiv_injective hps
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, K) (fun x ↦ (R.straight p x).2) (R.val p) :=
    (contDiff_snd.contMDiff.contMDiffAt.comp (R.val p) ((R.straight_spec p).2.2.2.1.contMDiffAt
      ((R.straight p).open_source.mem_nhds (R.straight_spec p).1))).mdifferentiableAt R.ne_zero
  have h3 := mfderiv_comp p h2 (R.contMDiff_val.mdifferentiable R.ne_zero p)
  have h4 : Function.Injective ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, K) (fun x ↦ (R.straight p x).2) (R.val p)).comp
      (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) R.val p)) := by
    rw [← h3]
    exact h1
  exact Function.Injective.of_comp h4

/-- The tangent vectors of a level set are in the kernel of `df`. -/
theorem mfderiv_f_val (p : R.Carrier) (v : TangentSpace 𝓘(ℝ, K) p) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) R.f (R.val p) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) R.val p v) = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) R.f (R.val p) :=
    (R.contMDiffOn.contMDiffAt (R.U.isOpen.mem_nhds (R.mem_U p))).mdifferentiableAt R.ne_zero
  have h2 := mfderiv_comp p h1 (R.contMDiff_val.mdifferentiable R.ne_zero p)
  have h3 : R.f ∘ R.val = fun _ ↦ R.c := funext R.f_val
  rw [h3, mfderiv_const] at h2
  exact (congrArg (fun L : K →L[ℝ] ℝ ↦ L v) h2).symm

end RegularLevel

/-! ### Level sets with a timelike gradient -/

variable [IsManifold 𝓘(ℝ, E) 1 M] {g : Metric E M}

/-- `w` is the **gradient** of `f` at `x`: `g(w, ·) = df_x`. -/
def Metric.HasGradient (g : Metric E M) (f : M → ℝ) (x : M) (w : TangentSpace 𝓘(ℝ, E) x) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, E) x, g.val x w v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v

theorem Metric.HasGradient.mfderiv_ne_zero {f : M → ℝ} {x : M} {w : TangentSpace 𝓘(ℝ, E) x}
    (h : g.HasGradient f x w) (hw : g.IsTimelike w) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x ≠ 0 := fun h0 ↦ by
  have h1 := h w
  rw [h0] at h1
  exact hw.ne h1

namespace RegularLevel

/-- The regular level set of a function whose gradient is timelike along it. -/
def ofTimelikeGradient (g : Metric E M) (U : Opens M) (f : M → ℝ) (c : ℝ) (hm : m ≠ 0)
    (hK : finrank ℝ K + 1 = finrank ℝ E) (hf : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) m f U)
    (hgrad : ∀ x ∈ U, f x = c → ∃ w, g.IsTimelike w ∧ g.HasGradient f x w) : RegularLevel E M K m where
  U := U
  f := f
  c := c
  ne_zero := hm
  finrank_add_one := hK
  contMDiffOn := hf
  mfderiv_ne_zero x hx hc := by
    obtain ⟨w, hw, h⟩ := hgrad x hx hc
    exact h.mfderiv_ne_zero hw

variable (R : RegularLevel E M K m) [IsManifold 𝓘(ℝ, E) m M] [FiniteDimensional ℝ E]
  [FiniteDimensional ℝ K]

/-- **A regular level set with timelike gradient is a spacelike hypersurface**, of class C^m
(`contMDiff_val`). -/
theorem isSpacelikeHypersurface (g : Metric E M)
    (hgrad : ∀ x ∈ R.U, R.f x = R.c → ∃ w, g.IsTimelike w ∧ g.HasGradient R.f x w) :
    g.IsSpacelikeHypersurface K R.val where
  contMDiff := R.contMDiff_val.of_le (ENat.one_le_iff_ne_zero_withTop.2 R.ne_zero)
  injective := R.injective_val
  finrank_add_one := R.finrank_add_one
  val_pos p v hv := by
    obtain ⟨w, hw, h⟩ := hgrad _ (R.mem_U p) (R.f_val p)
    refine hw.pos_of_orthogonal ((h _).trans (R.mfderiv_f_val p v)) fun h0 ↦ hv ?_
    exact R.mfderiv_val_injective p (h0.trans (map_zero _).symm)

/-- **The future unit normal of a level set is its normalised gradient**, when the gradient is timelike
and future-directed; for a past-directed one, that is for `f` increasing to the future, take `-f`. -/
theorem unitNormal_eq (τ : TimeOrientation g) (h : g.IsSpacelikeHypersurface K R.val) (p : R.Carrier)
    {w : TangentSpace 𝓘(ℝ, E) (R.val p)} (hw : τ.IsFutureTimelike w) (hg : g.HasGradient R.f (R.val p) w) :
    h.unitNormal τ p = (√(-g.val (R.val p) w w))⁻¹ • w := by
  have h1 : IsFutureUnitNormal (g.form (R.val p)) (τ.field (R.val p)) (tangentHyperplane E K R.val p)
      ((√(-g.form (R.val p) w w))⁻¹ • w) := by
    refine isFutureUnitNormal_smul ?_ hw.1 hw.2
    rintro _ ⟨v, rfl⟩
    exact (hg _).trans (R.mfderiv_f_val p v)
  exact (h.eq_unitNormal τ (fun v ↦ h1.orthogonal _ ⟨v, rfl⟩) h1.val_self h1.future).symm

end RegularLevel

/-! ### Acausality of level sets -/

namespace TimeOrientation

variable (τ : TimeOrientation g) {U : Opens M} {f : M → ℝ}

/-- A function whose derivative is positive on the future causal vectors of `U` increases strictly along
`≤_U`. -/
theorem lt_of_le_of_mfderiv_pos (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hpos : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) {x y : M} (h : τ.causality.le U x y) (hne : x ≠ y) :
    f x < f y := by
  rcases h with ⟨h, -⟩ | h
  · exact absurd h hne
  · clear hne
    induction h with
    | single h =>
      obtain ⟨γ, hγ⟩ := h
      exact hγ.lt_of_mfderiv_pos hf hpos
    | tail _ h ih =>
      obtain ⟨γ, hγ⟩ := h
      exact ih.trans (hγ.lt_of_mfderiv_pos hf hpos)

/-- **A level set of a function increasing along the future causal vectors of `U` is acausal in `U`.** -/
theorem isAcausalOn_level (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hpos : ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) x, τ.IsFutureCausal v →
      (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v) (c : ℝ) :
    τ.causality.IsAcausalOn U {x | x ∈ U ∧ f x = c} := by
  rintro x ⟨-, hx⟩ y ⟨-, hy⟩ h
  by_contra hne
  exact (τ.lt_of_le_of_mfderiv_pos hf hpos h hne).ne (hx.trans hy.symm)

/-- A past-directed timelike gradient makes `df` positive on the future causal vectors. -/
theorem mfderiv_pos_of_gradient {x : M} {w : TangentSpace 𝓘(ℝ, E) x} (hw : τ.IsFutureTimelike (-w))
    (hg : g.HasGradient f x w) {v : TangentSpace 𝓘(ℝ, E) x} (hv : τ.IsFutureCausal v) :
    (0 : ℝ) < mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x v := by
  have h1 : g.val x (-w) v < 0 := g.val_neg_of_val_neg (τ.timelike x) hw.1 hw.2 hv.1 hv.2
  rw [map_neg, _root_.neg_apply, neg_lt_zero, hg v] at h1
  exact h1

/-- **The level sets of a function with past-directed timelike gradient on `U` are acausal in `U`.** -/
theorem isAcausalOn_level_of_gradient (hf : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)
    (hgrad : ∀ x ∈ U, ∃ w, τ.IsFutureTimelike (x := x) (-w) ∧ g.HasGradient f x w) (c : ℝ) :
    τ.causality.IsAcausalOn U {x | x ∈ U ∧ f x = c} :=
  τ.isAcausalOn_level hf (fun x hx v hv ↦ by
    obtain ⟨w, hw, hg⟩ := hgrad x hx
    exact τ.mfderiv_pos_of_gradient hw hg hv) c

end TimeOrientation

end Lorentz
