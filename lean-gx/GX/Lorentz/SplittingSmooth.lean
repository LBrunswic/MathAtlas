import GX.Lorentz.TimeSmoothLines
import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# BBS § 6.4: a globally hyperbolic singular AdS spacetime with particles is diffeomorphic to `S × ℝ`, at the lines too

* **`bbscor:splitting`** — `colI_v1.tex:2552` — `exists_splitting_diffeomorph`.

In the readings of record DEC-344 and DEC-339 (b)–(d). Target `T-bbs-s6-splitting-smooth` (`roadmap/roadmap.toml`, paper
`bbs`). `GX.ParticleSplitting` has « ≈ » as a homeomorphism, `C^∞` off the lines; here it is a diffeomorphism. `l.` is a line of `papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard
axioms only.

> If `(M, g₀)` is globally hyperbolic, there is a decomposition `M ≈ S × ℝ` where every level `S × {∗}` is a
> Cauchy surface, and very vertical line `{∗} × ℝ` is a singular line or a time-like line. (l.2554–2556)
>
> Then the map `F: M → S × ℝ` defined by `F(x) = (p(x), T(x))` is the desired diffeomorphism between `M` and `S × ℝ`.
> (l.2568–2570)

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1, `C` its Causality of record; `M` has the
`C^∞` structure `GX.ParticleAtlas.smoothStructure`.
* **`exists_splitting_diffeomorph`**: if `A.IsGloballyHyperbolicFor C` there are `T : M → ℝ`, `C^∞` on `M` in the sense of
  `GX.TimeSmoothLines.IsSmoothTimeFunctionOn`, with Cauchy levels, and a splitting `F : M ≃ₜ T⁻¹(0) × ℝ`
  (`GX.ParticleSplitting.IsSplitting`: time, vertical lines singular or time-like) which is a `C^∞` diffeomorphism, the
  points of the lines included. Every level `T⁻¹(t)` is a Cauchy surface of record and a `C^∞` surface embedded in `M`.
* **`exists_isSplitting_diffeomorph`**: the same for every such `T` with Cauchy levels.
* `levelAtlas`, **`levelStructure`**: the level `T⁻¹(c)` of a `C^∞` function on a manifold modelled on `ℝ × ℂ`, not critical
  on this level. Its charts are the `ζ` of all the `C^∞` charts of `M` of the form `(T − c, ζ)`. `isManifold_level`,
  **`isSmoothEmbedding_level`**. `levelSurface`: the case of a smooth time function.
* `contMDiffAt_iff_of_isSmoothEmbedding`: a map to an embedded surface is `C^∞` if and only if it is so as a map to `M`; so
  **`contMDiff_id_of_isSmoothEmbedding`**: the structure for which the inclusion is a `C^∞` embedding is the only one.
* `contMDiff_of_diagonal`: a flow parametrised by `T` is `C^∞` if it is so at the points `(x, T(x))`. `exists_diffeomorph`:
  then `(p, T)` is a diffeomorphism.
* `exists_splitting_along`: the splitting along a given field; **`exists_vertical_eq`**: near a point of a line its verticals
  are those of the static charts; `contMDiff_flow`.
* Instance: `exists_splitting_diffeomorph_instance`, `ℝ × HypPlaneCone θ`, any `θ > 0`, with its particle; `S` is not
  compact and has a singular point.

The proof. `Z` is a time-like field, vertical about the lines, with `dT(Z) = 1`, and `W(x, t) = F⁻¹(p(x), t)` its flow,
parametrised by `T`. Off the lines `W` is `C^∞` (`IsSplitting.smooth`). Near a point of a line `T = u(t)`, `t` the time of a
chart `g` into `𝒫_θ` and `u` a `C^∞` function with `u′ > 0`. The curve `s ↦ g⁻¹(u⁻¹(s), pr₂ g(y))` is a curve of `Z`,
so it is `s ↦ W(y, s)`: in the coordinates `(t, ζ)` the flow is `((t, ζ), s) ↦ (u⁻¹(s), ζ)`, which is `C^∞` across `ζ = 0`.
So `W` is `C^∞` at every `(x, T(x))`, then at every `(x, t)`, by `W(W(x, s), t) = W(x, t)` and the connectedness of `ℝ`.
`S = T⁻¹(0)` is a surface since `dT ≠ 0`, and `F = (W(·, 0), T)`, `F⁻¹ = W` on `S × ℝ`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold with only massive particles, no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible hypotheses, DEC-339 (c) |
| globally hyperbolic (l.2465) | ✓ `A.IsGloballyHyperbolicFor C` |
| `M ≈ S × ℝ`, « the desired diffeomorphism » (l.2554, l.2569) | ✓ `Diffeomorph`, for a chosen `C^∞` structure of `M`, DEC-344, see (a) |
| `S` | ✓ `T⁻¹(0)`, with the structure induced by `M`, see (b) |
| every level is a Cauchy surface | ✓ `IsSmoothCauchySurfaceFor`, every `t ∈ ℝ`, and embedded in `M` |
| a vertical line is a singular line or a time-like line | ✓ `IsSplitting`, as in `GX.ParticleSplitting` |

## SCOPE (disclosed)

* **(a) The structure of `M`** is a choice: the atlas of `GX.ParticleAtlas`, whose charts at the lines are `(t, ζ)`, `t` the
  static time. The printed coordinates of l.2302, centred at all the points of a line, are not `C²`-compatible for a cone
  angle `< 2π` (`GX.ParticleAtlas.printed_incompatible`), so they do not define another one. The
  modulus of `ζ` is a choice too, and another one may give another structure (SCOPE (a) of `GX.ParticleAtlas`); by hand, the
  same `F` is a diffeomorphism for it, since near the lines `T` is a function of `t` and the flow acts on `t` alone.
  The statement is on the manifold `M`, not on `g₀`, which is given off the lines only.
* **(b) `S`** is a level of `T`, as in DEC-339 (b). For another Cauchy surface there is the homeomorphism
  `GX.ParticleSplitting.IsSplitting.exists_homeomorph_onto`; nothing is said here on its smoothness.
* **(c) `F`** is one splitting, along a field which is vertical near the lines. Not every `F` with
  `IsSplitting` is a diffeomorphism, by hand: on `ℝ × HypPlaneCone θ`, `T = t`, let the verticals turn about the line with
  the velocity `d(arg ζ)/dt = χ log |ζ|`, `χ` a cut-off near the line. They are time-like, since `sin σ · |log tan(σ/2)| → 0`,
  and `F(t, ζ) = (ζ e^{−it log |ζ|}, t)` near the line, not differentiable at `ζ = 0` for `t ≠ 0`.
* **(d)** `exists_splitting_along` repeats the proof of `GX.ParticleSplitting.exists_splitting`, to keep the field in the
  conclusion; the second follows from the first and can be shortened when that file is next opened.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff Manifold
open GX.SingularChartStructure GX.SlicePush GX.AdSCover GX.SmoothGraph GX.CauchySmoothing GX.TimeStep GX.SphHemiCone
open GX.ParticleSplitting GX.ParticleAtlas GX.TimeSmoothLines GX.ParticleChart GX.SurgeryKey
open GX.SlicePushOff GX.GraphReplace GX.CauchyTrap GX.InextensibleCurves GX.SmoothTimeFunction GX.TimeAcrossLines

namespace GX.SplittingSmooth

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. Maps into an embedded surface -/

/-- **A map to an embedded surface is `C^∞` if and only if it is so as a map to `M`.** -/
theorem contMDiffAt_iff_of_isSmoothEmbedding {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M]
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ ι)
    {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {φ : N → S} {y : N} :
    ContMDiffAt J 𝓘(ℝ, ℂ) ∞ φ y ↔ ContMDiffAt J 𝓘(ℝ, ℝ × ℂ) ∞ (fun z => ι (φ z)) y := by
  refine ⟨fun h => hι.contMDiff.contMDiffAt.comp y h, fun k => ?_⟩
  have h := hι.isImmersion.isImmersionAt (φ y)
  set e := h.domChart with he
  set f := h.codChart with hf
  have hφ : ContinuousAt φ y := hι.isEmbedding.continuousAt_iff.2 k.continuousAt
  have h1 : ∀ z ∈ e.source, (h.equiv.symm (f (ι z))).1 = e z := fun z hz => by
    have h2 : f (ι (e.symm (e z))) = h.equiv (e z, 0) := h.writtenInCharts (by simpa using e.map_source hz)
    rw [e.left_inv hz] at h2
    rw [h2, ContinuousLinearEquiv.symm_apply_apply]
  have k1 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun z => (h.equiv.symm (f (ι (φ z)))).1) y :=
    ContMDiffAt.comp (g := fun q => (h.equiv.symm q).1) y (contDiff_fst.comp h.equiv.symm.contDiff).contMDiff.contMDiffAt
      (ContMDiffAt.comp (g := f) y (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas h.mem_codChart_source) k)
  have k2 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (fun z => e.symm (h.equiv.symm (f (ι (φ z)))).1) y :=
    ContMDiffAt.comp (g := e.symm) y (contMDiffAt_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas (by
      rw [h1 _ h.mem_domChart_source]; exact e.map_source h.mem_domChart_source)) k1
  refine k2.congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually (e.open_source.mem_nhds h.mem_domChart_source)] with z hz
  rw [h1 _ hz]; exact (e.left_inv hz).symm

/-! ## 2. The levels of a function without critical points on a 3-manifold are surfaces -/

section Level

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] {T : M → ℝ} {c : ℝ}

/-- A chart which is `C^∞` with its inverse is in the maximal atlas. -/
theorem mem_maximalAtlas_of_contMDiffOn [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] {h : OpenPartialHomeomorph M (ℝ × ℂ)}
    (h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ h h.source)
    (h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ h.symm h.target) :
    h ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := by
  have key : ∀ f f' : OpenPartialHomeomorph M (ℝ × ℂ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f.symm f.target →
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f' f'.source →
      ContDiffOn ℝ ∞ (f.symm.trans f') (f.symm.trans f').source := fun f f' k1 k2 => by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (k2.comp (k1.mono ?_) ?_) <;> rw [OpenPartialHomeomorph.trans_source]
    · exact inter_subset_left
    · exact inter_subset_right
  have key' : ∀ f f' : OpenPartialHomeomorph M (ℝ × ℂ),
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f f.source →
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f.symm f.target →
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f' f'.source →
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f'.symm f'.target →
      f.symm.trans f' ∈ contDiffGroupoid ∞ 𝓘(ℝ, ℝ × ℂ) := fun f f' k1 k1' k2 k2' => by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
      Function.id_comp, preimage_id, range_id, inter_univ]
    refine ⟨key f f' k1' k2, ?_⟩
    have := key f' f k2' k1
    rwa [← OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.symm_symm]
  rw [IsManifold.mem_maximalAtlas_iff, _root_.mem_maximalAtlas_iff]
  intro e he
  have he := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, ℝ × ℂ)) (n := ∞) he
  have k1 := contMDiffOn_of_mem_maximalAtlas he
  have k2 := contMDiffOn_symm_of_mem_maximalAtlas he
  exact ⟨key' _ _ h1 h2 k1 k2, key' _ _ k1 k2 h1 h2⟩

/-- **A chart whose first coordinate is `T − c`**, at a point where `T` is not critical. -/
theorem exists_straight [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T) {x : M}
    (hx : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0) (c : ℝ) :
    ∃ h ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M, x ∈ h.source ∧ ∀ y ∈ h.source, (h y).1 = T y - c := by
  set f := chartAt (ℝ × ℂ) x with hf
  have hfm : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hxf : x ∈ f.source := mem_chart_source _ x
  have k1 := contMDiffOn_of_mem_maximalAtlas hfm
  have k2 := contMDiffOn_symm_of_mem_maximalAtlas hfm
  set t : ℝ × ℂ → ℝ := fun q => T (f.symm q) with ht
  have htc : ContDiffOn ℝ ∞ t f.target := by
    rw [← contMDiffOn_iff_contDiffOn]; exact hT.comp_contMDiffOn k2
  have htx : HasFDerivAt t (fderiv ℝ t (f x)) (f x) :=
    ((htc.contDiffAt (f.open_target.mem_nhds (f.map_source hxf))).differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ t (f x) with hD
  have hD0 : D ≠ 0 := fun h0 => hx (by
    have e1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f x :=
      (contMDiffAt_of_mem_maximalAtlas hfm hxf).mdifferentiableAt (by simp)
    have e2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) t (f x) D := htx.hasMFDerivAt
    have e3 := e2.comp x e1.hasMFDerivAt
    rw [h0] at e3
    have e4 : T =ᶠ[𝓝 x] t ∘ f := by
      filter_upwards [f.open_source.mem_nhds hxf] with y hy
      show T y = T (f.symm (f y)); rw [f.left_inv hy]
    have e5 := (e3.congr_of_eventuallyEq e4).mfderiv
    rw [e5]; exact ContinuousLinearMap.zero_comp _)
  obtain ⟨v, hv⟩ : ∃ v, D v = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, D w ≠ 0 := by
      by_contra h; push Not at h; exact hD0 (ContinuousLinearMap.ext h)
    exact ⟨(D w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩
  have hR : Function.RightInverse (ContinuousLinearMap.toSpanSingleton ℝ v) D := fun s => by simp [hv]
  set ℓ := ContinuousLinearEquiv.equivOfRightInverse D _ hR with hℓ
  have hfr : Module.finrank ℝ (LinearMap.ker (D : (ℝ × ℂ) →ₗ[ℝ] ℝ)) = Module.finrank ℝ ℂ := by
    have e1 := ℓ.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at e1
    exact (Nat.add_left_cancel e1).symm
  set m : LinearMap.ker (D : (ℝ × ℂ) →ₗ[ℝ] ℝ) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq hfr with hm
  set L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) := ℓ.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr m) with hL
  set Φ : ℝ × ℂ → ℝ × ℂ := fun q => (t q - c, (L q).2) with hΦ
  have hΦc : ContDiffOn ℝ ∞ Φ f.target :=
    (htc.sub contDiffOn_const).prodMk (contDiff_snd.comp L.contDiff).contDiffOn
  have hΦx : HasFDerivAt Φ (L : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) (f x) := by
    have e1 := (htx.sub_const c).prodMk
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp (f x) L.hasFDerivAt)
    refine e1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    exact Prod.ext rfl rfl
  have hfx := f.map_source hxf
  set P := (hΦc.contDiffAt (f.open_target.mem_nhds hfx)).toOpenPartialHomeomorph Φ hΦx (by simp) with hP
  have hPc : (P : ℝ × ℂ → ℝ × ℂ) = Φ := rfl
  have hPx : f x ∈ P.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ hΦx (by simp)
  -- the points where the derivative is invertible
  set O : Set (ℝ × ℂ) := f.target ∩ fderiv ℝ Φ ⁻¹' range ((↑) : ((ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) with hO
  have hOo : IsOpen O := (hΦc.continuousOn_fderiv_of_isOpen f.open_target (by simp)).isOpen_inter_preimage
    f.open_target ContinuousLinearEquiv.isOpen
  have hxO : f x ∈ O := ⟨hfx, L, hΦx.fderiv.symm⟩
  set Q := P.restrOpen O hOo with hQ
  have hQs : Q.source = P.source ∩ O := P.restrOpen_source O hOo
  have hQc : (Q : ℝ × ℂ → ℝ × ℂ) = Φ := rfl
  have hQ1 : ContDiffOn ℝ ∞ Q Q.source := by rw [hQs, hQc]; exact hΦc.mono fun q hq => hq.2.1
  have hQ2 : ContDiffOn ℝ ∞ Q.symm Q.target := fun q hq => by
    have e1 := Q.map_target hq
    rw [hQs] at e1
    obtain ⟨L', hL'⟩ := e1.2.2
    have e2 := hΦc.contDiffAt (f.open_target.mem_nhds e1.2.1)
    refine (Q.contDiffAt_symm hq (f₀' := L') ?_ e2).contDiffWithinAt
    rw [hL', hQc]; exact (e2.differentiableAt (by simp)).hasFDerivAt
  refine ⟨f.trans Q, mem_maximalAtlas_of_contMDiffOn ?_ ?_, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact (contMDiffOn_iff_contDiffOn.2 hQ1).comp (k1.mono inter_subset_left) inter_subset_right
  · rw [OpenPartialHomeomorph.trans_target]
    exact k2.comp ((contMDiffOn_iff_contDiffOn.2 hQ2).mono inter_subset_left) inter_subset_right
  · rw [OpenPartialHomeomorph.trans_source, hQs]; exact ⟨hxf, hPx, hxO⟩
  · rw [OpenPartialHomeomorph.trans_source] at hy
    show T (f.symm (f y)) - c = _
    rw [f.left_inv hy.1]

/-- **The chart of a level** given by a chart `h = (T − c, ζ)` of `M`: it is `ζ`, of inverse `ζ ↦ h⁻¹(0, ζ)`. The point
`σ₀` is only the value of the inverse outside the target. -/
def levelChart (h : OpenPartialHomeomorph M (ℝ × ℂ)) (hh : ∀ y ∈ h.source, (h y).1 = T y - c)
    (σ₀ : (T ⁻¹' {c} : Set M)) : OpenPartialHomeomorph (T ⁻¹' {c} : Set M) ℂ := by
  classical
  have hmem : ∀ ζ : ℂ, ((0, ζ) : ℝ × ℂ) ∈ h.target → h.symm (0, ζ) ∈ T ⁻¹' {c} := fun ζ hζ => by
    have := hh _ (h.map_target hζ)
    rw [h.right_inv hζ] at this
    exact (sub_eq_zero.1 this.symm)
  have h0 : ∀ σ : (T ⁻¹' {c} : Set M), (σ : M) ∈ h.source → h σ = (0, (h σ).2) := fun σ hσ =>
    Prod.ext ((hh _ hσ).trans (sub_eq_zero.2 σ.2)) rfl
  exact
  { toFun := fun σ => (h σ).2
    invFun := fun ζ => if hζ : ((0, ζ) : ℝ × ℂ) ∈ h.target then ⟨h.symm (0, ζ), hmem ζ hζ⟩ else σ₀
    source := Subtype.val ⁻¹' h.source
    target := (fun ζ : ℂ => ((0, ζ) : ℝ × ℂ)) ⁻¹' h.target
    map_source' := fun σ hσ => by
      show ((0, (h σ).2) : ℝ × ℂ) ∈ h.target
      rw [← h0 σ hσ]; exact h.map_source hσ
    map_target' := fun ζ hζ => by
      rw [dif_pos (show ((0, ζ) : ℝ × ℂ) ∈ h.target from hζ)]; exact h.map_target hζ
    left_inv' := fun σ hσ => by
      have h1 : ((0, (h σ).2) : ℝ × ℂ) ∈ h.target := by rw [← h0 σ hσ]; exact h.map_source hσ
      rw [dif_pos h1]
      exact Subtype.ext (by show h.symm (0, (h σ).2) = σ; rw [← h0 σ hσ]; exact h.left_inv hσ)
    right_inv' := fun ζ hζ => by
      rw [dif_pos (show ((0, ζ) : ℝ × ℂ) ∈ h.target from hζ)]
      show (h (h.symm (0, ζ))).2 = ζ
      rw [h.right_inv hζ]
    open_source := h.open_source.preimage continuous_subtype_val
    open_target := h.open_target.preimage (by fun_prop)
    continuousOn_toFun := continuous_snd.comp_continuousOn
      (h.continuousOn.comp continuous_subtype_val.continuousOn fun _ hσ => hσ)
    continuousOn_invFun := by
      rw [continuousOn_iff_continuous_restrict]
      refine continuous_induced_rng.2 ?_
      have h1 : ContinuousOn (fun ζ : ℂ => h.symm (0, ζ)) ((fun ζ : ℂ => ((0, ζ) : ℝ × ℂ)) ⁻¹' h.target) :=
        h.continuousOn_symm.comp (by fun_prop) fun _ hζ => hζ
      refine (continuousOn_iff_continuous_restrict.1 h1).congr fun ζ => ?_
      show h.symm (0, (ζ : ℂ)) = _
      simp only [Function.comp_apply, restrict_apply]
      rw [dif_pos (show ((0, (ζ : ℂ)) : ℝ × ℂ) ∈ h.target from ζ.2)] }

variable {h : OpenPartialHomeomorph M (ℝ × ℂ)} {hh : ∀ y ∈ h.source, (h y).1 = T y - c} {σ₀ : (T ⁻¹' {c} : Set M)}

omit [ChartedSpace (ℝ × ℂ) M] in
theorem levelChart_apply (σ : (T ⁻¹' {c} : Set M)) : levelChart h hh σ₀ σ = (h σ).2 := rfl

omit [ChartedSpace (ℝ × ℂ) M] in
theorem levelChart_source : (levelChart h hh σ₀).source = Subtype.val ⁻¹' h.source := rfl

omit [ChartedSpace (ℝ × ℂ) M] in
theorem mem_levelChart_target {ζ : ℂ} : ζ ∈ (levelChart h hh σ₀).target ↔ ((0, ζ) : ℝ × ℂ) ∈ h.target := Iff.rfl

omit [ChartedSpace (ℝ × ℂ) M] in
theorem levelChart_symm {ζ : ℂ} (hζ : ζ ∈ (levelChart h hh σ₀).target) :
    ((levelChart h hh σ₀).symm ζ : M) = h.symm (0, ζ) :=
  congrArg Subtype.val (dif_pos (show ((0, ζ) : ℝ × ℂ) ∈ h.target from hζ))

/-- **The atlas of a level**: the `ζ` of all the charts `(T − c, ζ)` of the maximal atlas of `M`. -/
def levelAtlas (T : M → ℝ) (c : ℝ) : Set (OpenPartialHomeomorph (T ⁻¹' {c} : Set M) ℂ) :=
  {e | ∃ h ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M, ∃ (hh : ∀ y ∈ h.source, (h y).1 = T y - c) (σ₀ : _),
    e = levelChart h hh σ₀}

/-- **The level `T⁻¹(c)` as a surface**, for `T : M → ℝ`, `C^∞` and not critical at the points of the level. The atlas is
`levelAtlas`, without a choice; only `chartAt` is one. -/
@[reducible] def levelStructure [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T)
    (hd : ∀ x, T x = c → mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0) : ChartedSpace ℂ (T ⁻¹' {c} : Set M) where
  atlas := levelAtlas T c
  chartAt σ := levelChart (exists_straight hT (hd σ σ.2) c).choose (exists_straight hT (hd σ σ.2) c).choose_spec.2.2 σ
  mem_chart_source σ := (exists_straight hT (hd σ σ.2) c).choose_spec.2.1
  chart_mem_atlas σ := ⟨_, (exists_straight hT (hd σ σ.2) c).choose_spec.1, _, _, rfl⟩

variable [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T)
  (hd : ∀ x, T x = c → mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0)

/-- **It is a `C^∞` surface.** -/
theorem isManifold_level : letI := levelStructure hT hd; IsManifold 𝓘(ℝ, ℂ) ∞ (T ⁻¹' {c} : Set M) := by
  letI := levelStructure hT hd
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨h, hm, hh, σ₀, rfl⟩ := he
  obtain ⟨h', hm', hh', σ₀', rfl⟩ := he'
  rintro ζ ⟨hζ, -⟩
  have hζ : ζ ∈ ((levelChart h hh σ₀).symm.trans (levelChart h' hh' σ₀')).source := hζ
  rw [OpenPartialHomeomorph.trans_source] at hζ
  have h1 : ((0, ζ) : ℝ × ℂ) ∈ h.target := hζ.1
  have h2 : h.symm (0, ζ) ∈ h'.source := by
    have : (((levelChart h hh σ₀).symm ζ : (T ⁻¹' {c} : Set M)) : M) ∈ h'.source := hζ.2
    rwa [levelChart_symm hζ.1] at this
  have h3 : ContDiffAt ℝ ∞ (fun q => h' (h.symm q)) (0, ζ) := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.comp (g := h') _ (contMDiffAt_of_mem_maximalAtlas hm' h2) (contMDiffAt_symm_of_mem_maximalAtlas hm h1)
  have h4 : ContDiffAt ℝ ∞ (fun ζ : ℂ => (h' (h.symm (0, ζ))).2) ζ :=
    contDiffAt_snd.comp ζ (ContDiffAt.comp (g := fun q => h' (h.symm q)) ζ h3 (contDiffAt_const.prodMk contDiffAt_id))
  refine (h4.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(levelChart h hh σ₀).open_target.mem_nhds hζ.1] with w hw
  show (h' ((levelChart h hh σ₀).symm w)).2 = _
  rw [levelChart_symm hw]

/-- **The inclusion of the level is a `C^∞` embedding.** -/
theorem isSmoothEmbedding_level : letI := levelStructure hT hd
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Subtype.val : (T ⁻¹' {c} : Set M) → M) := by
  letI := levelStructure hT hd
  haveI := isManifold_level hT hd
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun σ => ?_, IsEmbedding.subtypeVal⟩
  obtain ⟨h, hm, hσ, hh⟩ := exists_straight hT (hd σ σ.2) c
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ) (levelChart h hh σ) h
    hσ hσ (IsManifold.subset_maximalAtlas ⟨h, hm, hh, σ, rfl⟩) hm (fun _ h => h) fun ζ hζ => ?_
  have hζ : ζ ∈ (levelChart h hh σ).target := by simpa using hζ
  show h ((levelChart h hh σ).symm ζ) = (0, ζ)
  rw [levelChart_symm hζ, h.right_inv hζ]

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
/-- **The structure of the level is the only one**: two structures of `C^∞` surface on it, for both of which the inclusion in
`M` is a `C^∞` embedding, have the same `C^∞` maps (exchange them for the inverse). -/
theorem contMDiff_id_of_isSmoothEmbedding {S : Set M} (cs cs' : ChartedSpace ℂ S)
    (h : letI := cs; Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Subtype.val : S → M))
    (h' : letI := cs'; Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Subtype.val : S → M)) :
    @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S _ cs ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S _ cs' ∞ id := by
  have h1 : @ContMDiff ℝ _ ℂ _ _ ℂ _ 𝓘(ℝ, ℂ) S _ cs (ℝ × ℂ) _ _ (ℝ × ℂ) _ 𝓘(ℝ, ℝ × ℂ) M _ _ ∞ Subtype.val := by
    letI := cs; exact h.contMDiff
  letI := cs'
  exact fun σ => (@contMDiffAt_iff_of_isSmoothEmbedding M _ _ S _ cs' Subtype.val h' ℂ ℂ S _ _ _ 𝓘(ℝ, ℂ) _ cs id σ).2 (h1 σ)

end Level

/-! ## 3. A flow which is `C^∞` near its diagonal is `C^∞` -/

section Flow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M]

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] in
/-- A map `M × ℝ → M` is `C^∞` at a point as soon as it is so in two charts. -/
theorem contMDiffAt_of_charts {W : M × ℝ → M} {x : M} {t : ℝ} {f f' : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hf : f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M) (hf' : f' ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M)
    (hx : x ∈ f.source) (hW : W (x, t) ∈ f'.source) (hc : ContinuousAt W (x, t))
    (h : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => f' (W (f.symm q.1, q.2))) (f x, t)) :
    ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ W (x, t) := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × ℂ) × ℝ) ∞ (fun p : M × ℝ => (f p.1, p.2)) (x, t) :=
    ((contMDiffAt_of_mem_maximalAtlas hf hx).comp (x, t) contMDiffAt_fst).prodMk_space contMDiffAt_snd
  have h2 := ContMDiffAt.comp (f := fun p : M × ℝ => (f p.1, p.2)) (x, t) h.contMDiffAt h1
  have h3 := ContMDiffAt.comp (g := f'.symm) (x, t) (contMDiffAt_symm_of_mem_maximalAtlas hf' (by
    show f' (W (f.symm (f x), t)) ∈ f'.target
    rw [f.left_inv hx]; exact f'.map_source hW)) h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (f'.open_source.mem_nhds hW),
    continuous_fst.continuousAt.eventually (f.open_source.mem_nhds hx)] with p k1 k2
  show W p = f'.symm (f' (W (f.symm (f p.1), p.2)))
  rw [f.left_inv k2]; exact (f'.left_inv k1).symm

/-- **A flow parametrised by `T` is `C^∞` as soon as it is `C^∞` at the points `(x, T(x))`.** -/
theorem contMDiff_of_diagonal {W : M × ℝ → M} {T : M → ℝ} (hW : Continuous W)
    (hTW : ∀ x t, T (W (x, t)) = t) (hWW : ∀ x s t, W (W (x, s), t) = W (x, t))
    (h : ∀ x, ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ W (x, T x)) :
    ContMDiff (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ W := by
  rintro ⟨x, t⟩
  refine contMDiffAt_infty.2 fun n => ?_
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) n M := IsManifold.of_le hn
  set G : Set ℝ := {s | ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) n W (x, s)} with hG
  have key : ∀ s₁, ∃ ε > 0, ∀ s ∈ Ioo (s₁ - ε) (s₁ + ε), s ∈ G → ∀ t ∈ Ioo (s₁ - ε) (s₁ + ε), t ∈ G := by
    intro s₁
    have e1 : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) n W (W (x, s₁), s₁) := by
      have := (h (W (x, s₁))).of_le hn; rwa [hTW] at this
    have e2 := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 e1
    have e3 : Tendsto (fun r : ℝ × ℝ => (W (x, r.1), r.2)) (𝓝 (s₁, s₁)) (𝓝 (W (x, s₁), s₁)) :=
      ((hW.comp (by fun_prop : Continuous fun r : ℝ × ℝ => (x, r.1))).prodMk continuous_snd).tendsto (s₁, s₁)
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (e3.eventually e2)
    refine ⟨ε, hε, fun s hs hsG t ht => ?_⟩
    have k1 := hb (s, t) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    have k2 : ContMDiffAt (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) n (fun p : M × ℝ => W (p.1, s)) (x, t) :=
      ContMDiffAt.comp (f := fun p : M × ℝ => (p.1, s)) (g := W) (x, t) hsG (contMDiffAt_fst.prodMk contMDiffAt_const)
    have k3 := ContMDiffAt.comp (f := fun p : M × ℝ => (W (p.1, s), p.2)) (g := W) (x, t) k1 (k2.prodMk contMDiffAt_snd)
    exact k3.congr_of_eventuallyEq (Eventually.of_forall fun p => (hWW p.1 s p.2).symm)
  have hop : IsOpen G := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨ε, hε, hk⟩ := key s
    exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht => hk s ⟨by linarith, by linarith⟩ hs t ht
  have hcl : IsClosed G := isClosed_iff_nhds.2 fun s hs => by
    obtain ⟨ε, hε, hk⟩ := key s
    obtain ⟨u, hu, hu'⟩ := hs _ (Ioo_mem_nhds (by linarith : s - ε < s) (by linarith : s < s + ε))
    exact hk u hu hu' s ⟨by linarith, by linarith⟩
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨T x, (h x).of_le hn⟩
  exact (this ▸ mem_univ t : t ∈ G)

/-- **The product structure of a `C^∞` flow**, `T` its parameter, `C^∞` and without critical point: the homeomorphism
`F(x) = (p(x), T(x))` on `T⁻¹(0) × ℝ` is a diffeomorphism. -/
theorem exists_diffeomorph {T : M → ℝ} (hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ T)
    (hd : ∀ x, T x = 0 → mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) T x ≠ 0) (F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ)
    (h1 : ∀ x, (F x).2 = T x) (h2 : ∀ σ : (T ⁻¹' {0} : Set M), F.symm (σ, 0) = σ)
    (hW : ContMDiff (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun p : M × ℝ => F.symm ((F p.1).1, p.2))) :
    letI := levelStructure hT hd
    ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ((T ⁻¹' {0} : Set M) × ℝ), ∀ x, Φ x = F x := by
  letI := levelStructure hT hd
  have hemb := isSmoothEmbedding_level hT hd
  have hF1 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ) ∞ fun x => (F x).1 := fun x => by
    refine (contMDiffAt_iff_of_isSmoothEmbedding hemb).2 ?_
    have k := hW.comp (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℝ))))
    exact (k x).congr_of_eventuallyEq (Eventually.of_forall fun z => (h2 (F z).1).symm)
  have hF2 : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) ∞ fun x => (F x).2 := by simpa only [h1] using hT
  refine ⟨⟨F.toEquiv, hF1.prodMk hF2, ?_⟩, fun x => rfl⟩
  have k := hW.comp ((hemb.contMDiff.comp contMDiff_fst).prodMk
    (contMDiff_snd (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℝ)) (M := (T ⁻¹' {0} : Set M)) (N := ℝ)))
  refine k.congr fun p => ?_
  show F.symm p = F.symm ((F (p.1 : M)).1, p.2)
  rw [← h2 p.1, F.apply_symm_apply]

end Flow

/-! ## 4. The splitting along a given field -/

section Field

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ}
  {Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼}

/-- **The splitting along a given field** `Z`, vertical about the lines, `dT(Z) = 1`:
`GX.ParticleSplitting.exists_splitting`, with the field kept in the conclusion. -/
theorem exists_splitting_along [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t}))
    (hTs : IsSmoothOffLines A T) (hZ : IsVertField A Z) (hu : IsUnitFor A T Z) :
    ∃ F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ, IsSplitting A C T F ∧
      ∀ (σ : (T ⁻¹' {0} : Set M)) s, IsCurveAt A T Z (fun s => F.symm (σ, s)) s := by
  have hfield := isCurveField hA hC hTc hT hlev hTs hZ hu
  obtain ⟨F, h1, h2, h3⟩ := hfield.exists_homeomorph hTc
  have hTF : ∀ p, T (F.symm p) = p.2 := fun p => by rw [← h1, F.apply_symm_apply]
  have hcc : ∀ σ, Continuous fun t => F.symm (σ, t) := fun σ => F.symm.continuous.comp (by fun_prop)
  have hchr : ∀ σ a b, C.ChronalCurveOn ⊤ (fun t => F.symm (σ, t)) a b := fun σ a b =>
    chronalCurveOn hC hZ hT fun s _ => h3 σ s
  -- a vertical is in the lines or off them
  have hsing : ∀ σ t, F.symm (σ, t) ∈ A.sing ↔ (σ : M) ∈ A.sing := fun σ t => by
    have hcl : IsClosed {t | F.symm (σ, t) ∈ A.sing} := A.isClosed_sing.preimage (hcc σ)
    have hop : IsOpen {t | F.symm (σ, t) ∈ A.sing} := isOpen_iff_mem_nhds.2 fun s hs => (h3 σ s).2 hs
    have h0 : (0 : ℝ) ∈ {t | F.symm (σ, t) ∈ A.sing} ↔ (σ : M) ∈ A.sing := by
      show F.symm (σ, 0) ∈ A.sing ↔ _; rw [h2]
    rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
    · rw [h] at h0
      exact ⟨fun h4 => ((h ▸ h4 : t ∈ (∅ : Set ℝ))).elim, fun h4 => (h0.2 h4).elim⟩
    · rw [h] at h0
      exact ⟨fun _ => h0.1 trivial, fun _ => (h ▸ mem_univ t : t ∈ {t | F.symm (σ, t) ∈ A.sing})⟩
  refine ⟨F, ⟨h1, h2, fun σ => ?_, hchr, hsing, fun σ hσ => ?_, fun σ t hσ Γ hΓ ht => (h3 σ t).contDiffAt hZ hσ hΓ ht,
    fun x t hx Γ Γ' hΓ hΓ' hxΓ hxΓ' => contDiffAt_splitting hZ hTs h1 h3 hsing hx t hΓ hΓ' hxΓ hxΓ'⟩, h3⟩
  · refine Causal.LineDevelopment.inextensible_of_not_tendsto
      ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => (hchr σ a b).causalCurveOn⟩ (fun x _ h => ?_) fun x _ h => ?_
    · have := (hTc.tendsto x).comp h
      simp only [Function.comp_def, hTF] at this
      exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ this
    · have := (hTc.tendsto x).comp h
      simp only [Function.comp_def, hTF] at this
      exact not_tendsto_nhds_of_tendsto_atBot tendsto_id _ this
  · refine Subset.antisymm ?_ fun x hx => ?_
    · refine IsPreconnected.subset_connectedComponentIn (isPreconnected_range (hcc σ)) ⟨0, h2 σ⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact (hsing σ t).2 hσ
    · -- the points of the lines in `T⁻¹(0)` are isolated
      set D : Set (T ⁻¹' {0} : Set M) := {τ | (τ : M) ∈ A.sing} with hD
      have hDd : IsDiscrete D := by
        refine IsDiscrete.of_nhdsWithin fun τ hτ => ?_
        obtain ⟨V, hV, hinj⟩ := sing_injOn hC hZ hT (show (τ : M) ∈ A.sing from hτ)
        refine Filter.le_pure_iff.2 (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩)
        rintro τ' ⟨h4, h5⟩
        exact Subtype.ext (hinj _ h4 _ (mem_of_mem_nhds hV) h5 hτ
          ((show T τ' = 0 from τ'.2).trans (show T τ = 0 from τ.2).symm))
      have hF1 : MapsTo (fun y => (F y).1) (connectedComponentIn A.sing σ) D := fun y hy => by
        have h4 := connectedComponentIn_subset _ _ hy
        rw [← F.symm_apply_apply y] at h4
        exact (hsing (F y).1 (F y).2).1 h4
      obtain ⟨τ, -, h5⟩ := isPreconnected_connectedComponentIn.eqOn_const_of_mapsTo hDd
        (continuous_fst.comp F.continuous).continuousOn hF1 ⟨σ, hσ⟩
      have h6 : (F x).1 = σ := by
        have e1 : (F x).1 = τ := h5 hx
        have e2 : (F (σ : M)).1 = τ := h5 (mem_connectedComponentIn hσ)
        have e3 : F (σ : M) = (σ, 0) := by rw [← h2 σ, F.apply_symm_apply]
        rw [e1, ← e2, e3]
      exact ⟨(F x).2, by simp only [← h6]; exact F.symm_apply_apply x⟩

/-- **At a point `x` of a line the verticals are those of the static charts**: for a chart `g` into a `𝒫_θ`, near
`(x, T(x))` the curve of the field through `y` is `s ↦ g⁻¹(v(s), pr₂ g(y))`, `v` the inverse of the `C^∞` function `u` with
`T = u(t)`. -/
theorem exists_vertical_eq [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hTc : Continuous T) (hTs : IsSmoothOffLines A T) (hZ : IsVertField A Z) (hu : IsUnitFor A T Z)
    (hfield : IsCurveField T (IsCurveAt A T Z)) {W : M × ℝ → M} (hWd : ∀ y, W (y, T y) = y)
    (hW : ∀ y s, IsCurveAt A T Z (fun s => W (y, s)) s) {x : M} (hx : x ∈ A.sing) (hTx : IsTimeAt A T x)
    {θ : ℝ} [Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} (hg : A.IsIso (particleStructure θ) g)
    (hxg : x ∈ g.source) :
    ∃ v : ℝ → ℝ, ContDiffAt ℝ ∞ v (T x) ∧
      ∀ᶠ p : M × ℝ in 𝓝 (x, T x), W p ∈ g.source ∧ g (W p) = (v p.2, (g p.1).2) := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hTx.of_chart hA hx hg hxg
  obtain ⟨c, e, hxe, hes, hea, hel⟩ := exists_isLineChart_of_isIso hg hxg hx
  -- the inverse of `u`
  have hud : HasFDerivAt u ((ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hu2.ne') : ℝ ≃L[ℝ] ℝ) : ℝ →L[ℝ] ℝ)
      (g x).1 := by
    have := (hu1.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    refine this.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  set v := hu1.localInverse hud (by simp) with hv
  have hux : u (g x).1 = T x := hu3.self_of_nhds.symm
  have hv1 : ContDiffAt ℝ ∞ v (T x) := by rw [← hux]; exact hu1.to_localInverse hud (by simp)
  have hstr := hu1.hasStrictFDerivAt' hud (by simp)
  have hv2 : ∀ᶠ s in 𝓝 (T x), u (v s) = s := by rw [← hux]; exact hstr.eventually_right_inverse
  have hv3 : ∀ᶠ r in 𝓝 (g x).1, v (u r) = r := hstr.eventually_left_inverse
  have hvx : v (T x) = (g x).1 := by rw [← hux]; exact hv3.self_of_nhds
  refine ⟨v, hv1, ?_⟩
  -- the field near `x`
  have hvert : ∀ᶠ z in 𝓝 x, z ∉ A.sing → ∃ k : ℝ, ∀ Γ : OpenPartialHomeomorph M (AdSCover 2),
      A.IsIso adsCoverStructure Γ → z ∈ Γ.source → Z Γ z = k • vel e Γ z := by
    obtain ⟨X, i1, i2, e₀, a, ν, w₀, h1, h2, h3⟩ := hZ.vertical x hx
    filter_upwards [h3, vel_eq h1 hel hC hx h2 hxe] with z k1 k2 hz
    obtain ⟨k, -, hk⟩ := k1 hz
    exact ⟨k, fun Γ hΓ hzΓ => by rw [hk Γ hΓ hzΓ, k2 hz Γ hΓ hzΓ]⟩
  set ψ : M × ℝ → ParticleSpace θ := fun p => (v p.2 + c, (e p.1).2) with hψ
  have hex : e x = (v (T x) + c, (e x).2) := by rw [hvx]; exact Prod.ext (by rw [hea]) rfl
  have hψx : ψ (x, T x) = e x := hex.symm
  have hψc : ContinuousAt ψ (x, T x) := by
    refine ContinuousAt.prodMk (f := fun p : M × ℝ => v p.2 + c) (g := fun p : M × ℝ => (e p.1).2) ?_ ?_
    · exact (ContinuousAt.comp (f := fun p : M × ℝ => p.2) (g := v) hv1.continuousAt continuousAt_snd).add continuousAt_const
    · exact continuous_snd.continuousAt.comp
        (ContinuousAt.comp (f := fun p : M × ℝ => p.1) (g := e) (e.continuousAt hxe) continuousAt_fst)
  have hψt : ∀ᶠ p in 𝓝 (x, T x), ψ p ∈ e.target :=
    hψc.eventually (e.open_target.mem_nhds (by rw [hψx]; exact e.map_source hxe))
  have hψs : Tendsto (fun p => e.symm (ψ p)) (𝓝 (x, T x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe, ← hψx] at this
    exact this.comp hψc
  have hs1 : ∀ᶠ s in 𝓝 (T x), u (v s) = s ∧ DifferentiableAt ℝ v s :=
    hv2.and (((hv1.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)).mono fun s hs =>
      hs.differentiableAt (by simp))
  have hall := (hψt.and (hψs.eventually (hvert.and hu3))).and
    (((hTc.continuousAt.comp continuousAt_fst : ContinuousAt (fun p : M × ℝ => T p.1) (x, T x)).tendsto.prodMk_nhds
      continuousAt_snd.tendsto).eventually (hs1.prod_nhds hs1))
  have hvT : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ v (T y) = (g y).1 := by
    filter_upwards [e.open_source.mem_nhds hxe, hu3,
      (continuous_fst.continuousAt.comp (g.continuousAt hxg)).eventually hv3] with y k1 k2 k3
    exact ⟨k1, by rw [k2]; exact k3⟩
  obtain ⟨V, hV, I, hI, hVI⟩ := mem_nhds_prod_iff.1 hall
  obtain ⟨ε, hε, hIε⟩ := Metric.mem_nhds_iff.1 hI
  rw [Real.ball_eq_Ioo] at hIε
  have hTn : ∀ᶠ y in 𝓝 x, T y ∈ Ioo (T x - ε) (T x + ε) :=
    hTc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  have hIn : Ioo (T x - ε) (T x + ε) ∈ 𝓝 (T x) := Ioo_mem_nhds (by linarith) (by linarith)
  have hmain : ∀ y ∈ V, y ∈ e.source → v (T y) = (g y).1 → T y ∈ Ioo (T x - ε) (T x + ε) →
      ∀ s ∈ Ioo (T x - ε) (T x + ε), e.symm (ψ (y, s)) = W (y, s) := by
    intro y hyV hye hyv hyT
    set b := (e y).2 with hb
    set γ : ℝ → M := fun s => e.symm (ψ (y, s)) with hγ
    have hγe : ∀ s ∈ Ioo (T x - ε) (T x + ε), γ s ∈ e.source ∧ e (γ s) = (v s + c, b) := fun s hs => by
      have k := (hVI (show (y, s) ∈ V ×ˢ I from ⟨hyV, hIε hs⟩)).1.1
      exact ⟨e.map_target k, e.right_inv k⟩
    have hγT : ∀ s ∈ Ioo (T x - ε) (T x + ε), T (γ s) = s := fun s hs => by
      have k := hVI (show (y, s) ∈ V ×ˢ I from ⟨hyV, hIε hs⟩)
      have k1 : T (γ s) = u (g (γ s)).1 := k.1.2.2
      have k2 := congrArg Prod.fst (hea (γ s))
      rw [(hγe s hs).2] at k2
      have k3 : (g (γ s)).1 = v s := by simpa using k2.symm
      rw [k1, k3]; exact k.2.2.1
    have hγs : ∀ s ∈ Ioo (T x - ε) (T x + ε), γ s ∈ A.sing ↔ b = apex := fun s hs => by
      rw [← hel.sing_iff _ (hγe s hs).1, (hγe s hs).2]
    have hvd : ∀ s ∈ Ioo (T x - ε) (T x + ε), DifferentiableAt ℝ v s := fun s hs =>
      (hVI (show (y, s) ∈ V ×ˢ I from ⟨hyV, hIε hs⟩)).2.2.2
    have hvel : ∀ s ∈ Ioo (T x - ε) (T x + ε), HasVel A T Z γ s := by
      intro s hs
      obtain ⟨m1, m2⟩ := hγe s hs
      have hγc : ContinuousAt γ s := ContinuousAt.comp (f := fun s => ψ (y, s)) (g := e.symm)
        (e.continuousAt_symm (hVI (show (y, s) ∈ V ×ˢ I from ⟨hyV, hIε hs⟩)).1.1)
        (((hvd s hs).continuousAt.add continuousAt_const).prodMk continuousAt_const)
      refine ⟨hγc, hγT s hs, fun hzs Γ hΓ hzΓ => ?_⟩
      obtain ⟨k, hk⟩ := (hVI (show (y, s) ∈ V ×ˢ I from ⟨hyV, hIε hs⟩)).1.2.1 hzs
      have hk := hk Γ hΓ hzΓ
      obtain ⟨Γ₀, U, i, hsec, hzU⟩ := hel.chart.sector _ m1 hzs
      have hv := (hasDerivAt_vert hsec m1 hzU hΓ hzΓ).1
      -- the velocity of `γ` is a multiple of the vertical one
      have k1 : HasDerivAt (fun r => toC Γ (γ r)) (deriv v s • vel e Γ (γ s)) s := by
        have k2 : HasDerivAt (fun r => v r - v s) (deriv v s) s := (hvd s hs).hasDerivAt.sub_const _
        have k3 : HasDerivAt (fun r => toC Γ (vert e (γ s) r)) (vel e Γ (γ s)) (v s - v s) := by rw [sub_self]; exact hv
        refine (k3.scomp s k2).congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
        show toC Γ (γ r) = toC Γ (vert e (γ s) (v r - v s))
        rw [vert, m2]
        exact congrArg (fun r' : ℝ => toC Γ (e.symm (r', b))) (by ring : v r + c = v s + c + (v r - v s))
      -- `dT` of it is `1`
      have k4 : fderiv ℝ (readIn T Γ) (toC Γ (γ s)) (deriv v s • vel e Γ (γ s)) = 1 := by
        have k5 := ((hTs _ hzs Γ hΓ hzΓ).differentiableAt infty_ne).hasFDerivAt.comp_hasDerivAt s k1
        refine k5.unique ((hasDerivAt_id s).congr_of_eventuallyEq ?_)
        filter_upwards [isOpen_Ioo.mem_nhds hs, hγc.eventually (Γ.open_source.mem_nhds hzΓ)] with r hr hr'
        show T (fromC Γ (toC Γ (γ r))) = r
        rw [fromC_toC hr', hγT r hr]
      have k6 := hu _ hzs Γ hΓ hzΓ
      rw [hk, map_smul, smul_eq_mul] at k6
      rw [map_smul, smul_eq_mul] at k4
      have k7 : fderiv ℝ (readIn T Γ) (toC Γ (γ s)) (vel e Γ (γ s)) ≠ 0 := fun h => by simp [h] at k4
      rw [hk, mul_right_cancel₀ k7 (k6.trans k4.symm)]
      exact k1
    have hcur : ∀ s ∈ Ioo (T x - ε) (T x + ε), IsCurveAt A T Z γ s := fun s hs => by
      refine ⟨?_, fun h => ?_⟩
      · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using hvel r hr
      · filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr using (hγs r hr).2 ((hγs s hs).1 h)
    refine hfield.eqOn isPreconnected_Ioo hcur (fun s _ => hW y s) hyT ?_
    show e.symm (v (T y) + c, (e y).2) = W (y, T y)
    rw [hWd, hyv, show ((g y).1 + c, (e y).2) = e y from Prod.ext (by rw [hea]) rfl, e.left_inv hye]
  have hVn : ∀ᶠ p : M × ℝ in 𝓝 (x, T x), p.1 ∈ V ∧ (p.1 ∈ e.source ∧ v (T p.1) = (g p.1).1) ∧
      T p.1 ∈ Ioo (T x - ε) (T x + ε) :=
    (continuousAt_fst (p := (x, T x))).tendsto.eventually ((show ∀ᶠ y in 𝓝 x, y ∈ V from hV).and (hvT.and hTn))
  filter_upwards [hVn, continuousAt_snd.eventually hIn, hψt] with p ⟨k1, ⟨k2, k3⟩, k4⟩ k5 k6
  have k7 := hmain p.1 k1 k2 k3 k4 p.2 k5
  have k8 : e (W p) = ψ p := by rw [← k7]; exact e.right_inv k6
  have k9 : W p ∈ e.source := by rw [← k7]; exact e.map_target k6
  refine ⟨hes k9, ?_⟩
  rw [hea] at k8
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst k8
    simpa [hψ] using this
  · have := congrArg Prod.snd k8
    have h' := congrArg Prod.snd (hea p.1)
    exact this.trans h'

/-- **The flow of the splitting is `C^∞` on `M`, the lines included.** -/
theorem contMDiff_flow [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y)
    (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t})) (hTo : IsSmoothTimeFunctionOn hA T) (hZ : IsVertField A Z)
    (hu : IsUnitFor A T Z) {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (hF : IsSplitting A C T F)
    (h3 : ∀ (σ : (T ⁻¹' {0} : Set M)) s, IsCurveAt A T Z (fun s => F.symm (σ, s)) s) :
    letI := smoothStructure hA
    ContMDiff (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℂ) ∞ (fun p : M × ℝ => F.symm ((F p.1).1, p.2)) := by
  letI := smoothStructure hA
  haveI := isManifold hA
  have hTs := hTo.isSmoothTimeFunctionFor.smooth
  have hTc : Continuous T := hTo.contMDiff.continuous
  set W : M × ℝ → M := fun p => F.symm ((F p.1).1, p.2) with hW
  have hWc : Continuous W :=
    F.symm.continuous.comp ((continuous_fst.comp (F.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hWd : ∀ y, W (y, T y) = y := fun y => by
    show F.symm ((F y).1, T y) = y; rw [← hF.time]; exact F.symm_apply_apply y
  have hmax : ∀ f ∈ smoothAtlas A, f ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) ∞ M := fun f hf =>
    IsManifold.subset_maximalAtlas hf
  refine contMDiff_of_diagonal (T := T) hWc (fun x t => ?_) (fun x s t => ?_) fun x => ?_
  · rw [← hF.time, hW]; simp only [F.apply_symm_apply]
  · simp only [hW, F.apply_symm_apply]
  by_cases hx : x ∈ A.sing
  · -- at a point of a line
    obtain ⟨θ, hθ, g, hg, hxg, -⟩ := hTo.time x hx
    obtain ⟨v, hv, hev⟩ := exists_vertical_eq hA hC hTc hTs hZ hu (isCurveField hA hC hTc hT hlev hTs hZ hu) hWd
      (fun y s => h3 (F y).1 s) hx (hTo.time x hx) hg hxg
    set f := g.trans (zetaChart θ) with hf
    have hfm := hmax f (trans_zetaChart_mem hg)
    have hxf : x ∈ f.source := by rwa [hf, trans_zetaChart_source]
    refine contMDiffAt_of_charts hfm hfm hxf (by rwa [hWd]) hWc.continuousAt ?_
    have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => (v q.2, q.1.2)) (f x, T x) :=
      (ContDiffAt.comp (f := fun q : (ℝ × ℂ) × ℝ => q.2) (g := v) (f x, T x) hv contDiffAt_snd).prodMk
        (contDiffAt_snd.comp _ contDiffAt_fst)
    refine h1.congr_of_eventuallyEq ?_
    have hc : Tendsto (fun q : (ℝ × ℂ) × ℝ => (f.symm q.1, q.2)) (𝓝 (f x, T x)) (𝓝 (x, T x)) := by
      have := f.continuousAt_symm (f.map_source hxf)
      rw [ContinuousAt, f.left_inv hxf] at this
      exact (this.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
    filter_upwards [hc.eventually hev,
      (continuousAt_fst (p := (f x, T x))).tendsto.eventually (f.open_target.mem_nhds (f.map_source hxf))] with q k1 k2
    have k3 : zetaChart θ (g (f.symm q.1)) = q.1 := f.right_inv k2
    show zetaChart θ (g (W (f.symm q.1, q.2))) = _
    rw [k1.2, zetaChart_apply]
    exact Prod.ext rfl (show zetaMap θ (g (f.symm q.1)).2 = q.1.2 from congrArg Prod.snd k3)
  · -- at a regular point
    obtain ⟨Γ, hxΓ, -, hΓ⟩ := exists_isIso_adsCover hx
    have hxf : x ∈ (Γ.trans adsHomeo.toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxΓ, trivial⟩
    have hfm := hmax _ (trans_adsHomeo_mem hΓ)
    refine contMDiffAt_of_charts hfm hfm hxf (by rwa [hWd]) hWc.continuousAt ?_
    have h1 := hF.smooth x (T x) hx Γ Γ hΓ hΓ hxΓ (by rw [show F.symm ((F x).1, T x) = x from hWd x]; exact hxΓ)
    have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => toC Γ (F.symm ((F (fromC Γ (planeC.symm q.1))).1, q.2)))
        (planeC (toC Γ x), T x) := by
      refine ContDiffAt.comp (g := fun q : (ℝ × 𝔼) × ℝ => toC Γ (F.symm ((F (fromC Γ q.1)).1, q.2)))
        (f := fun q : (ℝ × ℂ) × ℝ => (planeC.symm q.1, q.2)) _ ?_
        ((planeC.symm.contDiff.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
      show ContDiffAt ℝ ∞ _ (planeC.symm (planeC (toC Γ x)), T x)
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact h1
    exact planeC.contDiff.contDiffAt.comp _ h2

end Field

/-! ## 5. The splitting of record is a diffeomorphism -/

section Final

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ}

/-- **The level `T⁻¹(t)` of a smooth time function as a `C^∞` surface**, embedded in `M`, its points on the lines included. -/
@[reducible] def levelSurface {hA : A.IsParticleStructure} (hT : IsSmoothTimeFunctionOn hA T) (t : ℝ) :
    ChartedSpace ℂ (T ⁻¹' {t} : Set M) :=
  letI := smoothStructure hA
  haveI := isManifold hA
  levelStructure hT.contMDiff fun x _ => hT.mfderiv_ne x

/-- **For every smooth time function with Cauchy levels** (`GX.TimeSmoothLines.IsSmoothTimeFunctionOn`) there is a splitting
which is a diffeomorphism of `M` onto `T⁻¹(0) × ℝ`. -/
theorem exists_isSplitting_diffeomorph [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y)
    (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t})) (hTo : IsSmoothTimeFunctionOn hA T) :
    ∃ F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ, IsSplitting A C T F ∧
      letI := smoothStructure hA
      letI := levelSurface hTo 0
      ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ((T ⁻¹' {0} : Set M) × ℝ), ∀ x, Φ x = F x := by
  have hTs := hTo.isSmoothTimeFunctionFor.smooth
  have hTc : Continuous T := by
    letI := smoothStructure hA
    exact hTo.contMDiff.continuous
  obtain ⟨Z₀, hZ₀⟩ := exists_vertField hA hC
  obtain ⟨Z, hZ, hu⟩ := hZ₀.normalise hTs hTo.inc
  obtain ⟨F, hF, h3⟩ := exists_splitting_along hA hC hTc hT hlev hTs hZ hu
  letI := smoothStructure hA
  haveI := isManifold hA
  exact ⟨F, hF, exists_diffeomorph hTo.contMDiff (fun x _ => hTo.mfderiv_ne x) F hF.time hF.base
    (contMDiff_flow hA hC hT hlev hTo hZ hu hF h3)⟩

/-- **A globally hyperbolic particle spacetime is diffeomorphic to `S × ℝ`**, the points of the lines included
(l.2554–2556, l.2568–2570). `T` is a Cauchy time function, `C^∞` on `M`; every level is a Cauchy surface of record and, with
the structure `levelSurface`, a `C^∞` surface embedded in `M`; `F` is a splitting along singular or time-like lines, and a
`C^∞` diffeomorphism from `M` onto `S × ℝ`, `S = T⁻¹(0)`. -/
theorem exists_splitting_diffeomorph [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : A.IsGloballyHyperbolicFor C) :
    ∃ (T : M → ℝ) (hT : IsSmoothTimeFunctionOn hA T) (F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ),
      C.IsCauchyTimeFunction T ∧ IsSplitting A C T F ∧ (∀ t : ℝ, IsSmoothCauchySurfaceFor A C (T ⁻¹' {t})) ∧
      letI := smoothStructure hA
      (∀ t : ℝ, letI := levelSurface hT t
        IsManifold 𝓘(ℝ, ℂ) ∞ (T ⁻¹' {t} : Set M) ∧
          Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Subtype.val : (T ⁻¹' {t} : Set M) → M)) ∧
      letI := levelSurface hT 0
      ∃ Φ : M ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯ ((T ⁻¹' {0} : Set M) × ℝ), ∀ x, Φ x = F x := by
  obtain ⟨T, h1, h2, h3, -, h5⟩ := exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor hA hG
  obtain ⟨F, hF, hΦ⟩ := exists_isSplitting_diffeomorph hA hG.choose_spec.1 h3 (fun t => (h5 t).1.2.2.2.2.2) h1
  letI := smoothStructure hA
  haveI := isManifold hA
  exact ⟨T, h1, F, h2, hF, h5, fun t => ⟨isManifold_level h1.contMDiff fun x _ => h1.mfderiv_ne x,
    isSmoothEmbedding_level h1.contMDiff fun x _ => h1.mfderiv_ne x⟩, hΦ⟩

open HypPlaneCone in
/-- **Instance**: `ℝ × HypPlaneCone θ`, any `θ > 0`, with its particle. The hypotheses of `exists_splitting_diffeomorph` hold at
once; `S` is not compact, it has a point on the particle and points off it, and `M` is diffeomorphic to `S × ℝ`. -/
theorem exists_splitting_diffeomorph_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsGloballyHyperbolicFor C ∧
      ∃ (hA : A.IsParticleStructure) (T : ℝ × HypPlaneCone θ → ℝ) (hT : IsSmoothTimeFunctionOn hA T)
        (F : (ℝ × HypPlaneCone θ) ≃ₜ (T ⁻¹' {0} : Set (ℝ × HypPlaneCone θ)) × ℝ), IsSplitting A C T F ∧
        ¬ IsCompact (T ⁻¹' {0}) ∧ (∃ σ ∈ T ⁻¹' {0}, σ ∈ A.sing) ∧ (∃ σ ∈ T ⁻¹' {0}, σ ∉ A.sing) ∧
        letI := smoothStructure hA
        letI := levelSurface hT 0
        ∃ Φ : (ℝ × HypPlaneCone θ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)⟯
          ((T ⁻¹' {0} : Set (ℝ × HypPlaneCone θ)) × ℝ), ∀ x, Φ x = F x := by
  intro A C
  obtain ⟨-, -, hA, ⟨z, hz⟩, hG, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance θ
  obtain ⟨T, hT, F, -, hF, h5, -, hΦ⟩ := exists_splitting_diffeomorph hA hG
  haveI : NoncompactSpace (HypPlaneCone θ) := (HypPlaneCone.polarHomeo (α := θ)).symm.isClosedEmbedding.noncompactSpace
  have key : ∀ y, y ∈ A.sing ↔ ((F y).1 : ℝ × HypPlaneCone θ) ∈ A.sing := fun y => by
    rw [← hF.sing_iff (F y).1 (F y).2]
    exact iff_of_eq (congrArg (· ∈ A.sing) (F.symm_apply_apply y).symm)
  obtain ⟨b, hb⟩ : ∃ b : HypPlaneCone θ, b ≠ HypPlaneCone.apex := by
    refine ⟨HypPlaneCone.polarHomeo.symm 1, fun h => ?_⟩
    have := congrArg HypPlaneCone.polarHomeo h
    rw [Homeomorph.apply_symm_apply, HypPlaneCone.polarHomeo_apex] at this
    exact one_ne_zero this
  have hreg : ((0, b) : ℝ × HypPlaneCone θ) ∉ A.sing := fun h => hb h.2
  exact ⟨inferInstance, inferInstance, hG, hA, T, hT, F, hF, noncompact_of_isCauchySurface (h5 0).1.2.2.2.2.2,
    ⟨_, (F z).1.2, (key z).1 hz⟩, ⟨_, (F (0, b)).1.2, fun h => hreg ((key _).2 h)⟩, hΦ⟩

end Final

end GX.SplittingSmooth
