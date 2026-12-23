import Lorentz.HypersurfaceDevelopment.Local
import Lorentz.IsometricEmbedding
import Lorentz.SmoothCausal

/-!
# The development of an acausal hypersurface of Minkowski space inside a given open set

Programme target T-loc-minkowski-hypersurface-development (`programme/roadmap.toml`; layer 3, model `minkowski`). **No label is marked.**
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex:1061`:

> by Theorem \ref{ThmEx} there exists a GHD $u_1 : U_1 \to \R$ and we can now consider the domain of dependence of $S$ in $U_1$ with
> respect to the Minkowski metric. By \cite[Chapter 14, 38. Theorem and 43. Lemma]{ONeill} this gives rise to a $m$-GHD.

`F` is a finite-dimensional real inner product space, `m` the metric of `ℝ × F`.

* `Minkowski.IsDevelopmentIn S U W`: `S ⊆ W ⊆ U`, `W` is globally hyperbolic for `m`, `S` is a Cauchy surface of `W` for ETT's inextensible
  causal curves, and for the inextendible timelike curves, piecewise C^n, of every class `n ≠ 0`.
* `exists_isDevelopmentIn_of_isAcausal`: **if `S` is acausal and its projection to `F` is open, every open `U ⊇ S` has such a `W`.** No
  smoothness.
* `isOpen_snd_range_of_immersion`: the projection of an acausal C¹ immersed hypersurface is open. So
  `exists_isDevelopmentIn_of_immersion`: **every acausal C¹ immersed hypersurface has such a `W` in every open `U` that contains it.**
* `isOpen_snd_image_of_isTimelikeCauchyOn`: conversely, a set with an open `W` of which it is a Cauchy surface has an open projection.
  `exists_isDevelopmentIn_iff`: for `S` acausal, the condition is necessary and sufficient.
* `Quasilinear.WaveData.exists_isDevelopmentIn`: the case of initial data for (4.61); it is the hypothesis `hDm` of `WaveData.ers_theorem_4_79`,
  `_4_80` (`hDm_of_isAcausal`), and of their forms `_printed`, `_printed_of_restart`, `_of_prop_4_63`, `_smooth` (`hDm_printed_of_isAcausal`).

**The proof.** Near a point of `S`, `S` is the graph of a function `f` with `|f(x) - f(y)| < ‖x - y‖`, and `graphBox_isCauchySurfaceOn` gives a
small open set of `U` with Cauchy surface the part of `S` in it. The union of the open subsets of `U` with a Cauchy surface contained in `S` has
Cauchy surface `S`, because `S` is acausal; it is then causally convex in Minkowski space, so globally hyperbolic. O'Neill's theorems are not used.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `S` smooth | ⚠ weakened: the image of a C¹ map with injective differential, from a manifold of dimension `dim F`, without boundary; or any set with an open projection |
| `S` embedded | ⚠ weakened: not used |
| `S` connected | ⚠ weakened: not used; `S` may be empty |
| `S` acausal for `m` | ✓ carried |
| `S` spacelike for `m` | not asked; `nullTangent_isDevelopmentIn` in `Examples` has a null tangent vector |
| `S` closed in `ℝ × F` | not asked; the instances of `Examples` are not closed |
| `S` without edge | ✓ it is the openness of the projection; for a hypersurface it is a consequence. It cannot be dropped: `segment_not_isDevelopmentIn` |
| `dim F` | finite; 0 and 1 included |

## SCOPE (disclosed)

* Minkowski space only.
* `W` is not said to be the domain of dependence of `S` in `U`, nor connected.
* `:1061` says that this « gives rise to a m-GHD ». Here is the half for `m`. That `u₁` on `W` is a GHD, `S` being a Cauchy hypersurface of `W` for `g(u₁, du₁)`
  too, needs that the inextensible curves are nested (`Lorentz.QuasilinearInextensible`) and is not in this file.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {S : Set (ℝ × F)} {U W : Opens (ℝ × F)}

/-- **`W` is a development of `S` in `U` for the Minkowski metric**: `S ⊆ W ⊆ U`, `W` is globally hyperbolic, and `S` is a Cauchy surface of
`W`, both for ETT's inextensible causal curves and for the inextendible timelike curves, piecewise C^n, for every `n ≠ 0`. -/
structure Minkowski.IsDevelopmentIn (S : Set (ℝ × F)) (U W : Opens (ℝ × F)) : Prop where
  le : W ≤ U
  subset : S ⊆ W
  globallyHyperbolicOn : (minkowskiTime F).causality.GloballyHyperbolicOn W
  isCauchySurfaceOn : (minkowskiTime F).causality.IsCauchySurfaceOn W S
  isTimelikeCauchyOn : ∀ n : ℕ∞ω, n ≠ 0 → (minkowskiTime F).IsTimelikeCauchyOn n W S

/-- The ladder's `globally_hyperbolic` (`Causal.Causality.GloballyHyperbolic`) for the spacetime `(W, m)`. -/
theorem Minkowski.IsDevelopmentIn.globallyHyperbolic (h : Minkowski.IsDevelopmentIn S U W) :
    ((minkowskiTime F).restrict W).causality.GloballyHyperbolic := by
  rw [TimeOrientation.restrict_causality]
  exact Causal.Causality.globallyHyperbolic_toSubtype h.globallyHyperbolicOn

/-! ### Acausal sets are graphs -/

/-- The graph over `P` of a function with `|f(x) - f(y)| < ‖x - y‖` for `x ≠ y` is acausal. -/
theorem isAcausal_graph_of_strict {P : Set F} {f : F → ℝ} (hf : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → |f x - f y| < ‖x - y‖) :
    (minkowskiTime F).causality.IsAcausal {z | z.2 ∈ P ∧ z.1 = f z.2} := by
  rintro x ⟨hx, hx1⟩ y ⟨hy, hy1⟩ hxy
  have h1 := minkowskiTime_le_iff.1 hxy
  by_contra hne
  have h2 : y.2 ≠ x.2 := fun h ↦ hne (Prod.ext (by rw [hx1, hy1, h]) h.symm)
  have h3 := (abs_lt.1 (hf _ hy _ hx h2)).2
  rw [hx1, hy1] at h1
  linarith

/-- **An acausal set of Minkowski space is the graph over its projection of a function with `|f(x) - f(y)| < ‖x - y‖`, `x ≠ y`.** -/
theorem exists_graph_of_isAcausal (hS : (minkowskiTime F).causality.IsAcausal S) :
    ∃ f : F → ℝ, S = {z | z.2 ∈ Prod.snd '' S ∧ z.1 = f z.2} ∧
      ∀ x ∈ Prod.snd '' S, ∀ y ∈ Prod.snd '' S, x ≠ y → |f x - f y| < ‖x - y‖ := by
  classical
  have key : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → |p.1 - q.1| < ‖p.2 - q.2‖ := fun p hp q hq hne ↦ by
    by_contra hcon
    rcases le_abs'.1 (not_lt.1 hcon) with h | h
    · exact hne (hS p hp q hq (minkowskiTime_le_iff.2 (by rw [norm_sub_rev]; linarith)))
    · exact hne (hS q hq p hp (minkowskiTime_le_iff.2 h)).symm
  let f : F → ℝ := fun x ↦ if h : x ∈ Prod.snd '' S then h.choose.1 else 0
  have hf : ∀ p ∈ S, f p.2 = p.1 := fun p hp ↦ by
    have h : p.2 ∈ Prod.snd '' S := mem_image_of_mem _ hp
    have h1 : f p.2 = h.choose.1 := dif_pos h
    rw [h1]
    by_contra hne
    have h2 := key _ h.choose_spec.1 p hp fun h3 ↦ hne (by rw [h3])
    rw [h.choose_spec.2, sub_self, norm_zero] at h2
    exact absurd h2 (not_lt.2 (abs_nonneg _))
  refine ⟨f, ?_, ?_⟩
  · ext z
    refine ⟨fun hz ↦ ⟨mem_image_of_mem _ hz, (hf z hz).symm⟩, ?_⟩
    rintro ⟨⟨p, hp, hpz⟩, h1⟩
    have : p = z := Prod.ext (by rw [h1, ← hpz, hf p hp]) hpz
    exact this ▸ hp
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
    rw [hf p hp, hf q hq]
    exact key p hp q hq fun h ↦ hne (by rw [h])

/-! ### Existence -/

/-- An open set of which the `m`-acausal set `S` is a Cauchy surface is a development. -/
theorem Minkowski.IsDevelopmentIn.of_isCauchySurfaceOn [FiniteDimensional ℝ F] (hS : (minkowskiTime F).causality.IsAcausal S)
    (hWU : W ≤ U) (hSW : S ⊆ W) (h : (minkowskiTime F).causality.IsCauchySurfaceOn W S) : Minkowski.IsDevelopmentIn S U W where
  le := hWU
  subset := hSW
  globallyHyperbolicOn := .of_causallyConvexIn (B := ⊤) (minkowskiTime F).causality_causallyArcConnected
    (Causal.Causality.globallyHyperbolicOn_top.2 minkowskiTime_globallyHyperbolic)
    (Causal.Causality.causallyConvexIn_of_isAcausalOn_of_secondCountable (Quasilinear.minkowskiTime_isCausal F)
      (minkowskiTime F).causality_causallyArcConnected le_top hSW h hS)
  isCauchySurfaceOn := h
  isTimelikeCauchyOn _ hn := TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hn h

/-- **An acausal set of Minkowski space with an open projection to `F` has a development in every open set that contains it.** -/
theorem exists_isDevelopmentIn_of_isAcausal [FiniteDimensional ℝ F] (hS : (minkowskiTime F).causality.IsAcausal S)
    (hP : IsOpen (Prod.snd '' S)) (hSU : S ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn S U W := by
  obtain ⟨f, hSf, hf⟩ := exists_graph_of_isAcausal hS
  set 𝒟 : Set (Opens (ℝ × F)) := {D | D ≤ U ∧ ∃ S' ⊆ S, (minkowskiTime F).causality.IsCauchySurfaceOn D S'} with h𝒟
  refine ⟨sSup 𝒟, .of_isCauchySurfaceOn hS (sSup_le fun D hD ↦ hD.1) (fun p hp ↦ ?_)
    (Causal.Causality.isCauchySurfaceOn_sSup_of_isAcausalOn (B := ⊤) (Quasilinear.minkowskiTime_isCausal F) hS
      (fun _ _ ↦ le_top) fun D hD ↦ hD.2)⟩
  obtain ⟨r₁, hr₁, h1⟩ := Metric.isOpen_iff.1 U.isOpen p (hSU hp)
  obtain ⟨r₂, hr₂, h2⟩ := Metric.isOpen_iff.1 hP p.2 (mem_image_of_mem _ hp)
  set r := min r₁ (r₂ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₂)
  have hsub : Metric.closedBall p.2 r ⊆ Prod.snd '' S :=
    (Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hr₂))).trans h2
  have hf' : ∀ x ∈ Metric.closedBall p.2 r, ∀ y ∈ Metric.closedBall p.2 r, x ≠ y → |f x - f y| < ‖x - y‖ :=
    fun x hx y hy ↦ hf x (hsub hx) y (hsub hy)
  have hpf : p = (f p.2, p.2) := Prod.ext (hSf ▸ hp : p ∈ {z | z.2 ∈ Prod.snd '' S ∧ z.1 = f z.2}).2 rfl
  refine Opens.mem_sSup.2 ⟨⟨graphBox f p.2 r, isOpen_graphBox hf'⟩, ⟨fun z hz ↦ h1 ?_, _, ?_, graphBox_isCauchySurfaceOn hf' rfl⟩, ?_⟩
  · have h3 := graphBox_subset_ball hz
    rw [← hpf] at h3
    exact Metric.ball_subset_ball (min_le_left _ _) h3
  · rintro z ⟨hz, hz1⟩
    rw [hSf]
    exact ⟨hsub (Metric.ball_subset_closedBall hz), hz1⟩
  · have h3 := mem_graphBox_of_graph hf' (Metric.mem_ball_self hr)
    rw [← hpf] at h3
    exact h3

/-! ### Hypersurfaces -/

section Immersion

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  {ι : Sig → ℝ × F}

/-- **`∂_t` is not tangent to an acausal set**, at a point where the map `ι` into it is differentiable. -/
theorem mfderiv_ne_vertical_of_isAcausal (hS : (minkowskiTime F).causality.IsAcausal (range ι)) {x : Sig}
    (hι : MDifferentiableAt 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x) (v : TangentSpace 𝓘(ℝ, K) x) :
    (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x v : ℝ × F) ≠ (1, 0) := by
  intro hv
  let A : K →L[ℝ] ℝ × F := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x
  obtain ⟨k, hk⟩ : ∃ k : K, A k = (1, 0) := ⟨v, hv⟩
  let G : K → ℝ × F := fun l ↦ ι ((chartAt K x).symm l)
  have hG : HasFDerivAt G A (chartAt K x x) := by
    have := hι.hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt, modelWithCornersSelf_coe, mfld_simps, hasFDerivWithinAt_univ,
      Function.comp_def] at this
    exact this
  have h1 : HasDerivAt (fun s : ℝ ↦ G (chartAt K x x + s • k)) ((1, 0) : ℝ × F) 0 := by
    have h2 : HasDerivAt (fun s : ℝ ↦ chartAt K x x + s • k) k 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add (chartAt K x x)
    have h3 := HasFDerivAt.comp_hasDerivAt (l := G) (0 : ℝ) (by simpa using hG) h2
    exact hk ▸ h3
  have h4 := h1.tendsto_slope_zero_right
  have ho : IsOpen {z : ℝ × F | ‖z.2‖ < z.1} := isOpen_lt (by fun_prop) (by fun_prop)
  obtain ⟨s, hs, hs0⟩ := ((h4.eventually (ho.mem_nhds (by simp))).and self_mem_nhdsWithin).exists
  have hs0 : 0 < s := hs0
  set p := G (chartAt K x x + (0 : ℝ) • k)
  set q := G (chartAt K x x + s • k)
  have h5 : ‖(q - p).2‖ < (q - p).1 := by
    have h6 : ‖(s⁻¹ • (q - p)).2‖ < (s⁻¹ • (q - p)).1 := by simpa [p, q] using hs
    rw [Prod.smul_snd, Prod.smul_fst, norm_smul, smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hs0.le)] at h6
    exact lt_of_mul_lt_mul_left h6 (inv_nonneg.2 hs0.le)
  have h7 : p = q := hS p (mem_range_self _) q (mem_range_self _) (minkowskiTime_le_iff.2 h5.le)
  rw [h7, sub_self] at h5
  simp at h5

variable [IsManifold 𝓘(ℝ, K) 1 Sig] [FiniteDimensional ℝ F]

/-- **The projection to `F` of an acausal C¹ immersed hypersurface is open.** -/
theorem isOpen_snd_range_of_immersion (hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) 1 ι)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x)) (hdim : finrank ℝ K + 1 = finrank ℝ (ℝ × F))
    (hS : (minkowskiTime F).causality.IsAcausal (range ι)) : IsOpen (Prod.snd '' range ι) := by
  rw [← range_comp]
  have hdim' : finrank ℝ K = finrank ℝ F := by rw [finrank_prod, finrank_self] at hdim; omega
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, K) 𝓘(ℝ, F) 1 (Prod.snd ∘ ι) := by
    intro x
    let A : K →L[ℝ] ℝ × F := mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x
    have hAinj : Function.Injective A := himm x
    haveI : FiniteDimensional ℝ K := .of_injective (A : K →ₗ[ℝ] ℝ × F) hAinj
    haveI : CompleteSpace K := FiniteDimensional.complete ℝ K
    let B : K →L[ℝ] F := (ContinuousLinearMap.snd ℝ ℝ F).comp A
    have hB : Function.Injective (B : K →ₗ[ℝ] F) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
      have hv2 : (A v).2 = 0 := hv
      by_contra hv0
      have hv1 : (A v).1 ≠ 0 := fun h ↦ hv0 (hAinj (by rw [map_zero]; exact Prod.ext h hv2))
      refine mfderiv_ne_vertical_of_isAcausal hS (hι.mdifferentiable one_ne_zero x) ((A v).1⁻¹ • v : K) ?_
      change A ((A v).1⁻¹ • v) = (1, 0)
      rw [map_smul]
      exact Prod.ext (by simp [hv1]) (by simp [hv2])
    let L : K ≃ₗ[ℝ] F := LinearEquiv.ofInjectiveOfFinrankEq (B : K →ₗ[ℝ] F) hB hdim'
    refine isLocalDiffeomorphAt_of_mfderiv ((ContinuousLinearMap.snd ℝ ℝ F).contMDiff.contMDiffAt.comp x (hι x)) L.toContinuousLinearEquiv ?_
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, F) (Prod.snd : ℝ × F → F) (ι x) (ContinuousLinearMap.snd ℝ ℝ F) :=
      (ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt.hasMFDerivAt
    have h2 := (h1.comp x (hι.mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
    rw [h2]
    ext v; rfl
  exact hloc.isOpen_range

/-- **ERS `:1061`, for the Minkowski metric.** Let `S` be an acausal hypersurface of Minkowski space, the image of a C¹ immersion of a manifold of
dimension `dim F`. Every open `U ⊇ S` contains an open `W ⊇ S` that is globally hyperbolic, with Cauchy surface `S`, for the causal and for the
timelike curves. `S` need not be spacelike for `m`, nor closed, nor connected. -/
theorem exists_isDevelopmentIn_of_immersion (hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) 1 ι)
    (himm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) ι x)) (hdim : finrank ℝ K + 1 = finrank ℝ (ℝ × F))
    (hS : (minkowskiTime F).causality.IsAcausal (range ι)) (hU : range ι ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn (range ι) U W :=
  exists_isDevelopmentIn_of_isAcausal hS (isOpen_snd_range_of_immersion hι himm hdim hS) hU

/-- The case of a spacelike hypersurface that is acausal. -/
theorem Metric.IsSpacelikeHypersurface.exists_isDevelopmentIn (h : (minkowski F).IsSpacelikeHypersurface K ι)
    (hS : (minkowskiTime F).causality.IsAcausal (range ι)) (hU : range ι ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn (range ι) U W :=
  exists_isDevelopmentIn_of_immersion h.contMDiff h.mfderiv_injective h.finrank_add_one hS hU

end Immersion

/-! ### The condition is necessary -/

omit [InnerProductSpace ℝ F] in
theorem mem_ordConnectedComponent_of_uIcc {A : Set ℝ} {t₀ s r : ℝ} (hs : s ∈ ordConnectedComponent A t₀) (h : uIcc s r ⊆ A) :
    r ∈ ordConnectedComponent A t₀ :=
  uIcc_subset_uIcc_union_uIcc.trans (union_subset hs h)

/-- **A Cauchy surface `S` of an open `W`, for the timelike curves, has the projection of `W`**, so an open one: the vertical line through a point of
`W` meets `S`. `S` need not be acausal. -/
theorem snd_image_eq_of_isTimelikeCauchyOn {n : ℕ∞ω} (hn : n ≠ 0) (hSW : S ⊆ W)
    (h : (minkowskiTime F).IsTimelikeCauchyOn n W S) : Prod.snd '' S = Prod.snd '' (W : Set (ℝ × F)) := by
  refine (image_mono hSW).antisymm ?_
  rintro _ ⟨p, hp, rfl⟩
  have h1 := (h.restrict hn).meetsTimelikeCurves
  set e : ℝ × F := (1, 0)
  set A : Set ℝ := {s | p + s • e ∈ W}
  obtain ⟨s, -, hs⟩ := exists_mem_of_affine h1 (J := ordConnectedComponent A 0) (z := p) (w := e)
    ⟨0, self_mem_ordConnectedComponent.2 (by simpa [A] using hp)⟩ inferInstance (by simp [e])
    (fun s hs r hr ↦ mem_ordConnectedComponent_of_uIcc hs hr) (fun s hs ↦ (ordConnectedComponent_subset hs : s ∈ A)) fun s hs ↦ by
      constructor
      · change minkowskiForm F (1, 0) (1, 0) < 0
        simp
      · change minkowskiForm F (1, 0) (1, 0) < 0
        simp
  exact ⟨_, hs, by simp [e]⟩

theorem isOpen_snd_image_of_isTimelikeCauchyOn {n : ℕ∞ω} (hn : n ≠ 0) (hSW : S ⊆ W)
    (h : (minkowskiTime F).IsTimelikeCauchyOn n W S) : IsOpen (Prod.snd '' S) := by
  rw [snd_image_eq_of_isTimelikeCauchyOn hn hSW h]
  exact isOpenMap_snd _ W.isOpen

/-- **An acausal set `S` of Minkowski space has a development in every open set that contains it if and only if its projection to `F` is open**, and
if and only if it is a Cauchy surface of some open set, for the timelike curves of some class. -/
theorem exists_isDevelopmentIn_iff [FiniteDimensional ℝ F] (hS : (minkowskiTime F).causality.IsAcausal S) :
    List.TFAE [∀ U : Opens (ℝ × F), S ⊆ U → ∃ W, Minkowski.IsDevelopmentIn S U W,
      ∃ (n : ℕ∞ω) (W : Opens (ℝ × F)), n ≠ 0 ∧ S ⊆ W ∧ (minkowskiTime F).IsTimelikeCauchyOn n W S,
      IsOpen (Prod.snd '' S)] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨W, hW⟩ := h ⊤ (subset_univ _)
    exact ⟨∞, W, by simp, hW.subset, hW.isTimelikeCauchyOn ∞ (by simp)⟩
  tfae_have 2 → 3 := fun ⟨_, _, hn, hSW, h⟩ ↦ isOpen_snd_image_of_isTimelikeCauchyOn hn hSW h
  tfae_have 3 → 1 := fun h _ hU ↦ exists_isDevelopmentIn_of_isAcausal hS h hU
  tfae_finish

/-! ### The consumers: initial data for (4.61) -/

namespace Quasilinear.WaveData

variable [FiniteDimensional ℝ F] {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {f : ℝ → ((ℝ × F) →L[ℝ] ℝ) → ℝ}
  {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig] (D : WaveData g K Sig) (hac : (minkowskiTime F).causality.IsAcausal D.surface)
include hac

/-- **The surface of initial data, acausal for `m`, has a development for `m` in every open set that contains it.** `S` is spacelike for `g(f₀, α₀)`,
which is not used for `m`: only that `S` is immersed. -/
theorem exists_isDevelopmentIn {U : Opens (ℝ × F)} (hU : D.surface ⊆ U) : ∃ W, Minkowski.IsDevelopmentIn D.surface U W := by
  haveI : IsManifold 𝓘(ℝ, K) 1 Sig := .of_le (n := ∞) (by exact_mod_cast le_top)
  refine exists_isDevelopmentIn_of_immersion (D.contMDiff_emb.of_le (by exact_mod_cast le_top)) (fun x ↦ ?_) D.finrank_add_one hac hU
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra h0
  have h1 := D.spacelike x v h0
  have h2 : (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, ℝ × F) D.emb x v : ℝ × F) = 0 := hv
  have h3 : ∀ B : (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ, B 0 0 = 0 := fun B ↦ by simp
  rw [h2] at h1
  exact h1.ne' (h3 _)

/-- The hypothesis `hDm` of `WaveData.ers_theorem_4_79` and `_4_80`. -/
theorem hDm_of_isAcausal {hsub : IsSubluminal g} : ∀ U u, Causal.IsDevelopment (D.Solves f) (waveCausality hsub) D.surface U u →
    ∃ W : Opens (ℝ × F), W ≤ U ∧ D.surface ⊆ W ∧ (minkowskiTime F).causality.IsCauchySurfaceOn W D.surface := fun _ _ h ↦
  (D.exists_isDevelopmentIn hac h.subset).imp fun _ H ↦ ⟨H.le, H.subset, H.isCauchySurfaceOn⟩

/-- The hypothesis `hDm` of `WaveData.ers_theorem_4_79_printed` and `_4_80_printed`. -/
theorem hDm_printed_of_isAcausal : ∀ U u, D.IsGHD f U u → ∃ W : Opens (ℝ × F), W ≤ U ∧ D.surface ⊆ W ∧
    (minkowskiTime F).causality.GloballyHyperbolicOn W ∧ (minkowskiTime F).IsTimelikeCauchyOn ∞ W D.surface := fun _ _ h ↦
  (D.exists_isDevelopmentIn hac h.2.1).imp fun _ H ↦
    ⟨H.le, H.subset, H.globallyHyperbolicOn, H.isTimelikeCauchyOn ∞ (by simp)⟩

end Quasilinear.WaveData

end Lorentz
