import GX.BBS.HSRegionAnnulus
import GX.Topology.AnnulusFill
import GX.BBS.HSBTZGauge

/-!
# The shapes of the de Sitter regions whose singular points are BTZ-like: an annulus, or a disc with one BTZ-like point

Research target `T-bbs-ds-region-shapes` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 3), second half of
the input (I1) of `bbsthm:thierry`, for the class of regions below: a step towards `bbscor:de_sitter_region_homeomorphic`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

**This file does not prove the theorem** `bbsthm:thierry`: `thierry_of_hyphyp` is an implication.
In it (I2), `bbsprop:hyphyp` on the surface, is a hypothesis, and so are the cited `CompactOneManifoldInput` (DEC-295) and « every singular point in `dS²(Σ)` is BTZ-like »,
which the paper does not assume.

> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk.
> (l.2036–2038)
>
> The resulting spacetime is as required an interaction between a BTZ black hole corresponding to $\bar{p}$ with a white
> hole corresponding to $\bar{q}'$ - it contains also a tachyon of positive mass corresponding to $\bar{q}$. (l.2250–2251)

## Main declarations

`A` is the HS-structure on `Σ = M`, `𝒮 = A.sing`, `ε = ±1` the foliation, `b` a sign (`true` future). An **isolated end** of
sign `b` is a point with a link at `p̄` of type BTZ-like of sign `b` (`.btzFuture`, `.btzPast`) or `.extremeBTZ b`
(`IsolatedType`).

* **No region is between two isolated ends.** `not_futureEnd_near`, local: `M` Hausdorff, `x` an isolated end of sign `−`, `z`
  one of sign `+`; it is false that the future `ε`-half-leaf of every regular de Sitter point near `x` ends at `z`.
  `exists_regionOver`: `Σ` compact, no photon of degree `≥ 4`, `T ∈ A.dsRegions` without closed causal curve, every point of
  `T ∩ 𝒮` BTZ-like; then `frontier T` contains a component `Z` of the non-isolated photons, and
  `GX.RegionAnnulus.RegionOver A T Z b` holds for a sign `b`: in particular `T ∖ 𝒮 ≃ₜ Z × ℝ`.
* **The proof.** The gauge `u ↦ B(σ̂(u), p̂)` of `z` is positive and decreases to the future near `z`. It extends along the
  leaves to every point whose future half-leaf ends at `z`, as a function `G` read near each point in the charts as the gauge
  `B(σ̂, v)` of a vector `v`, affine along the leaves, so positive and decreasing (`exists_gauge`; uniqueness: `gauge_congr`).
  If these points fill a punctured neighbourhood of `x`, the vector is the same all around `x`, so it is fixed by the holonomy
  of `x`, which is not `1`: it is a multiple `a p` of the apex `p` of `x`. But near `x` the gauge of `p` is positive and
  increasing (`not_down_near`). No level curve, leaf space or index is used.
* **At most one BTZ-like point** `subsingleton_sing`: `T ∩ 𝒮` has at most one point, for such a `T`; `Z ≃ₜ Circle` is not used.
* **The shape** `dsShape`: if moreover the components of the non-isolated photons in `frontier T` are circles, `T` is an open
  annulus without BTZ-like point, or an open disc with exactly one. `isOpenDisk_of_btz`: the BTZ-like point put back in a
  region over a circle.
* **(I1)** `dsShapes_of_circles`, `dsShapes`: `GX.ThierryAssembly.DSShapes A` if every de Sitter region of `Σ` is in the class;
  the circles are a hypothesis, or come from `CompactOneManifoldInput`.
* **The implication** `thierry_of_hyphyp`: `GX.ThierryAssembly.thierry_of_inputs` with (I1) and (I3) proved for the class;
  moreover case (4) does not occur (`not_whiteBlack`, for its inclusive form, which uses neither (I2) nor the cited input).
  `exists_hypRegion`: such a region `T` has a hyperbolic region on the other side of a component of the photons.
* **Instances**, all the hypotheses together. `instance_hs2`: `HS²`, the annulus, also for `dsShapes_of_circles`.
  `instance_btz`: the suspension of every BTZ-like circle, the disc. `kite_btz_needed`: the double of the kite has a past and a
  future isolated end, for `not_futureEnd_near`; all the hypotheses of `exists_regionOver` but « `T ∩ 𝒮` BTZ-like » hold there,
  and its conclusion fails.
* **(I1) without (I2)** `dsShapes_of_assembled`: `DSShapes` holds, without the cited input, on the surfaces `S̄₂` of
  `GX.HyphypNonPositive.exists_conclusionFails`, on which the conclusion of `bbsprop:hyphyp` fails. For `ζ = 1`, `λ = −1` this is
  the surface used in the proof of `GX.ThierryAssembly.exists_isPositive_no_situation`: there (I3) holds, (I2) fails and none of
  the four situations holds.

## Hypothesis checklist

| roadmap (T-bbs-ds-region-shapes) / BBS | here |
|---|---|
| `A` a compact singular HS-surface | ✓ carried |
| connected | ⚠ weakened: not used, but in `thierry_of_hyphyp`. In the roadmap it was for the third alternative, which does not occur |
| no photon of degree `≥ 4` (l.1116) | ✓ carried, for the photons only |
| `T` contains no closed causal curve (l.2044) | ✓ carried; `¬ A.HasCCC` in `not_whiteBlack` and `thierry_of_hyphyp` |
| every point of `T ∩ 𝒮` BTZ-like | ✓ carried; **not in the paper**; not droppable (`kite_btz_needed`) |
| « the components of the non-isolated photons in `frontier T` are circles, through CompactOneManifoldInput or as a hypothesis » | ✓ both; not used in `exists_regionOver`, `subsingleton_sing`, `not_whiteBlack` |
| « an annulus, a disc, or the whole surface with exactly two » | ✓ stronger: the first two only |
| positive (l.2022–2024) | ⚠ weakened: not used |

## SCOPE (disclosed)

* **(a) What is missing from `bbscor:de_sitter_region_homeomorphic`.** The regions with a singular point that is not BTZ-like:
  space-like of degree `2` (l.2027–2028), of trivial holonomy, or a Misner point, which the paper excludes by causality
  (l.1116–1125). (For a `T` beside a component of the non-isolated photons, on a compact `Σ` no photon of which has degree `≥ 4`, every singular point of `T` being BTZ-like or over
  `dS²` of degree `2`: if `T` contains neither a closed causal curve nor a closed extended `ε`-leaf, `T` minus its BTZ-like point, if any, is the product of this component and a line,
  `GX.ExtLeafProduct.extRegionOver`. For any `T` on a compact `Σ`, every singular point of `T` being BTZ-like or over `dS²` of degree `2`: if `T` contains neither a closed causal curve nor a closed extended
  `ε`-leaf, for one `ε`, and if, when no end of `T` is BTZ-like or extreme BTZ-like, no photon has degree `≥ 4` and the components of the non-isolated photons in `frontier T` are circles, `T` is an annulus, a disc or a sphere, with
  `0`, `1`, `2` BTZ-like points: `GX.RegionShapesTachyon.dsShape`.) For the class the sphere does not occur. The circles rest on `CompactOneManifoldInput` or on a hypothesis.
* **(b) Case (4) of the theorem.** `not_whiteBlack` is no counterexample to the printed case (4) (l.2191–2192): the paper allows
  tachyons, and its example has one (l.2251). It says that a compact surface without closed causal curve in that case has a
  singular point in `dS²(Σ)` that is not BTZ-like, if no photon has degree `≥ 4`. The index formula (l.2031) allows a sphere
  with two BTZ-like points and no other singular point (`1 + 1 = 2`): what excludes it is the structure, not the topology.
* **(c)** (I1) and (I3) are discharged for the class only. (I2) is not proved here; if moreover the cone angles are `≤ 2π` and no component of the non-isolated photons has a singular
  point, it is `GX.HyphypRegular.hyphypHolds_of_regular_circles`; if instead the surface is positive in the convention of record (`IsPositiveGlue`), light-like points on the circles allowed, it is
  `GX.HyphypNoTachyon.hyphypHolds_of_isPositiveGlue`.
* **(d)** `CompactOneManifoldInput` is not proved in the hub, so no instance of all the hypotheses of `dsShapes` or
  `thierry_of_hyphyp` is compiled; the others hold together on the surfaces of `GX.LeafEndsNoTachyon.thierry_instances`.
  The form with the circles, `dsShapes_of_circles`, has an instance without the input (`instance_hs2`).
* **(e)** That `T` is an annulus or a disc with photons of degree `≥ 4` is not decided. The bound on the degrees is not a hypothesis
  of `not_futureEnd_near`.
* **(f)** Positivity is not used, so neither convention (OQ-179) matters; OQ-176 is not touched: `not_whiteBlack` is for the
  inclusive form of case (4), which the form « exactly one of each » implies.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSRegionAnnulus`,
`GX.Topology.AnnulusFill` and `GX.BBS.HSBTZGauge`; `isOpenDisk_of_btz` and the end of `dsShape` are the source given in AUDIT-1
of `T-bbs-ds-region-annulus`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.LeafSinkLight GX.RegionAnnulus

namespace GX.RegionShapes

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Linear gauges -/

section Model

variable {ε : ℝ} {σ : HS 2} {v v' : 𝕄}

/-- **The gauge of `v`** on `dS²`: `σ ↦ B(σ̂, v)`, `σ̂ = dsHat σ`. -/
def gz (v : 𝕄) (σ : HS 2) : ℝ := Causal.Flat.minkB (dsHat σ) v

theorem gz_smul (g : Causal.Flat.lorentz 2) (hσ : σ ∈ HS.piece 2 .deSitter) :
    gz ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) (g • σ) = gz v σ := by
  rw [gz, dsHat_smul _ hσ, Causal.Flat.lorentz.minkB_apply g.2, gz]

/-- Along a leaf the gauge is affine. -/
theorem gz_isoCurve (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    gz v (isoCurve ε σ s) = (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ *
      (Causal.Flat.minkB (σ : 𝕄) v + s * Causal.Flat.minkB (isoDir ε (σ : 𝕄)) v) := by
  rw [gz, dsHat_isoCurve hε hσ, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left,
    Causal.Flat.minkB_smul_left]

/-- The direction of the leaf is the same at all its points, up to a positive factor. -/
theorem exists_isoDir_isoCurve (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    ∃ k : ℝ, 0 < k ∧ isoDir ε (σ : 𝕄) = k • isoDir ε ((isoCurve ε σ s : HS 2) : 𝕄) := by
  obtain ⟨k, hk, h⟩ := exists_isoCurve_add hε hσ s
  have hd := isoCurve_mem_deSitter hε hσ s
  have h1 := congrArg dsHat (h 1)
  have h0 := congrArg dsHat (h 0)
  rw [mul_zero] at h0
  rw [dsHat_isoCurve hε hσ, dsHat_isoCurve hε hd] at h1 h0
  have h2 := congrArg₂ (· - ·) h1 h0
  simp only [← smul_sub, add_sub_add_left_eq_sub, ← sub_smul, zero_smul, sub_zero, smul_smul] at h2
  have hp := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hσ))
  have hp' := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd))
  refine ⟨(Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹⁻¹ *
    ((Real.sqrt (Causal.Flat.minkQ ((isoCurve ε σ s : HS 2) : 𝕄)))⁻¹ * k), by positivity, ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ hp.ne']
  simpa using h2

/-- **Two gauges that agree near one point of `dS²` are equal.** -/
theorem eq_of_eventually (hσ : σ ∈ HS.piece 2 .deSitter) (h : ∀ᶠ τ in 𝓝 σ, gz v τ = gz v' τ) :
    v = v' := by
  rw [← sub_eq_zero]
  set u := v - v' with hu
  have h1 : ∀ᶠ τ : HS 2 in 𝓝 σ, Causal.Flat.minkB (τ : 𝕄) u = 0 := by
    filter_upwards [h, HS.isOpen_deSitter.mem_nhds hσ] with τ hτ hd
    have h2 : gz u τ = 0 := by rw [gz, hu, Causal.Flat.minkB_sub_right]; exact sub_eq_zero.2 hτ
    rw [gz, dsHat, Causal.Flat.minkB_smul_left] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd))).ne'
  have hσ0 : (σ : 𝕄) ≠ 0 := raySphere_ne_zero σ
  have key : ∀ w : 𝕄, Causal.Flat.minkB w u = 0 := fun w => by
    have hc : ContinuousAt (fun s : ℝ => rayNormalize σ ((σ : 𝕄) + s • w)) 0 := by
      refine ContinuousAt.comp (g := rayNormalize σ) (f := fun s : ℝ => (σ : 𝕄) + s • w) ?_ (by fun_prop)
      exact continuousAt_rayNormalize σ (by simpa using hσ0)
    have h0 : rayNormalize σ ((σ : 𝕄) + (0 : ℝ) • w) = σ := by
      have := isoCurve_zero 1 σ
      rw [isoCurve, zero_smul] at this
      rw [zero_smul]; exact this
    have h2 := hc.eventually (h0.symm ▸ h1)
    have h3 : ∀ᶠ s : ℝ in 𝓝 0, (σ : 𝕄) + s • w ≠ 0 :=
      (show ContinuousAt (fun s : ℝ => (σ : 𝕄) + s • w) 0 by fun_prop).eventually_ne (by simpa using hσ0)
    obtain ⟨s, ⟨hs, hs'⟩, hs0⟩ := ((h2.and h3).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rw [coe_rayNormalize _ hs', Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left,
      Causal.Flat.minkB_smul_left, h1.self_of_nhds, zero_add] at hs
    rcases mul_eq_zero.1 hs with h4 | h4
    · exact absurd h4 (inv_pos.2 (norm_pos_iff.2 hs')).ne'
    · exact (mul_eq_zero.1 h4).resolve_left (ne_of_gt hs0)
  exact Causal.Flat.eq_zero_of_forall_minkB key

end Model

/-! ## 2. Functions that are locally a gauge -/

section Germs

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {f f' : M → ℝ}
  {x y : M} {e : OpenPartialHomeomorph M (HS 2)}

/-- `f` is read near `y`, a regular de Sitter point, as the gauge of a vector. -/
def GaugeAt (A : SingularHSStructure M) (f : M → ℝ) (y : M) : Prop :=
  ∃ e ∈ A.atlas, y ∈ e.source ∧ e y ∈ HS.piece 2 .deSitter ∧ ∃ v, f =ᶠ[𝓝 y] fun u => gz v (e u)

/-- The same, positive at `y` and decreasing to the future along the `ε`-leaf of `y`. -/
def Down (A : SingularHSStructure M) (ε : ℝ) (f : M → ℝ) (y : M) : Prop :=
  ∃ e ∈ A.atlas, y ∈ e.source ∧ e y ∈ HS.piece 2 .deSitter ∧ ∃ v, (f =ᶠ[𝓝 y] fun u => gz v (e u)) ∧
    0 < gz v (e y) ∧ Causal.Flat.minkB (isoDir ε ((e y : HS 2) : 𝕄)) v < 0

theorem Down.gaugeAt (h : Down A ε f y) : GaugeAt A f y := by
  obtain ⟨e, he, hy, hd, v, h, -⟩ := h
  exact ⟨e, he, hy, hd, v, h⟩

theorem GaugeAt.mem (h : GaugeAt A f y) : y ∈ A.regDeSitter := by
  obtain ⟨e, he, hy, hd, -⟩ := h
  exact ⟨e, he, hy, hd⟩

theorem GaugeAt.congr (h : GaugeAt A f y) (hf : f =ᶠ[𝓝 y] f') : GaugeAt A f' y := by
  obtain ⟨e, he, hy, hd, v, h⟩ := h
  exact ⟨e, he, hy, hd, v, hf.symm.trans h⟩

theorem Down.congr (h : Down A ε f y) (hf : f =ᶠ[𝓝 y] f') : Down A ε f' y := by
  obtain ⟨e, he, hy, hd, v, h, h'⟩ := h
  exact ⟨e, he, hy, hd, v, hf.symm.trans h, h'⟩

/-- The gauge of a vector read in one chart. -/
theorem gaugeAt_chart (he : e ∈ A.atlas) (hy : y ∈ e.source) (hd : e y ∈ HS.piece 2 .deSitter) (v : 𝕄) :
    GaugeAt A (fun u => gz v (e u)) y := ⟨e, he, hy, hd, v, .rfl⟩

/-- A gauge read in another chart. -/
theorem GaugeAt.chart (h : GaugeAt A f y) (he : e ∈ A.atlas) (hy : y ∈ e.source) :
    ∃ v, f =ᶠ[𝓝 y] fun u => gz v (e u) := by
  have hyd := h.mem
  obtain ⟨e', he', hy', hd, v, h⟩ := h
  obtain ⟨g, hg⟩ := A.exists_isoField_chart_change (ε := 1) (one_pow 2) he' he hy' hy hyd
  refine ⟨(g : 𝕄 ≃ₗ[ℝ] 𝕄) v, ?_⟩
  filter_upwards [h, hg, (e'.continuousAt hy').preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hd)]
    with u h1 h2 h3
  rw [h1, h2.1, gz_smul g h3]

theorem Down.chart (hε : ε ^ 2 = 1) (h : Down A ε f y) (he : e ∈ A.atlas) (hy : y ∈ e.source) :
    ∃ v, (f =ᶠ[𝓝 y] fun u => gz v (e u)) ∧ 0 < gz v (e y) ∧
      Causal.Flat.minkB (isoDir ε ((e y : HS 2) : 𝕄)) v < 0 := by
  have hyd := h.gaugeAt.mem
  obtain ⟨e', he', hy', hd, v, h, h0, hs⟩ := h
  obtain ⟨g, hg⟩ := A.exists_isoField_chart_change (ε := 1) (one_pow 2) he' he hy' hy hyd
  have hgy := hg.self_of_nhds.1
  refine ⟨(g : 𝕄 ≃ₗ[ℝ] 𝕄) v, ?_, ?_, ?_⟩
  · filter_upwards [h, hg, (e'.continuousAt hy').preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hd)]
      with u h1 h2 h3
    rw [h1, h2.1, gz_smul g h3]
  · rwa [hgy, gz_smul g hd]
  · obtain ⟨c, hc, h1⟩ := isoDir_lorentz hε (minkQ_pos_of_mem_deSitter hd) g
    obtain ⟨c', hc', h2⟩ := HS.exists_coe_smul g (e' y)
    rw [hgy, h2, isoDir_smul hc']
    have h3 := congrArg (fun w => Causal.Flat.minkB w ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v)) h1
    simp only [Causal.Flat.lorentz.minkB_apply g.2, Causal.Flat.minkB_smul_left] at h3
    rw [h3] at hs
    exact neg_of_mul_neg_right hs hc.le

/-- Two gauges in one chart that agree near one point of it are equal. -/
theorem eq_of_chart (hy : y ∈ e.source) (hd : e y ∈ HS.piece 2 .deSitter) {v v' : 𝕄}
    (h : (fun u => gz v (e u)) =ᶠ[𝓝 y] fun u => gz v' (e u)) : v = v' := by
  refine eq_of_eventually hd ?_
  rw [← e.map_nhds_eq hy]
  exact h

/-- **Uniqueness of the continuation**: two functions that are locally gauges at every point of a
connected set and agree near one of its points agree near all. -/
theorem gauge_congr {K : Set M} (hK : IsPreconnected K) (hf : ∀ y ∈ K, GaugeAt A f y)
    (hf' : ∀ y ∈ K, GaugeAt A f' y) (hx : x ∈ K) (h : f =ᶠ[𝓝 x] f') : ∀ y ∈ K, f =ᶠ[𝓝 y] f' := by
  have h1 : IsOpen {y | f =ᶠ[𝓝 y] f'} := isOpen_iff_mem_nhds.2 fun y hy => eventually_eventually_nhds.2 hy
  have h2 : IsOpen {y | ∀ᶠ y' in 𝓝 y, ¬ f =ᶠ[𝓝 y'] f'} :=
    isOpen_iff_mem_nhds.2 fun y hy => eventually_eventually_nhds.2 hy
  refine fun y hy => hK.subset_left_of_subset_union h1 h2 (Set.disjoint_left.2 fun y h h' =>
    h'.self_of_nhds h) (fun y hy => ?_) ⟨x, hx, h⟩ hy
  by_cases hyy : f =ᶠ[𝓝 y] f'
  · exact Or.inl hyy
  refine Or.inr ?_
  obtain ⟨e, he, hye, hyd, v, hv⟩ := hf y hy
  obtain ⟨v', hv'⟩ := (hf' y hy).chart he hye
  have hne : v ≠ v' := fun h => hyy (hv.trans (h ▸ hv'.symm))
  filter_upwards [eventually_eventually_nhds.2 hv, eventually_eventually_nhds.2 hv',
    e.open_source.mem_nhds hye, (e.continuousAt hye).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hyd)]
    with u h1 h2 h3 h4 h5
  exact hne (eq_of_chart h3 h4 ((EventuallyEq.symm h1).trans (h5.trans h2)))

end Germs

/-! ## 3. The gauge of a sink, continued to the leaves that end at it -/

section Extend

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {g G : M → ℝ}
  {x y z w : M} {e : OpenPartialHomeomorph M (HS 2)}

/-- The points of a leaf before the points near `x` are near those before `x`. -/
theorem eventually_flow_past (hε : ε ^ 2 = 1) (h : A.IsoFutLeafRel ε w x) {N : Set M} (hN : N ∈ 𝓝 w) :
    ∀ᶠ q in 𝓝 x, ∃ w' ∈ N, A.IsoFutLeafRel ε w' q := by
  filter_upwards [eventually_flow (A := antipodal A) (neg_sq_eq_one hε)
    ((isoFutLeafRel_antipodal_iff hε).2 h) hN] with q ⟨w', h1, h2⟩
  exact ⟨w', h1, (isoFutLeafRel_antipodal_iff hε).1 h2⟩

/-- The leaf arcs of parameters `[0, L]` from the points near `x` stay in the chart. -/
theorem eventually_tube (hε : ε ^ 2 = 1) (hx : x ∈ e.source) (hd : e x ∈ HS.piece 2 .deSitter) {L : ℝ}
    (hT : ∀ s ∈ Icc 0 L, isoCurve ε (e x) s ∈ e.target) :
    ∀ᶠ u in 𝓝 x, ∀ s ∈ Icc 0 L, isoCurve ε (e u) s ∈ e.target := by
  have : ∀ᶠ u in 𝓝 x, ∀ s ∈ Icc 0 L, isoCurve ε (e u) s ∈ e.target := by
    obtain ⟨d, hdc, hdy, hd⟩ := exists_reading hx hd
    have : ∀ᶠ u in 𝓝 x, ∀ s ∈ Icc 0 L, isoCurve ε (d u : HS 2) s ∈ e.target := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have h1 : ContinuousAt (fun u : M × ℝ => isoCurve ε (d u.1 : HS 2) u.2) (x, s) :=
        ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve ε (v.1 : HS 2) v.2)
          (f := fun u : M × ℝ => (d u.1, u.2)) (continuous_isoCurve_uncurry hε).continuousAt
          ((ContinuousAt.comp (f := Prod.fst) (x := (x, s)) hdc continuousAt_fst).prodMk continuousAt_snd)
      exact h1.preimage_mem_nhds (e.open_target.mem_nhds (by
        show isoCurve ε (d x : HS 2) s ∈ _; rw [hdy]; exact hT s hs))
    filter_upwards [this, hd] with u h1 h2
    rwa [h2.2] at h1
  exact this

/-- The arc of a chart, as a connected set. -/
theorem isPreconnected_arc (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {L : ℝ}
    (hT : ∀ s ∈ Icc 0 L, isoCurve ε σ s ∈ e.target) :
    IsPreconnected ((fun s => e.symm (isoCurve ε σ s)) '' Icc 0 L) :=
  isPreconnected_Icc.image _ (e.continuousOn_symm.comp (continuous_isoCurve hε hσ).continuousOn hT)

/-- **One vector along an arc**: if `G` is locally a gauge along the arc of `e` from `x` and is the gauge of `v`
near its end, it is the gauge of `v` near `x`. -/
theorem gauge_arc (hε : ε ^ 2 = 1) (he : e ∈ A.atlas) (hd : e x ∈ HS.piece 2 .deSitter)
    {L : ℝ} (hT : ∀ s ∈ Icc 0 L, isoCurve ε (e x) s ∈ e.target)
    (hG : ∀ s ∈ Icc 0 L, GaugeAt A G (e.symm (isoCurve ε (e x) s))) {v : 𝕄} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 L)
    (h : G =ᶠ[𝓝 (e.symm (isoCurve ε (e x) s₀))] fun u => gz v (e u)) :
    ∀ s ∈ Icc 0 L, G =ᶠ[𝓝 (e.symm (isoCurve ε (e x) s))] fun u => gz v (e u) := by
  have h1 := gauge_congr (A := A) (isPreconnected_arc hε hd hT) (f := G) (f' := fun u => gz v (e u))
    (by rintro _ ⟨s, hs, rfl⟩; exact hG s hs)
    (by
      rintro _ ⟨s, hs, rfl⟩
      exact gaugeAt_chart he (e.map_target (hT s hs))
        (by simp only [e.right_inv (hT s hs)]; exact isoCurve_mem_deSitter hε hd s) v)
    (mem_image_of_mem _ hs₀) h
  exact fun s hs => h1 _ (mem_image_of_mem _ hs)

/-- « Positive and decreasing » goes back along an arc. -/
theorem Down.back (hε : ε ^ 2 = 1) (h : A.IsoFutArc ε x w)
    (hG : ∀ y, A.IsoFutLeafRel ε x y → GaugeAt A G y) (hw : Down A ε G w) : Down A ε G x := by
  obtain ⟨e, he, hx, hd, L, hL, hseg, rfl⟩ := read_from_start hε h
  have hT : ∀ s ∈ Icc 0 L, isoCurve ε (e x) s ∈ e.target := fun s hs => by
    rcases hL.eq_or_lt with h0 | h0
    · have h1 : s = 0 := le_antisymm (hs.2.trans h0.symm.le) hs.1
      have := hseg 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, ← h1] at this
    · have := hseg (s / L) ⟨div_nonneg hs.1 hL, (div_le_one h0).2 hs.2⟩
      rwa [div_mul_cancel₀ _ h0.ne'] at this
  have h0 : e.symm (isoCurve ε (e x) 0) = x := by rw [isoCurve_zero, e.left_inv hx]
  have hstd : A.IsoStdArc ε e (e x) L := ⟨he, hd, hL, hT⟩
  have hLI : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  obtain ⟨v, h1, h2, h3⟩ := hw.chart hε he (e.map_target (hT L hLI))
  have h4 := gauge_arc hε he hd hT (fun s hs => hG _ (Relation.TransGen.single (by
    have := hstd.isoFutArc hε ⟨le_rfl, hL⟩ hs hs.1
    rwa [h0] at this))) hLI h1 0 ⟨le_rfl, hL⟩
  rw [h0] at h4
  rw [e.right_inv (hT L hLI)] at h2 h3
  obtain ⟨k, hk, h5⟩ := exists_isoDir_isoCurve hε hd L
  have h6 : Causal.Flat.minkB (isoDir ε ((e x : HS 2) : 𝕄)) v < 0 := by
    rw [h5, Causal.Flat.minkB_smul_left]; exact mul_neg_of_pos_of_neg hk h3
  refine ⟨e, he, hx, hd, v, h4, ?_, h6⟩
  have hq := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd))
  rw [gz_isoCurve hε hd] at h2
  have h7 := (mul_pos_iff_of_pos_left hq).1 h2
  have h8 := gz_isoCurve (v := v) hε hd 0
  rw [isoCurve_zero] at h8
  rw [h8, mul_pos_iff_of_pos_left hq]
  nlinarith

/-- **A continuation of `g`**: `f` on the open set `N`, stable under the future `ε`-leaves, whose half-leaves
end at `z`; `f` is locally a gauge, and is `g` near the late points of each half-leaf. -/
structure Cont (A : SingularHSStructure M) (ε : ℝ) (z : M) (g : M → ℝ) (N : Set M) (f : M → ℝ) : Prop where
  isOpen : IsOpen N
  ends : ∀ u ∈ N, FutureEnd A ε u z
  stable : ∀ u ∈ N, ∀ w, A.IsoFutLeafRel ε u w → w ∈ N
  gauge : ∀ u ∈ N, GaugeAt A f u
  late : ∀ u ∈ N, ∃ w, A.IsoFutLeafRel ε u w ∧ ∀ x, A.IsoFutLeafRel ε w x → f =ᶠ[𝓝 x] g

/-- A half-leaf that converges is connected. -/
theorem isPreconnected_half (h : FutureEnd A ε x z) : IsPreconnected {w | A.IsoFutLeafRel ε x w} := by
  obtain ⟨c, hc, -, -, him, -⟩ := h
  rw [← him]; exact isPreconnected_Ici.image _ hc

/-- Two points of a half-leaf have a common later point. -/
theorem exists_later [T2Space M] (hε : ε ^ 2 = 1) (h : A.IsoFutLeafRel ε x y) (h' : A.IsoFutLeafRel ε x w) :
    ∃ u, A.IsoFutLeafRel ε y u ∧ A.IsoFutLeafRel ε w u := by
  have hd := fun {a b} (h : A.IsoFutLeafRel ε a b) => SingularHSStructure.isoLeafRel_regDeSitter hε h.isoLeafRel
  rcases SingularHSStructure.isoFutLeafRel_total hε (y := y) (z := w) h.isoLeafRel h'.isoLeafRel with h1 | h1
  · exact ⟨w, h1, SingularHSStructure.isoFutLeafRel_refl (hd h').2⟩
  · exact ⟨y, SingularHSStructure.isoFutLeafRel_refl (hd h).2, h1⟩

theorem Cont.unique [T2Space M] (hε : ε ^ 2 = 1) {N N' : Set M} {f f' : M → ℝ} (h : Cont A ε z g N f)
    (h' : Cont A ε z g N' f') (hy : y ∈ N) (hy' : y ∈ N') : f =ᶠ[𝓝 y] f' := by
  obtain ⟨w, h1, h2⟩ := h.late y hy
  obtain ⟨w', h1', h2'⟩ := h'.late y hy'
  obtain ⟨u, h3, h3'⟩ := exists_later hε h1 h1'
  exact gauge_congr (isPreconnected_half (h.ends y hy)) (fun x hx => h.gauge x (h.stable y hy x hx))
    (fun x hx => h'.gauge x (h'.stable y hy' x hx))
    (show u ∈ {w | A.IsoFutLeafRel ε y w} from SingularHSStructure.isoFutLeafRel_trans h1 h3)
    ((h2 u h3).trans (h2' u h3').symm) y
    (SingularHSStructure.isoFutLeafRel_refl (mem_of_futureEnd hε (h.ends y hy)))

theorem Cont.congr {N : Set M} {f f' : M → ℝ} (h : Cont A ε z g N f) (hf : ∀ u ∈ N, f =ᶠ[𝓝 u] f') :
    Cont A ε z g N f' := by
  refine ⟨h.isOpen, h.ends, h.stable, fun u hu => (h.gauge u hu).congr (hf u hu), fun u hu => ?_⟩
  obtain ⟨w, h1, h2⟩ := h.late u hu
  exact ⟨w, h1, fun x hx => (hf x (h.stable u hu x (SingularHSStructure.isoFutLeafRel_trans h1 hx))).symm.trans
    (h2 x hx)⟩

/-- **The largest continuation.** -/
theorem exists_max_cont [T2Space M] (hε : ε ^ 2 = 1) (g : M → ℝ) (z : M) :
    ∃ N f, Cont A ε z g N f ∧ ∀ N' f', Cont A ε z g N' f' → N' ⊆ N := by
  classical
  set P : M → Prop := fun y => ∃ (N : Set M) (f : M → ℝ), Cont A ε z g N f ∧ y ∈ N with hP
  set G : M → ℝ := fun y => if h : P y then h.choose_spec.choose y else 0 with hG
  have key : ∀ N f, Cont A ε z g N f → ∀ u ∈ N, f =ᶠ[𝓝 u] G := fun N f h u hu => by
    filter_upwards [h.isOpen.mem_nhds hu] with y hy
    have hy' : P y := ⟨N, f, h, hy⟩
    simp only [hG, dif_pos hy']
    obtain ⟨h1, h2⟩ := hy'.choose_spec.choose_spec
    exact (h.unique hε h1 hy h2).self_of_nhds
  refine ⟨{y | P y}, G, ⟨?_, ?_, ?_, ?_, ?_⟩, fun N' f' h y hy => ⟨N', f', h, hy⟩⟩
  · exact isOpen_iff_mem_nhds.2 fun y ⟨N, f, h, hy⟩ =>
      mem_of_superset (h.isOpen.mem_nhds hy) fun u hu => ⟨N, f, h, hu⟩
  · rintro u ⟨N, f, h, hu⟩; exact h.ends u hu
  · rintro u ⟨N, f, h, hu⟩ w hw; exact ⟨N, f, h, h.stable u hu w hw⟩
  · rintro u ⟨N, f, h, hu⟩; exact (h.congr (key N f h)).gauge u hu
  · rintro u ⟨N, f, h, hu⟩; exact (h.congr (key N f h)).late u hu

/-- **One step to the past**: a continuation on `N` extends to the origin of an arc that ends in `N`. -/
theorem Cont.extend [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∉ A.regDeSitter) {N : Set M}
    (h : Cont A ε z g N G) (hxw : A.IsoFutArc ε x w) (hw : w ∈ N) : ∃ N' f', Cont A ε z g N' f' ∧ x ∈ N' := by
  classical
  obtain ⟨e, he, hx, hd, L, hL, hseg, rfl⟩ := read_from_start hε hxw
  have hT : ∀ s ∈ Icc 0 L, isoCurve ε (e x) s ∈ e.target := fun s hs => by
    rcases hL.eq_or_lt with h0 | h0
    · have h1 : s = 0 := le_antisymm (hs.2.trans h0.symm.le) hs.1
      have := hseg 0 ⟨le_rfl, zero_le_one⟩
      rwa [zero_mul, ← h1] at this
    · have := hseg (s / L) ⟨div_nonneg hs.1 hL, (div_le_one h0).2 hs.2⟩
      rwa [div_mul_cancel₀ _ h0.ne'] at this
  obtain ⟨v, hv⟩ := (h.gauge _ hw).chart he (e.map_target (hT L ⟨hL, le_rfl⟩))
  -- the points followed in `e` to `N`, where `G` is the gauge of `v`
  set E : Set M := {u | u ∈ e.source ∧ e u ∈ HS.piece 2 .deSitter ∧ ∃ l, 0 ≤ l ∧
    (∀ s ∈ Icc 0 l, isoCurve ε (e u) s ∈ e.target) ∧ e.symm (isoCurve ε (e u) l) ∈ N ∧
      G =ᶠ[𝓝 (e.symm (isoCurve ε (e u) l))] fun u => gz v (e u)} with hEdef
  have hstd : ∀ {u l}, u ∈ e.source → e u ∈ HS.piece 2 .deSitter → 0 ≤ l →
      (∀ s ∈ Icc 0 l, isoCurve ε (e u) s ∈ e.target) → ∀ s ∈ Icc 0 l,
        A.IsoFutArc ε u (e.symm (isoCurve ε (e u) s)) := fun {u l} hu hud hl hT s hs => by
    have := (show A.IsoStdArc ε e (e u) l from ⟨he, hud, hl, hT⟩).isoFutArc hε ⟨le_rfl, hl⟩ hs hs.1
    rwa [isoCurve_zero, e.left_inv hu] at this
  have hEo : IsOpen E := isOpen_iff_mem_nhds.2 fun u ⟨hu, hud, l, hl, hT, hN, hG⟩ => by
    obtain ⟨hc, -⟩ := flow_near hε he hu hud (p := fun _ => l) continuousAt_const fun t ht =>
      hT _ ⟨mul_nonneg ht.1 hl, by nlinarith [ht.2]⟩
    filter_upwards [e.open_source.mem_nhds hu,
      (e.continuousAt hu).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hud), eventually_tube hε hu hud hT,
      hc.preimage_mem_nhds (h.isOpen.mem_nhds hN), hc.eventually (eventually_eventually_nhds.2 hG)]
      with u' h1 h2 h3 h4 h5
    exact ⟨h1, h2, l, hl, h3, h4, h5⟩
  have hxE : x ∈ E := ⟨hx, hd, L, hL, hT, hw, hv⟩
  -- on both sets the two functions agree
  have hagree : ∀ u ∈ E, u ∈ N → G u = gz v (e u) := fun u ⟨hu, hud, l, hl, hT, hN, hG⟩ huN => by
    have := gauge_arc hε he hud hT (fun s hs => h.gauge _ (h.stable u huN _
      (Relation.TransGen.single (hstd hu hud hl hT s hs)))) ⟨hl, le_rfl⟩ hG 0 ⟨le_rfl, hl⟩
    rw [isoCurve_zero, e.left_inv hu] at this
    exact this.self_of_nhds
  set f : M → ℝ := fun u => if u ∈ N then G u else gz v (e u) with hf
  have hfN : ∀ u ∈ N, G =ᶠ[𝓝 u] f := fun u hu => by
    filter_upwards [h.isOpen.mem_nhds hu] with u' hu'
    simp only [hf, if_pos hu']
  have hfE : ∀ u ∈ E, f =ᶠ[𝓝 u] fun u => gz v (e u) := fun u hu => by
    filter_upwards [hEo.mem_nhds hu] with u' hu'
    by_cases h1 : u' ∈ N
    · simp only [hf, if_pos h1]; exact hagree u' hu' h1
    · simp only [hf, if_neg h1]
  have hEend : ∀ u ∈ E, ∃ w ∈ N, A.IsoFutLeafRel ε u w := fun u ⟨hu, hud, l, hl, hT, hN, _⟩ =>
    ⟨_, hN, Relation.TransGen.single (hstd hu hud hl hT l ⟨hl, le_rfl⟩)⟩
  refine ⟨N ∪ E, f, ⟨h.isOpen.union hEo, ?_, ?_, ?_, ?_⟩, Or.inr hxE⟩
  · rintro u (hu | hu)
    · exact h.ends u hu
    · obtain ⟨w, hw, huw⟩ := hEend u hu
      exact LeafSink.futureEnd_of_rel hε hz huw (h.ends w hw)
  · rintro u (hu | hu) r hr
    · exact Or.inl (h.stable u hu r hr)
    · obtain ⟨hu, hud, l, hl, hT, hN, hG⟩ := hu
      have h0 : e.symm (isoCurve ε (e u) 0) = u := by rw [isoCurve_zero, e.left_inv hu]
      rcases mem_arc_or hε hz (show A.IsoStdArc ε e (e u) l from ⟨he, hud, hl, hT⟩) (h.ends _ hN)
        (h0.symm ▸ hr) with ⟨s, hs, rfl⟩ | h1
      · refine Or.inr ?_
        obtain ⟨k, hk, hka⟩ := exists_isoCurve_add hε hud s
        have hr := e.right_inv (hT s hs)
        have hka' : ∀ t, isoCurve ε (isoCurve ε (e u) s) t = isoCurve ε (e u) (s + t / k) := fun t => by
          rw [hka, mul_div_cancel₀ _ hk.ne']
        have hl' : s + k * (l - s) / k = l := by field_simp; ring
        refine ⟨e.map_target (hT s hs), by rw [hr]; exact isoCurve_mem_deSitter hε hud s, k * (l - s),
          mul_nonneg hk.le (sub_nonneg.2 hs.2), fun t ht => ?_, ?_, ?_⟩
        · rw [hr, hka']
          have h2 : t / k ≤ l - s := (div_le_iff₀ hk).2 (by linarith [ht.2])
          exact hT _ ⟨add_nonneg hs.1 (div_nonneg ht.1 hk.le), by linarith⟩
        · rw [hr, hka', hl']; exact hN
        · rw [hr, hka', hl']; exact hG
      · exact Or.inl (h.stable _ hN r h1)
  · rintro u (hu | hu)
    · exact (h.gauge u hu).congr (hfN u hu)
    · exact (gaugeAt_chart he hu.1 hu.2.1 v).congr (hfE u hu).symm
  · have key : ∀ u ∈ N, ∃ w, A.IsoFutLeafRel ε u w ∧ ∀ x, A.IsoFutLeafRel ε w x → f =ᶠ[𝓝 x] g := fun u hu => by
      obtain ⟨w, h1, h2⟩ := h.late u hu
      exact ⟨w, h1, fun x hx => (hfN x (h.stable u hu x
        (SingularHSStructure.isoFutLeafRel_trans h1 hx))).symm.trans (h2 x hx)⟩
    rintro u (hu | hu)
    · exact key u hu
    · obtain ⟨w, hw, huw⟩ := hEend u hu
      obtain ⟨w', h1, h2⟩ := key w hw
      exact ⟨w', SingularHSStructure.isoFutLeafRel_trans huw h1, h2⟩

/-- **The gauge of a sink extends to all the leaves that end at it.** `z` attracts the future `ε`-half-leaves of
the regular de Sitter points near it, and `g` is near `z`, `z` excepted, locally a gauge, positive and decreasing
to the future. Then there is `G` with these properties at every point whose future half-leaf ends at `z`. -/
theorem exists_gauge [T2Space M] (hε : ε ^ 2 = 1)
    (hs : ∀ V ∈ 𝓝 z, ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V)
    (hz : z ∉ A.regDeSitter) (hg : ∀ᶠ u in 𝓝 z, u ∈ A.regDeSitter → Down A ε g u) :
    ∃ G : M → ℝ, ∀ p, FutureEnd A ε p z → Down A ε G p := by
  obtain ⟨N, G, h, hmax⟩ := exists_max_cont (A := A) hε g z
  -- the half-leaves near `z`
  set O : Set M := {q | q ∈ A.regDeSitter ∧ FutureEnd A ε q z ∧ ∀ w, A.IsoFutLeafRel ε q w → Down A ε g w}
    with hO
  have hrd : ∀ {a b}, A.IsoFutLeafRel ε a b → b ∈ A.regDeSitter := fun h =>
    (SingularHSStructure.isoLeafRel_regDeSitter hε h.isoLeafRel).2
  have hOz : ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → q ∈ interior O := by
    filter_upwards [eventually_eventually_nhds.2 (hs _ hg)] with q hq hqd
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hq, A.isOpen_regDeSitter.mem_nhds hqd] with u hu hud
    exact ⟨hud, (hu hud).1, fun w hw => (hu hud).2 hw (hrd hw)⟩
  have hON : interior O ⊆ N := by
    have : Cont A ε z g (interior O) g := by
      refine ⟨isOpen_interior, fun u hu => (interior_subset hu).2.1, fun u hu w hw => ?_,
        fun u hu => ((interior_subset hu).2.2 u
          (SingularHSStructure.isoFutLeafRel_refl (interior_subset hu).1)).gaugeAt,
        fun u hu => ⟨u, SingularHSStructure.isoFutLeafRel_refl (interior_subset hu).1, fun x _ => .rfl⟩⟩
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [eventually_flow_past hε hw (mem_interior_iff_mem_nhds.1 hu)] with q ⟨u', h1, h2⟩
      exact ⟨hrd h2, futureEnd_of_later h1.2.1 h2,
        fun w h3 => h1.2.2 w (SingularHSStructure.isoFutLeafRel_trans h2 h3)⟩
    exact hmax _ _ this
  refine ⟨G, fun p hp => ?_⟩
  obtain ⟨w, hw, hwO⟩ := ConvergesTo.eventually hp SingularHSStructure.isoFutLeafRel_trans hOz
  replace hw : A.IsoFutLeafRel ε p w := hw
  have hwO' := hwO w (SingularHSStructure.isoFutLeafRel_refl (hrd hw)) (hrd hw)
  -- all the points before `w` are in `N`
  have hback : ∀ q, A.IsoFutLeafRel ε q w → q ∈ N := fun q hq => by
    induction hq using Relation.TransGen.head_induction_on with
    | single h1 =>
      obtain ⟨N', f', h2, h3⟩ := h.extend hε hz h1 (hON hwO')
      exact hmax _ _ h2 h3
    | head h1 _ ih =>
      obtain ⟨N', f', h2, h3⟩ := h.extend hε hz h1 ih
      exact hmax _ _ h2 h3
  -- a late point, where `G` is `g`
  obtain ⟨w', h1, h2⟩ := h.late w (hON hwO')
  have hpw : A.IsoFutLeafRel ε p w' := SingularHSStructure.isoFutLeafRel_trans hw h1
  have hD : Down A ε G w' := ((interior_subset hwO').2.2 w' h1).congr
    (h2 w' (SingularHSStructure.isoFutLeafRel_refl (hrd h1))).symm
  have hpN := hback p hw
  have key : ∀ q, A.IsoFutLeafRel ε q w' → q ∈ N → Down A ε G q := fun q hq => by
    induction hq using Relation.TransGen.head_induction_on with
    | single h3 => exact fun hq => Down.back hε h3 (fun y hy => h.gauge y (h.stable _ hq y hy)) hD
    | head h3 _ ih =>
      exact fun hq => Down.back hε h3 (fun y hy => h.gauge y (h.stable _ hq y hy))
        (ih (h.stable _ hq _ (Relation.TransGen.single h3)))
  exact key p hpw hpN

end Extend

/-! ## 4. The gauge of `p` at an apex of degree `0` -/

section Apex

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {ε : ℝ}

/-- The type of the isolated ends of sign `b`: BTZ-like, `.btzFuture` for `b = true` and `.btzPast` for
`b = false`, or extreme BTZ-like, `.extremeBTZ b`. -/
def IsolatedType (C : GammaLinkCircle L) (b : Bool) : Prop :=
  C.HasType (cond b .btzFuture .btzPast) ∨ C.HasType (.extremeBTZ b)

/-- The sign with which the gauge of `p` moves along the leaves: `−1` (decreasing) near an end of sign `+`. -/
def sgn (b : Bool) : ℝ := cond b (-1) 1

theorem slope_smul (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (g : Causal.Flat.lorentz 2)
    (v : 𝕄) : ∃ c : ℝ, 0 < c ∧ Causal.Flat.minkB (isoDir ε (σ : 𝕄)) v =
      c * Causal.Flat.minkB (isoDir ε ((g • σ : HS 2) : 𝕄)) ((g : 𝕄 ≃ₗ[ℝ] 𝕄) v) := by
  obtain ⟨c, hc, h1⟩ := isoDir_lorentz hε (minkQ_pos_of_mem_deSitter hσ) g
  obtain ⟨c', hc', h2⟩ := HS.exists_coe_smul g σ
  refine ⟨c, hc, ?_⟩
  rw [h2, isoDir_smul hc', ← Causal.Flat.lorentz.minkB_apply g.2, h1, Causal.Flat.minkB_smul_left]

/-- **The gauge of `p` near `p̄`**, read in the charts of the suspension: positive, and monotone along the leaves, with
the sign `sgn b`. -/
theorem apex_sign (Δ : C.DevData) {b : Bool} (hC : IsolatedType C b) :
    ∃ t₀ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → ∀ e ∈ Δ.suspStructure.atlas, x ∈ e.source →
      e x ∈ HS.piece 2 .deSitter ∧ 0 < gz (C.pt : 𝕄) (e x) ∧ ∀ ε : ℝ, ε ^ 2 = 1 →
        0 < sgn b * Causal.Flat.minkB (isoDir ε ((e x : HS 2) : 𝕄)) (C.pt : 𝕄) := by
  rcases hC with hC | hC
  · have hp : C.pt ∈ HS.piece 2 .deSitter := (GammaLinkCircle.btz_data (by
      cases b
      · exact Or.inl hC
      · exact Or.inr hC)).1
    obtain ⟨t₀, hb⟩ : ∃ t₀, Δ.IsGaugeBand (sgn b) t₀ := by
      cases b
      · exact Δ.exists_isGaugeBand_btzPast hC
      · exact Δ.exists_isGaugeBand_btzFuture hC
    refine ⟨t₀, hb.pos, fun x h0 h1 e he hx => ?_⟩
    have hd := (Δ.suspStructure.mem_regDeSitter_iff.1 (hb.regDeSitter x h0 h1)).2 e he hx
    have hq := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hp))
    refine ⟨hd, ?_, fun ε hε => ?_⟩
    · have h2 := hb.one_lt x h0 h1
      rw [Δ.btzGauge_eq_of_mem he hx, dsGauge, dsHat, dsHat, Causal.Flat.minkB_smul_right] at h2
      exact (mul_pos_iff_of_pos_left hq).1 (one_pos.trans h2)
    · have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hd)
      have h3 := Causal.Flat.minkB_neg_of_future hn.1 hn.2.2.1 (hb.read x h0 h1 e he hx)
      rw [Causal.Flat.minkB_smul_right, Causal.Flat.minkB_sub_right, minkB_isoDir_dsHat hε hd, dsHat,
        Causal.Flat.minkB_smul_right] at h3
      refine (mul_pos_iff_of_pos_left hq).1 ?_
      linarith
  · have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
    obtain ⟨h1, ⟨t₀, ht₀, h2⟩, -⟩ := LeafSinkExtreme.photonGauge_apex Δ hC
    refine ⟨t₀, ht₀, fun x hx0 hx1 e he hx => ?_⟩
    have hd := (Δ.suspStructure.mem_regDeSitter_iff.1 (h2 x hx0 hx1)).2 e he hx
    have h3 := h1 x (h2 x hx0 hx1)
    rw [LeafSinkExtreme.photonGauge_eq_of_mem Δ he hx] at h3
    refine ⟨hd, h3, fun ε hε => ?_⟩
    have h4 := LeafSinkExtreme.lightSlope_neg hε hp (LeafSinkExtreme.isFutureCausal_side hC)
      (LeafSinkExtreme.side_ne_zero b) hd h3.ne'
    have hq := inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd))
    rw [LeafSinkExtreme.lightSlope] at h4
    refine (mul_pos_iff_of_pos_left hq).1 ?_
    cases b <;> simp only [LeafSinkExtreme.side, sgn, cond_true, cond_false, if_true, Bool.false_eq_true,
      if_false] at h4 ⊢ <;> linarith

/-- The same at `[cos t p + sin t w(s)]`. -/
theorem arc_sign (Δ : C.DevData) {b : Bool} (hC : IsolatedType C b) :
    ∃ t₀ > 0, t₀ ≤ Real.pi ∧ ∀ s t, 0 < t → t < t₀ → arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter ∧
      0 < gz (C.pt : 𝕄) (arcPt C.pt (Δ.vlift s) t) ∧ ∀ ε : ℝ, ε ^ 2 = 1 →
        0 < sgn b * Causal.Flat.minkB (isoDir ε ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄)) (C.pt : 𝕄) := by
  obtain ⟨t₀, h0, h⟩ := apex_sign Δ hC
  refine ⟨min t₀ Real.pi, lt_min h0 Real.pi_pos, min_le_right _ _, fun s t ht ht' => ?_⟩
  have htπ := ht'.trans_le (min_le_right _ _)
  have ec := coe_proj ht htπ
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s (t := projIcc 0 Real.pi Real.pi_pos.le t)
    (by rw [ec]; exact ht) (by rw [ec]; exact htπ))
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he (by rw [ec]; exact ht) (by rw [ec]; exact htπ) hx
  rw [ec] at hg
  obtain ⟨h1, h2, h3⟩ := h (conePt Δ s t) (by rw [ht_conePt Δ s ht htπ]; exact ht)
    (by rw [ht_conePt Δ s ht htπ]; exact ht'.trans_le (min_le_left _ _)) e he hx
  have hp : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := g.2
  change e (conePt Δ s t) = _ at hg
  rw [hg] at h1 h2 h3
  have hd := (HS.smul_mem_piece_iff _).1 h1
  refine ⟨hd, ?_, fun ε hε => ?_⟩
  · rwa [← hp, gz_smul _ hd] at h2
  · obtain ⟨c, hc, h4⟩ := slope_smul hε hd (g : Causal.Flat.lorentz 2) (C.pt : 𝕄)
    rw [h4, hp, mul_left_comm]
    exact mul_pos hc (h3 ε hε)

/-- **The gauge of `p` near an isolated end of sign `+`** is locally a gauge, positive and decreasing. -/
theorem down_near {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {z : M} (hz : A.IsApexLink z C)
    (hC : IsolatedType C true) (hε : ε ^ 2 = 1) :
    ∃ g : M → ℝ, ∀ᶠ u in 𝓝 z, u ∈ A.regDeSitter → Down A ε g u := by
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := hz
  obtain ⟨t₀, ht₀, h⟩ := apex_sign Δ hC
  refine ⟨fun u => LeafSinkExtreme.photonGauge Δ (φ u), ?_⟩
  have hht : ∀ᶠ u in 𝓝 z, BiSusp.ht (φ u) < t₀ :=
    (BiSusp.continuous_ht.continuousAt.comp (φ.continuousAt hx)).eventually_lt continuousAt_const
      (by show BiSusp.ht (φ z) < t₀; rw [h0]; exact ht₀)
  filter_upwards [φ.open_source.mem_nhds hx, hht] with u hu hut hud
  have hus := (A.mem_regDeSitter_iff.1 hud).1
  obtain ⟨e, he, hue, hed⟩ := hud
  have hφu : φ u ∉ Δ.suspStructure.sing := fun h' => hus ((hφ.1 u hu).1 h')
  obtain ⟨e', he', hue'⟩ := Δ.suspStructure.exists_chart hφu
  obtain ⟨g, hg⟩ := hφ.2 u hu hus e he hue e' he' hue'
  obtain ⟨-, h2, h3⟩ := h (φ u) (BiSusp.notMem_poles_iff.1 hφu).1 hut e' he' hue'
  have hgu := hg.self_of_nhds
  set v : 𝕄 := (g : 𝕄 ≃ₗ[ℝ] 𝕄).symm (C.pt : 𝕄) with hv
  have hgv : (g : 𝕄 ≃ₗ[ℝ] 𝕄) v = (C.pt : 𝕄) := LinearEquiv.apply_symm_apply _ _
  refine ⟨e, he, hue, hed, v, ?_, ?_, ?_⟩
  · filter_upwards [hg, (φ.continuousAt hu).eventually (e'.open_source.mem_nhds hue'),
      (e.continuousAt hue).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hed)] with y h4 h5 h6
    show LeafSinkExtreme.photonGauge Δ (φ y) = _
    rw [LeafSinkExtreme.photonGauge_eq_of_mem Δ he' h5, h4, ← gz_smul g h6, hgv]
    rfl
  · rwa [← gz_smul g hed, hgv, ← hgu]
  · obtain ⟨c, hc, h4⟩ := slope_smul hε hed g v
    have h5 := h3 ε hε
    rw [hgu, sgn, cond_true] at h5
    rw [h4, hgv]
    exact mul_neg_of_pos_of_neg hc (by linarith)

/-- **`(s, t) ↦ [cos t p + sin t w(s)]` is open**, `0 < t < π`. -/
theorem arcPt_open (Δ : C.DevData) {q : ℝ × ℝ} (h0 : 0 < q.2) (hπ : q.2 < Real.pi) {P : HS 2 → Prop}
    (h : ∀ᶠ q' in 𝓝 q, P (arcPt C.pt (Δ.vlift q'.1) q'.2)) : ∀ᶠ σ in 𝓝 (arcPt C.pt (Δ.vlift q.1) q.2), P σ := by
  have ec := coe_proj h0 hπ
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing q.1
    (t := projIcc 0 Real.pi Real.pi_pos.le q.2) (by rw [ec]; exact h0) (by rw [ec]; exact hπ))
  obtain ⟨g, hg⟩ := Δ.eventually_chart_lift' he (X := ℝ × ℝ) (ŝ := Prod.fst) continuous_fst
    (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.2) (x₀ := q) (by rw [ec]; exact h0) (by rw [ec]; exact hπ) hx
  have hgq := hg.self_of_nhds
  have hI : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, 0 < q'.2 ∧ q'.2 < Real.pi :=
    (continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨h0, hπ⟩))
  obtain ⟨O, hO, hOo, hqO⟩ := mem_nhds_iff.1 (hg.and (h.and hI))
  obtain ⟨I, J, hI', hqI, hJ, hqJ, hIJ⟩ := mem_nhds_prod_iff'.1 (show O ∈ 𝓝 (q.1, q.2) from hOo.mem_nhds hqO)
  -- the image in the suspension
  have hopen : IsOpen ((BiSusp.mk' : L × Icc (0 : ℝ) Real.pi → BiSusp L) ''
      ((Δ.E '' I) ×ˢ ((↑) ⁻¹' (J ∩ Ioo 0 Real.pi)))) :=
    BiSusp.isOpen_image_mk' ((Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap I hI').prod
      ((hJ.inter isOpen_Ioo).preimage continuous_subtype_val)) fun p hp => ⟨trivial, hp.2.2⟩
  have hmem : ∀ᶠ y in 𝓝 (conePt Δ q.1 q.2), P ((g : Causal.Flat.lorentz 2)⁻¹ • e y) := by
    refine mem_of_superset (hopen.mem_nhds ⟨(Δ.E q.1, projIcc 0 Real.pi Real.pi_pos.le q.2),
      ⟨⟨q.1, hqI, rfl⟩, ?_⟩, rfl⟩) ?_
    · show ((projIcc 0 Real.pi Real.pi_pos.le q.2 : Icc (0 : ℝ) Real.pi) : ℝ) ∈ J ∩ Ioo 0 Real.pi
      rw [ec]; exact ⟨hqJ, h0, hπ⟩
    · rintro _ ⟨⟨_, t⟩, ⟨⟨s, hs, rfl⟩, ht⟩, rfl⟩
      obtain ⟨h1, h2, -⟩ := hO (hIJ (show (s, (t : ℝ)) ∈ I ×ˢ J from ⟨hs, ht.1⟩))
      simp only [projIcc_val] at h1
      show P ((g : Causal.Flat.lorentz 2)⁻¹ • e (BiSusp.mk (Δ.E s) t))
      rw [h1, inv_smul_smul]
      exact h2
  have h3 : ∀ᶠ τ in 𝓝 (e (conePt Δ q.1 q.2)), P ((g : Causal.Flat.lorentz 2)⁻¹ • τ) := by
    rw [← e.map_nhds_eq (show conePt Δ q.1 q.2 ∈ e.source from hx)]; exact hmem
  have hgq' : e (conePt Δ q.1 q.2) = (g : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift q.1) q.2 := by
    rw [ec] at hgq; exact hgq
  rw [hgq'] at h3
  have h4 := (continuous_const_smul (g : Causal.Flat.lorentz 2)).continuousAt.eventually h3
  simpa only [inv_smul_smul] using h4

end Apex

/-! ## 5. The two ends of a leaf are not both isolated -/

section TwoEnds

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x z : M}

/-- An isolated end of sign `+` attracts the future half-leaves near it, for both foliations. -/
theorem futureEnd_near_isolated [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (hz : A.IsApexLink z C) (hC : IsolatedType C true) (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V := by
  rcases hC with hC | hC
  · exact LeafSink.futureEnd_near_btzFuture hz hC hε hV
  · exact LeafSinkExtreme.futureEnd_near hz hC hε hV

/-- An isolated end of sign `−` attracts the past half-leaves near it, for both foliations. -/
theorem pastEnd_near_isolated [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (hz : A.IsApexLink z C) (hC : IsolatedType C false) (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V := by
  rcases hC with hC | hC
  · exact LeafSink.pastEnd_near_btzPast hz hC hε hV
  · exact LeafSinkExtreme.pastEnd_near hz hC hε hV

/-- **No positive gauge decreases to the future around an isolated end of sign `−`.** Let `x` have a link of type
`.btzPast` or `.extremeBTZ false`. There is no function on `M` which is, near `x`, locally the gauge
`u ↦ B(σ̂(u), v)` of a vector, positive, and decreasing to the future along the `ε`-leaves: the vector would be the same
all around `x`, fixed by the holonomy, so a multiple of `p`, and the gauge of `p` increases there. -/
theorem not_down_near {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hx : A.IsApexLink x C)
    (hC : IsolatedType C false) (hε : ε ^ 2 = 1) (G : M → ℝ) :
    ¬ ∀ᶠ u in 𝓝 x, u ∈ A.regDeSitter → Down A ε G u := by
  intro hG
  obtain ⟨Δ, φ, hxs, hφ, h0⟩ := hx
  obtain ⟨t₀, ht₀, ht₀π, hsign⟩ := arc_sign Δ hC
  obtain ⟨δ, hδ, -, -, hδV, -⟩ := exists_rep hxs hφ h0 hG (W := univ) univ_mem
  set t₁ := min t₀ δ with ht₁
  have ht₁0 : 0 < t₁ := lt_min ht₀ hδ
  set m : ℝ × ℝ → M := fun q => φ.symm (conePt Δ q.1 q.2) with hm
  set H : ℝ × ℝ → HS 2 := fun q => arcPt C.pt (Δ.vlift q.1) q.2 with hH
  set K : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 t₁ with hK
  have hKo : IsOpen K := isOpen_univ.prod isOpen_Ioo
  have hKc : IsPreconnected K := isPreconnected_univ.prod isPreconnected_Ioo
  have hK0 : ∀ q ∈ K, 0 < q.2 ∧ q.2 < t₀ ∧ q.2 < δ ∧ q.2 < Real.pi := fun q hq =>
    ⟨hq.2.1, hq.2.2.trans_le (min_le_left _ _), hq.2.2.trans_le (min_le_right _ _),
      hq.2.2.trans_le ((min_le_left _ _).trans ht₀π)⟩
  have hHd : ∀ q ∈ K, H q ∈ HS.piece 2 .deSitter := fun q hq =>
    (hsign q.1 q.2 (hK0 q hq).1 (hK0 q hq).2.1).1
  -- the charts of `M` read `m` as a translate of `H`
  have hread : ∀ q ∈ K, ∃ e ∈ A.atlas, m q ∈ e.source ∧ ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q' in 𝓝 q,
      e (m q') = g • H q' := by
    intro q hq
    obtain ⟨h1, -, h2, h3⟩ := hK0 q hq
    have ec := coe_proj h1 h3
    have htgt := (hδV q.1 q.2 h1 h2).1
    have hnp := conePt_notMem_poles Δ q.1 h1 h3
    have hms := φ.map_target htgt
    have hφm : φ (m q) = conePt Δ q.1 q.2 := φ.right_inv htgt
    have hns : m q ∉ A.sing := fun h => hnp (by
      have := (hφ.1 _ hms).2 h; rwa [hφm] at this)
    obtain ⟨e, he, hme⟩ := A.exists_chart hns
    obtain ⟨e', he', hme'⟩ := Δ.suspStructure.exists_chart hnp
    obtain ⟨g, hg⟩ := hφ.2 _ hms hns e he hme e' he' (by rw [hφm]; exact hme')
    obtain ⟨g', hg'⟩ := Δ.eventually_chart_lift' he' (X := ℝ × ℝ) (ŝ := Prod.fst) continuous_fst
      (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.2) (x₀ := q) (by rw [ec]; exact h1)
      (by rw [ec]; exact h3) hme'
    have hcp : Continuous fun q : ℝ × ℝ => conePt Δ q.1 q.2 :=
      BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))
    have hmc : ContinuousAt m q := (φ.continuousAt_symm htgt).comp (f := fun q : ℝ × ℝ => conePt Δ q.1 q.2)
      hcp.continuousAt
    refine ⟨e, he, hme, g⁻¹ * (g' : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hmc.eventually hg, hg', hKo.mem_nhds hq] with q' h4 h5 h6
    obtain ⟨h7, -, h8, h9⟩ := hK0 q' h6
    rw [coe_proj h7 h9] at h5
    rw [show φ (m q') = conePt Δ q'.1 q'.2 from φ.right_inv (hδV q'.1 q'.2 h7 h8).1] at h4
    rw [mul_smul, ← h5, eq_inv_smul_iff, ← h4]
    rfl
  have hmc : ∀ q ∈ K, ContinuousAt m q := fun q hq => by
    obtain ⟨h1, -, h2, h3⟩ := hK0 q hq
    have hcp : Continuous fun q : ℝ × ℝ => conePt Δ q.1 q.2 :=
      BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk
        (continuous_projIcc.comp continuous_snd))
    exact (φ.continuousAt_symm (hδV q.1 q.2 h1 h2).1).comp (f := fun q : ℝ × ℝ => conePt Δ q.1 q.2)
      hcp.continuousAt
  -- one vector near each point
  have hloc : ∀ q ∈ K, ∃ v, (∀ᶠ q' in 𝓝 q, G (m q') = gz v (H q')) ∧ 0 < gz v (H q) ∧
      Causal.Flat.minkB (isoDir ε ((H q : HS 2) : 𝕄)) v < 0 := by
    intro q hq
    obtain ⟨e, he, hme, g, hg⟩ := hread q hq
    have hgq := hg.self_of_nhds
    have hmd : m q ∈ A.regDeSitter := ⟨e, he, hme, by rw [hgq]; exact (HS.smul_mem_piece_iff g).2 (hHd q hq)⟩
    obtain ⟨w, h1, h2, h3⟩ := ((hδV q.1 q.2 (hK0 q hq).1 (hK0 q hq).2.2.1).2 hmd).chart hε he hme
    have hgw : (g : 𝕄 ≃ₗ[ℝ] 𝕄) ((g : 𝕄 ≃ₗ[ℝ] 𝕄).symm w) = w := LinearEquiv.apply_symm_apply _ _
    refine ⟨(g : 𝕄 ≃ₗ[ℝ] 𝕄).symm w, ?_, ?_, ?_⟩
    · filter_upwards [(hmc q hq).eventually h1, hg, hKo.mem_nhds hq] with q' h4 h5 h6
      rw [h4, h5, ← gz_smul g (hHd q' h6), hgw]
    · rwa [← gz_smul g (hHd q hq), hgw, ← hgq]
    · obtain ⟨c, hc, h4⟩ := slope_smul hε (hHd q hq) g ((g : 𝕄 ≃ₗ[ℝ] 𝕄).symm w)
      rw [h4, hgw, ← hgq]
      exact mul_neg_of_pos_of_neg hc h3
  have huniq : ∀ q ∈ K, ∀ v v', (∀ᶠ q' in 𝓝 q, gz v (H q') = gz v' (H q')) → v = v' := fun q hq v v' h =>
    eq_of_eventually (hHd q hq) (arcPt_open Δ (P := fun σ => gz v σ = gz v' σ) (hK0 q hq).1 (hK0 q hq).2.2.2 h)
  -- the same vector all around `x`
  set q₀ : ℝ × ℝ := (0, t₁ / 2) with hq₀
  have hq₀K : q₀ ∈ K := ⟨trivial, by constructor <;> simp only [hq₀] <;> linarith⟩
  obtain ⟨v, hv, hv0, hvs⟩ := hloc q₀ hq₀K
  have hall : ∀ q ∈ K, ∀ᶠ q' in 𝓝 q, G (m q') = gz v (H q') := by
    have h1 : IsOpen {q | ∀ᶠ q' in 𝓝 q, G (m q') = gz v (H q')} :=
      isOpen_iff_mem_nhds.2 fun q hq => eventually_eventually_nhds.2 hq
    have h2 : IsOpen {q | ∀ᶠ r in 𝓝 q, ¬ ∀ᶠ q' in 𝓝 r, G (m q') = gz v (H q')} :=
      isOpen_iff_mem_nhds.2 fun q hq => eventually_eventually_nhds.2 hq
    refine hKc.subset_left_of_subset_union h1 h2 (Set.disjoint_left.2 fun q h h' => h'.self_of_nhds h)
      (fun q hq => ?_) ⟨q₀, hq₀K, hv⟩
    by_cases hqq : ∀ᶠ q' in 𝓝 q, G (m q') = gz v (H q')
    · exact Or.inl hqq
    refine Or.inr ?_
    obtain ⟨v', hv', -⟩ := hloc q hq
    filter_upwards [eventually_eventually_nhds.2 hv', hKo.mem_nhds hq] with r h3 h4 h5
    refine hqq ?_
    rw [huniq r h4 v v' (by filter_upwards [h3, h5] with q' h6 h7; rw [← h6, h7])]
    exact hv'
  -- it is fixed by the holonomy
  set B : 𝕄 ≃ₗ[ℝ] 𝕄 := ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) with hB
  have hfix : B v = v := by
    have hq₁K : ((q₀.1 + 1, q₀.2) : ℝ × ℝ) ∈ K := ⟨trivial, hq₀K.2⟩
    have hshift : ContinuousAt (fun q : ℝ × ℝ => ((q.1 + 1, q.2) : ℝ × ℝ)) q₀ := by fun_prop
    have h1 : v = B.symm v := by
      refine huniq q₀ hq₀K _ _ ?_
      have h2 := hshift.eventually (hall _ hq₁K)
      filter_upwards [h2, hv, hKo.mem_nhds hq₀K] with q h3 h4 h5
      have e1 : m (q.1 + 1, q.2) = m q := by
        simp only [hm, conePt, Δ.periodic.add_one]
      have e2 : H (q.1 + 1, q.2) = (Δ.hol : Causal.Flat.lorentz 2) • H q := by
        simp only [hH, Δ.vlift_add_one]
        exact (smul_arcPt C.pt Δ.hol (Δ.tpMk_vlift_ne q.1) q.2).symm
      have e3 := gz_smul (v := B.symm v) (Δ.hol : Causal.Flat.lorentz 2) (hHd q h5)
      rw [← hB, LinearEquiv.apply_symm_apply] at e3
      rw [e1, h4, e2, e3] at h3
      exact h3
    exact ((LinearEquiv.symm_apply_eq B).1 h1.symm).symm
  -- so it is a multiple of `p`
  have hp0 : (C.pt : 𝕄) ≠ 0 := raySphere_ne_zero C.pt
  have hhol : Δ.hol ≠ 1 := by
    refine Δ.hol_ne_one_of_degree_eq_zero ?_ (not_lt.2 ?_)
    · rcases hC with hC | hC <;> rw [GammaLinkCircle.hasType_iff.1 hC] <;> rfl
    · rcases hC with hC | hC
      · exact (minkQ_pos_of_mem_deSitter (GammaLinkCircle.btz_data (Or.inl hC)).1).le
      · exact (GammaLinkCircle.cuspExtreme_data ⟨false, Or.inr rfl⟩ hC).1.ge
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a • (C.pt : 𝕄) = v := by
    by_contra hcon
    push Not at hcon
    refine hhol (Subtype.ext ?_)
    exact eq_one_of_apply_eq_self_of_linearIndependent
      ((LinearIndependent.pair_iff' hp0).2 hcon) Δ.hol.2 hfix
  obtain ⟨-, h1, h2⟩ := hsign q₀.1 q₀.2 (hK0 q₀ hq₀K).1 (hK0 q₀ hq₀K).2.1
  have h3 := h2 ε hε
  rw [sgn, cond_false, one_mul] at h3
  rw [← ha, gz, Causal.Flat.minkB_smul_right] at hv0
  rw [← ha, Causal.Flat.minkB_smul_right] at hvs
  have ha0 : 0 < a := pos_of_mul_pos_left hv0 (le_of_lt h1)
  exact absurd hvs (not_lt.2 (mul_pos ha0 h3).le)

/-- **The two ends of a de Sitter region are not both isolated**, local form. Let `x` have a link of type `.btzPast` or
`.extremeBTZ false`, and `z` one of type `.btzFuture` or `.extremeBTZ true`; `ε = ±1`. Then it is false that the future
`ε`-half-leaf of every regular de Sitter point near `x` ends at `z`. No compactness, no hypothesis on causality or on
the other singular points. -/
theorem not_futureEnd_near [T2Space M] {L L' : Type} [TopologicalSpace L] [TopologicalSpace L']
    {C : GammaLinkCircle L} {C' : GammaLinkCircle L'} (hx : A.IsApexLink x C) (hC : IsolatedType C false)
    (hz : A.IsApexLink z C') (hC' : IsolatedType C' true) (hε : ε ^ 2 = 1) :
    ¬ ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → FutureEnd A ε q z := by
  intro h
  obtain ⟨g, hg⟩ := down_near hz hC' hε
  obtain ⟨G, hG⟩ := exists_gauge hε (fun V hV => futureEnd_near_isolated hz hC' hε hV)
    (LeafSink.notMem_regDeSitter_of_isApexLink hz) hg
  exact not_down_near hx hC hε G (h.mono fun q hq hqd => hG q (hq hqd))

end TwoEnds

/-! ## 6. The shapes of the regions -/

section Shapes

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M}

/-- **A de Sitter region is not between two isolated ends.** `Σ` compact, no photon of degree `≥ 4`, `T` a de Sitter region
without closed causal curve, every singular point of `T` BTZ-like. Then the frontier of `T` contains a component `Z` of the
non-isolated photons, and `T` is fibred over it (`GX.RegionAnnulus.RegionOver`). -/
theorem exists_regionOver [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) :
    ∃ Z ∈ nonisolatedComponents A.photonPart, ∃ b, Z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
      RegionOver A T Z b := by
  haveI := hA.1.t2Space
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  -- an end is isolated, or on such a component
  have key : ∀ b z, LeafEndsNoTachyon.IsEnd A T b z →
      (∃ Z ∈ nonisolatedComponents A.photonPart, ∃ b, Z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
        RegionOver A T Z b) ∨
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink z C ∧ IsolatedType C b ∧
        (z ∈ A.photonPart → connectedComponentIn A.photonPart z = {z}) ∧
        ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → q ∈ T := by
    rintro b z (⟨hzT, L, _, C, hC, ht⟩ | ⟨hzT, hz⟩)
    · exact Or.inr ⟨L, inferInstance, C, hC, Or.inl ht,
        fun h => absurd (Or.inr (PhotonSides.dsRegions_subset hT hzT)) h,
        by
          filter_upwards [(hA.isOpen_of_mem_dsRegions hT).mem_nhds hzT] with q hq _ using hq⟩
    · obtain ⟨h2, h3, h4⟩ := LeafEndsNoTachyon.boundary_component hA hhd hT hzT hz
      rcases h4 with ⟨h4, L, _, C, hC, ht⟩ | ⟨h4, -⟩
      · refine Or.inr ⟨L, inferInstance, C, hC, Or.inr ht, fun _ => h4, ?_⟩
        obtain ⟨-, D, hD, hP⟩ := PhotonSides.extremeBTZ_puncturedIn hC ht
        obtain rfl := hP.ds_unique T hT hzT.1
        obtain ⟨V, hV, hzV, -, hVT⟩ := hP.nhds
        filter_upwards [hV.mem_nhds hzV] with q hq hqd
        exact hVT ⟨hq, fun h => LeafSink.notMem_regDeSitter_of_isApexLink hC (h ▸ hqd)⟩
      · exact Or.inl ⟨_, h4, b, h3, regionOver_of_adjacent hA hhd hT hc hs h4 ⟨z, ⟨h2, hzT.1⟩, hz⟩⟩
  obtain ⟨p, hp, hpd⟩ := LeafEndsNoTachyon.exists_regular hA hT hs
  obtain ⟨⟨z, hz, hpz, -⟩, x, hx, -, -⟩ := LeafEndsNoTachyon.leaf_ends hA h1 hT hc hs hp hpd
  rcases key _ z hz with h | ⟨L, _, C, hC, ht, hzc, -⟩
  · exact h
  rcases key _ x hx with h | ⟨L', _, C', hC', ht', -, hxT⟩
  · exact h
  exfalso
  refine not_futureEnd_near hC' ht' hC ht h1 ?_
  -- all the future half-leaves of `T` end at `z`
  obtain ⟨K, hK, hK'⟩ := one_end_component hA hhd hT hc hs true
  have hKz : K = {z} := by
    obtain ⟨z', hz', h2⟩ := hK 1 h1 p hp hpd
    obtain rfl : z' = z := EndsAt.unique (b := true) hpz h2
    rcases hK' with ⟨y, -, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [mem_singleton_iff.1 hz']
    · rw [connectedComponentIn_eq hz']
      exact hzc (connectedComponentIn_subset _ _ hz')
  filter_upwards [hxT] with q hq hqd
  obtain ⟨z', hz', h2⟩ := hK 1 h1 q (hq hqd) hqd
  rw [hKz, mem_singleton_iff] at hz'
  exact hz' ▸ h2

/-- **At most one BTZ-like point**, of either sign. -/
theorem subsingleton_sing [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) : (T ∩ A.sing).Subsingleton := by
  obtain ⟨Z, -, b, -, h⟩ := exists_regionOver hA hhd hT hc hs
  exact h.subsingleton

open EndsFrontier AnnulusFill in
/-- **The BTZ-like point put back**: a region over a circle of photons with one singular point `x` is an open disc. -/
theorem isOpenDisk_of_btz [CompactSpace M] (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) {b : Bool}
    (h : RegionOver A T Z b) (hc : Nonempty (Z ≃ₜ Circle)) {x : M} (hx : T ∩ A.sing = {x})
    (hf : (frontier T).Nonempty) : IsOpenDisk T := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hxT : x ∈ T ∩ A.sing := hx ▸ mem_singleton x
  have hU := h.annulus hc
  have he : T \ A.sing = T \ {x} := by rw [← sdiff_inter_self_eq_sdiff, inter_comm, hx]
  rw [he] at hU
  obtain ⟨hUo, ⟨e⟩⟩ := hU
  have hins : insert x (T \ {x}) = T := by rw [insert_sdiff_singleton, insert_eq_of_mem hxT.1]
  have hxU : x ∉ T \ {x} := fun h => h.2 rfl
  have hnotop : ¬ IsOpen ({x} : Set M) := fun ho => by
    obtain ⟨z, hz⟩ := hf
    have hTc := (SingularHSStructure.isConnected_of_mem_dsRegions hT).isPreconnected
    have := hTc.subset_left_of_subset_union ho hUo disjoint_sdiff_right
      (fun w hw => (em (w = x)).imp id fun h => ⟨hw, h⟩) ⟨x, hxT.1, rfl⟩
    exact absurd ((e.symm (Classical.choice inferInstance, 0)).2) (fun h => h.2 (this h.1))
  have hxcl : x ∈ closure (T \ {x}) := mem_closure_iff.2 fun O hO hxO => by
    by_contra hn
    refine hnotop ?_
    have : O ∩ T = {x} := by
      refine subset_antisymm (fun w hw => ?_) (by rintro _ rfl; exact ⟨hxO, hxT.1⟩)
      by_contra hwx
      exact hn ⟨w, hw.1, hw.2, hwx⟩
    exact this ▸ hO.inter hTo
  have ho : IsOpen (insert x (T \ {x})) := by rw [hins]; exact hTo
  have hcK : IsCompact (closure (T \ {x})) := isClosed_closure.isCompact
  have hW : insert x (T \ {x}) ∩ frontier (T \ {x}) ⊆ {x} := by
    rw [hUo.frontier_eq]
    rintro z ⟨hz | hz, hz'⟩
    · exact hz
    · exact (hz'.2 hz).elim
  have hp := nonempty_plane_of_isOpen_insert hUo hcK hxU hxcl ho e fun ⟨h1, h2⟩ => by
    obtain ⟨z, hz⟩ := hf
    rw [hTo.frontier_eq] at hz
    have hzx : z ≠ x := fun h => hz.2 (h ▸ hxT.1)
    have hzc : z ∈ closure (T \ {x}) := by
      have : closure T = closure (T \ {x}) := by
        rw [← hins, insert_eq, closure_union, isClosed_singleton.closure_eq, ← insert_eq, insert_eq_of_mem]
        · rw [← insert_eq, hins]
        · exact hxcl
      exact this ▸ hz.1
    have hzf : z ∈ frontier (T \ {x}) := by rw [hUo.frontier_eq]; exact ⟨hzc, fun h => hz.2 h.1⟩
    rw [frontier_eq_union_annulusEnd hUo e, annulusEnd_eq_singleton hUo hcK e h1 ho (mem_insert _ _) hW,
      annulusEnd_eq_singleton hUo hcK e h2 ho (mem_insert _ _) hW] at hzf
    exact hzx (by simpa using hzf)
  rw [hins] at hp
  exact ⟨hTo, hp⟩

/-- **The shape of a region.** Under the hypotheses of `exists_regionOver`, if the components of the non-isolated photons in
the frontier of `T` are circles: `T` is an open annulus without BTZ-like point, or an open disc with exactly one. The
third alternative of `GX.ThierryAssembly.DSShapes`, the whole surface with exactly two, does not occur. -/
theorem dsShape [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T → Nonempty (Z ≃ₜ Circle)) :
    (IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∨ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) := by
  haveI := hA.1.t2Space
  obtain ⟨Z, hZ, b, hZT, h⟩ := exists_regionOver hA hhd hT hc hs
  have hcirc := hC Z hZ fun z hz => (hZT hz).1
  have hmem : ∀ x, x ∈ T ∧ A.IsBTZLikeAt x ↔ x ∈ T ∩ A.sing := fun x =>
    ⟨fun ⟨h1, _, _, _, h2, _⟩ => ⟨h1, h2.mem_sing⟩, fun h1 => ⟨h1.1, hs x h1⟩⟩
  rcases h.subsingleton.eq_empty_or_singleton with h0 | ⟨x, hx⟩
  · refine Or.inl ⟨?_, fun x hx hb => ?_⟩
    · have := h.annulus hcirc
      rwa [← sdiff_inter_self_eq_sdiff, inter_comm, h0, sdiff_empty] at this
    · have := (hmem x).1 ⟨hx, hb⟩
      rw [h0] at this; exact this
  · refine Or.inr ⟨isOpenDisk_of_btz hA hT h hcirc hx ?_, x, (hmem x).2 (hx ▸ mem_singleton x), fun y hy => ?_⟩
    · obtain ⟨w, hw, hw'⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
      exact ⟨w, (hZT (hw' ▸ mem_connectedComponentIn hw)).1⟩
    · have := (hmem y).1 hy
      rw [hx] at this; exact this

/-- The hypotheses on every de Sitter region, from those on `Σ`. -/
theorem region_hyps (hc : ¬ A.HasCCC) (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) :
    ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x :=
  fun _ hT => ⟨fun ⟨γ, h, _⟩ => hc ⟨γ, h⟩, fun x hx => hs x hx.2 (PhotonSides.dsRegions_subset hT hx.1)⟩

/-- **(I1) for a surface all of whose de Sitter regions are such**, the components of the non-isolated photons being
circles. -/
theorem dsShapes_of_circles [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x)
    (hC : ∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) : ThierryAssembly.DSShapes A :=
  fun T hT => (dsShape hA hhd hT (h T hT).1 (h T hT).2 fun Z hZ _ => hC Z hZ).imp_right Or.inl

/-- **(I1) with the cited classification of compact connected 1-manifolds** (DEC-295) in place of the circles. -/
theorem dsShapes [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (h : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) (hI : CompactOneManifoldInput.{u}) : ThierryAssembly.DSShapes A := by
  haveI := hA.1.t2Space
  exact dsShapes_of_circles hA hhd h fun Z hZ => ((hA.photonPart_global hhd hI).2.2.2.2.2.2 Z hZ).2.2

/-- **A de Sitter region has a hyperbolic region beside it.** Under the hypotheses of `exists_regionOver`; the circles
are not used. -/
theorem exists_hypRegion [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x) :
    ∃ Z ∈ nonisolatedComponents A.photonPart, ∃ b, ∃ H, PhotonSides.Sides A Z b T H := by
  haveI := hA.1.t2Space
  obtain ⟨Z, hZ, b, hZT, -⟩ := exists_regionOver hA hhd hT hc hs
  obtain ⟨w, hw, hw'⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ
  have hwZ : w ∈ Z := hw' ▸ mem_connectedComponentIn hw
  obtain ⟨b', H, h⟩ := ThierryAssembly.sides_of_meets hA hhd hT hZ ⟨w, hwZ, (hZT hwZ).1.1⟩
  exact ⟨Z, hZ, b', H, h⟩

/-- **Case (4)** of `bbsthm:thierry` does not occur on a compact singular HS-surface without closed causal curve, no photon
of which has degree `≥ 4` and every singular point of which in `dS²(Σ)` is BTZ-like: it is false that such a `Σ` has no
hyperbolic region, a past and a future BTZ-like point, extreme or not. Without the hypothesis on the singular points the
case occurs: `GX.ThierryAssembly.inputs_kite`. -/
theorem not_whiteBlack [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) : ¬ A.ThierryWhiteBlack := by
  rintro ⟨h1, h2, ⟨x, hx⟩, -⟩
  obtain ⟨T, hT⟩ : A.dsRegions.Nonempty := by
    rcases ThierryAssembly.isBTZLikeAt_or_extreme (Or.inl hx) with h | ⟨L, _, C, hC, b, h⟩
    · exact ⟨_, x, ThierryAssembly.mem_dsPart_of_isBTZLikeAt h, rfl⟩
    · obtain ⟨-, D, hD, -⟩ := PhotonSides.extremeBTZ_puncturedIn hC h
      exact ⟨D, hD⟩
  obtain ⟨h3, h4⟩ := region_hyps hc hs T hT
  obtain ⟨Z, -, b, H, hS⟩ := exists_hypRegion hA hhd hT h3 h4
  have := hS.mem_hyp
  cases b
  · rw [h2] at this; exact this
  · rw [h1] at this; exact this

/-- **An implication, not a proof** of `bbsthm:thierry`. Two of the three inputs of
`GX.ThierryAssembly.thierry_of_inputs` are theorems for the class below, (I1) by `dsShapes`, from the cited input, and (I3) by
`GX.LeafEndsNoTachyon.dsEnds_of_dsPart`; what is left as hypotheses is (I2), `bbsprop:hyphyp` on `A` (`h2`), and the
cited classification of compact 1-manifolds (`hI`, DEC-295). `Σ` is a compact connected singular HS-surface, no photon of degree `≥ 4`, no closed causal curve, and every singular point in `dS²(Σ)` is
BTZ-like, which the paper does not assume. Then `Σ` has at most one hyperbolic region of each sign and is in exactly one of
the situations `0`, `1`, `2`; not in case (4). Situation `0` is case (1) for the completions `H̄`, not the printed one. -/
theorem thierry_of_hyphyp [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x) (hI : CompactOneManifoldInput.{u})
    (h2 : ThierryAssembly.HyphypHolds A) :
    A.AtMostOneHypRegion ∧ (∃! i, ThierryAssembly.situation A i) ∧ ¬ ThierryAssembly.situation A 3 := by
  obtain ⟨h3, h4⟩ := LeafEndsNoTachyon.thierry_of_inputs hA hhd hc hs hI
    (dsShapes hA hhd (region_hyps hc hs) hI) h2
  exact ⟨h3, h4, fun h => not_whiteBlack hA hhd hc hs (ThierryAssembly.ThierryWhiteBlackOne.whiteBlack h)⟩

end Shapes

/-! ## 7. Instances -/

section Instances

/-- **The hypotheses of `dsShape`**, together. -/
structure Hypotheses {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (T : Set M) : Prop where
  compact : CompactSpace M
  surface : IsSingularHSSurface M A
  degrees : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x
  region : T ∈ A.dsRegions
  no_ccc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T
  btz : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x
  circles : ∀ Z ∈ nonisolatedComponents A.photonPart, Z ⊆ frontier T → Nonempty (Z ≃ₜ Circle)

theorem Hypotheses.shape {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T : Set M}
    (h : Hypotheses A T) :
    (IsOpenAnnulus T ∧ ∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∨ (IsOpenDisk T ∧ ∃! x, x ∈ T ∧ A.IsBTZLikeAt x) := by
  haveI := h.compact
  exact dsShape h.surface h.degrees h.region h.no_ccc h.btz h.circles

/-- **Instance, the annulus**: `HS²`, `T = dS²`; the cited input is not used. The hypotheses of
`dsShapes_of_circles` hold too. -/
theorem instance_hs2 : let A := SingularHSStructure.ofHSSurface (HS 2)
    Hypotheses A (HS.piece 2 .deSitter) ∧ IsOpenAnnulus (HS.piece 2 .deSitter : Set (HS 2)) ∧
      (∀ Z ∈ nonisolatedComponents A.photonPart, Nonempty (Z ≃ₜ Circle)) ∧ ThierryAssembly.DSShapes A := by
  intro A
  obtain ⟨h, -, -, -, ha⟩ := RegionAnnulus.instance_hs2 true
  obtain ⟨-, -, -, -, -, -, hC⟩ := photonPart_global_hs2
  haveI := h.compact
  have h' : ∀ T ∈ A.dsRegions, (¬ ∃ γ : ℝ → HS 2, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun T hT => by
    rw [LeafEndsNoTachyon.hyps_hs2.2, mem_singleton_iff] at hT
    exact hT ▸ ⟨h.no_ccc, h.btz⟩
  exact ⟨⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.btz, fun Z hZ _ => hC Z hZ⟩, ha, hC,
    dsShapes_of_circles h.surface h.degrees h' hC⟩

/-- **Instance, the disc**: the suspension of every BTZ-like circle, of either type, with the region `T` of its apex
`p̄`; the cited input is not used. -/
theorem instance_btz {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool}
    (hC : C.HasType (cond b .btzPast .btzFuture)) :
    haveI := C.nonempty
    ∃ T, Hypotheses Δ.suspStructure T ∧ BiSusp.north L ∈ T ∧ Δ.suspStructure.IsBTZLikeAt (BiSusp.north L) ∧
      IsOpenDisk T := by
  haveI := C.nonempty
  obtain ⟨T, Z, h, hcirc, hR, hs, -⟩ := RegionAnnulus.instance_btz Δ hC
  haveI := h.compact
  haveI := h.surface.1.t2Space
  have hNT : BiSusp.north L ∈ T ∩ Δ.suspStructure.sing := hs ▸ mem_singleton _
  obtain ⟨w, hw, hw'⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  have hmeet : ∀ Z' ∈ nonisolatedComponents Δ.suspStructure.photonPart, Z' ⊆ frontier T →
      Z' ∈ {Z ∈ nonisolatedComponents Δ.suspStructure.photonPart | (Z ∩ closure T).Nonempty} :=
    fun Z' hZ' hf => by
      obtain ⟨y, hy, hy'⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ'
      have hyZ : y ∈ Z' := hy' ▸ mem_connectedComponentIn hy
      exact ⟨hZ', y, hyZ, (hf hyZ).1⟩
  obtain ⟨Z₁, hZ₁, b', hZ₁T, -⟩ := exists_regionOver h.surface h.degrees h.region h.no_ccc h.btz
  have hne : (frontier T).Nonempty := by
    obtain ⟨-, y, hy, -⟩ := hmeet Z₁ hZ₁ fun z hz => (hZ₁T hz).1
    exact ⟨y, (hZ₁T hy).1⟩
  have hD := isOpenDisk_of_btz h.surface h.region hR hcirc hs hne
  have hZT : (Z ∩ closure T).Nonempty := by
    obtain ⟨ε, hε, p, hp, hpd, z, hz, hE⟩ := h.half_leaf
    have hzP : z ∈ Δ.suspStructure.photonPart := connectedComponentIn_subset _ _ (hw' ▸ hz)
    obtain ⟨⟨z₁, h1, h2, h3⟩, z₂, h4, h5, h6⟩ :=
      LeafEndsNoTachyon.leaf_ends h.surface hε h.region h.no_ccc h.btz hp hpd
    have key : ∃ c, LeafEndsNoTachyon.IsEnd Δ.suspStructure T c z := by
      cases b
      · exact ⟨_, h6 z hE ▸ h4⟩
      · exact ⟨_, h3 z hE ▸ h1⟩
    obtain ⟨c, ⟨h7, -⟩ | ⟨h7, -⟩⟩ := key
    · exact absurd (Or.inr (PhotonSides.dsRegions_subset h.region h7)) hzP
    · exact ⟨z, hz, h7.1⟩
  have hsub := RegionGraph.subsingleton_of_isOpenDisk h.surface (Or.inl h.region) hD
  exact ⟨T, ⟨h.compact, h.surface, h.degrees, h.region, h.no_ccc, h.btz, fun Z' hZ' hf =>
    hsub ⟨h.component, hZT⟩ (hmeet Z' hZ' hf) ▸ hcirc⟩, hNT.1, h.btz _ hNT, hD⟩

/-- **« Every singular point of `T` is BTZ-like » cannot be dropped**, and an instance of the hypotheses of
`not_futureEnd_near`. The double of the kite is a compact connected singular HS-surface without closed causal curve and
without photon; its one de Sitter region is the whole surface and contains a past point `x` and a future point `z`, both of
isolated type; no component of the non-isolated photons exists. So all the hypotheses of `exists_regionOver` hold but this
one, and its conclusion fails. -/
theorem kite_btz_needed :
    let A := dsKiteDouble
    CompactSpace dsKite.DSDouble ∧ ConnectedSpace dsKite.DSDouble ∧ IsSingularHSSurface dsKite.DSDouble A ∧
      (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧ ¬ A.HasCCC ∧ A.dsRegions = {univ} ∧
      A.photonPart = ∅ ∧ nonisolatedComponents A.photonPart = ∅ ∧ (¬ ∀ x ∈ univ ∩ A.sing, A.IsBTZLikeAt x) ∧
      ∃ x z, (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
          IsolatedType C false) ∧
        (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink z C ∧ IsolatedType C true) ∧
        ∀ ε : ℝ, ε ^ 2 = 1 → ¬ ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → FutureEnd A ε q z := by
  intro A
  obtain ⟨h, hw⟩ := ThierryAssembly.inputs_kite
  obtain ⟨hA, hconn, hhd, hhyp, hph, D, hD⟩ := RegionGraph.kite_dsRegions
  haveI := h.surface.compactSpace
  haveI := hA.1.t2Space
  have hc : ¬ A.HasCCC := h.surface.isCausal.2
  have hds : A.dsRegions = {univ} := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := dsKiteDouble_thierryWhiteBlack
    exact h3
  have hno : nonisolatedComponents A.photonPart = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun Z ⟨x, hx, _⟩ => ?_
    have h1 : x ∈ A.photonPart := hx.1
    rw [show A.photonPart = ∅ from hph] at h1; exact h1
  obtain ⟨-, -, ⟨x, L, _, C, hC, ht⟩, z, L', _, C', hC', ht'⟩ :=
    ThierryAssembly.ThierryWhiteBlackOne.whiteBlack (show ThierryAssembly.ThierryWhiteBlackOne A from hw)
  refine ⟨inferInstance, hconn, hA, hhd, hc, hds, hph, hno, fun hs => ?_, x, z, ⟨L, inferInstance, C, hC, ht⟩,
    ⟨L', inferInstance, C', hC', ht'⟩, fun ε hε => not_futureEnd_near hC ht hC' ht' hε⟩
  obtain ⟨Z, hZ, -⟩ := exists_regionOver hA hhd (hds ▸ mem_singleton _ : univ ∈ A.dsRegions) (fun ⟨γ, h, _⟩ => hc ⟨γ, h⟩) hs
  rw [hno] at hZ; exact hZ

open HyphypNonPositive PosposGlue PosposCausal PosposBoth PosposBothComplete PosposComplete PosposLink PosposBothAssembly in
/-- **(I1) on the surface `S̄₂`** of `GX.HyphypNonPositive.exists_conclusionFails`: its singular points are light-like, so no de
Sitter region contains one, and each is an open annulus over a circle of photons. The cited input is not used. -/
theorem dsShapes_of_assembled {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {D : CutChart C baseU}
    {ζ : ℝ} {hζ : 0 < ζ} {l : ℝ} {Ψ : OpenPartialHomeomorph (S₂Space hζ l) (SbarSpace D hζ)}
    (h : Assembled D hζ l Ψ) (h' : ConclusionFails (Sbar D hζ)) : ThierryAssembly.DSShapes (Sbar D hζ) := by
  haveI := h'.surface.compactSpace
  have hA := h'.surface.isSingularHSSurface
  have hhd := PhotonSides.not_highDegree_of_isCausal h'.surface.isCausal
  intro T hT
  have hs : T ∩ (Sbar D hζ).sing = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
    rcases PhotonSides.dsRegions_subset hT hx.1 with hr | ⟨L', _, C', hC', hp⟩
    · exact ((Sbar D hζ).mem_regDeSitter_iff.1 hr).1 hx.2
    · obtain ⟨b, hb⟩ := linkType_of_assembled h hC'
      obtain ⟨θ, -, E, D', f, -, hP⟩ := C'.hasType_linkType
      rw [hb] at hP
      have hr : C'.pt.region = bdPiece b := by
        cases hd : decide (l < 0) <;> rw [hd] at hP <;> exact hP.1
      rw [HS.region_eq_of_mem hp] at hr
      cases b <;> cases hr
  obtain ⟨H, hH⟩ := h'.hypRegions_eq true
  have hHm : H ∈ (Sbar D hζ).hypRegions true := by rw [hH]; rfl
  obtain ⟨Z, hZ⟩ := h'.exists_adjacent T hT true H hHm
  have hS := PhotonSides.sides_of_isAdjacentAlong hA hhd hT hHm hZ
  have hZn := RegionGraph.mem_nonisolatedComponents_of_sides hA hhd hZ.component hS
  obtain ⟨z, hz, hZz⟩ := hZ.component
  have hzZ : z ∈ Z := hZz ▸ mem_connectedComponentIn hz
  have hR := regionOver_of_adjacent hA hhd hT (fun ⟨γ, h, _⟩ => h'.surface.isCausal.2 ⟨γ, h⟩)
    (fun x hx => by rw [hs] at hx; exact hx.elim) hZn ⟨z, ⟨hzZ, hS.closure_ds hzZ⟩, hS.sign hzZ⟩
  refine Or.inl ⟨?_, fun x _ => (h'.not_isBTZLikeAt x).1⟩
  have := hR.annulus hZ.circle
  rwa [← sdiff_inter_self_eq_sdiff, inter_comm, hs, sdiff_empty] at this

end Instances

end GX.RegionShapes
