import GX.Lorentz.HSTriangle
import GX.Lorentz.SmoothTimeFunction

/-!
# A collision in the place of a particle (BBS § 6.5, § 7.2): in a globally hyperbolic particle structure the past cone of a point of a particle is replaced by that of the interaction of `e(Σ)`, `Σ` the double of a triangle of `HS²`

Target `T-bbs-s6-collision-glue` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; `papers/bbs/NOTES-3+1.md` N73 § 3, 2), towards `bbsrem:uniqueness_maximal_globally_hyperbolic` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2766–2771). No label is marked. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> given some singular AdS spacetime without interaction, to define a surgery near a point in a singular line, introducing some collision or interaction at this point. The place where such a surgery can be performed is arbitrary. (l.2768–2771)

`M₁` is a globally hyperbolic particle structure, `p` a point of a particle of cone angle `θ < 2π`, `T` a triangle `(v₀, v₁, v₂)` as in l.2844–2845, of angle `θ/2` at `v₀`, `Σ` its double. `Σ` less the side `[v₁, v₂]` is the link `Σ_θ` of `p` less a compact disc `D` of `ℍ²₋` (`GX.HSTri.HSTriangle.exists_iso_fold`). The cone `κ` on `D` is replaced by the cone on `[v₁, v₂]`; neither the light cone of `p` nor the key lemma of the surgery is used.

## Main declarations

* **The reading of `e(Σ)`** `IsFoldModel`, `exists_foldModel`, for every triangle and every lifted structure `B` of its double: `J` is an isomorphism of record of `e(Σ)`, less the cone on `[v₁, v₂]`, onto an open part of `𝒫_θ`, whose complement is the cone on `D`; `V : e(Σ) → ℝ^{1,2}` is continuous on all of `e(Σ)`, and the static time and the distance to the line of `J z` are `tm (V z)`, `rd (V z)`; the closed tubes `{|t| ≤ δ, σ ≤ r}` of `e(Σ)` are compact (`IsFoldModel.isCompact_tube`).
* **The gluing** `IsCollision`, `exists_collision`: `M₂ = (M₁′ ∖ κ) ∪ C₀`, `C₀ = {|t| < δ, σ < r}` in `e(Σ)`; Hausdorff, a singular AdS spacetime, `p₀` its only interaction, its other singular points on time-like lines; which points are identified is part of the statement.
* **In a globally hyperbolic `M₁`** `exists_collision_of_cauchy` (a Cauchy surface `S₀ ∋ p`), `exists_collision_of_globallyHyperbolic` (a time function `τ`, `τ(p) = 0`, smooth Cauchy levels): `M₁′ = I⁺(S₋)`, `S₋` the lower slice of a flat tube about `p`, in `{|τ| < 1}`; `J⁻(p) ∩ M₁′` is the closed past cone of `p` in the tube, closed in `M₁′`; `N₀ = M₁′ ∖ J⁻(p)` contains `τ⁻¹(1)`.
* **What `M₁′` and `M₂` have in common** `IsCommonPart`: isometric embeddings of `N₀` in both; the image in `M₂` is what is not in the closed past cone of `p₀` in `C₀`; a filter of `N₀`, in the proof the particle after `p`, tends to `p` in `M₁` and to `p₀` in `M₂`.
* **The static time** `time_strict`, `IsCollision.time_strict`: strictly increasing along the causal curves of `C₀`, for the most inclusive curves of record, those that only pass continuously through `p₀`; `IsCollision.time_eq`: it is that of the tube.
* `exists_factor`: every lifted structure of the double is, up to one continuous factor `ρ > 0` on all of `Σ`, the one of the side charts.
* **Instance** `instance_collision`: `ℝ × HypPlaneCone θ`, every `θ ∈ ]0, 2π[`, in every neighbourhood of `p = (0, apex)`.

## The proof

*Hausdorff.* On the overlap `t` and `σ` are the same on the two sides, and they are continuous on `C₀`, the cone on `[v₁, v₂]` included. So points of the overlap that converge in `C₀` stay in a compact `{|t| ≤ δ', σ ≤ r'}` of the tube, and their limit in `M₁′ ∖ κ`, if any, is in the tube, off `κ`: it is in the overlap.
*`κ` closed.* The lower cap of the tube is on `S₋`, which `I⁺(S₋)` does not meet, `S₋` being in the frontier of the slab.
*The time across `[v₁, v₂]`.* In the chart that unfolds the double across the side, a point of the side is not moved by the reflection, so between two parameters on the wall `t` increases by the causal relation of `X₋₁`; between them the curve is in `𝒫_θ`. On the lines over `v₁`, `v₂` the vertical curves of a chart into `𝒫_{θ'}` give the order, and `t` is injective there. At `p₀` continuity is enough.

## Hypothesis checklist

| the target | here |
|---|---|
| « a globally hyperbolic particle structure `M₁` » | ✓ `IsParticleStructure`, `IsGloballyHyperbolicFor`; ⚠ Hausdorff and second countable, as for `bbsprop:ghtime` (DEC-338 (a)) |
| « a point `p` of a particle of angle `θ < 2π` » | ✓ `IsSingLinePointVia`, over a time-like point, cone angle `θ = 2 T.angle 0`; every such `θ` occurs |
| « `M₁′ = I⁺(S₋)` », slices from the slab | ✓ `GX.CylindricalRetract.IsSlabFor` |
| « a Hausdorff singular AdS spacetime with one interaction » | ✓ `T2Space`, `IsOneInteractionSpacetime` |
| « `M₁′` and `M₂` contain `N₀` » | ✓ `IsCommonPart` |
| « `t` continuous on `C₀`, strictly increasing » | ✓ `IsFoldModel.cont`, `continuous_tm`, `time_strict`; between parameters where the curve is not constant, as in DEC-338 (b) |

## SCOPE (disclosed)

* **(a) Not here**: that `τ⁻¹(1)` is a Cauchy surface of `M₁′`, `N₀` or `M₂` (T-bbs-s6-collision-cauchy), and that `M₁′` and `M₂` have no common extension (T-bbs-s6-uniqueness-remark). `τ⁻¹(1)` is one of `M₁`.
* **(b) « Causal curves » of `C₀`** are those of `GX.SingularChartStructure.IsCurve`, with no clause at `p₀`; the curves of record there, `IsCurveV` (DEC-269 (c)), are among them.
* **(c) `D`** is said to be a compact disc of `ℍ²₋(Σ_θ)` with the past apex in it; that it is a hyperbolic triangle doubled along two sides is in `exists_iso_fold` and is not repeated.
* **(d) The tube is small**: `r ≤ r₀`, `r₀` not given; `ψ₁`, `J`, `V` do not depend on `δ`, `r`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports. `exists_flat_slab` is the proof of `GX.AcausalSlice.exists_flat_slab_of_isSided` with one more clause.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.HSTri GX.HSTri.SideTriangle GX.SphHemiCone GX.SurgeryKey GX.AdSCover GX.SurgeryExample GX.SliceFlat GX.SurgerySlice
open GX.SingularChartStructure GX.CylindricalRetract GX.SlicePushOff GX.SmoothGraph GX.CylindricalCaps GX.CauchySmoothing

namespace GX.CollisionGlue

universe u

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The rescaled suspension of an isomorphism between open sets -/

section SuspPH

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- **The rescaled suspension of a partial homeomorphism** `ψ`, off the vertex: `[y, r] ↦ [ψ y, ρ(y) r]`, `r > 0`. -/
def suspPH (ψ : OpenPartialHomeomorph S S') {ρ : S → ℝ≥0} (hρ : Continuous ρ) (h0 : ∀ y, 0 < ρ y) :
    OpenPartialHomeomorph (Susp S) (Susp S') where
  toFun z := Susp.mk (ψ z.dir, ρ z.dir * z.r)
  invFun z := Susp.mk (ψ.symm z.dir, z.r / ρ (ψ.symm z.dir))
  source := suspCone ψ.source
  target := suspCone ψ.target
  map_source' z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    exact ⟨(ψ z.dir, ρ z.dir * z.r), ⟨ψ.map_source h2, mul_pos (h0 _) h1⟩, rfl⟩
  map_target' z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    exact ⟨(ψ.symm z.dir, z.r / ρ (ψ.symm z.dir)), ⟨ψ.map_target h2, div_pos h1 (h0 _)⟩, rfl⟩
  left_inv' z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have h3 : 0 < ρ z.dir * z.r := mul_pos (h0 _) h1
    show Susp.mk (ψ.symm (Susp.mk (ψ z.dir, ρ z.dir * z.r)).dir, (ρ z.dir * z.r) / ρ (ψ.symm (Susp.mk (ψ z.dir, ρ z.dir * z.r)).dir)) = z
    rw [Susp.dir_mk_of_pos h3, ψ.left_inv h2, mul_div_cancel_left₀ _ (h0 _).ne', Susp.mk_dir_r]
  right_inv' z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have h3 : 0 < z.r / ρ (ψ.symm z.dir) := div_pos h1 (h0 _)
    show Susp.mk (ψ (Susp.mk (ψ.symm z.dir, z.r / ρ (ψ.symm z.dir))).dir, ρ (Susp.mk (ψ.symm z.dir, z.r / ρ (ψ.symm z.dir))).dir * (z.r / ρ (ψ.symm z.dir))) = z
    rw [Susp.dir_mk_of_pos h3, ψ.right_inv h2, mul_div_cancel₀ _ (h0 _).ne', Susp.mk_dir_r]
  open_source := SurgeryKey.isOpen_suspCone ψ.open_source
  open_target := SurgeryKey.isOpen_suspCone ψ.open_target
  continuousOn_toFun z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have hd := Susp.continuousAt_dir h1
    exact (Susp.continuous_mk.continuousAt.comp (((ψ.continuousAt h2).comp hd).prodMk
      ((hρ.continuousAt.comp hd).mul Susp.continuous_r.continuousAt))).continuousWithinAt
  continuousOn_invFun z hz := by
    obtain ⟨h1, h2⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    have hd := (ψ.continuousAt_symm h2).comp (Susp.continuousAt_dir h1)
    exact (Susp.continuous_mk.continuousAt.comp (hd.prodMk
      (Susp.continuous_r.continuousAt.div₀ (hρ.continuousAt.comp hd) (h0 _).ne'))).continuousWithinAt

variable {ψ : OpenPartialHomeomorph S S'} {ρ : S → ℝ≥0} (hρ : Continuous ρ) (h0 : ∀ y, 0 < ρ y)

theorem suspPH_mk {q : S × ℝ≥0} (hq : 0 < q.2) : suspPH ψ hρ h0 (Susp.mk q) = Susp.mk (ψ q.1, ρ q.1 * q.2) := by
  show Susp.mk (ψ (Susp.mk q).dir, ρ (Susp.mk q).dir * q.2) = _
  rw [Susp.dir_mk_of_pos hq]

/-- **The rescaled suspension of an HS-isomorphism is an isomorphism of record**, if `ρ` is the factor between the lifts. -/
theorem isIso_suspPH (κ : ℝ) {B : LiftedSingularHSStructure S} {B' : LiftedSingularHSStructure S'}
    (hs : ∀ y ∈ ψ.source, ψ y ∈ B'.sing ↔ y ∈ B.sing)
    (hr : ∀ y ∈ ψ.source, ∀ a ∈ B.atlas, y ∈ a.chart.source → ∀ b ∈ B'.atlas, ψ y ∈ b.chart.source →
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y' in 𝓝 y, ((ρ y' : ℝ≥0) : ℝ) • b.lift (ψ y') = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y')) :
    (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ) (suspPH ψ hρ h0) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩
    rw [suspPH_mk hρ h0 h2]
    exact (B'.mk_mem_kSuspSing_iff (q := (ψ q.1, ρ q.1 * q.2)) (mul_pos (h0 _) h2)).trans
      ((hs _ h1).trans (B.mk_mem_kSuspSing_iff h2).symm)
  · rintro _ ⟨q, ⟨h1, h2⟩, rfl⟩ - _ ⟨a, ha, rfl⟩ hqa _ ⟨b, hb, rfl⟩ hqb
    rw [suspPH_mk hρ h0 h2] at hqb
    rw [LiftedChart.kConeChart_source] at hqa hqb
    obtain ⟨q₁, ⟨k1, k2⟩, k3⟩ := hqa
    obtain rfl := Susp.eq_of_mk_eq_of_pos k3 k2
    obtain ⟨q₂, ⟨k4, k5⟩, k6⟩ := hqb
    rw [Susp.eq_of_mk_eq_of_pos k6 k5] at k4
    obtain ⟨g, hg⟩ := hr _ h1 a ha k1 b hb k4
    refine ⟨kLinGroup κ 2 g, ?_⟩
    rw [Susp.nhds_mk_of_pos h2, eventually_map]
    filter_upwards [(continuous_fst.tendsto q₁).eventually hg, (isOpen_lt continuous_const continuous_snd).mem_nhds h2] with Q hQ hQ2
    apply Subtype.ext
    rw [suspPH_mk hρ h0 hQ2]
    show kStraight κ (((ρ Q.1 * Q.2 : ℝ≥0) : ℝ) • b.lift (ψ Q.1)) = kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((Q.2 : ℝ) • a.lift Q.1))
    rw [NNReal.coe_mul, mul_comm, ← smul_smul, hQ, ← map_smul, kStraight_lorentz κ g.2]

end SuspPH

/-! ## 2. The lifts of the double of a triangle: one continuous factor, the vertices included -/

section Factor

/-- The square of the lifts of `𝔢(L)`, a continuous function on all of `𝔢(L)`. -/
theorem exists_minkQ_liftedSusp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) :
    ∃ N : BiSusp L → ℝ, Continuous N ∧ (∀ x ∈ BiSusp.poles L, N x = Causal.Flat.minkQ (C.pt : 𝕄)) ∧
      ∀ b ∈ Δ.liftedSusp.atlas, ∀ x ∈ b.chart.source, Causal.Flat.minkQ (b.lift x) = N x := by
  let f : L → ℝ → ℝ := fun σ t => trQf (Causal.Flat.minkQ (C.pt : 𝕄)) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 (Real.cos t) (Real.sin t)
  have hf0 : ∀ σ σ', f σ 0 = f σ' 0 := fun σ σ' => by simp [f, trQf]
  have hfπ : ∀ σ σ', f σ Real.pi = f σ' Real.pi := fun σ σ' => by simp [f, trQf]
  have hfc : Continuous fun q : L × Icc (0 : ℝ) Real.pi => f q.1 q.2 := by
    have h1 := Δ.continuous_liftBQ
    simp only [f, trQf]
    fun_prop
  refine ⟨BiSusp.lift f hf0 hfπ, BiSusp.continuous_lift _ _ hfc, fun x hx => ?_, ?_⟩
  · obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    rw [BiSusp.lift_mk]
    rcases hx with h | h <;> rw [BiSusp.ht_mk] at h <;> simp [f, trQf, h]
  · rintro b ⟨c, W, hW, hl, rfl⟩ _ ⟨q, hq, rfl⟩
    show Causal.Flat.minkQ (arcVec C.pt (W q.1) q.2) = f q.1 q.2
    rw [arcVec, minkQ_smul_add_smul]
    have := Δ.liftBQ_of_isLiftOf hl hq.1
    simp only [f, ← this]

/-- **Near an apex the square of the lifts has a limit**, the square of the point of the link. -/
theorem tendsto_minkQ_lift {S : Type*} [TopologicalSpace S] {B : LiftedSingularHSStructure S} (hB : IsLiftedSingularHSSurface S B)
    {x : S} (hx : x ∈ B.sing) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), B.toSingular.IsApexLink x C ∧
      ∃ N : S → ℝ, Tendsto N (𝓝 x) (𝓝 (Causal.Flat.minkQ (C.pt : 𝕄))) ∧
        ∀ᶠ y in 𝓝 x, y ∉ B.sing → ∀ a ∈ B.atlas, y ∈ a.chart.source → Causal.Flat.minkQ (a.lift y) = N y := by
  obtain ⟨L, _, C, Δ, φ, hxφ, hφ⟩ := hB.2.2 x hx
  haveI := C.nonempty
  have hi : B.toSingular.IsIso Δ.suspStructure φ := by
    rw [← Δ.toSingular_liftedSusp]; exact hφ.isIso
  obtain ⟨N, hN, hN0, hN1⟩ := exists_minkQ_liftedSusp Δ
  have hp := (hφ.1 x hxφ).2 hx
  have key : Tendsto (fun y => N (φ y)) (𝓝 x) (𝓝 (Causal.Flat.minkQ (C.pt : 𝕄))) := by
    rw [← hN0 _ hp]; exact hN.continuousAt.tendsto.comp (φ.continuousAt hxφ)
  have key' : ∀ᶠ y in 𝓝 x, y ∉ B.sing → ∀ a ∈ B.atlas, y ∈ a.chart.source → Causal.Flat.minkQ (a.lift y) = N (φ y) := by
    filter_upwards [φ.open_source.mem_nhds hxφ] with y hy hys a ha hya
    have h1 : φ y ∉ Δ.liftedSusp.sing := fun h => hys ((hφ.1 y hy).1 h)
    have h2 : φ y ∈ support (LiftedChart.chart '' Δ.liftedSusp.atlas) := by rw [Δ.liftedSusp.support_eq]; exact h1
    obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := mem_support.1 h2
    obtain ⟨g, hg⟩ := hφ.2 y hy hys a ha hya b hb hyb
    rw [← hN1 b hb _ hyb, hg.self_of_nhds, g.2.1]
  rcases hp with h0 | h0
  · exact ⟨L, _, C, ⟨Δ, φ, hxφ, hi, h0⟩, _, key, key'⟩
  · refine ⟨L, _, C.antipode, SingularHSStructure.isApexLink_antipode_of_south Δ hxφ hi (BiSusp.eq_south_of_ht h0), _, ?_, key'⟩
    have : Causal.Flat.minkQ ((C.antipode.pt : HS 2) : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) := by
      rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]
    rw [this]; exact key

theorem exists_devV_change (t : SideTriangle) (k l : Fin 3) {y : Dbl} (hy : y ∈ U k ∩ U l) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ z in 𝓝 y, t.devV l z = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.devV k z) := by
  by_cases hkl : k = l
  · subst hkl
    exact ⟨1, Eventually.of_forall fun z => rfl⟩
  rcases lt_or_gt_of_ne (height_ne_zero_of_mem_U hkl hy.1 hy.2) with h | h
  · refine ⟨t.chg k l, ?_⟩
    filter_upwards [(isOpen_lt continuous_height continuous_const).mem_nhds h] with z hz
    have hz : ¬ 0 ≤ height z := not_le.2 hz
    rw [devV, devV, if_neg hz, if_neg hz]
    show _ = (t.σ l * t.σ k) (t.σ k (t.foldV z))
    rw [LinearEquiv.mul_apply, t.σ_σ]
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_lt continuous_const continuous_height).mem_nhds h] with z hz
    have hz : 0 ≤ height z := le_of_lt hz
    rw [devV, devV, if_pos hz, if_pos hz]; rfl

theorem minkQ_devV (t : SideTriangle) (k : Fin 3) (y : Dbl) : Causal.Flat.minkQ (t.devV k y) = Causal.Flat.minkQ (t.foldV y) := by
  unfold devV
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

theorem continuousAt_devV (t : SideTriangle) {k : Fin 3} {y : Dbl} (hy : y ∈ U k) : ContinuousAt (t.devV k) y := by
  have h : ContinuousOn (t.devV k) (U k) := by
    rw [continuousOn_iff_continuous_restrict]
    refine Continuous.if_le (t.continuous_foldV.comp continuous_subtype_val) (((t.continuous_σ k).comp t.continuous_foldV).comp continuous_subtype_val)
      continuous_const (continuous_height.comp continuous_subtype_val) fun z hz => ?_
    obtain ⟨j, hj⟩ := (height_eq_zero_iff (z : Dbl)).1 hz.symm
    obtain rfl := eq_of_mem_U z.2 hj
    refine (t.σ_of_minkB_eq_zero ?_).symm
    rw [← t.μ_eq_zero_iff, t.μ_foldV]; exact hj
  exact h.continuousAt ((isOpen_U k).mem_nhds hy)

/-- **The lifts of the double**: for every lifted structure `B` of the double of `T`, every chart is a side chart, and its lift is
`ρ(y)` times the vector `devV k y` of the side chart, with one continuous `ρ > 0` on all of `Σ`, the vertices included. -/
theorem exists_factor (T : HSTriangle) {B : LiftedSingularHSStructure Dbl} (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) :
    ∃ ρ : Dbl → ℝ≥0, Continuous ρ ∧ (∀ y, 0 < ρ y) ∧ ∀ a ∈ B.atlas, ∃ k, a.chart = T.devK k ∧
      ∀ y ∈ U k, a.lift y = ((ρ y : ℝ≥0) : ℝ) • T.devV k y := by
  have hat : ∀ a ∈ B.atlas, ∃ k, T.devK k = a.chart := fun a ha => by
    have : a.chart ∈ T.double.atlas := by rw [← hB]; exact ⟨a, ha, rfl⟩
    exact this
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  -- the factor of one chart
  let R : LiftedChart Dbl → Fin 3 → Dbl → ℝ := fun a k y => ‖a.lift y‖ / ‖T.devV k y‖
  have hR0 : ∀ a k, T.devK k = a.chart → ∀ y ∈ U k, 0 < R a k y ∧ a.lift y = R a k y • T.devV k y := fun a k hk y hy => by
    have hs : y ∈ a.chart.source := by rw [← hk, T.devK_source]; exact hy
    have h1 := norm_pos_iff.2 (a.lift_ne y hs)
    have h2 := norm_pos_iff.2 (T.devV_ne_zero k y)
    refine ⟨div_pos h1 h2, ?_⟩
    have h3 := a.lift_eq y hs
    rw [← hk, T.devK_apply hy, T.coe_devRay, smul_smul, ← div_eq_mul_inv] at h3
    exact h3
  have hRc : ∀ a k, T.devK k = a.chart → ∀ y ∈ U k, ContinuousAt (R a k) y := fun a k hk y hy => by
    have hs : y ∈ a.chart.source := by rw [← hk, T.devK_source]; exact hy
    exact (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds hs)).norm.div (continuousAt_devV _ hy).norm
      (norm_ne_zero_iff.2 (T.devV_ne_zero k y))
  have huniq : ∀ a ∈ B.atlas, ∀ b ∈ B.atlas, ∀ k l, T.devK k = a.chart → T.devK l = b.chart → ∀ y ∈ U k ∩ U l, R a k y = R b l y := by
    intro a ha b hb k l hk hl y hy
    have hsa : y ∈ a.chart.source := by rw [← hk, T.devK_source]; exact hy.1
    have hsb : y ∈ b.chart.source := by rw [← hl, T.devK_source]; exact hy.2
    obtain ⟨g, hg⟩ := B.compatible a ha b hb y ⟨hsa, hsb⟩
    obtain ⟨g', hg'⟩ := exists_devV_change T.toSideTriangle k l hy
    have hgg : g = g' := by
      refine HypExpDisc.lorentz_eq_of_eventually (σ := T.devK k y) ?_
      rw [← (T.devK k).map_nhds_eq (by rw [T.devK_source]; exact hy.1), eventually_map]
      filter_upwards [hg, hg', ((isOpen_U k).inter (isOpen_U l)).mem_nhds hy] with z z1 z2 z3
      have w1 := hR0 a k hk z z3.1
      have w2 := hR0 b l hl z z3.2
      rw [w2.2, w1.2, z2, map_smul] at z1
      rw [T.devK_apply z3.1, devRay, hs_smul_def, hs_smul_def, DSTriangle.linRaySmul_ray _ (T.devV_ne_zero k z),
        DSTriangle.linRaySmul_ray _ (T.devV_ne_zero k z)]
      show DSTriangle.ray ((g : 𝕄 ≃ₗ[ℝ] 𝕄) _) = DSTriangle.ray ((g' : 𝕄 ≃ₗ[ℝ] 𝕄) _)
      rw [← ray_smul w1.1, ← z1, ray_smul w2.1]
    subst hgg
    have w1 := hR0 a k hk y hy.1
    have w2 := hR0 b l hl y hy.2
    have := hg.self_of_nhds
    rw [w2.2, w1.2, hg'.self_of_nhds, map_smul] at this
    exact (smul_left_injective ℝ ((LinearEquiv.map_ne_zero_iff (g : 𝕄 ≃ₗ[ℝ] 𝕄)).2 (T.devV_ne_zero k y)) this).symm
  have hcov : ∀ y, y ∉ range vertex → ∃ a ∈ B.atlas, ∃ k, T.devK k = a.chart ∧ y ∈ U k := fun y hy => by
    have h2 : y ∈ support (LiftedChart.chart '' B.atlas) := by rw [B.support_eq, hsing]; exact hy
    obtain ⟨_, ⟨a, ha, rfl⟩, hya⟩ := mem_support.1 h2
    obtain ⟨k, hk⟩ := hat a ha
    exact ⟨a, ha, k, hk, by rwa [← hk, T.devK_source] at hya⟩
  haveI : Nonempty (LiftedChart Dbl) := by
    obtain ⟨k, hk⟩ := interior_K_nonempty
    have hk' := (mem_interior_K_iff k).1 hk
    obtain ⟨a, -⟩ := hcov (mkD k 0) (by
      rintro ⟨i, hi⟩
      have h1 : ∃ j : Fin 3, j ≠ i := ⟨i + 1, by fin_cases i <;> decide⟩
      obtain ⟨j, hj⟩ := h1
      have h2 := bary_mkD (interior_subset hk) 0 j
      rw [← hi, bary_vertex, if_neg hj] at h2
      exact (hk' j).ne h2)
    exact ⟨a⟩
  choose! α hα κ' hκ hU using hcov
  let R₀ : Dbl → ℝ := fun y => R (α y) (κ' y) y
  have hR₀ : ∀ a ∈ B.atlas, ∀ k, T.devK k = a.chart → ∀ y ∈ U k, R₀ y = R a k y := fun a ha k hk y hy => by
    have hv := (exists_mem_U_iff y).1 ⟨k, hy⟩
    exact huniq _ (hα y hv) a ha _ k (hκ y hv) hk y ⟨hU y hv, hy⟩
  -- the limits at the vertices
  have hlim : ∀ i, ∃ c : ℝ, 0 < c ∧ Tendsto R₀ (𝓝[≠] (vertex i)) (𝓝 c) := fun i => by
    have hi : vertex i ∈ B.sing := hsing ▸ mem_range_self i
    obtain ⟨L, _, C, hC, N, hN, hN'⟩ := tendsto_minkQ_lift hB' hi
    rw [hB] at hC
    have hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := minkQ_lt_zero_of_mem_hypPiece
      ((SingularHSStructure.mem_singPiece_hypPiece_iff.1 (T.vertex_mem_singPiece i)).2 L inferInstance C hC)
    refine ⟨√(-Causal.Flat.minkQ (C.pt : 𝕄)), Real.sqrt_pos.2 (by linarith), ?_⟩
    have hf : ContinuousAt (fun y => Causal.Flat.minkQ (T.foldV y)) (vertex i) :=
      (Causal.Flat.continuous_minkQ.comp T.continuous_foldV).continuousAt
    have hfi : Causal.Flat.minkQ (T.foldV (vertex i)) = -1 := by rw [T.foldV_vertex, T.v_unit]
    have h1 : Tendsto (fun y => √(N y / Causal.Flat.minkQ (T.foldV y))) (𝓝 (vertex i)) (𝓝 √(-Causal.Flat.minkQ (C.pt : 𝕄))) := by
      have h2 : Tendsto (fun y => Causal.Flat.minkQ (T.foldV y)) (𝓝 (vertex i)) (𝓝 (-1)) := hfi ▸ hf.tendsto
      have := (hN.div h2 (by norm_num)).sqrt
      rwa [div_neg, div_one] at this
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    have hr : ∀ᶠ y in 𝓝[≠] (vertex i), y ∉ range vertex := by
      have : ((range vertex) \ {vertex i})ᶜ ∈ 𝓝 (vertex i) :=
        (((finite_range vertex).subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y h1 h2 h3
      exact h1 ⟨h3, h2⟩
    have hneg : ∀ᶠ y in 𝓝 (vertex i), Causal.Flat.minkQ (T.foldV y) < 0 := 
      hf.eventually (gt_mem_nhds (show Causal.Flat.minkQ (T.foldV (vertex i)) < 0 by rw [hfi]; norm_num))
    filter_upwards [hr, mem_nhdsWithin_of_mem_nhds hN', mem_nhdsWithin_of_mem_nhds hneg] with y h1 h2 h3
    obtain ⟨p1, p2⟩ := hR0 _ _ (hκ y h1) y (hU y h1)
    have h4 := h2 (hsing ▸ h1) _ (hα y h1) (by rw [← hκ y h1, T.devK_source]; exact hU y h1)
    rw [← h4, p2, Causal.Flat.minkQ_smul, minkQ_devV, mul_div_assoc, div_self h3.ne, mul_one, Real.sqrt_sq p1.le]
  choose c hc0 hc using hlim
  classical
  let ρ : Dbl → ℝ := fun y => if h : ∃ i, vertex i = y then c h.choose else R₀ y
  have hρv : ∀ i, ρ (vertex i) = c i := fun i => by
    have h : ∃ j, vertex j = vertex i := ⟨i, rfl⟩
    show (if h : ∃ j, vertex j = vertex i then c h.choose else _) = _
    rw [dif_pos h, vertex_injective h.choose_spec]
  have hρr : ∀ y, y ∉ range vertex → ρ y = R₀ y := fun y hy => dif_neg hy
  have hρ0 : ∀ y, 0 < ρ y := fun y => by
    by_cases hy : y ∈ range vertex
    · obtain ⟨i, rfl⟩ := hy; rw [hρv]; exact hc0 i
    · rw [hρr y hy]; exact (hR0 _ _ (hκ y hy) y (hU y hy)).1
  have hρc : Continuous ρ := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y ∈ range vertex
    · obtain ⟨i, rfl⟩ := hy
      rw [continuousAt_iff_punctured_nhds, hρv]
      refine (hc i).congr' ?_
      have : ((range vertex) \ {vertex i})ᶜ ∈ 𝓝 (vertex i) :=
        (((finite_range vertex).subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
      filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with y h1 h2
      exact (hρr y fun h3 => h1 ⟨h3, h2⟩).symm
    · refine (hRc _ _ (hκ y hy) y (hU y hy)).congr ?_
      filter_upwards [(isOpen_U _).mem_nhds (hU y hy)] with z hz
      rw [hρr z ((exists_mem_U_iff z).1 ⟨_, hz⟩), hR₀ _ (hα y hy) _ (hκ y hy) z hz]
  refine ⟨fun y => ⟨ρ y, (hρ0 y).le⟩, hρc.subtype_mk _, fun y => hρ0 y, fun a ha => ?_⟩
  obtain ⟨k, hk⟩ := hat a ha
  refine ⟨k, hk.symm, fun y hy => ?_⟩
  show _ = ρ y • _
  rw [hρr y ((exists_mem_U_iff y).1 ⟨k, hy⟩), hR₀ a ha k hk y hy]
  exact (hR0 a k hk y hy).2

end Factor

/-! ## 3. The static time and the distance to the line, on `e(Σ)` and in `𝒫_θ` -/

section Coord

/-- **The static time** of the point of `ũAdS₃` over a vector `v` of `ℝ^{1,2}` at `p₀`. -/
def tm (v : 𝕄) : ℝ := (adsConeLift 1 v).angle

/-- **The distance to the static line** of the point of `ũAdS₃` over a vector `v` at `p₀`, in the conformal static metric. -/
def rd (v : 𝕄) : ℝ := Real.arctan ‖(adsConeLift 1 v).space‖

theorem continuous_tm : Continuous tm := continuous_angle.comp (continuous_adsConeLift 1)

theorem continuous_rd : Continuous rd := Real.continuous_arctan.comp (continuous_space.comp (continuous_adsConeLift 1)).norm

theorem tm_congr {u v : 𝕄} (h1 : u.1 = v.1) (h2 : ‖u.2‖ = ‖v.2‖) : tm u = tm v := (adsConeLift_congr h1 h2).1

theorem rd_congr {u v : 𝕄} (h1 : u.1 = v.1) (h2 : ‖u.2‖ = ‖v.2‖) : rd u = rd v := congrArg Real.arctan (adsConeLift_congr h1 h2).2

theorem rd_nonneg (v : 𝕄) : 0 ≤ rd v := Real.arctan_nonneg.2 (norm_nonneg _)

theorem rd_zero : rd 0 = 0 := by
  rw [rd, adsConeLift_space, smul_eq_zero_of_right _ (show (0 : 𝕄).2 = 0 from rfl), norm_zero, Real.arctan_zero]

theorem tm_zero : tm 0 = 0 := by
  have h := (abs_angle_le_iff (0 : 𝕄)).2 (by simp [Causal.Flat.minkQ])
  change |tm 0| ≤ rd 0 at h
  rw [rd_zero] at h
  exact abs_nonpos_iff.1 h

/-- A past time-like vector is over the open past cone. -/
theorem rd_lt_neg_tm {v : 𝕄} (h : Causal.Flat.IsFutureTimelike (-v)) : rd v < -tm v := by
  have hv1 : v.1 < 0 := by have := h.1; rw [Prod.fst_neg] at this; linarith
  have hQ : Causal.Flat.minkQ v < 0 := by have := h.2; rwa [Causal.Flat.minkQ_neg] at this
  have h1 : rd v < |tm v| := by
    by_contra hn
    exact absurd ((abs_angle_le_iff v).1 (not_lt.1 hn)) (not_le.2 hQ)
  have h2 : tm v < 0 := by
    show Real.arccos 1 + Complex.arg _ < 0
    rw [Real.arccos_one, zero_add, Complex.arg_neg_iff]
    exact mul_neg_of_pos_of_neg (kStrM_pos _) hv1
  rwa [abs_of_neg h2] at h1

/-- The frame of the pole. -/
def poleFrame : TFrame (HS.pole 2) where
  A := 1
  κ := 1
  hκ := one_ne_zero
  hp := by rw [one_smul]; rfl

theorem poleFrame_co (v : 𝕄) : poleFrame.co v = v := by
  show (((1 : Causal.Flat.lorentz 2)⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v
  rw [inv_one]; rfl

variable {θ : ℝ} [Fact (0 < θ)]

theorem suspDev_coneApex (q : (ℝ × Icc (0 : ℝ) Real.pi) × ℝ≥0) : ((coneApexDevData θ).suspDev q).1 = (q.2 : ℝ) * Real.cos q.1.2 ∧
    ‖((coneApexDevData θ).suspDev q).2‖ = (q.2 : ℝ) * Real.sin q.1.2 := by
  have h0 : 0 ≤ Real.sin q.1.2 := Real.sin_nonneg_of_nonneg_of_le_pi q.1.2.2.1 q.1.2.2.2
  constructor
  · show (q.2 : ℝ) * (Real.cos q.1.2 * 1 + Real.sin q.1.2 * 0) = _
    ring
  · show ‖(q.2 : ℝ) • (Real.cos q.1.2 • (0 : EuclideanSpace ℝ (Fin 2)) + Real.sin q.1.2 • Complex.orthonormalBasisOneI.repr (Circle.exp _ : ℂ))‖ = _
    rw [smul_zero, zero_add, norm_smul, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_of_nonneg q.2.coe_nonneg, Real.norm_of_nonneg h0]

/-- **`e(Σ_θ)` in `𝒫_θ`, with the coordinates**: `GX.SurgeryKey.exists_particle_embedding` for `Σ_θ = 𝔢(ℝ/θℤ)`; the point `[x, r]` has the static time and
the distance to the line of every vector of time coordinate `r cos h`, of space norm `r sin h`, `h` the angle of `x` from the future apex. -/
theorem exists_modelEmbedding : ∃ j : Susp (BiSusp (AddCircle θ)) → ParticleSpace θ,
    ((coneApexDevData θ).liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp (AddCircle θ)))), j x = (0, apex)) ∧ range j = coneDomain θ ∧
      ∀ (x : BiSusp (AddCircle θ)) (r : ℝ≥0) (v : 𝕄), v.1 = (r : ℝ) * Real.cos (BiSusp.ht x) → ‖v.2‖ = (r : ℝ) * Real.sin (BiSusp.ht x) →
        (j (Susp.mk (x, r))).1 = tm v ∧ rad (j (Susp.mk (x, r))).2 = rd v := by
  set Δ := coneApexDevData θ
  obtain ⟨Φ, c, hc, hΦ, hΦ1, hΦi, -, hcone⟩ := Δ.exists_angle poleFrame
  have hcθ : θ = |c| := coneAngle_coneApexCircle.symm.trans hcone
  obtain ⟨j, h1, h2, h3⟩ := exists_openEmbedding Δ poleFrame hΦ hΦ1 hΦi hcθ Fact.out hc
  have key : ∀ (x : BiSusp (AddCircle θ)) (r : ℝ≥0) (v : 𝕄), v.1 = (r : ℝ) * Real.cos (BiSusp.ht x) → ‖v.2‖ = (r : ℝ) * Real.sin (BiSusp.ht x) →
        (j (Susp.mk (x, r))).1 = tm v ∧ rad (j (Susp.mk (x, r))).2 = rd v := fun x r v hv1 hv2 => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have e : Susp.mk (BiSusp.mk (Δ.E s) t, r) = Δ.suspPt ((s, t), r) := rfl
    have hf : frameVec Δ poleFrame ((s, t), r) = Δ.suspDev ((s, t), r) := poleFrame_co _
    obtain ⟨k1, k2⟩ := suspDev_coneApex (θ := θ) ((s, t), r)
    rw [e, h3]
    constructor
    · show tm (frameVec Δ poleFrame _) = _
      rw [hf]; exact tm_congr (k1.trans hv1.symm) (k2.trans hv2.symm)
    · show rad (SphHemiCone.mk _) = _
      rw [rad_mk]
      show rd (frameVec Δ poleFrame _) = _
      rw [hf]; exact rd_congr (k1.trans hv1.symm) (k2.trans hv2.symm)
  refine ⟨j, isIsometricEmbedding_of_coord Δ poleFrame hΦ hc h1 h3, fun x hx => ?_, h2, key⟩
  obtain ⟨⟨x, r⟩, rfl⟩ := Susp.mk_surjective x
  obtain rfl : r = 0 := hx
  obtain ⟨k1, k2⟩ := key x 0 0 (by simp) (by simp)
  exact Prod.ext (k1.trans tm_zero) (rad_eq_zero.1 (k2.trans rd_zero))

/-- Near every point of a suspension there are points at an angle from the apex other than `π/4`, `3π/4`. -/
theorem frequently_cos_ne {L : Type*} [TopologicalSpace L] (x : BiSusp L) : ∃ᶠ x' in 𝓝 x, Real.cos (BiSusp.ht x') ^ 2 ≠ Real.sin (BiSusp.ht x') ^ 2 := by
  have hπ := Real.pi_pos
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  by_cases h : Real.cos (t : ℝ) ^ 2 = Real.sin (t : ℝ) ^ 2
  · -- move towards `π/2`
    let f : ℝ → Icc (0 : ℝ) Real.pi := fun ε => projIcc 0 Real.pi hπ.le ((t : ℝ) + ε * (Real.pi / 2 - t))
    have hf : Continuous f := continuous_projIcc.comp (by fun_prop)
    have hf0 : f 0 = t := by
      show projIcc 0 Real.pi hπ.le ((t : ℝ) + 0 * _) = t
      rw [zero_mul, add_zero, projIcc_val]
    have hg : Continuous fun ε => BiSusp.mk σ (f ε) := BiSusp.continuous_mk'.comp (continuous_const.prodMk hf)
    have ht : Tendsto (fun ε => BiSusp.mk σ (f ε)) (𝓝[>] 0) (𝓝 (BiSusp.mk σ t)) := by
      have := (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [hf0] at this
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    have hm : (t : ℝ) + ε * (Real.pi / 2 - t) ∈ Icc 0 Real.pi := by
      obtain ⟨h1, h2⟩ := t.2
      constructor <;> nlinarith [hε.1, hε.2]
    rw [BiSusp.ht_mk, show ((f ε : Icc (0 : ℝ) Real.pi) : ℝ) = _ from congrArg Subtype.val (projIcc_of_mem hπ.le hm)]
    intro h'
    have h1 : Real.cos (2 * (t : ℝ)) = 0 := by rw [Real.cos_two_mul']; linarith
    have h2 : Real.cos (2 * ((t : ℝ) + ε * (Real.pi / 2 - t))) = 0 := by rw [Real.cos_two_mul']; linarith
    have h3 : 2 * ((t : ℝ) + ε * (Real.pi / 2 - t)) = 2 * t + ε * (Real.pi - 2 * t) := by ring
    rw [h3, Real.cos_add, h1, zero_mul, zero_sub, neg_eq_zero] at h2
    have h4 : Real.sin (2 * (t : ℝ)) ≠ 0 := fun h5 => by have := Real.sin_sq_add_cos_sq (2 * (t : ℝ)); rw [h1, h5] at this; norm_num at this
    have h5 := (mul_eq_zero.1 h2).resolve_left h4
    have h6 : Real.pi - 2 * (t : ℝ) ≠ 0 := fun h7 => by
      rw [show 2 * (t : ℝ) = Real.pi by linarith, Real.cos_pi] at h1; norm_num at h1
    have h7 : |ε * (Real.pi - 2 * (t : ℝ))| < Real.pi := by
      rw [abs_mul, abs_of_pos hε.1]
      have : |Real.pi - 2 * (t : ℝ)| ≤ Real.pi := abs_le.2 ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
      nlinarith [hε.1, hε.2, abs_nonneg (Real.pi - 2 * (t : ℝ))]
    rw [Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 h7).1 (abs_lt.1 h7).2] at h5
    exact (mul_ne_zero hε.1.ne' h6) h5
  · exact fun hn => hn.self_of_nhds h

end Coord

/-! ## 4. `e(Σ)` less the cone on the side `[v₁, v₂]`, read in `𝒫_θ` -/

section Model

/-- The Euclidean norm of a vector of `ℝ^{1,2}`. -/
def eu (v : 𝕄) : ℝ := √(v.1 ^ 2 + ‖v.2‖ ^ 2)

theorem continuous_eu : Continuous eu := by unfold eu; fun_prop

theorem eu_pos {v : 𝕄} (h : v ≠ 0) : 0 < eu v := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h0 => h ?_)
  have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖]
  have h2 : ‖v.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg ‖v.2‖]
  exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h1) (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))

/-- **What is used of `e(Σ)`**, `Σ` the double of the triangle `T`, `B` its lifts: `J` reads `e(Σ)`, less the cone on the side
`[v₁, v₂]`, in `𝒫_θ`; `V : e(Σ) → ℝ^{1,2}` is continuous on all of `e(Σ)`, and the static time and the distance to the line of
`J z` are those of `V z`. The image of `J` is `coneDomain θ` less a closed cone in the past of `(0, c)`. On the ray over `y`, `V` is
`r ρ(y) g(fold y)`, one `g ∈ SO₀(1,2)`, `ρ` the factor of the lifts. `disc`: the cone left out is the one on a compact disc `D` of
`ℍ²₋(Σ_θ)`, the past apex in it, by an isometric embedding `j` of `e(Σ_θ)` in `𝒫_θ`. -/
structure IsFoldModel (T : HSTriangle) (B : LiftedSingularHSStructure Dbl) {θ : ℝ} [Fact (0 < θ)]
    (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄) : Prop where
  iso : (B.kSuspStructure (-1)).IsIso (particleStructure θ) J
  source : J.source = suspCone {y | 0 < bary y 0}
  target : J.target ⊆ coneDomain θ
  apex_notMem : ((0 : ℝ), (apex : SphHemiCone θ)) ∉ J.target
  past : ∀ w ∈ coneDomain θ, w ∉ J.target → w = (0, apex) ∨ rad w.2 < -w.1
  disc : ∃ (j : Susp (BiSusp (AddCircle θ)) → ParticleSpace θ) (D : Set (BiSusp (AddCircle θ))),
    ((coneApexDevData θ).liftedSusp.kSuspStructure (-1)).IsIsometricEmbedding (particleStructure θ) j ∧
      (∀ x ∈ (Susp.O : Set (Susp (BiSusp (AddCircle θ)))), j x = (0, apex)) ∧ range j = coneDomain θ ∧ IsCompact D ∧
      D ⊆ (coneApexDevData θ).suspStructure.hypPart false ∧ BiSusp.south (AddCircle θ) ∈ D ∧
      Nonempty (D ≃ₜ Metric.closedBall (0 : ℂ) 1) ∧ J.target = j '' suspCone Dᶜ
  cont : Continuous V
  vertex : ∀ x ∈ (Susp.O : Set (Susp Dbl)), V x = 0
  coord : ∀ z ∈ J.source, (J z).1 = tm (V z) ∧ rad (J z).2 = rd (V z)
  lifts : ∃ (g : Causal.Flat.lorentz 2) (ρ : Dbl → ℝ≥0), (∀ y, 0 < ρ y) ∧
    (∀ y r, V (Susp.mk (y, r)) = ((r * ρ y : ℝ≥0) : ℝ) • (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)) ∧
    ∀ a ∈ B.atlas, ∃ k, a.chart = T.devK k ∧ ∀ y ∈ U k, a.lift y = ((ρ y : ℝ≥0) : ℝ) • T.devV k y

/-- A radial vector field on a compact `S` is continuous on the suspension, the vertex included. -/
theorem continuous_radialField {S : Type*} [TopologicalSpace S] [CompactSpace S] {W : S → 𝕄} (hW : Continuous W) :
    Continuous fun z : Susp S => (z.r : ℝ) • W z.dir := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ (Susp.O : Set (Susp S))
  · obtain ⟨M, hM⟩ := (isCompact_range hW).isBounded.exists_norm_le
    have h0 : (z.r : ℝ) • W z.dir = 0 := by rw [show z.r = 0 from hz, NNReal.coe_zero, zero_smul]
    show Tendsto _ _ (𝓝 ((z.r : ℝ) • W z.dir))
    rw [h0]
    have h1 : Tendsto (fun z' : Susp S => (z'.r : ℝ) * M) (𝓝 z) (𝓝 0) := by
      have hc : Continuous fun z' : Susp S => (z'.r : ℝ) * M := (NNReal.continuous_coe.comp Susp.continuous_r).mul continuous_const
      have := hc.tendsto z
      rwa [show ((z.r : ℝ≥0) : ℝ) * M = 0 by rw [show z.r = 0 from hz, NNReal.coe_zero, zero_mul]] at this
    refine squeeze_zero_norm (fun z' => ?_) h1
    rw [norm_smul, Real.norm_of_nonneg z'.r.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (hM _ (mem_range_self _)) z'.r.coe_nonneg
  · have hr := Susp.notMem_O_iff.1 hz
    exact (NNReal.continuous_coe.comp Susp.continuous_r).continuousAt.smul (hW.continuousAt.comp (Susp.continuousAt_dir hr))

/-- The square of the lifts of `Σ_θ = 𝔢(ℝ/θℤ)`. -/
theorem minkQ_lift_coneApex {θ : ℝ} [Fact (0 < θ)] (b : LiftedChart (BiSusp (AddCircle θ))) (hb : b ∈ (coneApexDevData θ).liftedSusp.atlas) :
    ∀ x ∈ b.chart.source, Causal.Flat.minkQ (b.lift x) = -Real.cos (BiSusp.ht x) ^ 2 + Real.sin (BiSusp.ht x) ^ 2 := by
  obtain ⟨c, W, hW, hl, rfl⟩ := hb
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  have h1 := hA.self_of_nhds
  rw [hs] at h1
  show Causal.Flat.minkQ (arcVec _ (W q.1) q.2) = _
  rw [h1, arcVec_gammaP_pt, (A : Causal.Flat.lorentz 2).2.1]
  obtain ⟨k1, k2⟩ := suspDev_coneApex (θ := θ) ((s, q.2), 1)
  have k3 : (coneApexDevData θ).suspDev ((s, q.2), 1) = arcVec (coneApexCircle θ).pt ((coneApexDevData θ).vlift s) q.2 := by
    show ((1 : ℝ≥0) : ℝ) • _ = _
    rw [NNReal.coe_one, one_smul]
  rw [k3, NNReal.coe_one, one_mul] at k1 k2
  show -(_ : ℝ) ^ 2 + ‖_‖ ^ 2 = _
  rw [k1, k2]; rfl

theorem exists_foldModel (T : HSTriangle) {B : LiftedSingularHSStructure Dbl} (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B)
    {θ : ℝ} [hθ0 : Fact (0 < θ)] (hθ : 2 * T.angle 0 = θ) : ∃ (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄), IsFoldModel T B J V := by
  subst hθ
  obtain ⟨ρ, hρ, hρ0, hlift⟩ := exists_factor T hB hB'
  obtain ⟨g, ψ, ⟨hs, hiso, -, hDc, hDh, hDs, hDb⟩, hfold, hout⟩ := T.exists_iso_fold
  obtain ⟨j, hjE, hjO, hjr, hjc⟩ := exists_modelEmbedding (θ := 2 * T.angle 0)
  have hjE' := hjE
  obtain ⟨jh, hj1, rfl, hj2⟩ := hjE'
  set Δ := coneApexDevData (2 * T.angle 0) with hΔ
  have hg0 : ∀ y, (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y) ≠ 0 := fun y => (LinearEquiv.map_ne_zero_iff _).2 (T.foldV_ne_zero y)
  have hgc : Continuous fun y => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y) :=
    (LinearMap.continuous_of_finiteDimensional ((g : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).comp T.continuous_foldV
  let m : Dbl → ℝ≥0 := fun y => ⟨eu ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)), (eu_pos (hg0 y)).le⟩
  have hm : Continuous m := (continuous_eu.comp hgc).subtype_mk _
  have hm0 : ∀ y, 0 < m y := fun y => eu_pos (hg0 y)
  have hR : Continuous fun y => ρ y * m y := hρ.mul hm
  have hR0 : ∀ y, 0 < ρ y * m y := fun y => mul_pos (hρ0 y) (hm0 y)
  -- the coordinates of the fold
  have hhv : ∀ y ∈ ψ.source, ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)).1 = (m y : ℝ) * Real.cos (BiSusp.ht (ψ y)) ∧
      ‖((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)).2‖ = (m y : ℝ) * Real.sin (BiSusp.ht (ψ y)) := fun y hy => by
    have h1 := hfold y hy
    obtain ⟨σ, t, ht⟩ := BiSusp.mk_surjective (ψ y)
    rw [← ht, foldC_mk] at h1
    rw [← ht, BiSusp.ht_mk]
    have hsin : 0 ≤ Real.sin (t : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2
    obtain ⟨c, hc, h2, h3⟩ := TorusPillow.coe_polarPt ‖σ‖ t
    rw [h1, fold, hs_smul_def, DSTriangle.linRaySmul_ray _ (T.foldV_ne_zero y), DSTriangle.coe_ray (hg0 y)] at h2 h3
    set w := (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y) with hw
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (hg0 y)
    have h4 : w.1 = (‖w‖ * c) * Real.cos t := by
      have h2 : ‖w‖⁻¹ * w.1 = c * Real.cos t := h2
      field_simp at h2; linarith
    have h5 : ‖w.2‖ = (‖w‖ * c) * Real.sin t := by
      have h3 := congrArg norm h3
      rw [Prod.smul_snd, norm_smul, norm_smul, TorusPillow.norm_dirE, mul_one, norm_inv, norm_norm, Real.norm_of_nonneg (mul_nonneg hc.le hsin)] at h3
      field_simp at h3; linarith
    have h6 : (m y : ℝ) = ‖w‖ * c := by
      show eu w = _
      rw [eu, h4, h5, show (‖w‖ * c * Real.cos t) ^ 2 + (‖w‖ * c * Real.sin t) ^ 2 = (‖w‖ * c) ^ 2 by
        have := Real.sin_sq_add_cos_sq (t : ℝ)
        linear_combination (‖w‖ * c) ^ 2 * this]
      exact Real.sqrt_sq (mul_pos hw0 hc).le
    rw [h6]; exact ⟨h4, h5⟩
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  -- the factor between the lifts
  have hread : ∀ y ∈ ψ.source, ∀ a ∈ B.atlas, y ∈ a.chart.source → ∀ b ∈ Δ.liftedSusp.atlas, ψ y ∈ b.chart.source →
      ∃ h : Causal.Flat.lorentz 2, ∀ᶠ y' in 𝓝 y, (((ρ y' * m y' : ℝ≥0) : ℝ≥0) : ℝ) • b.lift (ψ y') = (h : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y') := by
    intro y hy a ha hya b hb hyb
    have hys : y ∉ T.double.sing := by
      have h1 : y ∈ support (LiftedChart.chart '' B.atlas) := mem_support.2 ⟨a.chart, ⟨a, ha, rfl⟩, hya⟩
      rw [B.support_eq, hsing] at h1; exact h1
    have ha' : a.chart ∈ T.double.atlas := by rw [← hB]; exact ⟨a, ha, rfl⟩
    have hb' : b.chart ∈ Δ.suspStructure.atlas := by rw [← Δ.toSingular_liftedSusp]; exact ⟨b, hb, rfl⟩
    obtain ⟨h, hh⟩ := hiso.2 y hy hys _ ha' hya _ hb' hyb
    obtain ⟨k, hk, hkl⟩ := hlift a ha
    refine ⟨h, ?_⟩
    have hO : ∀ᶠ y' in 𝓝 y, y' ∈ ψ.source ∧ y' ∈ a.chart.source ∧ ψ y' ∈ b.chart.source := by
      filter_upwards [ψ.open_source.mem_nhds hy, a.chart.open_source.mem_nhds hya, (ψ.continuousAt hy).preimage_mem_nhds (b.chart.open_source.mem_nhds hyb)] with y' h1 h2 h3
      exact ⟨h1, h2, h3⟩
    let ν : Dbl → ℝ := fun y' => ‖(h : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y')‖ / ‖b.lift (ψ y')‖
    have hν : ∀ᶠ y' in 𝓝 y, 0 < ν y' ∧ (h : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y') = ν y' • b.lift (ψ y') := by
      filter_upwards [hh, hO] with y' h1 ⟨h2, h3, h4⟩
      have p1 := a.lift_ne y' h3
      have p2 := norm_pos_iff.2 (b.lift_ne _ h4)
      have p3 : (h : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y') ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 p1
      refine ⟨div_pos (norm_pos_iff.2 p3) p2, ?_⟩
      rw [a.chart_eq_rayNormalize h3 (HS.pole 2), b.chart_eq_rayNormalize h4 (HS.pole 2), lorentz_smul_rayNormalize h p1] at h1
      have h5 := congrArg Subtype.val h1
      rw [coe_rayNormalize _ (b.lift_ne _ h4), coe_rayNormalize _ p3] at h5
      show _ = (‖_‖ / ‖_‖) • _
      rw [div_eq_mul_inv, mul_smul, h5, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 p3), one_smul]
    have hνc : ∀ᶠ y' in 𝓝 y, ContinuousAt ν y' := by
      filter_upwards [hO] with y' ⟨h2, h3, h4⟩
      have k1 : ContinuousAt (fun z => (h : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift z)) y' :=
        (LinearMap.continuous_of_finiteDimensional ((h : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)).continuousAt.comp
          (a.continuousOn_lift.continuousAt (a.chart.open_source.mem_nhds h3))
      have k2 : ContinuousAt (fun z => b.lift (ψ z)) y' :=
        (b.continuousOn_lift.continuousAt (b.chart.open_source.mem_nhds h4)).comp (f := ψ) (ψ.continuousAt h2)
      exact k1.norm.div k2.norm (norm_ne_zero_iff.2 (b.lift_ne _ h4))
    filter_upwards [hν, hνc, hO, (hν.and hO).eventually_nhds] with y' h1 h2 ⟨h3, h4, h5⟩ h6
    rw [h1.2]
    congr 1
    have hf : ∃ᶠ z in 𝓝 y', Real.cos (BiSusp.ht (ψ z)) ^ 2 ≠ Real.sin (BiSusp.ht (ψ z)) ^ 2 := by
      have := frequently_cos_ne (ψ y')
      rwa [← ψ.map_nhds_eq h3, frequently_map] at this
    refine tendsto_nhds_unique_of_frequently_eq (f := fun z => (((ρ z * m z : ℝ≥0) : ℝ≥0) : ℝ)) (g := ν) (NNReal.continuous_coe.comp hR).continuousAt h2.tendsto ?_
    refine (hf.and_eventually h6).mono fun z hz => ?_
    obtain ⟨z1, ⟨z2, z3⟩, z4, z5, z6⟩ := hz
    have e1 := minkQ_lift_coneApex b hb _ z6
    have e2 : Causal.Flat.minkQ (a.lift z) = ((ρ z * m z : ℝ≥0) : ℝ) ^ 2 * Causal.Flat.minkQ (b.lift (ψ z)) := by
      have hzU : z ∈ U k := by rw [← T.devK_source, ← hk]; exact z5
      have e3 : Causal.Flat.minkQ (T.foldV z) = Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV z)) := (g.2.1 _).symm
      obtain ⟨e4, e5⟩ := hhv z z4
      have e6 : Causal.Flat.minkQ ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV z)) = -((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV z)).1 ^ 2 + ‖((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV z)).2‖ ^ 2 := rfl
      rw [hkl z hzU, Causal.Flat.minkQ_smul, minkQ_devV, e3, e6, e4, e5, e1, NNReal.coe_mul]
      ring
    have e7 : ν z ^ 2 * Causal.Flat.minkQ (b.lift (ψ z)) = Causal.Flat.minkQ (a.lift z) := by
      rw [← Causal.Flat.minkQ_smul, ← z3]; exact h.2.1 _
    have e8 : Causal.Flat.minkQ (b.lift (ψ z)) ≠ 0 := by rw [e1]; intro h0; exact z1 (by linarith)
    rw [e2] at e7
    have e9 := mul_right_cancel₀ e8 e7
    exact ((pow_left_inj₀ z2.le (NNReal.coe_nonneg _) two_ne_zero).1 e9).symm
  have hsg : ∀ y ∈ ψ.source, ψ y ∈ Δ.liftedSusp.sing ↔ y ∈ B.sing := fun y hy => by
    rw [hsing]; exact hiso.1 y hy
  have hJi := (isIso_suspPH hR hR0 (-1) hsg hread).trans hj2
  let W : Dbl → 𝕄 := fun y => ((ρ y : ℝ≥0) : ℝ) • (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)
  have hW : Continuous W := (NNReal.continuous_coe.comp hρ).smul hgc
  have hV : ∀ y r, ((Susp.mk (y, r)).r : ℝ) • W (Susp.mk (y, r)).dir = ((r * ρ y : ℝ≥0) : ℝ) • (g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y) := fun y r => by
    show (r : ℝ) • W _ = _
    rcases eq_zero_or_pos r with h | h
    · rw [h]; simp
    · rw [Susp.dir_mk_of_pos h, NNReal.coe_mul, mul_smul]
  have hjs : ∀ z, z ∈ jh.source := fun z => hj1 ▸ mem_univ z
  have hsrc : ((suspPH ψ hR hR0).trans jh).source = suspCone ψ.source := by
    rw [OpenPartialHomeomorph.trans_source, hj1, preimage_univ, inter_univ]; rfl
  have htgt : ∀ w, w ∈ ((suspPH ψ hR hR0).trans jh).target ↔ ∃ z ∈ suspCone ψ.target, jh z = w := fun w => by
    rw [OpenPartialHomeomorph.trans_target]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h2, jh.right_inv h1⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨jh.map_source (hjs z), ?_⟩
      show jh.symm (jh z) ∈ suspCone ψ.target
      rw [jh.left_inv (hjs z)]; exact hz
  have hO : Susp.mk (BiSusp.north _, 0) ∈ (Susp.O : Set (Susp (BiSusp (AddCircle (2 * T.angle 0))))) := rfl
  refine ⟨(suspPH ψ hR hR0).trans jh, fun z => (z.r : ℝ) • W z.dir, hJi, by rw [hsrc, hs], fun w hw => ?_, fun hw => ?_, fun w hw hwt => ?_, ?_,
    continuous_radialField hW, fun x hx => ?_, fun z hz => ?_, g, ρ, hρ0, hV, hlift⟩
  · obtain ⟨z, -, rfl⟩ := (htgt w).1 hw
    rw [← hjr]; exact mem_range_self z
  · obtain ⟨z, hz, hz'⟩ := (htgt _).1 hw
    rw [← hjO _ hO] at hz'
    have h1 := jh.injOn (hjs z) (hjs _) hz'
    obtain ⟨h2, -⟩ := LiftedSingularHSStructure.mem_suspCone_iff.1 hz
    rw [h1] at h2; exact lt_irrefl _ h2
  · rw [← hjr] at hw
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨⟨x, s⟩, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos s with h | h
    · exact Or.inl (hjO _ h)
    right
    have hx : x ∈ ψ.targetᶜ := fun hx => hwt ((htgt _).2 ⟨_, ⟨(x, s), ⟨hx, h⟩, rfl⟩, rfl⟩)
    obtain ⟨α, hα, hαx⟩ := (hout x).1 hx
    have h1 : Causal.Flat.IsFutureTimelike (-(foldC x : 𝕄)) := by
      set z := α 0 • (-T.v 0) + α 1 • T.v 1 + α 2 • T.v 2 with hz
      have hz' : z = ∑ i, (![-α 0, α 1, α 2] : Fin 3 → ℝ) i • T.v i := by rw [hz, Fin.sum_univ_three]; simp
      have hz0 : z ≠ 0 := fun h => by
        have := raySphere_ne_zero (foldC x)
        rw [hαx, h, map_zero] at this; exact this rfl
      have h2 := T.past_of_μ (z := z) (by rw [hz', T.μ_sum]; simpa using hα 0) (by rw [hz', T.μ_sum]; simpa using hα 1) (by rw [hz', T.μ_sum]; simpa using hα 2) hz0
      rw [hαx, ← map_neg]
      exact Causal.Flat.lorentz.isFutureTimelike_apply g.2 h2
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨c, hc, k2, k3⟩ := TorusPillow.coe_polarPt ‖σ‖ t
    have hsin : 0 ≤ Real.sin (t : ℝ) := Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2
    have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 h
    set v : 𝕄 := ((s : ℝ) / c) • (foldC (BiSusp.mk σ t) : 𝕄) with hv
    have v1 : v.1 = (s : ℝ) * Real.cos (BiSusp.ht (BiSusp.mk σ t)) := by
      show ((s : ℝ) / c) * (foldC (BiSusp.mk σ t) : 𝕄).1 = _
      rw [foldC_mk, k2, BiSusp.ht_mk]; field_simp
    have v2 : ‖v.2‖ = (s : ℝ) * Real.sin (BiSusp.ht (BiSusp.mk σ t)) := by
      show ‖((s : ℝ) / c) • (foldC (BiSusp.mk σ t) : 𝕄).2‖ = _
      rw [foldC_mk, k3, BiSusp.ht_mk, norm_smul, norm_smul, TorusPillow.norm_dirE, mul_one, Real.norm_of_nonneg (div_pos hs' hc).le,
        Real.norm_of_nonneg (mul_nonneg hc.le hsin)]
      field_simp
    obtain ⟨e1, e2⟩ := hjc _ s v v1 v2
    rw [e1, e2]
    refine rd_lt_neg_tm ?_
    rw [hv, ← smul_neg]
    refine ⟨mul_pos (div_pos hs' hc) h1.1, ?_⟩
    rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos (div_pos hs' hc) 2) h1.2
  · refine ⟨jh, ψ.targetᶜ, hjE, hjO, hjr, hDc, hDh, hDs, hDb, ?_⟩
    rw [compl_compl]
    ext w; exact htgt w
  · show (x.r : ℝ) • _ = _
    rw [show x.r = 0 from hx, NNReal.coe_zero, zero_smul]
  · rw [hsrc] at hz
    obtain ⟨⟨y, r⟩, ⟨h1, h2⟩, rfl⟩ := hz
    show (jh (suspPH ψ hR hR0 (Susp.mk (y, r)))).1 = tm (_ • _) ∧ rad (jh (suspPH ψ hR hR0 (Susp.mk (y, r)))).2 = rd (_ • _)
    rw [suspPH_mk hR hR0 (q := (y, r)) h2, hV]
    obtain ⟨e4, e5⟩ := hhv y h1
    refine hjc _ _ _ ?_ ?_
    · show ((r * ρ y : ℝ≥0) : ℝ) * ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)).1 = _
      rw [e4]; push_cast; ring
    · show ‖((r * ρ y : ℝ≥0) : ℝ) • ((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV y)).2‖ = _
      rw [norm_smul, e5, Real.norm_of_nonneg (NNReal.coe_nonneg _)]; push_cast; ring

/-- The vectors of bounded static time and distance form a compact set. -/
theorem isCompact_tm_rd {δ r : ℝ} (hδ : δ < Real.pi / 2) (hr : r < Real.pi / 2) : IsCompact {v : 𝕄 | |tm v| ≤ δ ∧ rd v ≤ r} := by
  have hπ := Real.pi_pos
  let K : Set (AdSCover 2) := toProd ⁻¹' (Icc (-δ) δ ×ˢ Metric.closedBall 0 (Real.tan r))
  have hK : IsCompact K := toProd.isCompact_preimage.2 (isCompact_Icc.prod (isCompact_closedBall _ _))
  have hKs : K ⊆ adsConeSheet 1 := fun w hw => by
    have h1 : |w.angle| ≤ δ := abs_le.2 hw.1
    refine ⟨by rw [Real.arccos_one, sub_zero]; linarith, ?_⟩
    have h2 : 0 < Real.cos w.angle := Real.cos_pos_of_mem_Ioo (abs_lt.1 (h1.trans_lt hδ))
    have h3 : (0 : ℝ) < 1 * (adsRad w.space * Real.cos w.angle) := by rw [one_mul]; exact mul_pos (adsRad_pos _) h2
    show -1 < 1 * (adsRad w.space * Real.cos w.angle)
    linarith
  have h1 : IsCompact ((adsConeHomeo (η := 1) (Or.inl rfl)).symm '' (Subtype.val ⁻¹' K)) :=
    ((Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hKs)).2 hK).image (adsConeHomeo (η := 1) (Or.inl rfl)).symm.continuous
  refine h1.of_isClosed_subset ((isClosed_le continuous_tm.abs continuous_const).inter (isClosed_le continuous_rd continuous_const)) fun v hv => ?_
  refine ⟨adsConeHomeo (Or.inl rfl) v, ⟨abs_le.1 hv.1, ?_⟩, Homeomorph.symm_apply_apply _ v⟩
  rw [mem_closedBall_zero_iff]
  have h2 : ‖(adsConeLift 1 v).space‖ = Real.tan (rd v) := (Real.tan_arctan _).symm
  show ‖(adsConeLift 1 v).space‖ ≤ _
  rw [h2]
  rcases hv.2.eq_or_lt with e | e
  · rw [e]
  · exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (rd_nonneg v) hr e).le

/-- **The closed tubes of `e(Σ)` are compact**: `{|t| ≤ δ, σ ≤ r}`, the vertex and the cone on `[v₁, v₂]` included. -/
theorem IsFoldModel.isCompact_tube {T : HSTriangle} {B : LiftedSingularHSStructure Dbl} {θ : ℝ} [Fact (0 < θ)] {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)}
    {V : Susp Dbl → 𝕄} (h : IsFoldModel T B J V) {δ r : ℝ} (hδ : δ < Real.pi / 2) (hr : r < Real.pi / 2) : IsCompact {z | |tm (V z)| ≤ δ ∧ rd (V z) ≤ r} := by
  obtain ⟨M, hM⟩ := (isCompact_tm_rd hδ hr).isBounded.exists_norm_le
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  -- `V` at radius `1` is bounded below
  have hc : Continuous fun y => ‖V (Susp.mk (y, 1))‖ := (h.cont.comp (Susp.continuous_mk.comp (continuous_id.prodMk continuous_const))).norm
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn ⟨HSTri.vertex 0, mem_univ _⟩ hc.continuousOn
  have hpos : ∀ y, 0 < ‖V (Susp.mk (y, 1))‖ := fun y => by
    rw [hV, one_mul]
    exact norm_pos_iff.2 (smul_ne_zero (NNReal.coe_pos.2 (hρ0 y)).ne' ((LinearEquiv.map_ne_zero_iff _).2 (T.foldV_ne_zero y)))
  have hK : IsCompact ((Susp.mk : Dbl × ℝ≥0 → Susp Dbl) '' (univ ×ˢ Icc 0 (Real.toNNReal (M / ‖V (Susp.mk (y₀, 1))‖)))) :=
    (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  refine hK.of_isClosed_subset ((isClosed_le (continuous_tm.comp h.cont).abs continuous_const).inter (isClosed_le (continuous_rd.comp h.cont) continuous_const)) fun z hz => ?_
  obtain ⟨⟨y, s⟩, rfl⟩ := Susp.mk_surjective z
  refine ⟨(y, s), ⟨mem_univ _, zero_le, ?_⟩, rfl⟩
  have h1 := hM _ hz
  have h2 : V (Susp.mk (y, s)) = (s : ℝ) • V (Susp.mk (y, 1)) := by
    rw [hV, hV, smul_smul, one_mul, NNReal.coe_mul]
  rw [h2, norm_smul, Real.norm_of_nonneg s.coe_nonneg] at h1
  have h3 : ‖V (Susp.mk (y₀, 1))‖ ≤ ‖V (Susp.mk (y, 1))‖ := hy₀ (mem_univ y)
  exact NNReal.le_toNNReal_of_coe_le ((le_div_iff₀ (hpos y₀)).2 ((mul_le_mul_of_nonneg_left h3 s.coe_nonneg).trans h1))

end Model

/-! ## 5. The gluing -/

section Glue

variable {M₁ : Type u} [TopologicalSpace M₁] {θ : ℝ} [hθ0 : Fact (0 < θ)]

/-- **The closed past cone of `p`** in the tube `{|t| < δ, σ < r}` of a chart `ψ₁` into `𝒫_θ`, `ψ₁ p = (0, c)`. -/
def pastCone (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (δ r : ℝ) : Set M₁ :=
  {z | z ∈ particleTube ψ₁ 0 δ r ∧ rad (ψ₁ z).2 ≤ -(ψ₁ z).1}

/-- **The cone `κ`** that is replaced: the points of the tube that `e(Σ) ∖ e([v₁, v₂])` does not reach. -/
def kapCone (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (δ r : ℝ) : Set M₁ :=
  {z | z ∈ particleTube ψ₁ 0 δ r ∧ ψ₁ z ∉ J.target}

/-- **`C₀`**, the part of `e(Σ)` that is put in the place of the tube: `{|t| < δ, σ < r}`, with the static time and the distance of `V`. -/
def piece (V : Susp Dbl → 𝕄) (δ r : ℝ) : Set (Susp Dbl) := {z | |tm (V z)| < δ ∧ rd (V z) < r}

variable {T : HSTriangle} {B : LiftedSingularHSStructure Dbl} {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄}
  {ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {δ r : ℝ}

theorem isOpen_piece (h : IsFoldModel T B J V) (δ r : ℝ) : IsOpen (piece V δ r) :=
  (isOpen_lt (continuous_tm.comp h.cont).abs continuous_const).inter (isOpen_lt (continuous_rd.comp h.cont) continuous_const)

omit hθ0 in
theorem isOpen_particleTube (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (δ r : ℝ) : IsOpen (particleTube ψ₁ 0 δ r) := by
  have h : IsOpen {w : ParticleSpace θ | |w.1 - 0| < δ ∧ rad w.2 < r} :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const)
  exact ψ₁.isOpen_inter_preimage h

omit hθ0 in
theorem mem_coneDomain_of_lt {w : ParticleSpace θ} (h : |w.1| < Real.pi / 2) : w ∈ coneDomain θ := by
  have hπ := Real.pi_pos
  refine ⟨by linarith, ?_⟩
  have h1 : 0 < Real.cos w.1 := Real.cos_pos_of_mem_Ioo (abs_lt.1 h)
  have h2 : 0 < Real.cos (rad w.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [rad_nonneg w.2], rad_lt _⟩
  linarith [div_pos h1 h2]

/-- **`κ` is in the closed past cone.** -/
theorem kapCone_subset (h : IsFoldModel T B J V) (hδ : δ ≤ Real.pi / 2) : kapCone ψ₁ J δ r ⊆ pastCone ψ₁ δ r := by
  rintro z ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  have h3 : |(ψ₁ z).1| < δ := by have := h1.2.1; rwa [sub_zero] at this
  rcases h.past _ (mem_coneDomain_of_lt (h3.trans_le hδ)) h2 with h4 | h4
  · rw [h4]; show rad apex ≤ -(0 : ℝ); rw [rad_eq_zero.2 rfl, neg_zero]
  · exact h4.le

/-- **`κ` is closed in `M₁′`**, if the closed past cone is. -/
theorem isOpen_diff_kapCone (h : IsFoldModel T B J V) (hδ : δ ≤ Real.pi / 2) {M' : Opens M₁} (hcl : IsOpen ((M' : Set M₁) \ pastCone ψ₁ δ r)) :
    IsOpen ((M' : Set M₁) \ kapCone ψ₁ J δ r) := by
  have h1 : (M' : Set M₁) \ kapCone ψ₁ J δ r = ((M' : Set M₁) \ pastCone ψ₁ δ r) ∪ (M' ∩ (particleTube ψ₁ 0 δ r ∩ (ψ₁.source ∩ ψ₁ ⁻¹' J.target))) := by
    ext z
    constructor
    · rintro ⟨h2, h3⟩
      by_cases h4 : z ∈ pastCone ψ₁ δ r
      · exact Or.inr ⟨h2, h4.1, h4.1.1, by by_contra h5; exact h3 ⟨h4.1, h5⟩⟩
      · exact Or.inl ⟨h2, h4⟩
    · rintro (⟨h2, h3⟩ | ⟨h2, h3, h4⟩)
      · exact ⟨h2, fun h4 => h3 (kapCone_subset h hδ h4)⟩
      · exact ⟨h2, fun h5 => h5.2 h4.2⟩
  rw [h1]
  exact hcl.union (M'.isOpen.inter ((isOpen_particleTube ψ₁ δ r).inter (ψ₁.isOpen_inter_preimage J.open_target)))

/-- **`M₂` is `(M₁′ ∖ κ) ∪ C₀`**: `i` and `k` are isometric embeddings of record of `M₁′ ∖ κ` and of `C₀`, that cover `M₂`, and two
points have the same image exactly when they correspond by `ψ₁` and `J`; `M₂` is a singular AdS spacetime, `p₀` its only interaction, every other singular point is on a time-like line. -/
structure IsCollision (A₁ : SingularKStructure (-1) M₁) (B : LiftedSingularHSStructure Dbl) (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ))
    (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (δ r : ℝ) (U : Opens M₁) (C₀ : Opens (Susp Dbl))
    {M₂ : Type u} [TopologicalSpace M₂] (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂) : Prop where
  spacetime : IsOneInteractionSpacetime A₂ p₀
  emb₁ : (A₁.restrictOpens U).IsIsometricEmbedding A₂ i
  emb₂ : ((B.kSuspStructure (-1)).restrictOpens C₀).IsIsometricEmbedding A₂ k
  cover : range i ∪ range k = univ
  glue : ∀ (u : U) (c : C₀), i u = k c ↔ (u : M₁) ∈ particleTube ψ₁ 0 δ r ∧ (c : Susp Dbl) ∈ J.source ∧ ψ₁ u = J c
  vertex : ∀ c : C₀, (c : Susp Dbl) ∈ (Susp.O : Set (Susp Dbl)) → k c = p₀

theorem isSingLinePointVia_of_isIso {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M} {A' : SingularKStructure κ N}
    {χ : OpenPartialHomeomorph M N} (hχ : A.IsIso A' χ) {z : M} (hz : z ∈ χ.source) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    (h : A'.IsSingLinePointVia (χ z) Δ) : A.IsSingLinePointVia z Δ := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  exact ⟨χ.trans φ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hz, h1⟩, h2, hχ.trans h3⟩

theorem isInteraction_of_isIso {κ : ℝ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularKStructure κ M} {A' : SingularKStructure κ N}
    {χ : OpenPartialHomeomorph M N} (hχ : A.IsIso A' χ) {z : M} (hz : z ∈ χ.source) (h : A.IsInteraction z) : A'.IsInteraction (χ z) := by
  rw [isInteraction_iff] at h ⊢
  refine ⟨(hχ.1 z hz).2 h.1, ?_⟩
  rintro ⟨-, L, _, C, Δ, h1⟩
  exact h.2 ⟨h.1, L, _, C, Δ, isSingLinePointVia_of_isIso hχ hz h1⟩

/-- **The gluing.** `M₁` a Hausdorff particle structure, `ψ₁` a chart into `𝒫_θ` whose target contains the open tube `{|t| < δ, σ < r}`,
`M' ⊇` the tube an open set in which `κ` is closed (`hU`: `M' ∖ κ` is open). The cone `κ` is replaced by the cone on `[v₁, v₂]`. -/
theorem exists_collision [T2Space M₁] {A₁ : SingularKStructure (-1) M₁} (hM : IsSingularAdSSpacetime M₁ A₁) (hA : A₁.IsParticleStructure)
    (hψ : A₁.IsIso (particleStructure θ) ψ₁) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (h : IsFoldModel T B J V)
    (hδ0 : 0 < δ) (hr0 : 0 < r) (hr : r ≤ Real.pi / 2) (htube : {w : ParticleSpace θ | |w.1| < δ ∧ rad w.2 < r} ⊆ ψ₁.target)
    {M' : Opens M₁} (hTM : particleTube ψ₁ 0 δ r ⊆ M') {U : Opens M₁} (hU : (U : Set M₁) = (M' : Set M₁) \ kapCone ψ₁ J δ r)
    {C₀ : Opens (Susp Dbl)} (hC₀ : (C₀ : Set (Susp Dbl)) = piece V δ r) :
    ∃ (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂),
      IsCollision A₁ B ψ₁ J δ r U C₀ A₂ i k p₀ := by
  have hUm : ∀ z, z ∈ U ↔ z ∈ M' ∧ ¬ (z ∈ particleTube ψ₁ 0 δ r ∧ ψ₁ z ∉ J.target) := fun z => by
    rw [← SetLike.mem_coe, hU]; rfl
  have hCm : ∀ z, z ∈ C₀ ↔ |tm (V z)| < δ ∧ rd (V z) < r := fun z => by rw [← SetLike.mem_coe, hC₀]; rfl
  let W : Opens (Susp Dbl) := C₀ ⊓ ⟨J.source, J.open_source⟩
  have hWC : W ≤ C₀ := inf_le_left
  have hWJ : ∀ z ∈ W, z ∈ J.source := fun z hz => hz.2
  have hJt : ∀ z ∈ W, J z ∈ ψ₁.target ∧ |(J z).1| < δ ∧ rad (J z).2 < r := fun z hz => by
    obtain ⟨h1, h2⟩ := h.coord z (hWJ z hz)
    obtain ⟨h3, h4⟩ := (hCm z).1 hz.1
    rw [← h1] at h3; rw [← h2] at h4
    exact ⟨htube ⟨h3, h4⟩, h3, h4⟩
  let F := J.trans ψ₁.symm
  have hF : ∀ z, F z = ψ₁.symm (J z) := fun z => rfl
  have hFs : (W : Set (Susp Dbl)) ⊆ F.source := fun z hz => by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨hWJ z hz, (hJt z hz).1⟩
  have hFt : ∀ z ∈ W, F z ∈ particleTube ψ₁ 0 δ r ∧ ψ₁ (F z) = J z := fun z hz => by
    obtain ⟨h1, h2, h3⟩ := hJt z hz
    have h4 : ψ₁ (F z) = J z := ψ₁.right_inv h1
    exact ⟨⟨ψ₁.map_target h1, by rw [h4, sub_zero]; exact h2, by rw [h4]; exact h3⟩, h4⟩
  have hFU : ∀ z ∈ W, F z ∈ U := fun z hz => by
    obtain ⟨h1, h2⟩ := hFt z hz
    exact (hUm _).2 ⟨hTM h1, fun h3 => h3.2 (by rw [h2]; exact J.map_source (hWJ z hz))⟩
  -- the overlap is not empty
  have hO : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  have hOC : ∀ x ∈ (Susp.O : Set (Susp Dbl)), x ∈ C₀ := fun x hx => by
    rw [hCm, h.vertex x hx, tm_zero, rd_zero, abs_zero]; exact ⟨hδ0, hr0⟩
  haveI : Nonempty C₀ := ⟨⟨_, hOC _ hO⟩⟩
  haveI : Nonempty W := by
    have hc : Continuous fun s : ℝ≥0 => Susp.mk (vertex 0, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
    obtain ⟨s, h1, h2⟩ := (((hc.tendsto 0).eventually (C₀.isOpen.mem_nhds (hOC _ hO))).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi (0 : ℝ≥0) ∈ 𝓝[>] 0)).exists
    exact ⟨⟨_, h1, by show _ ∈ J.source; rw [h.source]; exact ⟨(vertex 0, s), ⟨by show 0 < bary (vertex 0) 0; rw [bary_vertex, if_pos rfl]; exact one_pos, h2⟩, rfl⟩⟩⟩
  have h₁ := isIsoEmbedding_restrict (h.iso.trans hψ.symm) hFs hFU
  have h₂ := (B.kSuspStructure (-1)).isIsoEmbedding_opensIncl hWC
  set j₁ : W → U := fun z => ⟨F z, hFU z z.2⟩ with hj₁
  have i₁ := h₁.isOpenEmbedding.injective
  have i₂ := h₂.isOpenEmbedding.injective
  -- a point of `M₁′ ∖ κ` in the tube corresponds to a point of `W`
  have hback : ∀ a : U, (a : M₁) ∈ particleTube ψ₁ 0 δ r → ∃ w : W, j₁ w = a ∧ J w = ψ₁ a := fun a ha => by
    have h1 : ψ₁ a ∈ J.target := by by_contra h2; exact ((hUm _).1 a.2).2 ⟨ha, h2⟩
    have h2 := J.map_target h1
    have h3 := J.right_inv h1
    have h4 := h.coord _ h2
    rw [h3] at h4
    have h5 : J.symm (ψ₁ a) ∈ W := ⟨(hCm _).2 ⟨by rw [← h4.1]; have := ha.2.1; rwa [sub_zero] at this, by rw [← h4.2]; exact ha.2.2⟩, h2⟩
    exact ⟨⟨_, h5⟩, Subtype.ext (by show ψ₁.symm (J (J.symm (ψ₁ a))) = a; rw [h3, ψ₁.left_inv ha.1]), h3⟩
  -- Hausdorff
  have hT : T2Space (Causal.Gluing j₁ (opensIncl hWC)) := by
    refine (Causal.Gluing.t2Space_iff h₁.isOpenEmbedding h₂.isOpenEmbedding).2 ⟨inferInstance, inferInstance, ?_⟩
    rw [← closure_subset_iff_isClosed]
    rintro ⟨a, b⟩ hab
    obtain ⟨hb1, hb2⟩ := (hCm b).1 b.2
    obtain ⟨δ', hδ1, hδ2⟩ := exists_between hb1
    obtain ⟨r', hr1, hr2⟩ := exists_between hb2
    -- the points near `b` stay in a compact part of the tube
    let Kc : Set (ParticleSpace θ) := {w | |w.1| ≤ δ' ∧ rad w.2 ≤ r'}
    have hKc : IsCompact Kc := by
      have h1 : IsCompact (Metric.closedBall (apex : SphHemiCone θ) r') := isCompact_closedBall_apex (by linarith)
      have h2 : Kc = Icc (-δ') δ' ×ˢ Metric.closedBall (apex : SphHemiCone θ) r' := by
        ext w
        rw [mem_prod, Metric.mem_closedBall, dist_apex, mem_Icc, ← abs_le]; rfl
      rw [h2]; exact isCompact_Icc.prod h1
    have hKt : Kc ⊆ ψ₁.target := fun w hw => htube ⟨hw.1.trans_lt hδ2, hw.2.trans_lt hr2⟩
    have hKcl : IsClosed (ψ₁.symm '' Kc) := (hKc.image_of_continuousOn (ψ₁.continuousOn_symm.mono hKt)).isClosed
    have hN : IsOpen {q : U × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} :=
      (isOpen_lt (continuous_tm.comp (h.cont.comp (continuous_subtype_val.comp continuous_snd))).abs continuous_const).inter
        (isOpen_lt (continuous_rd.comp (h.cont.comp (continuous_subtype_val.comp continuous_snd))) continuous_const)
    have ha : (a : M₁) ∈ ψ₁.symm '' Kc := by
      have h1 := hN.inter_closure ⟨show ((a, b) : U × C₀) ∈ _ from ⟨hδ1, hr1⟩, hab⟩
      have h2 : ({q : U × C₀ | |tm (V q.2)| < δ' ∧ rd (V q.2) < r'} ∩ Causal.Gluing.graph j₁ (opensIncl hWC)) ⊆ (fun q : U × C₀ => (q.1 : M₁)) ⁻¹' (ψ₁.symm '' Kc) := by
        rintro _ ⟨⟨h3, h4⟩, w, rfl⟩
        obtain ⟨h5, h6⟩ := h.coord w (hWJ w w.2)
        exact ⟨J w, ⟨by rw [h5]; exact h3.le, by rw [h6]; exact h4.le⟩, rfl⟩
      exact closure_minimal h2 (hKcl.preimage (continuous_subtype_val.comp continuous_fst)) h1
    obtain ⟨w, hw, hwa⟩ := ha
    have hat : (a : M₁) ∈ particleTube ψ₁ 0 δ r := by
      rw [← hwa]
      refine ⟨ψ₁.map_target (hKt hw), ?_, ?_⟩
      · rw [ψ₁.right_inv (hKt hw), sub_zero]; exact hw.1.trans_lt hδ2
      · rw [ψ₁.right_inv (hKt hw)]; exact hw.2.trans_lt hr2
    obtain ⟨w₀, hw₀, -⟩ := hback a hat
    have hwb : opensIncl hWC w₀ = b := by
      by_contra hne
      obtain ⟨O₁, O₂, hO₁, hO₂, h1, h2, hd⟩ := t2_separation hne
      have h3 : j₁ '' (opensIncl hWC ⁻¹' O₁) ∈ 𝓝 a := by
        rw [← hw₀]
        exact (h₁.isOpenEmbedding.isOpenMap _ (hO₁.preimage h₂.isOpenEmbedding.continuous)).mem_nhds ⟨w₀, h1, rfl⟩
      obtain ⟨_, ⟨⟨w₁, h4, h5⟩, h6⟩, w₂, rfl⟩ := mem_closure_iff_nhds.1 hab _ (prod_mem_nhds h3 (hO₂.mem_nhds h2))
      obtain rfl := i₁ h5
      exact disjoint_left.1 hd h4 h6
    exact ⟨w₀, Prod.ext hw₀ hwb⟩
  haveI : Nonempty U := ⟨j₁ (Classical.arbitrary W)⟩
  set A₂ := SingularChartStructure.glue h₁ h₂ with hA₂
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have hm : ∀ i, vertex i ∈ B.sing := fun i => hsing ▸ mem_range_self i
  have hE := (T.interaction.2 B hB hB' _ hO).2.2.2.2.2.1
  have hI₁ : (A₁.restrictOpens U).IsIso A₂ _ := SingularChartStructure.isIso_glue_ι₁ h₁ h₂
  have hI₂ : ((B.kSuspStructure (-1)).restrictOpens C₀).IsIso A₂ _ := SingularChartStructure.isIso_glue_ι₂ h₁ h₂
  have hR₂ := (B.kSuspStructure (-1)).isIso_restrictOpens_incl C₀ inferInstance
  set p₀ : Causal.Gluing j₁ (opensIncl hWC) := Causal.Gluing.ι₂ j₁ (opensIncl hWC) ⟨_, hOC _ hO⟩ with hp₀
  have hsrc₂ : ∀ c : C₀, c ∈ ((SingularChartStructure.isOpenEmbedding_glue_ι₂ h₁ h₂).toOpenPartialHomeomorph _).source := fun c => by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  have hsrc₁ : ∀ c : U, c ∈ ((SingularChartStructure.isOpenEmbedding_glue_ι₁ h₁ h₂).toOpenPartialHomeomorph _).source := fun c => by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  refine ⟨_, inferInstance, A₂, Causal.Gluing.ι₁ j₁ (opensIncl hWC), Causal.Gluing.ι₂ j₁ (opensIncl hWC), p₀, ⟨?_, ?_, ?_⟩,
    isIsoEmbedding_glue_ι₁ h₁ h₂, isIsoEmbedding_glue_ι₂ h₁ h₂, ?_, fun u c => ?_, fun c hc => ?_⟩
  · exact isSingularKSpacetime_glue h₁ h₂ hT (hM.restrictOpens U) (hE.spacetime.restrictOpens C₀)
  · have h1 : ((B.kSuspStructure (-1)).restrictOpens C₀).IsInteraction ⟨_, hOC _ hO⟩ := by
      rw [isInteraction_iff]
      refine ⟨Or.inl hO, ?_⟩
      rintro ⟨-, L, _, C, Δ, h1⟩
      have h2 := hE.interaction
      rw [isInteraction_iff] at h2
      refine h2.2 ⟨h2.1, L, _, C, Δ, ?_⟩
      have h3 := isSingLinePointVia_of_isIso hR₂.symm (z := Susp.mk (vertex 0, 0)) (by rw [OpenPartialHomeomorph.symm_source, Opens.openPartialHomeomorphSubtypeCoe_target]; exact hOC _ hO) (Δ := Δ) (by
        have : (C₀.openPartialHomeomorphSubtypeCoe inferInstance).symm (Susp.mk (vertex 0, 0)) = ⟨_, hOC _ hO⟩ :=
          (C₀.openPartialHomeomorphSubtypeCoe inferInstance).left_inv (x := ⟨_, hOC _ hO⟩) (by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial)
        rw [this]; exact h1)
      exact h3
    exact isInteraction_of_isIso hI₂ (hsrc₂ _) h1
  · intro x hx hne
    rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨L, _, C, Δ, k1, k2⟩ := hA.restrictOpens (U := U) u ((hI₁.1 u (hsrc₁ u)).1 hx)
      refine ⟨L, _, C, Δ, ?_, k2⟩
      refine isSingLinePointVia_of_isIso hI₁.symm (by rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self u) ?_
      have := ((SingularChartStructure.isOpenEmbedding_glue_ι₁ h₁ h₂).toOpenPartialHomeomorph _).left_inv (hsrc₁ u)
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
      rw [this]; exact k1
    · have hcs : (c : Susp Dbl) ∈ (B.kSuspStructure (-1)).sing := (hI₂.1 c (hsrc₂ c)).1 hx
      have hcO : (c : Susp Dbl) ≠ Susp.mk (vertex 0, 0) := fun h1 => hne (congrArg _ (Subtype.ext h1))
      obtain ⟨L, _, C, Δ, k1, k2⟩ := hE.particles c hcs hcO
      refine ⟨L, _, C, Δ, ?_, k2⟩
      refine isSingLinePointVia_of_isIso hI₂.symm (by rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact mem_range_self c) ?_
      have := ((SingularChartStructure.isOpenEmbedding_glue_ι₂ h₁ h₂).toOpenPartialHomeomorph _).left_inv (hsrc₂ c)
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
      rw [this]; exact k1.restrictOpens
  · refine eq_univ_of_forall fun x => ?_
    rcases Causal.Gluing.exists_ι x with ⟨u, rfl⟩ | ⟨c, rfl⟩
    exacts [Or.inl (mem_range_self u), Or.inr (mem_range_self c)]
  · rw [Causal.Gluing.ι₁_eq_ι₂_iff i₁ i₂]
    constructor
    · rintro ⟨w, rfl, rfl⟩
      exact ⟨(hFt w w.2).1, hWJ w w.2, (hFt w w.2).2⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨c, c.2, h2⟩, Subtype.ext ?_, rfl⟩
      show ψ₁.symm (J c) = u
      rw [← h3, ψ₁.left_inv h1.1]
  · exact congrArg _ (Subtype.ext (Susp.eq_of_mem_O hc hO))

end Glue

/-! ## 6. The static time along the causal curves of `C₀` -/

section Steps

variable {X : Type*} [TopologicalSpace X] {f : X → ℝ} {γ : ℝ → X}

/-- The curve `γ` is at the same point at `s₁` and `s₂`, or `f` has increased. -/
def Step (f : X → ℝ) (γ : ℝ → X) (s₁ s₂ : ℝ) : Prop := γ s₁ = γ s₂ ∨ f (γ s₁) < f (γ s₂)

omit [TopologicalSpace X] in
theorem Step.trans {a b c : ℝ} (h1 : Step f γ a b) (h2 : Step f γ b c) : Step f γ a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1 ▸ h2)
  · exact Or.inr (h2 ▸ h1)
  · exact Or.inr (h1.trans h2)

omit [TopologicalSpace X] in
theorem Step.le {a b : ℝ} (h : Step f γ a b) : f (γ a) ≤ f (γ b) := by
  rcases h with h | h
  · rw [h]
  · exact h.le

/-- `Step` near a parameter. -/
def LocStep (f : X → ℝ) (γ : ℝ → X) (s : ℝ) : Prop := ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ ≤ s₂ → Step f γ s₁ s₂

omit [TopologicalSpace X] in
/-- From near every parameter to an interval. -/
theorem step_of_loc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (h : ∀ s ∈ Icc a b, LocStep f γ s) : Step f γ a b := by
  choose! ε hε hw using h
  obtain ⟨t, h0, hm, ⟨m, hm1⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hab (c := fun i : Icc a b => Subtype.val ⁻¹' Ioo (i - ε i) (i + ε i : ℝ))
    (fun i => isOpen_Ioo.preimage continuous_subtype_val) (fun z _ => mem_iUnion.2 ⟨z, by constructor <;> linarith [hε z z.2]⟩)
  have key : ∀ n, Step f γ (t 0) (t n) := fun n => by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      obtain ⟨i, hi⟩ := hc n
      have hle := hm (Nat.le_succ n)
      have hu : ∀ z : Icc a b, (z : ℝ) ∈ Icc (0 : ℝ) 1 := fun z => ⟨ha.trans z.2.1, z.2.2.trans hb⟩
      exact ih.trans (hw i i.2 _ ⟨hi (left_mem_Icc.2 hle), hu _⟩ _ ⟨hi (right_mem_Icc.2 hle), hu _⟩ hle)
  have := key m
  rwa [h0, hm1 m le_rfl] at this

/-- **A closed set of exceptions.** `f ∘ γ` steps on the intervals on which `γ` avoids the closed set `Z`, and between two points of `Z`: then
it steps on every interval. -/
theorem step_of_exception [T2Space X] {Z : Set X} (hZ : IsClosed Z) {a b : ℝ} (hc : ContinuousOn γ (Icc a b)) (hf : ContinuousOn (fun s => f (γ s)) (Icc a b)) (hab : a ≤ b)
    (h1 : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ → (∀ u ∈ Icc s₁ s₂, γ u ∉ Z) → Step f γ s₁ s₂)
    (h2 : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ → γ s₁ ∈ Z → γ s₂ ∈ Z → Step f γ s₁ s₂) : Step f γ a b := by
  by_cases h : ∀ u ∈ Icc a b, γ u ∉ Z
  · exact h1 a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab h
  push Not at h
  obtain ⟨u₀, hu₀, hZu⟩ := h
  have hK : IsCompact (Icc a b ∩ γ ⁻¹' Z) := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hZ) inter_subset_left
  obtain ⟨z₁, ⟨hz₁, hZ₁⟩, hmin⟩ := hK.exists_isLeast ⟨u₀, hu₀, hZu⟩
  obtain ⟨z₂, ⟨hz₂, hZ₂⟩, hmax⟩ := hK.exists_isGreatest ⟨u₀, hu₀, hZu⟩
  have h12 : z₁ ≤ z₂ := hmin ⟨hz₂, hZ₂⟩
  -- up to the first point of `Z`
  have k1 : Step f γ a z₁ := by
    rcases hz₁.1.eq_or_lt with h | h
    · rw [h]; exact Or.inl rfl
    have hav : ∀ u ∈ Ico a z₁, γ u ∉ Z := fun u hu hh => absurd (hmin ⟨⟨hu.1, hu.2.le.trans hz₁.2⟩, hh⟩) (not_le.2 hu.2)
    have hstep : ∀ u ∈ Ico a z₁, ∀ u' ∈ Ico a z₁, u ≤ u' → Step f γ u u' := fun u hu u' hu' huu =>
      h1 u ⟨hu.1, hu.2.le.trans hz₁.2⟩ u' ⟨hu'.1, hu'.2.le.trans hz₁.2⟩ huu fun v hv => hav v ⟨hu.1.trans hv.1, hv.2.trans_lt hu'.2⟩
    haveI : (𝓝[<] z₁).NeBot := inferInstance
    have hev : ∀ᶠ u in 𝓝[<] z₁, u ∈ Ico a z₁ := Ico_mem_nhdsLT h
    have hle : 𝓝[<] z₁ ≤ 𝓝[Icc a b] z₁ := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [hev] with u hu using ⟨hu.1, hu.2.le.trans hz₁.2⟩
    have t1 : Tendsto γ (𝓝[<] z₁) (𝓝 (γ z₁)) := (hc z₁ hz₁).mono_left hle
    have t2 : Tendsto (fun s => f (γ s)) (𝓝[<] z₁) (𝓝 (f (γ z₁))) := (hf z₁ hz₁).mono_left hle
    by_cases hk : ∃ u ∈ Ico a z₁, γ u ≠ γ a
    · obtain ⟨u, hu, hne⟩ := hk
      have k2 := (hstep a ⟨le_rfl, h⟩ u hu hu.1).resolve_left (Ne.symm hne)
      refine Or.inr (k2.trans_le (ge_of_tendsto t2 ?_))
      filter_upwards [hev, Ioo_mem_nhdsLT hu.2] with v hv hv'
      exact (hstep u hu v hv hv'.1.le).le
    · push Not at hk
      exact Or.inl (tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [hev] with u hu using (hk u hu).symm)) t1)
  have k3 : Step f γ z₂ b := by
    rcases hz₂.2.eq_or_lt with h | h
    · rw [h]; exact Or.inl rfl
    have hav : ∀ u ∈ Ioc z₂ b, γ u ∉ Z := fun u hu hh => absurd (hmax ⟨⟨hz₂.1.trans hu.1.le, hu.2⟩, hh⟩) (not_le.2 hu.1)
    have hstep : ∀ u ∈ Ioc z₂ b, ∀ u' ∈ Ioc z₂ b, u ≤ u' → Step f γ u u' := fun u hu u' hu' huu =>
      h1 u ⟨hz₂.1.trans hu.1.le, hu.2⟩ u' ⟨hz₂.1.trans hu'.1.le, hu'.2⟩ huu fun v hv => hav v ⟨hu.1.trans_le hv.1, hv.2.trans hu'.2⟩
    have hev : ∀ᶠ u in 𝓝[>] z₂, u ∈ Ioc z₂ b := Ioc_mem_nhdsGT h
    have hle : 𝓝[>] z₂ ≤ 𝓝[Icc a b] z₂ := by
      refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
      filter_upwards [hev] with u hu using ⟨hz₂.1.trans hu.1.le, hu.2⟩
    have t1 : Tendsto γ (𝓝[>] z₂) (𝓝 (γ z₂)) := (hc z₂ hz₂).mono_left hle
    have t2 : Tendsto (fun s => f (γ s)) (𝓝[>] z₂) (𝓝 (f (γ z₂))) := (hf z₂ hz₂).mono_left hle
    by_cases hk : ∃ u ∈ Ioc z₂ b, γ u ≠ γ b
    · obtain ⟨u, hu, hne⟩ := hk
      have k2 := (hstep u hu b ⟨h, le_rfl⟩ hu.2).resolve_left hne
      refine Or.inr (lt_of_le_of_lt (le_of_tendsto t2 ?_) k2)
      filter_upwards [hev, Ioo_mem_nhdsGT hu.1] with v hv hv'
      exact (hstep v hv u hu hv'.2.le).le
    · push Not at hk
      exact Or.inl (tendsto_nhds_unique t1 (tendsto_const_nhds.congr' (by filter_upwards [hev] with u hu using (hk u hu).symm)))
  exact k1.trans ((h2 z₁ hz₁ z₂ hz₂ h12 hZ₁ hZ₂).trans k3)

end Steps

section Time

/-- **The static time increases for the causal relation of `X₋₁`**, near `p₀`. -/
theorem tm_lt_of_kle {v w : 𝕄} (h : KLe (-1) (kStraight (-1) v) (kStraight (-1) w)) (hv : |tm v| < Real.pi / 2) (hw : |tm w| < Real.pi / 2) :
    v = w ∨ tm v < tm w := by
  have hπ := Real.pi_pos
  have e : ∀ u : 𝕄, ((adsCover (adsConeLift 1 u) : kModel (-1) 2) : KAmb 2) = kStraight (-1) u := fun u => by
    rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]
  rw [← e v, ← e w] at h
  obtain ⟨h1, h2, h3⟩ := (kle_neg_one_iff (adsCover _).2 (adsCover _).2).1 h
  rw [adsTime_adsCover] at h3
  have hs : 0 ≤ Real.sin (tm w - tm v) := by
    by_contra hn
    exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg (mul_pos (adsRad_pos _) (adsRad_pos _)) (not_le.1 hn)))
  rw [abs_lt] at hv hw
  have h0 : 0 ≤ tm w - tm v := by
    by_contra hn
    exact absurd hs (not_le.2 (Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hn) (by linarith [hv.2, hw.1])))
  have h4 := (kle_adsCover_iff h1 h0 (by show tm w - tm v < _; linarith [hv.1, hw.2])).1 h
  rcases h0.eq_or_lt with h5 | h5
  · left
    have h6 : adsSphDist (adsConeLift 1 v) (adsConeLift 1 w) = 0 := le_antisymm (h4.trans h5.symm.le) (adsSphDist_nonneg _ _)
    have h7 : (adsConeLift 1 v).space = (adsConeLift 1 w).space := (AdSHemi.adsSphDist_eq_zero_iff _ _).1 h6
    exact adsConeLift_injective (Or.inl rfl) (AdSCover.ext_iff'.2 ⟨by show tm v = tm w; linarith, h7⟩)
  · exact Or.inr (by linarith)

/-- On the ray over a past time-like vector the static time decreases with the radius. -/
theorem tm_ray {u : 𝕄} (hu : Causal.Flat.IsFutureTimelike (-u)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h1 : |tm (a • u)| < Real.pi / 2) (h2 : |tm (b • u)| < Real.pi / 2) : tm (b • u) < tm (a • u) := by
  have hb : 0 < b := ha.trans_lt hab
  have hc : HypCone false u := hu
  have h3 := GammaLinkCircle.DevData.klt_radial hc hb (s₁ := 0) (s₂ := 1 - a / b) ⟨le_rfl, zero_le_one⟩ ⟨by rw [sub_nonneg, div_le_one hb]; exact hab.le, by linarith [div_nonneg ha hb.le]⟩
    (by rw [sub_pos, div_lt_one hb]; exact hab)
  have e1 : GammaLinkCircle.DevData.radPar false b 0 = b := by simp [GammaLinkCircle.DevData.radPar]
  have e2 : GammaLinkCircle.DevData.radPar false b (1 - a / b) = a := by simp only [GammaLinkCircle.DevData.radPar, Bool.false_eq_true, if_false]; field_simp; ring
  rw [e1, e2] at h3
  refine (tm_lt_of_kle h3.kle h2 h1).resolve_left fun h => ?_
  have h4 : u ≠ 0 := fun h5 => by have := hu.1; rw [h5] at this; simp at this
  exact hab.ne' (smul_left_injective ℝ h4 h)

end Time

section Curves

theorem neBot_nhdsNE_apex {θ : ℝ} : (𝓝[≠] (apex : SphHemiCone θ)).NeBot := by
  have hπ := Real.pi_pos
  let m : ℝ → SphHemiCone θ := fun ε => if h : 0 ≤ ε ∧ ε < Real.pi / 2 then SphHemiCone.mk ⟨ε, 0, h.1, h.2⟩ else apex
  have hm : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 2), rad (m ε) = ε := fun ε hε => by
    show rad (dite _ _ _) = ε
    rw [dif_pos ⟨hε.1.le, hε.2⟩, rad_mk]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (Real.pi / 2) := Ioo_mem_nhdsGT (by linarith)
  have h : Tendsto m (𝓝[>] 0) (𝓝[≠] apex) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [tendsto_iff_dist_tendsto_zero]
      refine (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' ?_
      filter_upwards [hev] with ε hε
      rw [dist_apex, hm ε hε]; rfl
    · filter_upwards [hev] with ε hε h1
      have := hm ε hε
      rw [h1, rad_eq_zero.2 rfl] at this
      exact hε.1.ne this
  exact h.neBot

theorem parWin_ordConnected {s ε u v : ℝ} (hu : u ∈ parWin s ε) (hv : v ∈ parWin s ε) : Icc u v ⊆ parWin s ε := fun _ hw =>
  ⟨⟨hu.1.1.trans_le hw.1, hw.2.trans_lt hv.1.2⟩, hu.2.1.trans hw.1, hw.2.trans hv.2.2⟩

variable {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄} {γ : ℝ → Susp Dbl}

/-- **Off the cone on `[v₁, v₂]`** the static time is that of `𝒫_θ`, and it increases. -/
theorem step_off (h : IsFoldModel T B J V) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : ∀ s ∈ Icc a b, γ s ∈ J.source) : Step (fun z => tm (V z)) γ a b := by
  rcases hab.eq_or_lt with e | hab'
  · rw [e]; exact Or.inl rfl
  have h1 := dist_le_of_isCurve_sub h.iso hγ ha hab' hb hs
  have ka := hs a (left_mem_Icc.2 hab)
  have kb := hs b (right_mem_Icc.2 hab)
  rw [(h.coord _ ka).1, (h.coord _ kb).1] at h1
  rcases (dist_nonneg.trans h1).eq_or_lt with e | e
  · refine Or.inl (J.injOn ka kb (Prod.ext ?_ (dist_le_zero.1 (h1.trans e.symm.le))))
    rw [(h.coord _ ka).1, (h.coord _ kb).1]; linarith
  · exact Or.inr (sub_pos.1 e)

theorem locStep_off (h : IsFoldModel T B J V) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hsJ : γ s ∈ J.source) :
    LocStep (fun z => tm (V z)) γ s := by
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (J.open_source.mem_nhds hsJ)
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => step_off h hγ h₁.2.1 h12 h₂.2.2 fun u hu => hw u (parWin_ordConnected h₁ h₂ hu)⟩

theorem continuousOn_time (h : IsFoldModel T B J V) (hγ : ContinuousOn γ (Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ContinuousOn (fun s => tm (V (γ s))) (Icc a b) :=
  (continuous_tm.comp h.cont).comp_continuousOn (hγ.mono (Icc_subset_Icc ha hb))

/-- Two points on the wall with the same vector are equal. -/
theorem eq_of_wall (T : HSTriangle) {y₁ y₂ : Dbl} (h1 : bary y₁ 0 = 0) (h2 : bary y₂ 0 = 0) {a₁ a₂ : ℝ} (h0 : 0 < a₁)
    (h : a₁ • T.foldV y₁ = a₂ • T.foldV y₂) : y₁ = y₂ ∧ a₁ = a₂ := by
  have h3 : ∀ i, a₁ * bary y₁ i = a₂ * bary y₂ i := fun i => by
    rw [← T.μ_foldV, ← T.μ_foldV, ← T.μ_smul, ← T.μ_smul, h]
  have h4 : a₁ = a₂ := by
    have e1 := sum_bary y₁
    have e2 := sum_bary y₂
    rw [Fin.sum_univ_three] at e1 e2
    have := h3 0; have := h3 1; have := h3 2
    calc a₁ = a₁ * (bary y₁ 0 + bary y₁ 1 + bary y₁ 2) := by rw [e1, mul_one]
      _ = a₂ * (bary y₂ 0 + bary y₂ 1 + bary y₂ 2) := by linarith
      _ = a₂ := by rw [e2, mul_one]
  refine ⟨ext_bary ?_ fun i => ?_, h4⟩
  · rw [(height_eq_zero_iff y₁).2 ⟨0, h1⟩, (height_eq_zero_iff y₂).2 ⟨0, h2⟩]
  · have := h3 i
    rw [← h4] at this
    exact mul_left_cancel₀ h0.ne' this

/-- **Across the wall**, at the regular points of the cone on `[v₁, v₂]`: the static time is that of the two sides, and on the wall itself
it increases for the causal relation of the chart that unfolds the double across `[v₁, v₂]`. -/
theorem locStep_wall (h : IsFoldModel T B J V) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hreg : γ s ∉ (B.kSuspStructure (-1)).sing) (hsJ : γ s ∉ J.source) (hsC : |tm (V (γ s))| < Real.pi / 2) :
    LocStep (fun z => tm (V z)) γ s := by
  obtain ⟨g, ρ, hρ0, hV, hlift⟩ := h.lifts
  have hoff : ∀ y r, 0 < r → Susp.mk (y, r) ∉ J.source → bary y 0 = 0 := fun y r hr hn => by
    refine le_antisymm (not_lt.1 fun h1 => hn ?_) (bary_nonneg y 0)
    rw [h.source]; exact ⟨(y, r), ⟨h1, hr⟩, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, ε₁, hε₁, hw₁⟩ := hγ.2.1 s hs hreg
  obtain ⟨k, hk, hkl⟩ := hlift a ha
  have hsrc : ∀ z ∈ (a.kConeChart (-1)).source, ∃ y r, 0 < r ∧ y ∈ U k ∧ z = Susp.mk (y, r) := fun z hz => by
    rw [LiftedChart.kConeChart_source] at hz
    obtain ⟨⟨y, r⟩, ⟨h1, h2⟩, rfl⟩ := hz
    exact ⟨y, r, h2, by rw [← T.devK_source, ← hk]; exact h1, rfl⟩
  have hk0 : k = 0 := by
    obtain ⟨y, r, h1, h2, h3⟩ := hsrc _ (hw₁ s (LiftedSingularHSStructure.mem_parWin_self hs hε₁)).1
    rw [h3] at hsJ
    exact (eq_of_mem_U h2 (hoff y r h1 hsJ)).symm
  subst hk0
  -- on the wall the chart reads `V` up to `g`
  have hread : ∀ y r, 0 < r → y ∈ U 0 → bary y 0 = 0 → kStraight (-1) (V (Susp.mk (y, r))) = kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) ((a.kConeChart (-1) (Susp.mk (y, r)) : kModel (-1) 2) : KAmb 2) :=
    fun y r hr hy hb => by
      have h1 : T.devV 0 y = T.foldV y := by rw [devV, if_pos ((height_eq_zero_iff y).2 ⟨0, hb⟩).ge]
      have e1 : ((a.kConeChart (-1) (Susp.mk (y, r)) : kModel (-1) 2) : KAmb 2) = kStraight (-1) ((r : ℝ) • a.lift y) := rfl
      rw [e1, hkl y hy, h1, ← kStraight_lorentz (-1) g.2, hV, map_smul, map_smul, smul_smul, NNReal.coe_mul]
  obtain ⟨ε₂, hε₂, hw₂⟩ := exists_parWin_mapsTo hγ.1 hs ((isOpen_lt (continuous_tm.comp h.cont).abs continuous_const).mem_nhds hsC)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have hsub : Icc s₁ s₂ ⊆ parWin s (min ε₁ ε₂) := parWin_ordConnected h₁ h₂
  have hsub₁ : ∀ u ∈ Icc s₁ s₂, u ∈ parWin s ε₁ := fun u hu => LiftedSingularHSStructure.parWin_mono (min_le_left _ _) (hsub hu)
  have hsub₂ : ∀ u ∈ Icc s₁ s₂, |tm (V (γ u))| < Real.pi / 2 := fun u hu => hw₂ u (LiftedSingularHSStructure.parWin_mono (min_le_right _ _) (hsub hu))
  refine step_of_exception J.open_source.isClosed_compl (hγ.1.mono (Icc_subset_Icc h₁.2.1 h₂.2.2)) (continuousOn_time h hγ.1 h₁.2.1 h₂.2.2) h12 (fun u hu v hv huv hav => ?_)
    fun u hu v hv huv hZu hZv => ?_
  · exact step_off h hγ (h₁.2.1.trans hu.1) huv (hv.2.trans h₂.2.2) fun w hw => not_not.1 (hav w hw)
  · rcases huv.eq_or_lt with e | huv'
    · rw [e]; exact Or.inl rfl
    obtain ⟨k1, k2⟩ := hw₁ u (hsub₁ u hu)
    have k3 := k2 v (hsub₁ v hv) huv'
    have b1 := hsub₂ u hu
    have b2 := hsub₂ v hv
    obtain ⟨y₁, r₁, p1, p2, p3⟩ := hsrc _ k1
    obtain ⟨y₂, r₂, q1, q2, q3⟩ := hsrc _ (hw₁ v (hsub₁ v hv)).1
    have p4 := hoff y₁ r₁ p1 (p3 ▸ hZu)
    have q4 := hoff y₂ r₂ q1 (q3 ▸ hZv)
    rw [p3, q3] at k3
    have k4 := ((isKInvariant_kle (-1)) (kLinGroup (-1) 2 g) _ ((a.kConeChart (-1) (Susp.mk (y₂, r₂)) : kModel (-1) 2) : KAmb 2) (a.kConeChart (-1) (Susp.mk (y₁, r₁))).2).2 k3
    change KLe (-1) (kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) _) (kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) _) at k4
    rw [← hread y₁ r₁ p1 p2 p4, ← hread y₂ r₂ q1 q2 q4] at k4
    rw [p3] at b1; rw [q3] at b2
    show γ u = γ v ∨ tm (V (γ u)) < tm (V (γ v))
    rw [p3, q3]
    refine (tm_lt_of_kle k4 b1 b2).imp_left fun k5 => ?_
    rw [hV, hV, ← map_smul, ← map_smul] at k5
    obtain ⟨k6, k7⟩ := eq_of_wall T p4 q4 (NNReal.coe_pos.2 (mul_pos p1 (hρ0 _))) ((g : 𝕄 ≃ₗ[ℝ] 𝕄).injective k5)
    subst k6
    have k8 : r₁ = r₂ := mul_right_cancel₀ (hρ0 y₁).ne' (NNReal.coe_injective k7)
    rw [k8]

theorem locStep_reg (h : IsFoldModel T B J V) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hreg : γ s ∉ (B.kSuspStructure (-1)).sing) (hsC : |tm (V (γ s))| < Real.pi / 2) : LocStep (fun z => tm (V z)) γ s := by
  by_cases hJ : γ s ∈ J.source
  · exact locStep_off h hγ hs hJ
  · exact locStep_wall h hγ hs hreg hJ hsC

/-- **On the lines over `v₁` and `v₂`**, in a chart into the model of a particle. -/
theorem locStep_line (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {i : Fin 3} (hi : i ≠ 0) {r : ℝ≥0} (hr : 0 < r) (hsv : γ s = Susp.mk (vertex i, r)) (hsC : |tm (V (γ s))| < Real.pi / 2) :
    LocStep (fun z => tm (V z)) γ s := by
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  have hO : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  obtain ⟨L, _, Γ, Δ, -, hQ, -, hvia⟩ := (T.interaction.2 B hB hB' _ hO).2.2.1 i
  haveI : Fact (0 < Γ.coneAngle) := ⟨GammaLinkCircle.coneAngle_pos_of_timelike hQ⟩
  -- a neighbourhood without another line
  set O : Set (Susp Dbl) := {z | |tm (V z)| < Real.pi / 2} ∩ suspCone (range vertex \ {vertex i})ᶜ with hOdef
  have hOo : IsOpen O := (isOpen_lt (continuous_tm.comp h.cont).abs continuous_const).inter
    (SurgeryKey.isOpen_suspCone (((finite_range vertex).subset sdiff_subset).isClosed.isOpen_compl))
  have hOs : γ s ∈ O := ⟨hsC, by rw [hsv]; exact ⟨(vertex i, r), ⟨fun h1 => h1.2 rfl, hr⟩, rfl⟩⟩
  have hOsing : ∀ z ∈ O, z ∈ (B.kSuspStructure (-1)).sing → ∃ r', 0 < r' ∧ z = Susp.mk (vertex i, r') := by
    rintro _ ⟨-, ⟨y, r'⟩, ⟨h1, h2⟩, rfl⟩ h3
    have h4 : y ∈ B.sing := (B.mk_mem_kSuspSing_iff (q := (y, r')) h2).1 h3
    rw [hsing] at h4
    have h5 : y = vertex i := by by_contra h6; exact h1 ⟨h4, h6⟩
    exact ⟨r', h2, by rw [h5]⟩
  have hvs : (B.kSuspStructure (-1)).IsSingLinePointVia (γ s) Δ := by rw [hsv]; exact hvia r hr
  obtain ⟨χ, c1, c2, c3, c4⟩ := ParticleChart.exists_isIso_particle hvs hQ rfl (hOo.mem_nhds hOs) 0
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (χ.open_target.mem_nhds (c3 ▸ χ.map_source c1))
  have hbox : ∀ (t : ℝ) (y : SphHemiCone Γ.coneAngle), |t| < d → rad y < d → (t, y) ∈ χ.target := fun t y h1 h2 => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex]; exact max_lt h1 h2)
  -- the window
  have hWo : IsOpen (χ.source ∩ χ ⁻¹' {w | |w.1| < d ∧ rad w.2 < d}) := χ.isOpen_inter_preimage
    ((isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const))
  obtain ⟨ε, hε, hw⟩ := exists_parWin_mapsTo hγ.1 hs (hWo.mem_nhds ⟨c1, by
    rw [mem_preimage, c3]; exact ⟨by rw [abs_zero]; exact hd, by rw [rad_eq_zero.2 rfl]; exact hd⟩⟩)
  refine ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => ?_⟩
  have hsub : Icc s₁ s₂ ⊆ parWin s ε := parWin_ordConnected h₁ h₂
  have hu01 : ∀ u ∈ Icc s₁ s₂, u ∈ Icc (0 : ℝ) 1 := fun u hu => (hsub hu).2
  refine step_of_exception (B.kSuspStructure (-1)).isClosed_sing (hγ.1.mono (Icc_subset_Icc h₁.2.1 h₂.2.2)) (continuousOn_time h hγ.1 h₁.2.1 h₂.2.2) h12
    (fun u hu v hv huv hav => ?_) fun u hu v hv huv hZu hZv => ?_
  · refine step_of_loc (hu01 u hu).1 huv (hu01 v hv).2 fun w hw' => ?_
    have hwI : w ∈ Icc s₁ s₂ := ⟨hu.1.trans hw'.1, hw'.2.trans hv.2⟩
    exact locStep_reg h hγ (hu01 w hwI) (hav w hw') (c2 (hw w (hsub hwI)).1).1
  · rcases huv.eq_or_lt with e | huv'
    · rw [e]; exact Or.inl rfl
    have hχ : ∀ w ∈ Icc u v, γ w ∈ χ.source := fun w hw' => (hw w (hsub ⟨hu.1.trans hw'.1, hw'.2.trans hv.2⟩)).1
    have k1 := dist_le_of_isCurve_sub c4 hγ (hu01 u hu).1 huv' (hu01 v hv).2 hχ
    obtain ⟨m1, m2, -⟩ := hw u (hsub hu)
    obtain ⟨m3, m4, -⟩ := hw v (hsub hv)
    have a1 : (χ (γ u)).2 = apex := ((c4.1 _ m1).2 hZu).2
    have a2 : (χ (γ v)).2 = apex := ((c4.1 _ m3).2 hZv).2
    set t₁ := (χ (γ u)).1 with ht₁
    set t₂ := (χ (γ v)).1 with ht₂
    have e1 : χ (γ u) = (t₁, apex) := Prod.ext rfl a1
    have e2 : χ (γ v) = (t₂, apex) := Prod.ext rfl a2
    have hle : t₁ ≤ t₂ := by linarith [dist_nonneg.trans k1]
    by_cases hne : γ u = γ v
    · exact Or.inl hne
    right
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle fun h1 => hne (χ.injOn m1 m3 (by rw [e1, e2, h1]))
    -- the vertical curves beside the line
    have hmono : tm (V (γ u)) ≤ tm (V (γ v)) := by
      have hF : ∀ t, |t| < d → Tendsto (fun y : SphHemiCone Γ.coneAngle => tm (V (χ.symm (t, y)))) (𝓝[≠] apex) (𝓝 (tm (V (χ.symm (t, apex))))) := fun t ht => by
        have h1 : ContinuousAt (fun y : SphHemiCone Γ.coneAngle => χ.symm (t, y)) apex :=
          (χ.continuousAt_symm (hbox t apex ht (by rw [rad_eq_zero.2 rfl]; exact hd))).comp (f := fun y : SphHemiCone Γ.coneAngle => (t, y)) (Continuous.prodMk_right t).continuousAt
        exact ((continuous_tm.comp h.cont).continuousAt.comp h1).tendsto.mono_left nhdsWithin_le_nhds
      haveI := neBot_nhdsNE_apex (θ := Γ.coneAngle)
      have h3 : χ.symm (t₁, apex) = γ u := by rw [← e1, χ.left_inv m1]
      have h4 : χ.symm (t₂, apex) = γ v := by rw [← e2, χ.left_inv m3]
      rw [← h3, ← h4]
      refine le_of_tendsto_of_tendsto (hF t₁ m2) (hF t₂ m4) ?_
      have hrad : ∀ᶠ y : SphHemiCone Γ.coneAngle in 𝓝[≠] apex, rad y < d :=
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_rad continuous_const).mem_nhds (by show rad apex < d; rw [rad_eq_zero.2 rfl]; exact hd))
      filter_upwards [hrad, self_mem_nhdsWithin] with y hy hya
      have hseg : ∀ x ∈ Icc (0 : ℝ) 1, (t₁ + (t₂ - t₁) * x, y) ∈ χ.target := fun x hx => by
        refine hbox _ _ ?_ hy
        have l1 := abs_lt.1 m2
        have l2 := abs_lt.1 m4
        have l3 := mul_nonneg (sub_nonneg.2 hle) hx.1
        have l4 := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.2 hle)
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have hc := (ParticleChart.isCurve_particleGraph (θ := Γ.coneAngle) (c := 0) (g := fun _ => y) zero_le_one hlt fun τ _ τ' _ => by simp).1
      have hc' := c4.symm.isCurve (isKInvariant_kle _) hc hseg
      have hstep := step_of_loc (f := fun z => tm (V z)) (a := 0) (b := 1) le_rfl zero_le_one le_rfl fun x hx =>
        locStep_reg h hc' hx (fun h1 => hya ?_) (c2 (χ.map_target (hseg x hx))).1
      · have := hstep.le
        simpa only [Function.comp_apply, mul_zero, add_zero, mul_one, add_sub_cancel] using this
      · have h2 := (c4.1 _ (χ.map_target (hseg x hx))).2 h1
        rw [χ.right_inv (hseg x hx)] at h2
        exact h2.2
    refine lt_of_le_of_ne hmono fun heq => hne ?_
    obtain ⟨r₁, p1, p2⟩ := hOsing _ (c2 m1) hZu
    obtain ⟨r₂, q1, q2⟩ := hOsing _ (c2 m3) hZv
    have b1 := (c2 m1).1
    have b2 := (c2 m3).1
    have hpast : Causal.Flat.IsFutureTimelike (-((g : 𝕄 ≃ₗ[ℝ] 𝕄) (T.foldV (vertex i)))) := by
      rw [← map_neg, T.foldV_vertex]
      refine Causal.Flat.lorentz.isFutureTimelike_apply g.2 ?_
      have := T.u_future i
      rwa [HSTriangle.u, if_neg hi] at this
    rw [mem_setOf_eq, p2, hV] at b1
    rw [mem_setOf_eq, q2, hV] at b2
    rw [p2, q2] at heq
    change tm (V _) = tm (V _) at heq
    rw [hV, hV] at heq
    have hρ := hρ0 (vertex i)
    have key : r₁ = r₂ := by
      rcases lt_trichotomy r₁ r₂ with h1 | h1 | h1
      · exact absurd heq (tm_ray hpast (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 (mul_lt_mul_of_pos_right h1 hρ)) b1 b2).ne'
      · exact h1
      · exact absurd heq (tm_ray hpast (NNReal.coe_nonneg _) (NNReal.coe_lt_coe.2 (mul_lt_mul_of_pos_right h1 hρ)) b2 b1).ne
    rw [p2, q2, key]

/-- **The static time on `C₀` is strictly increasing along its causal curves** (l.2375–2376, « strictly increasing along any future oriented
causal curve »): `γ` a future causal curve of record of `e(Σ)` in `{|t| < π/2}`, that may pass through the vertex, the lines and the cone on
`[v₁, v₂]`; `t` increases between any two parameters between which `γ` is not constant. At the vertex only the continuity of `γ` is used. -/
theorem time_strict (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) (hγ : (B.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hC : ∀ s ∈ Icc a b, |tm (V (γ s))| < Real.pi / 2) (hne : ∃ s ∈ Icc a b, γ s ≠ γ a) :
    tm (V (γ a)) < tm (V (γ b)) := by
  have hsing : B.sing = range vertex := by
    have : B.toSingular.sing = T.double.sing := by rw [hB]
    exact this
  have key : ∀ u v, a ≤ u → u ≤ v → v ≤ b → Step (fun z => tm (V z)) γ u v := fun u v hu huv hv => by
    refine step_of_exception (Z := (Susp.O : Set (Susp Dbl))) (isClosed_singleton.preimage Susp.continuous_r) (hγ.1.mono (Icc_subset_Icc (ha.trans hu) (hv.trans hb)))
      (continuousOn_time h hγ.1 (ha.trans hu) (hv.trans hb)) huv (fun u' hu' v' hv' huv' hav => ?_) fun u' _ v' _ _ h1 h2 => Or.inl (Susp.eq_of_mem_O h1 h2)
    refine step_of_loc ((ha.trans hu).trans hu'.1) huv' ((hv'.2.trans hv).trans hb) fun w hw => ?_
    have hwab : w ∈ Icc a b := ⟨hu.trans (hu'.1.trans hw.1), hw.2.trans (hv'.2.trans hv)⟩
    have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hwab.1, hwab.2.trans hb⟩
    by_cases hJ : γ w ∈ J.source
    · exact locStep_off h hγ hw01 hJ
    by_cases hr : γ w ∈ (B.kSuspStructure (-1)).sing
    · have hO := Susp.notMem_O_iff.1 (hav w hw)
      obtain ⟨⟨y, r⟩, hyr⟩ := Susp.mk_surjective (γ w)
      rw [← hyr] at hO
      have hy : y ∈ B.sing := (B.mk_mem_kSuspSing_iff (q := (y, r)) hO).1 (hyr ▸ hr)
      rw [hsing] at hy
      obtain ⟨i, rfl⟩ := hy
      refine locStep_line h hB hB' hγ hw01 (i := i) (fun hi => hJ ?_) hO hyr.symm (hC w hwab)
      rw [h.source, ← hyr, hi]
      exact ⟨(vertex 0, r), ⟨by show 0 < bary (vertex 0) 0; rw [bary_vertex, if_pos rfl]; exact one_pos, hO⟩, rfl⟩
    · exact locStep_reg h hγ hw01 hr (hC w hwab)
  obtain ⟨s, hs, hsne⟩ := hne
  have h1 := (key a s le_rfl hs.1 hs.2).resolve_left (Ne.symm hsne)
  exact h1.trans_le (key s b hs.1 hs.2 le_rfl).le

end Curves

/-! ## 7. The slab about a Cauchy surface, and the closed past cone of `p` -/

section Slab

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- A curve of record from `a` to `b` gives `γ s ≤ γ s'`, `s ≤ s'`. -/
theorem le_of_curve (hC : C.toPrecausality = A.precausality) {γ : ℝ → M} (hγ : A.IsCurve (KLe (-1)) γ) {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') (h1 : s' ≤ 1) :
    C.le ⊤ (γ s) (γ s') := by
  rcases h.eq_or_lt with e | h'
  · rw [e]; exact C.le_refl trivial
  · rw [le_iff_of_toPrecausality hC]
    exact .single ⟨_, hγ.comp_affine h0 h' h1, fun _ _ => trivial, by simp, by simp⟩

/-- **From one side of a surface to the other**: a causal curve from the past side `P` is still in `P`, or has met `S`. -/
theorem cross_of_le (hC : C.toPrecausality = A.precausality) {S P F : Set M} (hP : IsOpen P) (hF : IsOpen F) (hd : Disjoint P F) (hu : P ∪ S ∪ F = univ)
    {q x : M} (h : C.le ⊤ q x) (hq : q ∈ P) : x ∈ P ∨ ∃ m ∈ S, C.le ⊤ m x := by
  rw [le_iff_of_toPrecausality hC] at h
  have step : ∀ a b, CurveJoin (A.IsCurve (KLe (-1))) ((⊤ : Opens M) : Set M) a b → a ∈ P → b ∈ P ∨ ∃ m ∈ S, C.le ⊤ m b := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩ ha
    by_cases hm : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∈ S
    · obtain ⟨s, hs, hsS⟩ := hm
      exact Or.inr ⟨_, hsS, le_of_curve hC hγ hs.1 hs.2 le_rfl⟩
    · push Not at hm
      left
      have hpre : IsPreconnected (γ '' Icc 0 1) := isPreconnected_Icc.image _ hγ.1
      have hsub : γ '' Icc 0 1 ⊆ P ∪ F := by
        rintro _ ⟨s, hs, rfl⟩
        rcases (hu ▸ mem_univ (γ s) : γ s ∈ P ∪ S ∪ F) with (h | h) | h
        exacts [Or.inl h, absurd h (hm s hs), Or.inr h]
      have := hpre.subset_left_of_subset_union hP hF hd hsub ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ha⟩
      exact this ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  induction h with
  | single h => exact step _ _ h hq
  | tail h h' ih =>
    rcases ih with ih | ⟨m, hm, hmb⟩
    · exact step _ _ h' ih
    · exact Or.inr ⟨m, hm, C.le_trans hmb ((le_iff_of_toPrecausality hC _ _ _).2 (.single h'))⟩

variable [T2Space M] [SecondCountableTopology M] {θ : ℝ} [Fact (0 < θ)] {g : OpenPartialHomeomorph M (ParticleSpace θ)} {S O N : Set M} {p : M}

/-- **Flat tubes with a slab, about a Cauchy surface** `S` through a point `p` of a particle: `GX.AcausalSlice.exists_flat_slab_of_isSided`, without its
clauses on the light cones and on the regions, and with one more: a point of `J⁺(S)` which has a point of `J⁻(S)` in its past, both outside `O`, is in `I⁺(S₋)`. -/
theorem exists_flat_slab (hA : A.IsParticleStructure) (hS : A.IsCauchySurfaceFor C S) (hg : A.IsIso (particleStructure θ) g) (hp : p ∈ S) (hpg : p ∈ g.source)
    (h0 : g p = (0, apex)) (hO : IsOpen O) (hSO : S ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g 0 δ r ⊆ N ∧ ∃ Sm Sp : Set M,
      IsSlabFor A C S p (particleTube g 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧ IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧
      closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧
      ∀ q x, C.le ⊤ q x → q ∈ C.Jminus ⊤ S → q ∉ O → x ∈ C.Jplus ⊤ S → x ∉ O → x ∈ C.Iplus ⊤ Sm := by
  have hC := hS.1
  obtain ⟨-, hs, hu⟩ := isSided_of_regularOrParticle hS fun x _ => hA x
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨hchart, hcap⟩ := GX.SmoothSlices.isCapCentre_of_isIso hg h0
  obtain ⟨H, ρ₁, h1, h2, h3, h4, h5, h6, -, h8⟩ :=
    GX.AcausalSlice.exists_smooth_flat_of_isSided hA hC hs hu hS.2.1.1 hp hpg hchart one_pos hcap hO hSO
  have hS'O : H '' S ⊆ O := fun z hz => by
    rcases (hu ▸ mem_univ z : z ∈ (C.Jminus ⊤ S \ S) ∪ S ∪ (C.Jplus ⊤ S \ S)) with (h | h) | h
    exacts [h5 ⟨Or.inr h, Or.inl hz⟩, hSO h, h4 ⟨Or.inr h, Or.inl hz⟩]
  have hT' : Nonempty (H '' S ≃ₜ S) := ⟨(H.image S).symm⟩
  rw [h0] at h8
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := GX.SmoothSlices.exists_cylinders_of_flat hA hC hg h1 h2.isAcausal h2.isAchronal hT' h6 hpg h0
    h8 hO hS'O hN
  refine ⟨r₀, k2, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨j1, Sm, Sp, j2, j3⟩ := k4 δ r hδ hδr hr
  have hsz : IsTubeSize (fun _ => (0 : ℝ)) (g p).2 ρ r δ := by
    rw [h0]; exact isTubeSize_flat hδ hδr j3.room (hr.trans_lt k3)
  have hUQ := GX.AcausalSlice.chartTube_subset_slab (T := S) (hchart.iso C hC) hpg h6 k1 j3.slices hsz
  rw [show (g p).2 = apex by rw [h0], particleTube_eq] at hUQ
  refine ⟨j1, Sm, Sp, GX.AcausalSlice.isSlabFor_of_slab j2 j3.slices hT' j3.isCylindrical j3.frontier_future j3.frontier_past hUQ,
    j2.smooth_past, j2.smooth_future, j2.closure_subset, fun q x hqx hq hqO hx hxO => ?_⟩
  have hqP : q ∈ H '' (C.Jminus ⊤ S \ S) := by
    rcases (h3 ▸ mem_univ q : q ∈ _ ∪ H '' S ∪ _) with (h | h) | h
    · exact h
    · exact absurd (h5 ⟨Or.inr ⟨hq, fun h => hqO (hSO h)⟩, Or.inl h⟩) hqO
    · exact absurd (h5 ⟨Or.inr ⟨hq, fun h => hqO (hSO h)⟩, Or.inr h⟩) hqO
  have hxP : x ∉ H '' (C.Jminus ⊤ S \ S) := fun h => hxO (h4 ⟨Or.inr ⟨hx, fun h => hxO (hSO h)⟩, Or.inr h⟩)
  obtain ⟨m, hm, hmx⟩ := (cross_of_le hC h2.isOpen_past h2.isOpen_future h2.disjoint h3 hqx hqP).resolve_left hxP
  obtain ⟨m', hm', hlt⟩ := (j2.mid_subset hm).1
  exact ⟨m', hm', (pushUp_particle hA hC).lt_of_lt_of_le hlt hmx⟩

end Slab

section Past

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {θ : ℝ} [hθ0 : Fact (0 < θ)] {ψ : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {δ r : ℝ}

/-- **Towards the apex**: a segment from `y`, along which the distance to the line decreases. -/
theorem exists_radial (y : SphHemiCone θ) : ∃ g : ℝ → SphHemiCone θ, g 0 = y ∧ g 1 = apex ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, dist (g s) (g s') = |s - s'| * rad y) ∧ ∀ s ∈ Icc (0 : ℝ) 1, rad (g s) = (1 - s) * rad y := by
  obtain ⟨g, h0, h1, h2⟩ := Causal.GeodesicSpace.exists_geodesic y (apex : SphHemiCone θ)
  rw [dist_apex] at h2
  refine ⟨g, h0, h1, h2, fun s hs => ?_⟩
  rw [← dist_apex, ← h1, h2 s hs 1 ⟨zero_le_one, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [hs.2])]

/-- A point of the closed past cone is before `p`; of the open one, long before. -/
theorem le_of_cone (hC : C.toPrecausality = A.precausality) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex))
    (ht : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ⊆ ψ.target) {w : ParticleSpace θ} (h1 : -δ ≤ w.1) (h2 : rad w.2 ≤ -w.1) :
    C.le ⊤ (ψ.symm w) p ∧ (rad w.2 < -w.1 → C.lt ⊤ (ψ.symm w) p) := by
  obtain ⟨t, y⟩ := w
  change -δ ≤ t at h1
  change rad y ≤ -t at h2
  have hr0 := rad_nonneg y
  have hpe : ψ.symm (0, apex) = p := by rw [← h0, ψ.left_inv hp]
  rcases (show t ≤ 0 by linarith).eq_or_lt with e | ht0
  · subst e
    have : y = apex := rad_eq_zero.1 (le_antisymm (by linarith) hr0)
    subst this
    refine ⟨by rw [hpe]; exact C.le_refl trivial, fun h3 => ?_⟩
    have h4 : rad (apex : SphHemiCone θ) < -(0 : ℝ) := h3
    linarith [rad_nonneg (apex : SphHemiCone θ)]
  obtain ⟨g, g0, g1, g2, g3⟩ := exists_radial y
  have hnt : 0 < -t := by linarith
  -- the graph over `[t, 0]`
  have hmem : ∀ τ ∈ Icc t 0, (τ - t) / -t ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
    ⟨div_nonneg (by linarith [hτ.1]) hnt.le, by rw [div_le_one hnt]; linarith [hτ.2]⟩
  have hLip : Causal.LipOn (rad y / -t) (fun τ => g ((τ - t) / -t)) t 0 := fun τ hτ τ' hτ' => by
    show dist (g _) (g _) ≤ _
    rw [g2 _ (hmem τ hτ) _ (hmem τ' hτ'), ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hnt]
    exact le_of_eq (by ring)
  have hc1 : rad y / -t ≤ 1 := by rw [div_le_one hnt]; exact h2
  obtain ⟨c1, c2⟩ := ParticleChart.isCurve_particleGraph (θ := θ) hc1 ht0 hLip
  have htgt : ∀ u ∈ Icc (0 : ℝ) 1, (t + (0 - t) * u, g ((t + (0 - t) * u - t) / -t)) ∈ ψ.target := fun u hu => by
    have e : t + (0 - t) * u ∈ Icc t 0 := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ht ⟨abs_le.2 ⟨by linarith [e.1], by linarith [e.2]⟩, ?_⟩
    show rad (g _) ≤ δ
    rw [g3 _ (hmem _ e)]
    have := (hmem _ e).1
    nlinarith
  have e0 : ψ.symm (t + (0 - t) * 0, g ((t + (0 - t) * 0 - t) / -t)) = ψ.symm (t, y) := by
    rw [mul_zero, add_zero, sub_self, zero_div, g0]
  have e1 : ψ.symm (t + (0 - t) * 1, g ((t + (0 - t) * 1 - t) / -t)) = p := by
    rw [mul_one, zero_sub, add_neg_cancel, zero_sub, div_self hnt.ne', g1, hpe]
  refine ⟨(le_iff_of_toPrecausality hC _ _ _).2 (.single ⟨_, hψ.symm.isCurve (isKInvariant_kle _) c1 htgt, fun _ _ => trivial, e0, e1⟩), fun h3 => ?_⟩
  exact (lt_iff_of_toPrecausality hC _ _ _).2 (.single ⟨_, hψ.symm.isCurve (isKInvariant_klt _) (c2 (by rw [div_lt_one hnt]; exact h3)) htgt, fun _ _ => trivial, e0, e1⟩)

variable {T : Type*} [TopologicalSpace T] {Sm Sp : Set M}

omit hθ0 in
/-- `S₋` is achronal, because it is in the frontier of the slab. -/
theorem disjoint_Iplus (h : IsSlabFor A C T p (particleTube ψ 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp) {z : M} (hz : z ∈ Sm) : z ∉ C.Iplus ⊤ Sm := fun h1 => by
  have h2 : z ∈ frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by rw [h.frontier_eq]; exact Or.inl hz
  rw [h.isOpen.frontier_eq] at h2
  exact h2.2 ⟨h1, h.lt hz⟩

/-- **The closed past cone of `p` in the tube is closed in `M₁′ = I⁺(S₋)`**: its lower cap is on `S₋`. -/
theorem isOpen_diff_pastCone [T2Space M] (hC : C.toPrecausality = A.precausality) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex))
    (hδ : 0 < δ) (hδr : δ < r) (hr : r < Real.pi / 2) (ht : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ.target)
    (h : IsSlabFor A C T p (particleTube ψ 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp) : IsOpen (C.Iplus ⊤ Sm \ pastCone ψ δ r) := by
  have ht' : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ⊆ ψ.target := fun w hw => ht ⟨hw.1, hw.2.trans hδr.le⟩
  have hSm : IsClosed Sm := h.spacelike_past.1
  -- the lower cap is on `S₋`
  have hcap : ∀ y : SphHemiCone θ, rad y ≤ δ → ψ.symm (-δ, y) ∈ Sm := by
    have hopen : ∀ y : SphHemiCone θ, rad y < δ → ψ.symm (-δ, y) ∈ Sm := fun y hy => by
      have hw : ((-δ, y) : ParticleSpace θ) ∈ ψ.target := ht' ⟨by rw [abs_neg, abs_of_pos hδ], hy.le⟩
      have h1 : C.lt ⊤ (ψ.symm (-δ, y)) p := (le_of_cone hC hψ hp h0 ht' le_rfl (by show rad y ≤ - -δ; rw [neg_neg]; exact hy.le)).2 (by show rad y < - -δ; rw [neg_neg]; exact hy)
      have h2 : ψ.symm (-δ, y) ∈ frontier (particleTube ψ 0 δ r) ∩ C.Iminus ⊤ {p} := by
        refine ⟨?_, p, rfl, h1⟩
        rw [(isOpen_particleTube ψ δ r).frontier_eq]
        refine ⟨?_, fun h3 => ?_⟩
        · have hc : Tendsto (fun s : ℝ => ψ.symm (-δ + s, y)) (𝓝[>] 0) (𝓝 (ψ.symm (-δ, y))) := by
            have h3 : ContinuousAt (fun s : ℝ => ψ.symm (-δ + s, y)) 0 := by
              refine ContinuousAt.comp_of_eq (g := ψ.symm) (f := fun s : ℝ => ((-δ + s, y) : ParticleSpace θ)) (ψ.continuousAt_symm hw) (by fun_prop) (by rw [add_zero])
            have h4 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            rwa [add_zero] at h4
          refine mem_closure_of_tendsto hc ?_
          filter_upwards [Ioo_mem_nhdsGT hδ] with s hs
          have h5 : |(-δ + s : ℝ)| < δ := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have h6 : ((-δ + s, y) : ParticleSpace θ) ∈ ψ.target := ht' ⟨h5.le, hy.le⟩
          exact ⟨ψ.map_target h6, by rw [ψ.right_inv h6, sub_zero]; exact h5, by rw [ψ.right_inv h6]; exact hy.trans hδr⟩
        · have h4 := h3.2.1
          rw [ψ.right_inv hw, sub_zero, abs_neg, abs_of_pos hδ] at h4
          exact lt_irrefl _ h4
      rw [← h.cap_past] at h2
      exact h2.2
    intro y hy
    obtain ⟨g, g0, g1, g2, g3⟩ := exists_radial y
    rcases (rad_nonneg y).eq_or_lt with e | e
    · exact hopen y (e ▸ hδ)
    have hw : ((-δ, y) : ParticleSpace θ) ∈ ψ.target := ht' ⟨by rw [abs_neg, abs_of_pos hδ], hy⟩
    have hg : Tendsto g (𝓝[>] 0) (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h1 : Tendsto (fun s : ℝ => s * rad y) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => s * rad y) (𝓝 0) (𝓝 (0 * rad y)) := (continuous_id.mul continuous_const).tendsto 0
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with s hs
      rw [← g0, g2 s ⟨hs.1.le, hs.2.le⟩ 0 ⟨le_rfl, zero_le_one⟩, sub_zero, abs_of_pos hs.1, g0]
    have h2 : Tendsto (fun s => ψ.symm (-δ, g s)) (𝓝[>] 0) (𝓝 (ψ.symm (-δ, y))) :=
      (ψ.continuousAt_symm hw).tendsto.comp (tendsto_const_nhds.prodMk_nhds hg)
    refine hSm.mem_of_tendsto h2 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with s hs
    refine hopen _ ?_
    rw [g3 s ⟨hs.1.le, hs.2.le⟩]
    nlinarith [hs.1]
  -- the compact cone
  let Kc : Set (ParticleSpace θ) := {w | |w.1| ≤ δ ∧ rad w.2 ≤ r} ∩ {w | rad w.2 ≤ -w.1}
  have hKc : IsCompact Kc := by
    have h1 : IsCompact (Metric.closedBall (apex : SphHemiCone θ) r) := isCompact_closedBall_apex hr
    have h2 : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} = Icc (-δ) δ ×ˢ Metric.closedBall (apex : SphHemiCone θ) r := by
      ext w
      rw [mem_prod, Metric.mem_closedBall, dist_apex, mem_Icc, ← abs_le]; rfl
    refine IsCompact.inter_right ?_ (isClosed_le (continuous_rad.comp continuous_snd) continuous_fst.neg)
    rw [h2]; exact isCompact_Icc.prod h1
  have hKcl : IsClosed (ψ.symm '' Kc) := (hKc.image_of_continuousOn (ψ.continuousOn_symm.mono fun w hw => ht hw.1)).isClosed
  have e : C.Iplus ⊤ Sm \ pastCone ψ δ r = C.Iplus ⊤ Sm ∩ (ψ.symm '' Kc)ᶜ := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rintro ⟨w, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
      have hw := ht ⟨h3, h4⟩
      have h5 : rad w.2 ≤ -w.1 := h5
      have h6 := rad_nonneg w.2
      rcases (abs_le.1 h3).1.eq_or_lt with h7 | h7
      · refine disjoint_Iplus h (hcap w.2 (by linarith)) ?_
        rw [h7]; exact h1
      · exact h2 ⟨⟨ψ.map_target hw, by rw [ψ.right_inv hw, sub_zero]; exact abs_lt.2 ⟨h7, by linarith⟩, by rw [ψ.right_inv hw]; linarith⟩,
          by rw [ψ.right_inv hw]; exact h5⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun h3 => h2 ⟨ψ z, ⟨⟨?_, h3.1.2.2.le⟩, h3.2⟩, ψ.left_inv h3.1.1⟩⟩
      have := h3.1.2.1; rw [sub_zero] at this; exact this.le
  rw [e]
  exact C.isOpen_Iplus.inter hKcl.isOpen_compl

/-- **`J⁻(p) ∩ M₁′` is the closed past cone of `p` in the tube.** -/
theorem Jminus_inter_eq [T2Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hψ : A.IsIso (particleStructure θ) ψ) (hp : p ∈ ψ.source) (h0 : ψ p = (0, apex))
    (hδ : 0 < δ) (hδr : δ < r) (hr : r < Real.pi / 2) (ht : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ.target)
    (h : IsSlabFor A C T p (particleTube ψ 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp) : C.Iplus ⊤ Sm ∩ C.Jminus ⊤ {p} = pastCone ψ δ r := by
  have ht' : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ δ} ⊆ ψ.target := fun w hw => ht ⟨hw.1, hw.2.trans hδr.le⟩
  have hTM : particleTube ψ 0 δ r ⊆ C.Iplus ⊤ Sm := fun z hz => (h.subset hz).1
  have hpt : p ∈ pastCone ψ δ r := ⟨⟨hp, by rw [h0, sub_zero, abs_zero]; exact hδ, by rw [h0, rad_eq_zero.2 rfl]; exact hδ.trans hδr⟩, by rw [h0]; show rad apex ≤ -(0 : ℝ); rw [rad_eq_zero.2 rfl, neg_zero]⟩
  apply Subset.antisymm
  · rintro z ⟨hzM, _, rfl, hzp⟩
    let M' : Opens M := ⟨C.Iplus ⊤ Sm, C.isOpen_Iplus⟩
    let O : Opens M := ⟨particleTube ψ 0 δ r, isOpen_particleTube ψ δ r⟩
    have hne : Nonempty M' := ⟨⟨z, hzM⟩⟩
    let χ : OpenPartialHomeomorph M' (ParticleSpace θ) := (M'.openPartialHomeomorphSubtypeCoe hne).trans (ψ.restrOpen O O.isOpen)
    have hχ : (A.restrictOpens M').IsIso (particleStructure θ) χ := (A.isIso_restrictOpens_incl M' hne).trans (isIso_restrOpen hψ O)
    have hχs : ∀ y : M', y ∈ χ.source ↔ (y : M) ∈ particleTube ψ 0 δ r := fun y => by
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter]
      exact ⟨fun h1 => h1.2, fun h1 => ⟨h1.1, h1⟩⟩
    have hset : χ.source ∩ χ ⁻¹' {w | rad w.2 ≤ 0 - w.1} = Subtype.val ⁻¹' pastCone ψ δ r := by
      ext y
      rw [mem_inter_iff, hχs]
      refine and_congr Iff.rfl ?_
      show rad (ψ y).2 ≤ 0 - (ψ y).1 ↔ rad (ψ y).2 ≤ -(ψ y).1
      rw [zero_sub]
    have hcl : IsClosed (χ.source ∩ χ ⁻¹' {w | rad w.2 ≤ 0 - w.1}) := by
      rw [hset, ← isOpen_compl_iff]
      have h1 : (Subtype.val ⁻¹' pastCone ψ δ r : Set M')ᶜ = Subtype.val ⁻¹' (C.Iplus ⊤ Sm \ pastCone ψ δ r) := by
        ext y; exact ⟨fun h2 => ⟨y.2, h2⟩, fun h2 => h2.2⟩
      rw [h1]
      exact (isOpen_diff_pastCone hC hψ hp h0 hδ hδr hr ht h).preimage continuous_subtype_val
    have hPu := pushUp_particle hA hC
    have hfut : ∀ a b, C.le ⊤ a b → a ∈ C.Iplus ⊤ Sm → b ∈ C.Iplus ⊤ Sm := fun a b hab ⟨m, hm, hma⟩ => ⟨m, hm, hPu.lt_of_lt_of_le hma hab⟩
    -- one curve
    have step : ∀ a b, CurveJoin (A.IsCurve (KLe (-1))) ((⊤ : Opens M) : Set M) a b → a ∈ C.Iplus ⊤ Sm → b ∈ pastCone ψ δ r → a ∈ pastCone ψ δ r := by
      classical
      rintro a b ⟨γ, hγ, -, rfl, rfl⟩ ha hb
      have hM : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ C.Iplus ⊤ Sm := fun s hs => hfut _ _ (le_of_curve hC hγ le_rfl hs.1 hs.2) ha
      let γ' : ℝ → M' := fun s => if hs : γ s ∈ C.Iplus ⊤ Sm then ⟨γ s, hs⟩ else ⟨γ 0, ha⟩
      have hγ' : ∀ s ∈ Icc (0 : ℝ) 1, (γ' s : M) = γ s := fun s hs => by
        show ((dite _ _ _ : M') : M) = _
        rw [dif_pos (hM s hs)]
      have h1 : (A.restrictOpens M').IsCurve (KLe (-1)) γ' :=
        (isCurve_restrictOpens_iff (isKInvariant_kle _)).2 (GX.SlicePush.isCurve_congr_Icc hγ hγ')
      have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have h2 := past_trap hχ hcl h1 le_rfl zero_le_one le_rfl (by
        rw [hset]; show (γ' 1 : M) ∈ pastCone ψ δ r; rw [hγ' 1 i1]; exact hb)
      rw [hset] at h2
      have h3 : (γ' 0 : M) ∈ pastCone ψ δ r := h2
      rwa [hγ' 0 i0] at h3
    rw [le_iff_of_toPrecausality hC] at hzp
    induction hzp using Relation.TransGen.head_induction_on with
    | single h1 => exact step _ _ h1 hzM hpt
    | head h1 h2 ih =>
      exact step _ _ h1 hzM (ih (hfut _ _ ((le_iff_of_toPrecausality hC _ _ _).2 (.single h1)) hzM))
  · intro z hz
    refine ⟨hTM hz.1, p, rfl, ?_⟩
    have h1 := hz.1.2.1
    rw [sub_zero] at h1
    have := (le_of_cone hC hψ hp h0 ht' (w := ψ z) (abs_lt.1 h1).1.le hz.2).1
    rwa [ψ.left_inv hz.1.1] at this

end Past

/-! ## 8. A globally hyperbolic particle structure in which a collision replaces a particle -/

section Main

/-- A vector of positive time coordinate is after `p₀` in static time. -/
theorem tm_pos {v : 𝕄} (h : 0 < v.1) : 0 < tm v := by
  have h1 : 0 ≤ tm v := by
    show 0 ≤ Real.arccos 1 + Complex.arg _
    rw [Real.arccos_one, zero_add, Complex.arg_nonneg_iff]
    exact (mul_pos (kStrM_pos _) h).le
  refine lt_of_le_of_ne h1 fun h2 => ?_
  have h3 : adsRad (adsConeLift 1 v).space * Real.sin (tm v) = kStrM (-1 * Causal.Flat.minkQ v) * v.1 := by
    have := adsCoverMap_adsConeLift (η := 1) (Or.inl rfl) v
    rw [one_smul] at this
    exact congrArg (fun q : KAmb 2 => q.2.1) this
  rw [← h2, Real.sin_zero, mul_zero] at h3
  exact (mul_pos (kStrM_pos _) h).ne h3

variable {M₁ : Type u} [TopologicalSpace M₁] {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}
  {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)} {V : Susp Dbl → 𝕄}

/-- The points of `e(Σ)` that are not in the closed past cone of the vertex are not on the cone on `[v₁, v₂]`. -/
theorem mem_source_of_not_past (h : IsFoldModel T B J V) {z : Susp Dbl} (hz : ¬ rd (V z) ≤ -tm (V z)) : z ∈ J.source := by
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
  rcases eq_zero_or_pos r with h0 | h0
  · exact absurd (by rw [h.vertex _ (show Susp.mk (y, r) ∈ (Susp.O : Set (Susp Dbl)) from h0), tm_zero, rd_zero, neg_zero]) hz
  rw [h.source]
  refine ⟨(y, r), ⟨?_, h0⟩, rfl⟩
  by_contra hy
  have hy0 : bary y 0 = 0 := le_antisymm (not_lt.1 hy) (bary_nonneg y 0)
  refine hz (rd_lt_neg_tm ?_).le
  have h1 := T.past_of_μ (z := T.foldV y) (by rw [T.μ_foldV, hy0]) (by rw [T.μ_foldV]; exact bary_nonneg y 1) (by rw [T.μ_foldV]; exact bary_nonneg y 2) (T.foldV_ne_zero y)
  have h2 := Causal.Flat.lorentz.isFutureTimelike_apply g.2 h1
  have h3 : (0 : ℝ) < ((r * ρ y : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (mul_pos h0 (hρ0 y))
  rw [hV, ← smul_neg, ← map_neg]
  refine ⟨mul_pos h3 h2.1, ?_⟩
  rw [Causal.Flat.minkQ_smul]; exact mul_neg_of_pos_of_neg (pow_pos h3 2) h2.2

/-- **What is common to `M₁′` and `M₂`** in a collision `M₂`: `N₀`, for `N₀ = M₁′ ∖ J⁻(p)`. `limit` says that some filter of `N₀` tends to `p` in `M₁` and
to `p₀` in `M₂`; in the proof it is the particle after `p`, and the statement does not say so. -/
structure IsCommonPart (A₁ : SingularKStructure (-1) M₁) (p : M₁) (V : Susp Dbl → 𝕄) {M' U N₀ : Opens M₁} {C₀ : Opens (Susp Dbl)} (hNM : N₀ ≤ M') (hNU : N₀ ≤ U)
    {M₂ : Type u} [TopologicalSpace M₂] (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂) : Prop where
  emb₁ : (A₁.restrictOpens N₀).IsIsometricEmbedding (A₁.restrictOpens M') (opensIncl hNM)
  emb₂ : (A₁.restrictOpens N₀).IsIsometricEmbedding A₂ (i ∘ opensIncl hNU)
  range₂ : range (i ∘ opensIncl hNU) = (k '' {c | rd (V c) ≤ -tm (V c)})ᶜ
  limit : ∃ F : Filter N₀, F.NeBot ∧ Tendsto (fun z : N₀ => (z : M₁)) F (𝓝 p) ∧ Tendsto (i ∘ opensIncl hNU) F (𝓝 p₀)

/-- **A particle is replaced by a collision in a globally hyperbolic spacetime** (l.2768–2771). `M₁` a Hausdorff, second countable particle structure at κ = −1, `C` its
Causality of record, `S₀` a Cauchy surface of record, `p ∈ S₀` a point of a particle of cone angle `θ`, `T` a triangle with one future and two past vertices, of angle `θ/2` at `v₀`
(so `θ < 2π`; there is one for each, `GX.HSTri.HSTriangle.exists_angle`), `B` a lifted structure of its double `Σ`, `O ⊇ S₀` open, `N` a neighbourhood of `p`. There are a chart `ψ₁` at `p` into `𝒫_θ` and a reading
`J`, `V` of `e(Σ)` in `𝒫_θ` such that, for all `0 < δ < r` small, the tube `{|t| < δ, σ < r}` is in `N`, has slices `S₋`, `S₊` that bound a slab of closure in `O`, and with `M₁′ = I⁺(S₋)`, `κ ⊆ J⁻(p) ∩ M₁′`, `N₀ = M₁′ ∖ J⁻(p)`:
`J⁻(p) ∩ M₁′` is the closed past cone of `p` in the tube, `κ` is closed in `M₁′`, and there is `M₂ = (M₁′ ∖ κ) ∪ C₀`, a Hausdorff singular AdS spacetime, second countable, with one interaction `p₀`, in the place of `p`; `N₀` is open in `M₁′`
and in `M₂`; a filter of `N₀` (in the proof, the particle after `p`) tends to `p` in `M₁` and to `p₀` in `M₂`. -/
theorem exists_collision_of_cauchy [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} (hA : A₁.IsParticleStructure)
    {S₀ : Set M₁} (hS : A₁.IsCauchySurfaceFor C S₀) {p : M₁} (hp : p ∈ S₀) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle = θ) (hTθ : 2 * T.angle 0 = θ)
    (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) {O : Set M₁} (hO : IsOpen O) (hSO : S₀ ⊆ O) {N : Set M₁} (hN : N ∈ 𝓝 p) :
    ∃ (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄) (r₀ : ℝ),
      A₁.IsIso (particleStructure θ) ψ₁ ∧ p ∈ ψ₁.source ∧ ψ₁ p = (0, apex) ∧ IsFoldModel T B J V ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ₁.target ∧ particleTube ψ₁ 0 δ r ⊆ N ∧
        ∃ (Sm Sp : Set M₁) (M' U N₀ : Opens M₁) (C₀ : Opens (Susp Dbl)),
          IsSlabFor A₁ C S₀ p (particleTube ψ₁ 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧ IsSmoothSpacelikeSurface A₁ Sm ∧ IsSmoothSpacelikeSurface A₁ Sp ∧
          closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧
          (∀ q x, C.le ⊤ q x → q ∈ C.Jminus ⊤ S₀ → q ∉ O → x ∈ C.Jplus ⊤ S₀ → x ∉ O → x ∈ M') ∧
          (M' : Set M₁) = C.Iplus ⊤ Sm ∧ (U : Set M₁) = (M' : Set M₁) \ kapCone ψ₁ J δ r ∧ (N₀ : Set M₁) = (M' : Set M₁) \ C.Jminus ⊤ {p} ∧
          (C₀ : Set (Susp Dbl)) = piece V δ r ∧ (M' : Set M₁) ∩ C.Jminus ⊤ {p} = pastCone ψ₁ δ r ∧ kapCone ψ₁ J δ r ⊆ C.Jminus ⊤ {p} ∧ particleTube ψ₁ 0 δ r ⊆ M' ∧
          ∃ (hNM : N₀ ≤ M') (hNU : N₀ ≤ U) (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂),
            T2Space M₂ ∧ SecondCountableTopology M₂ ∧ IsCollision A₁ B ψ₁ J δ r U C₀ A₂ i k p₀ ∧ IsCommonPart A₁ p V hNM hNU A₂ i k p₀ := by
  have hC := hS.1
  obtain ⟨J, V, h⟩ := exists_foldModel T hB hB' hTθ
  obtain ⟨ψ₁, hpψ, -, h0, hψ⟩ := ParticleChart.exists_isIso_particle hv hQ hθ hN 0
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1 (ψ₁.open_target.mem_nhds (h0 ▸ ψ₁.map_source hpψ))
  obtain ⟨r₁, hr₁, hslab⟩ := exists_flat_slab hA hS hψ hp hpψ h0 hO hSO hN
  have hπ := Real.pi_pos
  refine ⟨ψ₁, J, V, min r₁ (min (d / 2) (Real.pi / 4)), hψ, hpψ, h0, h, lt_min hr₁ (lt_min (by linarith) (by linarith)),
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith), fun δ r hδ hδr hr => ?_⟩
  have hrd : r ≤ d / 2 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrπ : r ≤ Real.pi / 4 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht : {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ₁.target := fun w hw => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_apex]
    exact max_lt (by linarith [hw.1]) (by linarith [hw.2]))
  obtain ⟨hsub, Sm, Sp, k1, k2, k3, k4, k5⟩ := hslab δ r hδ hδr (hr.trans (min_le_left _ _))
  have hr2 : r < Real.pi / 2 := by linarith
  have hPc := isOpen_diff_pastCone hC hψ hpψ h0 hδ hδr hr2 ht k1
  have hJm := Jminus_inter_eq hA hC hψ hpψ h0 hδ hδr hr2 ht k1
  let M' : Opens M₁ := ⟨C.Iplus ⊤ Sm, C.isOpen_Iplus⟩
  have hδπ : δ ≤ Real.pi / 2 := by linarith
  let U : Opens M₁ := ⟨(M' : Set M₁) \ kapCone ψ₁ J δ r, isOpen_diff_kapCone h hδπ hPc⟩
  have hN₀ : (M' : Set M₁) \ C.Jminus ⊤ {p} = (M' : Set M₁) \ pastCone ψ₁ δ r := by
    rw [← hJm]; ext z; exact ⟨fun h1 => ⟨h1.1, fun h2 => h1.2 h2.2⟩, fun h1 => ⟨h1.1, fun h2 => h1.2 ⟨h1.1, h2⟩⟩⟩
  let N₀ : Opens M₁ := ⟨(M' : Set M₁) \ C.Jminus ⊤ {p}, by rw [hN₀]; exact hPc⟩
  let C₀ : Opens (Susp Dbl) := ⟨piece V δ r, isOpen_piece h δ r⟩
  have hkap : kapCone ψ₁ J δ r ⊆ C.Jminus ⊤ {p} := fun z hz => (hJm.symm ▸ kapCone_subset h hδπ hz : z ∈ C.Iplus ⊤ Sm ∩ C.Jminus ⊤ {p}).2
  have hTM : particleTube ψ₁ 0 δ r ⊆ M' := fun z hz => (k1.subset hz).1
  have hNM : N₀ ≤ M' := fun z hz => hz.1
  have hNU : N₀ ≤ U := fun z hz => ⟨hz.1, fun h1 => hz.2 (hkap h1)⟩
  have hNm : ∀ z, z ∈ N₀ ↔ z ∈ M' ∧ z ∉ pastCone ψ₁ δ r := fun z => by
    have := Set.ext_iff.1 hN₀ z; exact this
  obtain ⟨M₂, tM, A₂, i, k, p₀, H⟩ := exists_collision hA.isSingularAdSSpacetime hA hψ hB hB' h hδ (hδ.trans hδr) hr2.le
    (fun w hw => ht ⟨hw.1.le, hw.2.le⟩) hTM (U := U) rfl (C₀ := C₀) rfl
  -- the points of the particle after `p`
  obtain ⟨g, ρ, hρ0, hV, -⟩ := h.lifts
  have hOv : Susp.mk (vertex 0, 0) ∈ (Susp.O : Set (Susp Dbl)) := rfl
  have hc : Continuous fun s : ℝ≥0 => Susp.mk (vertex 0, s) := Susp.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hOC : Susp.mk (vertex 0, 0) ∈ C₀ := by
    show |tm (V _)| < δ ∧ rd (V _) < r
    rw [h.vertex _ hOv, tm_zero, rd_zero, abs_zero]; exact ⟨hδ, hδ.trans hδr⟩
  have hvJ : ∀ s : ℝ≥0, 0 < s → Susp.mk (vertex 0, s) ∈ J.source := fun s hs => by
    rw [h.source]; exact ⟨(vertex 0, s), ⟨by show 0 < bary (vertex 0) 0; rw [bary_vertex, if_pos rfl]; exact one_pos, hs⟩, rfl⟩
  have hvC : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, 0 < s ∧ Susp.mk (vertex 0, s) ∈ C₀ := by
    have h1 : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, Susp.mk (vertex 0, s) ∈ C₀ := ((hc.tendsto 0).eventually (C₀.isOpen.mem_nhds hOC)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with s h2 h3 using ⟨h3, h2⟩
  have hvt : ∀ s : ℝ≥0, 0 < s → 0 < tm (V (Susp.mk (vertex 0, s))) := fun s hs => by
    refine tm_pos ?_
    rw [hV, T.foldV_vertex]
    exact mul_pos (NNReal.coe_pos.2 (mul_pos hs (hρ0 _))) (Causal.Flat.lorentz.isFutureTimelike_apply g.2 (by have := T.u_future 0; rwa [HSTriangle.u, if_pos rfl] at this)).1
  -- a point of `C₀` off the past cone is a point of `N₀`
  have hback : ∀ c : C₀, ¬ rd (V c) ≤ -tm (V c) → ∃ z : N₀, i (opensIncl hNU z) = k c ∧ (z : M₁) = ψ₁.symm (J c) := fun c hc' => by
    have hcJ := mem_source_of_not_past h hc'
    obtain ⟨e1, e2⟩ := h.coord c hcJ
    obtain ⟨b1, b2⟩ := (show |tm (V c)| < δ ∧ rd (V c) < r from c.2)
    rw [← e1] at b1; rw [← e2] at b2
    have hw : J c ∈ ψ₁.target := ht ⟨b1.le, b2.le⟩
    have hz1 : ψ₁.symm (J c) ∈ particleTube ψ₁ 0 δ r := ⟨ψ₁.map_target hw, by rw [ψ₁.right_inv hw, sub_zero]; exact b1, by rw [ψ₁.right_inv hw]; exact b2⟩
    have hz : ψ₁.symm (J c) ∈ N₀ := (hNm _).2 ⟨hTM hz1, fun h1 => hc' (by have := h1.2; rw [ψ₁.right_inv hw, e1, e2] at this; exact this)⟩
    exact ⟨⟨_, hz⟩, (H.glue _ _).2 ⟨hz1, hcJ, ψ₁.right_inv hw⟩, rfl⟩
  haveI : Nonempty N₀ := by
    obtain ⟨s, h1, h2⟩ := hvC.exists
    obtain ⟨z, -⟩ := hback ⟨_, h2⟩ (by
      show ¬ rd (V (Susp.mk (vertex 0, s))) ≤ -tm (V (Susp.mk (vertex 0, s)))
      have := hvt s h1; have := rd_nonneg (V (Susp.mk (vertex 0, s))); intro h3; linarith)
    exact ⟨z⟩
  haveI : T2Space M₂ := H.spacetime.spacetime.1.t2Space
  haveI : SecondCountableTopology M₂ := by
    haveI : SecondCountableTopology (Susp Dbl) := (suspHomeoR3 homeoSph2).secondCountableTopology
    let W : Bool → Set M₂ := fun b => if b then range i else range k
    haveI : ∀ b, SecondCountableTopology (W b) := fun b => by
      cases b
      · exact (H.emb₂.isOpenEmbedding.isEmbedding.toHomeomorph).symm.secondCountableTopology
      · exact (H.emb₁.isOpenEmbedding.isEmbedding.toHomeomorph).symm.secondCountableTopology
    refine secondCountableTopology_of_countable_cover (U := W) (fun b => ?_) (eq_univ_of_forall fun x => mem_iUnion.2 ?_)
    · cases b
      exacts [H.emb₂.isOpenEmbedding.isOpen_range, H.emb₁.isOpenEmbedding.isOpen_range]
    · rcases (H.cover ▸ mem_univ x : x ∈ range i ∪ range k) with h1 | h1
      exacts [⟨true, h1⟩, ⟨false, h1⟩]
  refine ⟨ht, hsub, Sm, Sp, M', U, N₀, C₀, k1, k2, k3, k4, k5, rfl, rfl, rfl, rfl, hJm, hkap, hTM, hNM, hNU, M₂, tM, A₂, i, k, p₀, inferInstance, inferInstance, H,
    ⟨A₁.isIsoEmbedding_opensIncl hNM, IsIsoEmbedding.comp (A₁.isIsoEmbedding_opensIncl hNU) H.emb₁, ?_, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨z, rfl⟩ ⟨c, hc', hcz⟩
      obtain ⟨h1, h2, h3⟩ := (H.glue _ _).1 hcz.symm
      obtain ⟨e1, e2⟩ := h.coord c h2
      refine ((hNm _).1 z.2).2 ⟨h1, ?_⟩
      have h3 : ψ₁ z = J c := h3
      rw [h3, e1, e2]; exact hc'
    · intro hx
      rcases (H.cover ▸ mem_univ x : x ∈ range i ∪ range k) with ⟨u, rfl⟩ | ⟨c, rfl⟩
      · by_cases hu : (u : M₁) ∈ pastCone ψ₁ δ r
        · exfalso
          have hut : ψ₁ u ∈ J.target := by by_contra h1; exact u.2.2 ⟨hu.1, h1⟩
          have hs := J.map_target hut
          have hri := J.right_inv hut
          obtain ⟨e1, e2⟩ := h.coord _ hs
          rw [hri] at e1 e2
          have b1 := hu.1.2.1
          rw [sub_zero, e1] at b1
          have b2 := hu.1.2.2
          rw [e2] at b2
          refine hx ⟨⟨J.symm (ψ₁ u), b1, b2⟩, ?_, ((H.glue _ _).2 ⟨hu.1, hs, hri.symm⟩).symm⟩
          show rd (V (J.symm (ψ₁ u))) ≤ -tm (V (J.symm (ψ₁ u)))
          rw [← e1, ← e2]; exact hu.2
        · exact ⟨⟨u, (hNm _).2 ⟨u.2.1, hu⟩⟩, rfl⟩
      · obtain ⟨z, hz, -⟩ := hback c fun h1 => hx ⟨c, h1, rfl⟩
        exact ⟨z, hz⟩
  · classical
    have hex : ∀ s : ℝ≥0, ∃ z : N₀, 0 < s ∧ Susp.mk (vertex 0, s) ∈ C₀ → (z : M₁) = ψ₁.symm (J (Susp.mk (vertex 0, s))) ∧
        ∀ hs : Susp.mk (vertex 0, s) ∈ C₀, i (opensIncl hNU z) = k ⟨_, hs⟩ := fun s => by
      by_cases hs : 0 < s ∧ Susp.mk (vertex 0, s) ∈ C₀
      · obtain ⟨z, h1, h2⟩ := hback ⟨_, hs.2⟩ (by
          show ¬ rd (V (Susp.mk (vertex 0, s))) ≤ -tm (V (Susp.mk (vertex 0, s)))
          have := hvt s hs.1; have := rd_nonneg (V (Susp.mk (vertex 0, s))); intro h3; linarith)
        exact ⟨z, fun _ => ⟨h2, fun _ => h1⟩⟩
      · exact ⟨Classical.arbitrary _, fun h1 => absurd h1 hs⟩
    choose Z hZ using hex
    haveI : (𝓝[>] (0 : ℝ≥0)).NeBot := inferInstance
    refine ⟨map Z (𝓝[>] 0), inferInstance, tendsto_map'_iff.2 ?_, tendsto_map'_iff.2 ?_⟩
    · have h1 : Tendsto (fun s : ℝ≥0 => J (Susp.mk (vertex 0, s))) (𝓝[>] 0) (𝓝 (0, apex)) := by
        have hVc : Tendsto (fun s : ℝ≥0 => V (Susp.mk (vertex 0, s))) (𝓝[>] 0) (𝓝 0) := by
          have := ((h.cont.comp hc).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          rwa [Function.comp_apply, h.vertex _ hOv] at this
        refine Tendsto.prodMk_nhds ?_ ?_
        · have h2 := (continuous_tm.tendsto 0).comp hVc
          rw [tm_zero] at h2
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact (h.coord _ (hvJ s hs)).1.symm
        · rw [tendsto_iff_dist_tendsto_zero]
          have h2 := (continuous_rd.tendsto 0).comp hVc
          rw [rd_zero] at h2
          refine h2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          rw [dist_apex]; exact (h.coord _ (hvJ s hs)).2.symm
      have h2 : Tendsto (fun s : ℝ≥0 => ψ₁.symm (J (Susp.mk (vertex 0, s)))) (𝓝[>] 0) (𝓝 p) := by
        have h3 := (ψ₁.continuousAt_symm (ψ₁.map_source hpψ)).tendsto
        rw [ψ₁.left_inv hpψ, h0] at h3
        exact h3.comp h1
      refine h2.congr' ?_
      filter_upwards [hvC] with s hs using ((hZ s hs).1).symm
    · have h1 : ContinuousAt k ⟨_, hOC⟩ := H.emb₂.isOpenEmbedding.continuous.continuousAt
      have h2 : k ⟨_, hOC⟩ = p₀ := H.vertex _ hOv
      rw [ContinuousAt, h2] at h1
      intro W hW
      have h3 := h1 hW
      rw [mem_map, nhds_subtype_eq_comap, mem_comap] at h3
      obtain ⟨W', hW', hsubW⟩ := h3
      have h4 : ∀ᶠ s : ℝ≥0 in 𝓝[>] 0, Susp.mk (vertex 0, s) ∈ W' := ((hc.tendsto 0).eventually hW').filter_mono nhdsWithin_le_nhds
      show ∀ᶠ s in 𝓝[>] 0, i (opensIncl hNU (Z s)) ∈ W
      filter_upwards [hvC, h4] with s hs hs'
      rw [(hZ s hs).2 hs.2]
      exact hsubW (show ((⟨_, hs.2⟩ : C₀) : Susp Dbl) ∈ W' from hs')

end Main

section Collision

variable {M₁ : Type u} [TopologicalSpace M₁] {θ : ℝ} [hθ0 : Fact (0 < θ)] {T : HSTriangle} {B : LiftedSingularHSStructure Dbl}

/-- **The static time on the two pieces is one function**: where `M₁′ ∖ κ` and `C₀` are glued, the static time of `C₀` and that of the tube agree. -/
theorem IsCollision.time_eq {A₁ : SingularKStructure (-1) M₁} {ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)}
    {V : Susp Dbl → 𝕄} {δ r : ℝ} {U : Opens M₁} {C₀ : Opens (Susp Dbl)} {M₂ : Type u} [TopologicalSpace M₂] {A₂ : SingularKStructure (-1) M₂} {i : U → M₂} {k : C₀ → M₂} {p₀ : M₂}
    (H : IsCollision A₁ B ψ₁ J δ r U C₀ A₂ i k p₀) (h : IsFoldModel T B J V) {u : U} {c : C₀} (huc : i u = k c) : (ψ₁ u).1 = tm (V c) ∧ rad (ψ₁ u).2 = rd (V c) := by
  obtain ⟨-, h2, h3⟩ := (H.glue u c).1 huc
  rw [h3]; exact h.coord c h2

/-- **The static time is strictly increasing along the causal curves of `M₂` in `C₀`**, the curves through `p₀` and through the cone on `[v₁, v₂]` included. -/
theorem IsCollision.time_strict {A₁ : SingularKStructure (-1) M₁} {ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)} {J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)}
    {V : Susp Dbl → 𝕄} {δ r : ℝ} {U : Opens M₁} {C₀ : Opens (Susp Dbl)} {M₂ : Type u} [TopologicalSpace M₂] {A₂ : SingularKStructure (-1) M₂} {i : U → M₂} {k : C₀ → M₂} {p₀ : M₂}
    (H : IsCollision A₁ B ψ₁ J δ r U C₀ A₂ i k p₀) (h : IsFoldModel T B J V) (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B)
    (hC₀ : (C₀ : Set (Susp Dbl)) = piece V δ r) (hδ : δ ≤ Real.pi / 2) {γ : ℝ → C₀} (hγ : A₂.IsCurve (KLe (-1)) (k ∘ γ)) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hne : ∃ s ∈ Icc a b, γ s ≠ γ a) : tm (V (γ a)) < tm (V (γ b)) := by
  obtain ⟨χ, h1, h2, h3⟩ := H.emb₂
  have hs : ∀ c, c ∈ χ.source := fun c => h1 ▸ mem_univ c
  have h4 := (h3.isCurve_symm_comp (isKInvariant_kle _) (U := univ) (fun c _ => hs c) hγ fun s _ => ⟨γ s, trivial, by rw [h2]; rfl⟩).1
  have h5 : χ.symm ∘ (k ∘ γ) = γ := funext fun s => by
    show χ.symm (k (γ s)) = γ s
    rw [← h2, χ.left_inv (hs _)]
  rw [h5] at h4
  have h6 := (isCurve_restrictOpens_iff (isKInvariant_kle _)).1 h4
  obtain ⟨s, hs1, hs2⟩ := hne
  refine CollisionGlue.time_strict (γ := fun s => (γ s : Susp Dbl)) h hB hB' h6 ha hb (fun s _ => ?_) ⟨s, hs1, fun e => hs2 (Subtype.ext e)⟩
  have h7 : (γ s : Susp Dbl) ∈ piece V δ r := hC₀ ▸ (γ s).2
  exact h7.1.trans_le hδ

/-- **The construction of the target.** `M₁` a Hausdorff, second countable, globally hyperbolic particle structure at κ = −1; `p` a point of a particle of cone angle `θ`; `T` a triangle of angle `θ/2` at
`v₀` (`θ < 2π`), `Σ` its double, `B` a lifted structure of `Σ`; `N` a neighbourhood of `p`. There are a Cauchy time function `τ`, `τ(p) = 0`, whose levels are smooth Cauchy surfaces, and, for all `0 < δ < r` small, a tube `{|t| < δ, σ < r}` about `p` in `N`
with slices `S₋`, `S₊` in `{|τ| < 1}`; with `M₁′ = I⁺(S₋)`, `N₀ = M₁′ ∖ J⁻(p)`, `κ ⊆ J⁻(p) ∩ M₁′`: `M₂ = (M₁′ ∖ κ) ∪ C₀` (`IsCollision`) is a Hausdorff, second countable singular AdS spacetime with one interaction; `N₀` is open in `M₁′` and in `M₂` (`IsCommonPart`),
and contains the Cauchy surface `τ⁻¹(1)` of `M₁`. -/
theorem exists_collision_of_globallyHyperbolic [T2Space M₁] [SecondCountableTopology M₁] {A₁ : SingularKStructure (-1) M₁} {C : Causal.Causality M₁} (hA : A₁.IsParticleStructure)
    (hG : A₁.IsGloballyHyperbolicFor C) {p : M₁} {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A₁.IsSingLinePointVia p Δ) (hQ : Causal.Flat.minkQ (Γ.pt : 𝕄) < 0) (hθ : Γ.coneAngle = θ) (hTθ : 2 * T.angle 0 = θ)
    (hB : B.toSingular = T.double) (hB' : IsLiftedSingularHSSurface Dbl B) {N : Set M₁} (hN : N ∈ 𝓝 p) :
    ∃ (τ : M₁ → ℝ) (ψ₁ : OpenPartialHomeomorph M₁ (ParticleSpace θ)) (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄) (r₀ : ℝ),
      C.IsCauchyTimeFunction τ ∧ (∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y) ∧ (∀ t : ℝ, IsSmoothCauchySurfaceFor A₁ C (τ ⁻¹' {t})) ∧ τ p = 0 ∧
      A₁.IsIso (particleStructure θ) ψ₁ ∧ p ∈ ψ₁.source ∧ ψ₁ p = (0, apex) ∧ IsFoldModel T B J V ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → {w : ParticleSpace θ | |w.1| ≤ δ ∧ rad w.2 ≤ r} ⊆ ψ₁.target ∧ particleTube ψ₁ 0 δ r ⊆ N ∧
        ∃ (Sm Sp : Set M₁) (M' U N₀ : Opens M₁) (C₀ : Opens (Susp Dbl)),
          IsSlabFor A₁ C (τ ⁻¹' {0}) p (particleTube ψ₁ 0 δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧ IsSmoothSpacelikeSurface A₁ Sm ∧ IsSmoothSpacelikeSurface A₁ Sp ∧ Sm ∪ Sp ⊆ {x | |τ x| < 1} ∧
          (M' : Set M₁) = C.Iplus ⊤ Sm ∧ (U : Set M₁) = (M' : Set M₁) \ kapCone ψ₁ J δ r ∧ (N₀ : Set M₁) = (M' : Set M₁) \ C.Jminus ⊤ {p} ∧
          (C₀ : Set (Susp Dbl)) = piece V δ r ∧ (M' : Set M₁) ∩ C.Jminus ⊤ {p} = pastCone ψ₁ δ r ∧ kapCone ψ₁ J δ r ⊆ C.Jminus ⊤ {p} ∧ particleTube ψ₁ 0 δ r ⊆ M' ∧
          τ ⁻¹' {1} ⊆ N₀ ∧
          ∃ (hNM : N₀ ≤ M') (hNU : N₀ ≤ U) (M₂ : Type u) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂),
            T2Space M₂ ∧ SecondCountableTopology M₂ ∧ IsCollision A₁ B ψ₁ J δ r U C₀ A₂ i k p₀ ∧ IsCommonPart A₁ p V hNM hNU A₂ i k p₀ := by
  obtain ⟨T₀, t1, t2, -, -, -, -, t7⟩ := GX.SmoothTimeFunction.bbsprop_ghtime hA hG
  have hC : C.toPrecausality = A₁.precausality := (t7 0).1.1
  let τ : M₁ → ℝ := fun x => T₀ x - T₀ p
  have hτc : Continuous τ := t1.1.continuous.sub continuous_const
  have hτs : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y := fun x y h hne => sub_lt_sub_right (t2 x y h hne) _
  have hτl : ∀ t : ℝ, IsSmoothCauchySurfaceFor A₁ C (τ ⁻¹' {t}) := fun t => by
    have : τ ⁻¹' {t} = T₀ ⁻¹' {t + T₀ p} := by
      ext x; show T₀ x - T₀ p = t ↔ T₀ x = t + T₀ p; exact sub_eq_iff_eq_add
    rw [this]; exact t7 _
  have hτp : τ p = 0 := sub_self _
  have hO : IsOpen {x | |τ x| < 1} := isOpen_lt hτc.abs continuous_const
  have hSO : τ ⁻¹' {0} ⊆ {x | |τ x| < 1} := fun x hx => by
    show |τ x| < 1
    rw [show τ x = 0 from hx, abs_zero]; exact one_pos
  obtain ⟨ψ₁, J, V, r₀, a1, a2, a3, a4, a5, a6, a7⟩ := exists_collision_of_cauchy hA (hτl 0).1 (p := p) hτp hv hQ hθ hTθ hB hB' hO hSO hN
  refine ⟨τ, ψ₁, J, V, r₀, GX.SmoothTimeFunction.isCauchyTimeFunction_of_strict hA hC hτc hτs fun t => (hτl t).1.2.2.2.2.2, hτs, hτl, hτp, a1, a2, a3, a4, a5, a6, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨b1, b2, Sm, Sp, M', U, N₀, C₀, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, d⟩ := a7 δ r hδ hδr hr
  refine ⟨b1, b2, Sm, Sp, M', U, N₀, C₀, c1, c2, c3, ?_, c6, c7, c8, c9, c10, c11, c12, fun x hx => ?_, d⟩
  · rw [← c1.frontier_eq]; exact frontier_subset_closure.trans c4
  · have hx : τ x = 1 := hx
    obtain ⟨I, γ, hγ, hxγ, hγτ⟩ := Causal.Causality.exists_inextensible_of_timeFunction (C := C) (W := ⊤) hτc hτs
      (Causal.Causality.CausalCurveOn.causalCurveIn_Icc
        (Causal.Causality.causalCurveOn_const (a := 0) (b := 0) (show x ∈ (⊤ : Opens M₁) from trivial)) le_rfl)
    obtain ⟨s, hs, hsx⟩ := hxγ ⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩
    have hs1 : s = 1 := by rw [← hγτ s hs, hsx, hx]
    have hlev : ∀ t : ℝ, t ∈ I ∧ τ (γ t) = t := fun t => by
      obtain ⟨_, ⟨⟨a, ha, rfl⟩, h1⟩, -⟩ := (hτl t).1.2.2.2.2.2 I γ hγ
      have h1 : τ (γ a) = t := h1
      rw [hγτ a ha] at h1
      subst h1
      exact ⟨ha, hγτ _ ha⟩
    have hle : ∀ t t' : ℝ, t ≤ t' → C.le ⊤ (γ t) (γ t') := fun t t' h1 => hγ.1.le_of_le (hlev t).1 (hlev t').1 h1
    have hx1 : γ 1 = x := by rw [← hs1]; exact hsx
    have hxM : x ∈ M' := by
      refine c5 (γ (-1)) x (hx1 ▸ hle _ _ (by norm_num)) ⟨γ 0, (hlev 0).2, hle _ _ (by norm_num)⟩ ?_ ⟨γ 0, (hlev 0).2, hx1 ▸ hle _ _ (by norm_num)⟩ ?_
      · show ¬ |τ (γ (-1))| < 1
        rw [(hlev (-1)).2]; norm_num
      · show ¬ |τ x| < 1
        rw [hx]; norm_num
    show x ∈ (N₀ : Set M₁)
    rw [c8]
    refine ⟨hxM, ?_⟩
    rintro ⟨q, hq, h1⟩
    rw [mem_singleton_iff.1 hq] at h1
    by_cases h2 : x = p
    · rw [h2, hτp] at hx; norm_num at hx
    · have := hτs _ _ h1 h2
      rw [hx, hτp] at this; norm_num at this

/-- **Instance**, every `θ ∈ ]0, 2π[`: `M₁ = ℝ × HypPlaneCone θ`, the Fuchsian spacetime of the hyperbolic plane with one cone point, globally hyperbolic, `p = (0, apex)` on its particle of cone angle `θ`. All the hypotheses of
`exists_collision_of_globallyHyperbolic` hold, for a triangle `T` and a lifted structure `B` of its double; so there is a collision `M₂` in the place of `p`, in every neighbourhood `N` of it. -/
theorem instance_collision {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧ A.IsGloballyHyperbolicFor C ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), A.IsSingLinePointVia p Δ ∧ Causal.Flat.minkQ (Γ.pt : 𝕄) < 0 ∧ Γ.coneAngle = θ) ∧
      ∃ (T : HSTriangle) (B : LiftedSingularHSStructure Dbl), 2 * T.angle 0 = θ ∧ B.toSingular = T.double ∧ IsLiftedSingularHSSurface Dbl B ∧
        ∀ N ∈ 𝓝 p, ∃ (ψ₁ : OpenPartialHomeomorph (ℝ × HypPlaneCone θ) (ParticleSpace θ)) (J : OpenPartialHomeomorph (Susp Dbl) (ParticleSpace θ)) (V : Susp Dbl → 𝕄) (δ r : ℝ)
          (U : Opens (ℝ × HypPlaneCone θ)) (C₀ : Opens (Susp Dbl)) (M₂ : Type) (_ : TopologicalSpace M₂) (A₂ : SingularKStructure (-1) M₂) (i : U → M₂) (k : C₀ → M₂) (p₀ : M₂),
          IsFoldModel T B J V ∧ particleTube ψ₁ 0 δ r ⊆ N ∧ T2Space M₂ ∧ A₂.IsInteraction p₀ ∧ IsCollision A B ψ₁ J δ r U C₀ A₂ i k p₀ := by
  haveI : Fact (0 < θ) := ⟨h0⟩
  intro A C p
  obtain ⟨a1, a2, a3, -, a4, -, -, ⟨L, _, Γ, Δ, a6, a7, a8⟩, -⟩ := GX.SurgeryCorollary.surgery_corollary_smooth_instance θ h0
  haveI := a1; haveI := a2
  obtain ⟨T, hT⟩ := HSTriangle.exists_angle (θ / 2) (by linarith) (by linarith)
  have hθ : 2 * T.angle 0 = θ := by rw [hT]; ring
  obtain ⟨B, hB, hB'⟩ := T.interaction.1
  have hG : A.IsGloballyHyperbolicFor C := ⟨_, a4.1⟩
  refine ⟨a1, a2, a3, hG, ⟨L, _, Γ, Δ, a6, a7, a8⟩, T, B, hθ, hB, hB', fun N hN => ?_⟩
  obtain ⟨τ, ψ₁, J, V, r₀, -, -, -, -, -, -, -, b8, b9, -, b10⟩ := exists_collision_of_globallyHyperbolic a3 hG a6 a7 a8 hθ hB hB' hN
  obtain ⟨-, c1, Sm, Sp, M', U, N₀, C₀, -, -, -, -, -, -, -, -, -, -, -, -, -, -, M₂, _, A₂, i, k, p₀, d1, -, d2, -⟩ := b10 (r₀ / 2) r₀ (by linarith) (by linarith) le_rfl
  exact ⟨ψ₁, J, V, r₀ / 2, r₀, U, C₀, M₂, _, A₂, i, k, p₀, b8, c1, d1, d2.spacetime.interaction, d2⟩

end Collision

end GX.CollisionGlue
