import Lorentz.BornInfeldCausal
import Lorentz.QuasilinearUniqueness
import Lorentz.BornInfeldGHDs.PastSets

/-!
# Globally hyperbolic developments of the subluminal Born–Infeld equation, from past sets of the plane `(ρ, σ)`

Programme target T-loc-born-infeld-ghds (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** Tools for the proof of
Eperon–Reall–Sbierski 1802.03020, Theorem 3.45 (`ghd_02_19.tex:560–724`), for any profiles `Φ₁`, `Φ₂`.

For `c > 0` the past of a point for `m̂ = c dρ dσ` is towards larger `ρ` and smaller `σ`. `IsGHDRegion Φ₁ Φ₂ t V`: the open set `V` is a past set, `Ψ` is
injective on it with `Φ₁'²Φ₂'² ≠ 1`, and it contains the curve `x⁰ ∘ Ψ = t`. Then:

* `IsGHDRegion.exists_isDiffeoOn`: `Ψ` is a diffeomorphism of `V` onto an open `U`, which contains the line `{x⁰ = t}`.
* `IsGHDRegion.globallyHyperbolic`: `(U, g)` is globally hyperbolic with Cauchy surface `{x⁰ = t}`, for ETT's notion and for the inextendible timelike curves.
* `IsGHDRegion.exists_developments`: one datum of which every such region gives a development, on a connected domain.
* `IsGHDRegion.exists_two_developments`: two such regions `V_a`, `V_b` give two globally hyperbolic developments of the same data on `{x⁰ = t}`. That the
  data are the same is not proved in the paper: a point of `{x⁰ = t}` has one preimage in `V_a` and one in `V_b`; they are the same point, because the
  curve `x⁰ ∘ Ψ = t` is in both regions and `Ψ` is injective on each.
* `IsGHDRegion.shift`: the shift of the profiles that carries `t` to `0`.

## Hypothesis checklist

| paper | here |
|---|---|
| `c = 1` | ⚠ weakened: every `c > 0` |
| `Φ₁ = Φ₂` | ⚠ weakened: any profiles |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Quasilinear

namespace BornInfeld

variable {Φ₁ Φ₂ : ℝ → ℝ} {V U : Opens (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {c t : ℝ}

/-! ### `Ψ` on the whole plane -/

/-- **`x⁰ ∘ Ψ = t` is a Cauchy surface of the plane `(ℝ², m̂)`**, `c > 0`, in the coordinates `ρ = x - t`, `σ = x + t`. Nothing is asked of the Jacobian of `Ψ`. -/
theorem IsProfile.isCauchySurface_level (h : IsProfile Φ₁ Φ₂) (t : ℝ) :
    (minkowskiTime ℝ).causality.IsCauchySurface {y : ℝ × ℝ | (hodographPt Φ₁ Φ₂ (nullCoord y)).1 = t} := by
  set I₁ : ℝ → ℝ := fun ρ ↦ ∫ x in Ioi ρ, deriv Φ₁ x ^ 2 with hI₁
  set I₂ : ℝ → ℝ := fun σ ↦ ∫ x in Iic σ, deriv Φ₂ x ^ 2 with hI₂
  have h1 : ∀ r, 0 ≤ I₁ r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : ∀ r, 0 ≤ I₂ r := fun r ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have m1 : ∀ {a b}, a ≤ b → I₁ b ≤ I₁ a := fun {a b} hab ↦
    setIntegral_mono_set (h.conv₁ a) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Ioi_subset_Ioi hab).eventuallyLE
  have m2 : ∀ {a b}, a ≤ b → I₂ a ≤ I₂ b := fun {a b} hab ↦
    setIntegral_mono_set (h.conv₂ b) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Iic_subset_Iic.2 hab).eventuallyLE
  have e : ∀ y : ℝ × ℝ, (hodographPt Φ₁ Φ₂ (nullCoord y)).1 = y.1 + (I₁ (y.2 - y.1) + I₂ (y.2 + y.1)) / 2 :=
    IsProfile.fst_hodographPt_nullCoord
  have hmono : ∀ {x y : ℝ × ℝ}, (minkowskiTime ℝ).causality.le ⊤ x y →
      I₁ (x.2 - x.1) ≤ I₁ (y.2 - y.1) ∧ I₂ (x.2 + x.1) ≤ I₂ (y.2 + y.1) := fun {x y} hxy ↦ by
    have h3 := abs_le.1 (minkowskiTime_le_iff.1 hxy)
    exact ⟨m1 (by linarith [h3.2]), m2 (by linarith [h3.1])⟩
  refine minkowskiTime_isCauchySurface_level (f := fun y ↦ (hodographPt Φ₁ Φ₂ (nullCoord y)).1)
    (continuous_fst.comp (h.contDiff_hodographPt.continuous.comp nullCoord.continuous)) (fun x y hxy hne ↦ ?_)
    (fun _ ↦ ⟨0, fun y _ ↦ ?_⟩) (fun y₀ ↦ ⟨(I₁ (y₀.2 - y₀.1) + I₂ (y₀.2 + y₀.1)) / 2, fun y hy ↦ ?_⟩) t
  · have h3 := hmono hxy
    have h4 := (minkowskiTime_eq_or_fst_lt hxy).resolve_left hne
    simp only [e]; linarith [h3.1, h3.2]
  · simp only [e]; linarith [h1 (y.2 - y.1), h2 (y.2 + y.1)]
  · have h3 := hmono hy
    simp only [e]; linarith [h3.1, h3.2]

/-- **`Ψ : ℝ² → ℝ²` is surjective**, for all profiles. -/
theorem IsProfile.surjective_hodograph (h : IsProfile Φ₁ Φ₂) : Function.Surjective (hodograph Φ₁ Φ₂) := by
  rintro ⟨ξ, η⟩
  set S : ℝ → ℝ := fun r ↦ η - ∫ x in Ioi r, deriv Φ₁ x ^ 2 with hS
  set F : ℝ → ℝ := fun r ↦ r - ∫ x in Iic (S r), deriv Φ₂ x ^ 2 with hF
  have hnn : ∀ s, 0 ≤ ∫ x in Iic s, deriv Φ₂ x ^ 2 := fun s ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hle : ∀ r, S r ≤ η := fun r ↦ by
    have : 0 ≤ ∫ x in Ioi r, deriv Φ₁ x ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    simp only [hS]; linarith
  have hup : ∀ r, ∫ x in Iic (S r), deriv Φ₂ x ^ 2 ≤ ∫ x in Iic η, deriv Φ₂ x ^ 2 := fun r ↦
    setIntegral_mono_set (h.conv₂ η) (Eventually.of_forall fun _ ↦ sq_nonneg _) (Iic_subset_Iic.2 (hle r)).eventuallyLE
  have hsur : Function.Surjective F := by
    refine Continuous.surjective (continuous_iff_continuousAt.2 fun r ↦ (h.hasDerivAt_reduced η r).continuousAt) ?_ ?_
    · exact tendsto_atTop_mono (fun r ↦ sub_le_sub_left (hup r) r) (tendsto_atTop_add_const_right _ _ tendsto_id)
    · exact tendsto_atBot_mono (fun r ↦ sub_le_self r (hnn _)) tendsto_id
  obtain ⟨r, hr⟩ := hsur ξ
  exact ⟨(r, S r), Prod.ext hr (by simp [hS, hodograph])⟩

/-! ### Past sets of the plane `(ρ, σ)` -/

/-- **A past set of `(ℝ², m̂)`, `c > 0`**: closed under larger `ρ` and smaller `σ`. -/
def IsPastRegion (V : Opens (ℝ × ℝ)) : Prop := ∀ p ∈ V, ∀ q : ℝ × ℝ, p.1 ≤ q.1 → q.2 ≤ p.2 → q ∈ V

/-- The past sets are those of the Minkowski plane, by `ρ = x - t`, `σ = x + t`. -/
theorem IsPastRegion.linPreimage (hV : IsPastRegion V) :
    ∀ p ∈ linPreimage nullCoord V, ∀ q, (minkowskiTime ℝ).causality.le ⊤ q p → q ∈ linPreimage nullCoord V := fun p hp q hqp ↦ by
  have h3 := abs_le.1 (minkowskiTime_le_iff.1 hqp)
  exact hV _ hp _ (by simp only [nullCoord_apply]; linarith [h3.2]) (by simp only [nullCoord_apply]; linarith [h3.1])

/-- A past set of the plane is connected: two points have a common past. -/
theorem IsPastRegion.isPreconnected (hV : IsPastRegion V) : IsPreconnected (V : Set (ℝ × ℝ)) := by
  refine isPreconnected_of_forall_pair fun p hp q hq ↦ ?_
  have key : ∀ p ∈ V, ∀ q : ℝ × ℝ, p.1 ≤ q.1 → q.2 ≤ p.2 → segment ℝ p q ⊆ V := fun p hp q h1 h2 z hz ↦ by
    obtain ⟨θ, ⟨h3, h4⟩, rfl⟩ := (segment_eq_image' ℝ p q).subset hz
    refine hV p hp _ ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]; nlinarith [mul_nonneg h3 (sub_nonneg.2 h1)]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]; nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]
  let m : ℝ × ℝ := (max p.1 q.1, min p.2 q.2)
  refine ⟨segment ℝ p m ∪ segment ℝ q m, union_subset (key p hp m (le_max_left _ _) (min_le_left _ _))
    (key q hq m (le_max_right _ _) (min_le_right _ _)), .inl (left_mem_segment ℝ _ _), .inr (left_mem_segment ℝ _ _), ?_⟩
  exact (convex_segment p m).isPreconnected.union m (right_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) (convex_segment q m).isPreconnected

/-- **The regions of the plane `(ρ, σ)` that give globally hyperbolic developments of data on `{x⁰ = t}`**, for `c > 0`: `V` is a past set, `Ψ` is injective on
it, its Jacobian does not vanish, and `V` contains the curve `x⁰ ∘ Ψ = t`. -/
structure IsGHDRegion (Φ₁ Φ₂ : ℝ → ℝ) (t : ℝ) (V : Opens (ℝ × ℝ)) : Prop where
  past : IsPastRegion V
  injOn : InjOn (hodograph Φ₁ Φ₂) V
  jacobian : ∀ p ∈ V, deriv Φ₁ p.1 ^ 2 * deriv Φ₂ p.2 ^ 2 ≠ 1
  level : ∀ p, (hodographPt Φ₁ Φ₂ p).1 = t → p ∈ V

namespace IsGHDRegion

variable (h : IsProfile Φ₁ Φ₂) (hV : IsGHDRegion Φ₁ Φ₂ t V)
include h hV

/-- `Ψ` is a diffeomorphism of `V` onto an open set `U` that contains the line `{x⁰ = t}`. -/
theorem exists_isDiffeoOn : ∃ U : Opens (ℝ × ℝ), IsDiffeoOn (hodograph Φ₁ Φ₂) V U ∧ {x : ℝ × ℝ | x.1 = t} ⊆ inMink U := by
  obtain ⟨U, hd⟩ := h.isDiffeoOn_of_injOn hV.injOn hV.jacobian
  refine ⟨U, hd, fun x hx ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.surjective_hodograph (nullCoord x)
  have h1 : hodographPt Φ₁ Φ₂ p = x := by rw [hodographPt, hp, nullCoord.symm_apply_apply]
  rw [← h1]
  exact mem_inMink_hodographPt hd (hV.level p (by rw [h1]; exact hx))

/-- **`(U, g)` is globally hyperbolic with Cauchy surface `{x⁰ = t}`** (the step « it is easy to convince oneself », `ghd_02_19.tex:679, 685`), for ETT's
notion of Cauchy surface and for that of the inextendible timelike curves, and for every time orientation. -/
theorem globallyHyperbolic (hd : IsDiffeoOn (hodograph Φ₁ Φ₂) V U) (hΦ : IsHodographSolution Φ₁ Φ₂ V Φ) (hc : 0 < c)
    (τ : TimeOrientation (h.solutionMetric hd hΦ hc.ne')) : τ.causality.GloballyHyperbolic ∧
      τ.causality.IsCauchySurface (Subtype.val ⁻¹' {x : ℝ × ℝ | x.1 = t}) ∧
      τ.IsTimelikeCauchyOn ∞ ⊤ (Subtype.val ⁻¹' {x : ℝ × ℝ | x.1 = t}) := by
  have hP := hV.past.linPreimage
  have hpre := hV.past.isPreconnected
  obtain ⟨h1, h2, -⟩ := IsProfile.causal_properties_iff hpre τ (flatTime hc.ne' V) {x : ℝ × ℝ | x.1 = t}
  have h3 : τ.causality.IsCauchySurface (Subtype.val ⁻¹' {x : ℝ × ℝ | x.1 = t}) :=
    h2.2 ((flat_isCauchySurface_iff hc.ne' hc (mhat_nullCoord c) hpre _ {p | (hodographPt Φ₁ Φ₂ p).1 = t}).2
      (minkowskiTime_isCauchySurfaceOn_of_past hP (fun y hy ↦ hV.level (nullCoord y) hy) (h.isCauchySurface_level t)))
  exact ⟨h1.2 ((flat_globallyHyperbolic_iff hc.ne' hc (mhat_nullCoord c) hpre _).2 (minkowskiTime_globallyHyperbolicOn_of_past hP)), h3,
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) h3⟩

end IsGHDRegion

/-! ### The data on `{x⁰ = t}` -/

/-- The line `{x⁰ = t}`, `s ↦ (t, s)`. -/
def sliceEmb (t s : ℝ) : ℝ × ℝ := (t, s)

theorem range_sliceEmb (t : ℝ) : range (sliceEmb t) = {x : ℝ × ℝ | x.1 = t} := by
  ext x
  exact ⟨by rintro ⟨s, rfl⟩; rfl, fun hx ↦ ⟨x.2, Prod.ext (Eq.symm hx) rfl⟩⟩

theorem sliceEmb_isEmbedding (t : ℝ) : IsEmbedding (sliceEmb t) :=
  .of_leftInverse (f := Prod.snd) (fun _ ↦ rfl) continuous_snd (by unfold sliceEmb; fun_prop)

theorem contMDiff_sliceEmb (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (sliceEmb t) := (contDiff_const.prodMk contDiff_id).contMDiff

theorem mfderiv_sliceEmb (t p : ℝ) (X : ℝ) : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (sliceEmb t) p X : ℝ × ℝ) = (0, X) := by
  have h1 : HasFDerivAt (sliceEmb t) ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) p := (hasFDerivAt_const t p).prodMk (hasFDerivAt_id p)
  rw [mfderiv_eq_fderiv, h1.fderiv]; rfl

/-- `{x⁰ = t}` is spacelike for `g`, `c > 0`: `g(∂₁, ∂₁) = c (1 + (∂₁Φ)²)`. -/
theorem sliceEmb_spacelike (hc : 0 < c) (Φ : ℝ × ℝ → ℝ) (p X : ℝ) (hX : X ≠ 0) :
    0 < field (biForm c) Φ (sliceEmb t p) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (sliceEmb t) p X : ℝ × ℝ)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (sliceEmb t) p X : ℝ × ℝ) := by
  rw [mfderiv_sliceEmb]
  change 0 < biForm c _ _ _ _
  rw [biForm_apply]
  have h1 := mul_self_pos.2 hX
  have h2 := mul_self_nonneg (fderiv ℝ Φ (sliceEmb t p) (0, X))
  simp only
  nlinarith [mul_pos hc h1, mul_nonneg hc.le h2]

/-- **The data that a solution induces on `{x⁰ = t}`**, `c > 0`: `f₀ = Φ(t, ·)`, `α₀ = dΦ(t, ·)`. -/
def sliceData (hc : 0 < c) (t : ℝ) (hs : IsSolution (biForm c) (fun _ _ ↦ 0) U Φ) (hU : {x : ℝ × ℝ | x.1 = t} ⊆ U) :
    WaveData (biForm c) ℝ ℝ :=
  WaveData.ofSolution hs (sliceEmb_isEmbedding t) (contMDiff_sliceEmb t) (by simp) (fun _ ↦ hU rfl) (sliceEmb_spacelike hc Φ)

theorem sliceData_surface (hc : 0 < c) (t : ℝ) (hs : IsSolution (biForm c) (fun _ _ ↦ 0) U Φ) (hU : {x : ℝ × ℝ | x.1 = t} ⊆ U) :
    (sliceData hc t hs hU).surface = {x | x.1 = t} := range_sliceEmb t

/-! ### Two developments -/

/-- **One datum for all the regions**: there is a datum on `{x⁰ = t}` of which every region gives a globally hyperbolic development, on a connected domain. -/
theorem IsGHDRegion.exists_developments (h : IsProfile Φ₁ Φ₂) (hc : 0 < c) {V₀ : Opens (ℝ × ℝ)} (h₀ : IsGHDRegion Φ₁ Φ₂ t V₀) :
    ∃ D : WaveData (biForm c) ℝ ℝ, D.surface = {x | x.1 = t} ∧ ∀ V : Opens (ℝ × ℝ), IsGHDRegion Φ₁ Φ₂ t V → ∃ U : Opens (ℝ × ℝ),
      (U : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V ∧ IsConnected (U : Set (ℝ × ℝ)) ∧ D.IsGHD (fun _ _ ↦ 0) U (hodographSolution Φ₁ Φ₂ V) := by
  obtain ⟨U₀, hd₀, hU₀⟩ := h₀.exists_isDiffeoOn h
  have hs₀ := h.ers_theorem_3_22 hd₀ hc.ne'
  set D := sliceData hc t hs₀ hU₀ with hD
  have hsurf : D.surface = {x | x.1 = t} := sliceData_surface hc t hs₀ hU₀
  refine ⟨D, hsurf, fun V hV ↦ ?_⟩
  obtain ⟨U, hd, hU⟩ := hV.exists_isDiffeoOn h
  have himg : (inMink U : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' V := by
    ext x
    exact ⟨fun hx ↦ exists_hodographPt_eq hd hx, by rintro ⟨p, hp, rfl⟩; exact mem_inMink_hodographPt hd hp⟩
  have hdata : D.HasData (inMink U) (hodographSolution Φ₁ Φ₂ V) := fun s _ ↦ by
    obtain ⟨p, hp⟩ := h.surjective_hodograph (nullCoord (sliceEmb t s))
    have h1 : hodographPt Φ₁ Φ₂ p = sliceEmb t s := by rw [hodographPt, hp, nullCoord.symm_apply_apply]
    have h2 : (hodographPt Φ₁ Φ₂ p).1 = t := by rw [h1]; rfl
    have hp₀ := h₀.level p h2
    have hpV := hV.level p h2
    change hodographSolution Φ₁ Φ₂ V (sliceEmb t s) = hodographSolution Φ₁ Φ₂ V₀ (sliceEmb t s) ∧
      fderiv ℝ (hodographSolution Φ₁ Φ₂ V) (sliceEmb t s) = fderiv ℝ (hodographSolution Φ₁ Φ₂ V₀) (sliceEmb t s)
    rw [← h1, hd₀.isHodographSolution p hp₀, hd.isHodographSolution p hpV, h.fderiv_solution hd₀ hd₀.isHodographSolution hp₀,
      h.fderiv_solution hd hd.isHodographSolution hpV]
    exact ⟨rfl, rfl⟩
  obtain ⟨τ, -⟩ := h.exists_isStandard hd hd.isHodographSolution hc.ne'
  obtain ⟨g1, -, g3⟩ := hV.globallyHyperbolic h hd hd.isHodographSolution hc τ
  refine ⟨inMink U, himg, ⟨⟨(t, 0), hU rfl⟩, ?_⟩, ⟨h.ers_theorem_3_22 hd hc.ne', hdata⟩, by rw [hsurf]; exact hU, h.isHyperbolicOn hd hd.isHodographSolution hc.ne', τ, g1, by
    rw [hsurf]; exact g3⟩
  rw [himg]
  exact hV.past.isPreconnected.image _ h.contDiff_hodographPt.continuous.continuousOn

/-- **Two regions give two globally hyperbolic developments of the same data**, for the subluminal equation, `c > 0`. The domains are `Ψ(V_a)` and `Ψ(V_b)`, in
the coordinates `(x⁰, x¹)`; the solutions are those of Theorem 3.22, (3.21). -/
theorem IsGHDRegion.exists_two_developments (h : IsProfile Φ₁ Φ₂) {Va Vb : Opens (ℝ × ℝ)} (ha : IsGHDRegion Φ₁ Φ₂ t Va)
    (hb : IsGHDRegion Φ₁ Φ₂ t Vb) (hc : 0 < c) : ∃ (D : WaveData (biForm c) ℝ ℝ) (Ua Ub : Opens (ℝ × ℝ)),
      D.surface = {x | x.1 = t} ∧ (Ua : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Va ∧ (Ub : Set (ℝ × ℝ)) = hodographPt Φ₁ Φ₂ '' Vb ∧
      D.IsGHD (fun _ _ ↦ 0) Ua (hodographSolution Φ₁ Φ₂ Va) ∧ D.IsGHD (fun _ _ ↦ 0) Ub (hodographSolution Φ₁ Φ₂ Vb) := by
  obtain ⟨D, hS, H⟩ := ha.exists_developments h hc
  obtain ⟨Ua, a1, -, a2⟩ := H Va ha
  obtain ⟨Ub, b1, -, b2⟩ := H Vb hb
  exact ⟨D, Ua, Ub, hS, a1, b1, a2, b2⟩

/-- **The two solutions at a point `x = Ψ(p) = Ψ(q)`, `p ∈ V_a`, `q ∈ V_b`, `p ≠ q`: they take different values there**, for increasing profiles. By (3.34) one of
`p`, `q` has both coordinates larger, and `Φ = Φ₁(ρ) + Φ₂(σ)`. No gradient is used; the paper compares the gradients, `ghd_02_19.tex:723`. -/
theorem hodographSolution_ne (h : IsProfile Φ₁ Φ₂) (m₁ : StrictMono Φ₁) (m₂ : StrictMono Φ₂) {Va Vb : Opens (ℝ × ℝ)}
    (ha : InjOn (hodograph Φ₁ Φ₂) Va) (hb : InjOn (hodograph Φ₁ Φ₂) Vb) {p q : ℝ × ℝ} (hp : p ∈ Va) (hq : q ∈ Vb) (hpq : p ≠ q)
    (he : hodograph Φ₁ Φ₂ p = hodograph Φ₁ Φ₂ q) :
    hodographSolution Φ₁ Φ₂ Va (hodographPt Φ₁ Φ₂ p) ≠ hodographSolution Φ₁ Φ₂ Vb (hodographPt Φ₁ Φ₂ p) := by
  have e : ∀ {V : Opens (ℝ × ℝ)}, InjOn (hodograph Φ₁ Φ₂) V → ∀ p ∈ V,
      hodographSolution Φ₁ Φ₂ V (hodographPt Φ₁ Φ₂ p) = Φ₁ p.1 + Φ₂ p.2 := fun {V} hi p hp ↦ by
    have h1 : nullCoord (hodographPt Φ₁ Φ₂ p) = hodograph Φ₁ Φ₂ p := nullCoord.apply_symm_apply _
    have h2 : Function.invFunOn (hodograph Φ₁ Φ₂) V (hodograph Φ₁ Φ₂ p) = p := hi.leftInvOn_invFunOn hp
    rw [hodographSolution, h1, h2]
  have h1 : hodographPt Φ₁ Φ₂ p = hodographPt Φ₁ Φ₂ q := congrArg nullCoord.symm he
  rw [e ha p hp, h1, e hb q hq]
  rcases mul_pos_iff.1 (h.delta_mul_pos hpq he) with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact (add_lt_add (m₁ (sub_pos.1 h2)) (m₂ (sub_pos.1 h3))).ne
  · exact (add_lt_add (m₁ (sub_neg.1 h2)) (m₂ (sub_neg.1 h3))).ne'

/-! ### The translation in `x⁰` -/

theorem integral_Ioi_shift (f : ℝ → ℝ) (a T : ℝ) : ∫ x in Ioi a, f (x + T) = ∫ x in Ioi (a + T), f x := by
  have h1 := (measurePreserving_add_right volume T).setIntegral_preimage_emb (measurableEmbedding_addRight T) f (Ioi (a + T))
  simpa using h1

theorem integral_Iic_shift (f : ℝ → ℝ) (a T : ℝ) : ∫ x in Iic a, f (x + T) = ∫ x in Iic (a + T), f x := by
  have h1 := (measurePreserving_add_right volume T).setIntegral_preimage_emb (measurableEmbedding_addRight T) f (Iic (a + T))
  simpa using h1

/-- The shifted profiles are profiles. -/
theorem IsProfile.shift (h : IsProfile Φ₁ Φ₂) (T : ℝ) : IsProfile (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) := by
  refine ⟨h.smooth₁.comp (contDiff_id.add contDiff_const), h.smooth₂.comp (contDiff_id.add contDiff_const), fun ρ ↦ ?_, fun σ ↦ ?_⟩
  · simp only [deriv_comp_add_const]
    have h1 := (measurePreserving_add_right volume T).integrableOn_comp_preimage (measurableEmbedding_addRight T)
      (f := fun x ↦ deriv Φ₁ x ^ 2) (s := Ioi (ρ + T))
    simpa [Function.comp_def] using h1.2 (h.conv₁ _)
  · simp only [deriv_comp_add_const]
    have h1 := (measurePreserving_add_right volume (-T)).integrableOn_comp_preimage (measurableEmbedding_addRight (-T))
      (f := fun x ↦ deriv Φ₂ x ^ 2) (s := Iic (σ + -T))
    simpa [Function.comp_def] using h1.2 (h.conv₂ _)

/-- `Ψ` for the shifted profiles: `x⁰ ∘ Ψ` is translated by `T`, `x¹ ∘ Ψ` is not. -/
theorem hodograph_shift (Φ₁ Φ₂ : ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) :
    hodograph (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) p = hodograph Φ₁ Φ₂ (p.1 + T, p.2 + -T) + (-T, T) := by
  simp only [hodograph, deriv_comp_add_const]
  rw [integral_Ioi_shift (fun x ↦ deriv Φ₁ x ^ 2), integral_Iic_shift (fun x ↦ deriv Φ₂ x ^ 2)]
  ext <;> simp <;> ring

theorem hodographPt_shift (Φ₁ Φ₂ : ℝ → ℝ) (T : ℝ) (p : ℝ × ℝ) :
    hodographPt (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) p = hodographPt Φ₁ Φ₂ (p.1 + T, p.2 + -T) + (T, 0) := by
  rw [hodographPt, hodograph_shift, map_add, ← hodographPt, nullCoord_symm_apply]
  congr 1
  ext <;> simp

/-- The region `V` for the shifted profiles. -/
def shiftRegion (T : ℝ) (V : Opens (ℝ × ℝ)) : Opens (ℝ × ℝ) :=
  ⟨(fun p : ℝ × ℝ ↦ (p.1 + T, p.2 + -T)) ⁻¹' V, V.isOpen.preimage (by fun_prop)⟩

theorem IsGHDRegion.shift {T : ℝ} (hV : IsGHDRegion Φ₁ Φ₂ (-T) V) :
    IsGHDRegion (fun x ↦ Φ₁ (x + T)) (fun x ↦ Φ₂ (x + -T)) 0 (shiftRegion T V) := by
  refine ⟨fun p hp q h1 h2 ↦ hV.past _ hp _ (by simpa using h1) (by simpa using h2), fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hodograph_shift, hodograph_shift, add_left_inj] at hpq
    have h1 := hV.injOn hp hq hpq
    simp only [Prod.mk.injEq, add_left_inj] at h1
    exact Prod.ext h1.1 h1.2
  · simp only [deriv_comp_add_const]
    exact hV.jacobian _ hp
  · rw [hodographPt_shift] at hp
    exact hV.level _ (by simp only [Prod.fst_add] at hp; linarith)

end BornInfeld

end Quasilinear

end Lorentz
