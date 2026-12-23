import Lorentz.IsometryRigid.Rigid
import Lorentz.GaussLemma.ExpDomain

/-!
# A map that is isometric on an open set carries the geodesics of that set to geodesics

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked: the lemma is in
`ExtendIsometry/Main.lean`. `f : N → M` is isometric on the open `W` (`Metric.IsIsometricOn`), of class C^l,
`l ≥ 2`; nothing is asked outside `W`.

* `Metric.IsGeodesicOn.restrict`: a geodesic of `N` that stays in `W` is a geodesic of the manifold `W`.
* `Metric.IsIsometricOn.isGeodesicOn_comp`: `f ∘ γ` is a geodesic if `γ` is one and stays in `W`.
* `Metric.IsIsometricOn.exp_mfderiv`: **`exp ∘ df = f ∘ exp`** at the vectors whose geodesic over `[0, 1]` stays
  in `W`. `Lorentz.Exp.Isometry` has these for maps isometric everywhere.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metrics smooth | ⚠ weakened: C¹ on C² for the geodesics, C² on C³ for `exp` |
| the same finite dimension | ✓ carried |
| Hausdorff | ✓ carried for `exp` only |

## SCOPE (disclosed)

* The converse of `IsGeodesicOn.restrict` (the inclusion of `W` is isometric) is `IsIsometricMap.isGeodesicOn_comp`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]

namespace Metric

variable {gN : Metric E N} {gM : Metric E' M} {W : Opens N} {f : N → M} {J : Set ℝ}

/-! ### The geodesics of an open subset -/

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) 1 N] in
theorem mem_chartAt_opens_source {x z : W} :
    z ∈ (chartAt E x).source ↔ z.1 ∈ (chartAt E x.1).source := by
  change z ∈ ((chartAt E x.1).subtypeRestr ⟨x⟩).source ↔ _
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  rfl

/-- The preferred chart of the open subset `W` at `x` and the one of `N` have the same inverse near a
point of the target. -/
theorem chartAt_opens_coordIn_eventuallyEq (W : Opens N) (x : W) {y : E}
    (hy : y ∈ (chartAt E x).target) :
    (gN.restrict W).coordIn (chartAt E x) =ᶠ[𝓝 y] gN.coordIn (chartAt E x.1) := by
  have he : chartAt E x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 W := IsManifold.chart_mem_maximalAtlas x
  have he' : chartAt E x.1 ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 N :=
    IsManifold.chart_mem_maximalAtlas x.1
  have h0 : ∀ z ∈ (chartAt E x).target, ((chartAt E x).symm z).1 ∈ (chartAt E x.1).source ∧
      chartAt E x.1 ((chartAt E x).symm z).1 = z := fun z hz ↦
    ⟨mem_chartAt_opens_source.1 ((chartAt E x).map_target hz), (chartAt E x).right_inv hz⟩
  filter_upwards [(chartAt E x).open_target.mem_nhds hy] with z hz
  obtain ⟨h1, h2⟩ := h0 z hz
  have h3 : (fun z ↦ chartAt E x.1 ((chartAt E x).symm z).1) =ᶠ[𝓝 z] id :=
    eventually_of_mem ((chartAt E x).open_target.mem_nhds hz) fun w hw ↦ (h0 w hw).2
  ext a b
  rw [(gN.restrict_isIsometricMap W).coordIn_eq he he' hz h1 a b, h3.fderiv_eq, h2]
  simp

/-- **A geodesic of `N` that stays in the open set `W` is a geodesic of the manifold `W`.** -/
theorem IsGeodesicOn.restrict {γ : ℝ → W} (h : gN.IsGeodesicOn (fun t ↦ (γ t).1) J) :
    (gN.restrict W).IsGeodesicOn γ J := fun t ht ↦ by
  obtain ⟨U, hU, h1, v, hv⟩ := h t ht
  refine ⟨U, hU, fun s hs ↦ mem_chartAt_opens_source.2 (h1 hs), v, isIntegralCurveOn_sprayIn_iff.2 fun s hs ↦ ?_⟩
  obtain ⟨h2, h3⟩ := isIntegralCurveOn_sprayIn_iff.1 hv s hs
  refine ⟨h2, ?_⟩
  have h4 : (gN.restrict W).christoffelIn (chartAt E (γ t)) (chartAt E (γ t) (γ s)) =
      gN.christoffelIn (chartAt E (γ t).1) (chartAt E (γ t).1 (γ s).1) :=
    christoffel_congr (chartAt_opens_coordIn_eventuallyEq W (γ t)
      ((chartAt E (γ t)).map_source (mem_chartAt_opens_source.2 (h1 hs))))
  rw [h4]
  exact h3

/-! ### Images by a map that is isometric on `W` -/

namespace IsIsometricOn

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E') {l : ℕ∞ω}
include hdim

theorem isGeodesicOn_comp [IsManifold 𝓘(ℝ, E) 2 N] [IsManifold 𝓘(ℝ, E') 2 M] (hl : 2 ≤ l)
    (h : gN.IsIsometricOn gM l W f) (hgN : gN.IsCkMetric 1) (hgM : gM.IsCkMetric 1) {γ : ℝ → N}
    (hγ : gN.IsGeodesicOn γ J) (hW : MapsTo γ J W) : gM.IsGeodesicOn (fun s ↦ f (γ s)) J := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact fun t ht ↦ ht.elim
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  obtain ⟨h1, h2⟩ := (isIsometricOn_iff hl0).1 h
  let c : ℝ → W := fun t ↦ if ht : γ t ∈ W then ⟨γ t, ht⟩ else ⟨γ t₀, hW ht₀⟩
  have hc : ∀ t ∈ J, (c t).1 = γ t := fun t ht ↦ by simp [c, show γ t ∈ W from hW ht]
  have h3 : (gN.restrict W).IsGeodesicOn c J := (hγ.congr (γ' := fun t ↦ (c t).1) hc).restrict
  have h4 := h1.isGeodesicOn_comp (h2.of_le hl) (h1.mfderiv_surjective hdim)
    (hgN.restrict W) hgM h3
  exact h4.congr fun t ht ↦ congrArg f (hc t ht).symm

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] hdim [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The velocity of `f ∘ γ` is `df` of the one of `γ`. -/
theorem _root_.Lorentz.Metric.IsGeodesicOn.velocityOn_comp_of_mdifferentiableAt {γ : ℝ → N}
    (hγ : gN.IsGeodesicOn γ J) (hJ : UniqueDiffOn ℝ J) {t : ℝ} (ht : t ∈ J)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t)) :
    (velocityOn (E := E') (fun s ↦ f (γ s)) J t : E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t) (velocityOn (E := E) γ J t) := by
  refine velocityOn_of_hasMFDerivWithinAt (hJ t ht) ((hf.hasMFDerivAt.comp_hasMFDerivWithinAt t
    (hγ.hasMFDerivWithinAt hJ ht)).congr_mfderiv ?_)
  ext
  change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t)
      (ContinuousLinearMap.toSpanSingleton ℝ (velocityOn (E := E) γ J t : E) (1 : ℝ)) =
    ContinuousLinearMap.toSpanSingleton ℝ
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ t) (velocityOn (E := E) γ J t) : E') (1 : ℝ)
  simp

/-- **`exp ∘ df = f ∘ exp`** for a map isometric on `W`, at the vectors whose geodesic over `[0, 1]` stays
in `W`. -/
theorem exp_mfderiv [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M] [T2Space N] [T2Space M]
    (hl : 2 ≤ l) (h : gN.IsIsometricOn gM l W f) (hgN : gN.IsCkMetric 2) (hgM : gM.IsCkMetric 2)
    {x : N} {v : TangentSpace 𝓘(ℝ, E) x} (hv : (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) N) ∈ gN.expDomain)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, gN.exp ⟨x, t • v⟩ ∈ W) :
    (⟨f x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v⟩ : TangentBundle 𝓘(ℝ, E') M) ∈ gM.expDomain ∧
      gM.exp ⟨f x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v⟩ = f (gN.exp ⟨x, v⟩) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  haveI : IsManifold 𝓘(ℝ, E') 2 M := .of_le (n := 3) (by norm_num)
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  obtain ⟨γ, hγ, h0, h1⟩ := exists_exp_eq hv
  have hγt : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W := fun t ht ↦ by
    have h2 := (hγ.exp_smul hgN ordConnected_Icc uniqueDiffOn_Icc_zero_one
      (left_mem_Icc.2 zero_le_one) ht).2
    rw [← h2]
    obtain ⟨h3, h4⟩ := TotalSpace.mk.inj h0
    have h5 : (⟨γ 0, t • velocityOn γ (Icc 0 1) 0⟩ : TangentBundle 𝓘(ℝ, E) N) = ⟨x, t • v⟩ :=
      tangentBundle_mk_eq h3 (congrArg (fun a : E ↦ t • a) (eq_of_heq h4))
    rw [h5]; exact hW t ht
  have h2 := (h.isGeodesicOn_comp hdim hl (hgN.of_le (by norm_num)) (hgM.of_le (by norm_num)) hγ
    hγt).exp_eq hgM
  have h3 : ((⟨f (γ 0), velocityOn (E := E') (fun s ↦ f (γ s)) (Icc 0 1) 0⟩ :
      TangentBundle 𝓘(ℝ, E') M)) = ⟨f x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v⟩ := by
    have h4 : (velocityOn (E := E') (fun s ↦ f (γ s)) (Icc 0 1) 0 : E') =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f (γ 0) (velocityOn (E := E) γ (Icc 0 1) 0) : E') :=
      hγ.velocityOn_comp_of_mdifferentiableAt uniqueDiffOn_Icc_zero_one
      (left_mem_Icc.2 zero_le_one) (h.mdifferentiableAt hl0 (hγt 0 (by simp)))
    refine (tangentBundle_mk_eq (E := E') rfl h4).trans ?_
    exact congrArg (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E') f) h0
  rw [h3] at h2
  rw [h1]
  exact h2

end IsIsometricOn

end Metric

end Lorentz
