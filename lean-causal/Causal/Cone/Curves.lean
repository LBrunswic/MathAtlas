import Causal.Cone.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Causal and timelike curves of a cone field

Target `T-cone-causality`. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, § 1 and
§ 2.2.

> Given a closed cone field C, we say that the curve γ : I → M is C-causal (or just causal) if it is
> locally Lipschitz and if the inclusion γ̇(t) ∈ C(γ(t)) ∪ T⁰M holds for almost all t ∈ I.

* `LipAt γ s t`: `γ` is Lipschitz near `t` in `s`, read in the chart at `γ t`; `LipAt.comp`: then `f ∘ γ` is
  Lipschitz near `t` for every `f` which is `C¹` at `γ t`, so the chart does not matter.
* `vel γ t`: the velocity, a point of `T M`.
* `IsLipCurve S U γ a b`: a locally Lipschitz curve of `U` over `[a, b]` with velocity in `S` almost
  everywhere. For `S = C.withZero` this is a causal curve of `C`.
* `IsTimeArc S U γ a b`: a `C¹` arc of `U` over `[a, b]`, `a < b`, with velocity in `S` everywhere. For `S`
  an open cone field, a timelike arc. Piecewise `C¹` timelike curves are the chains of these.
* Operations: `mono`, `subarc`, `comp_affine` (affine change of parameter, orientation reversed or not),
  `congr`, `concat`, `map` (image by a map `C¹` along the curve), `IsTimeArc.isLipCurve`.

## Hypothesis checklist

| Bernard–Suhr | here |
|---|---|
| `γ` locally Lipschitz for the Riemannian distance | ✓ Lipschitz near each parameter, in a chart |
| `γ̇(t) ∈ C(γ(t)) ∪ T⁰M` for almost all `t` | ✓ with the derivative asked to exist (it does almost everywhere when `E` has finite dimension, Rademacher) |
| timelike: piecewise smooth, one-sided derivatives in `E` | ⚠ chains of `C¹` arcs; see SCOPE |

## SCOPE (disclosed)

* A timelike arc is `C¹` at each point of `[a, b]`, ends included, in the two-sided sense. A `C¹` arc on
  `[a, b]` with one-sided derivatives at the ends extends past them by a segment of a chart (argued, not
  formalized). Bernard–Suhr's Lemma 2.11 (Lipschitz curves with Clarke differential in `E`, smooth curves
  and piecewise smooth curves give the same future) is not proved. A part of it is `ClosedConeField.eq_or_coneLt_of_coneLe`
  (`Causal.Cone.Order.Stable`): a Lipschitz curve with velocity, almost everywhere, in a closed cone field inside `E`, or zero,
  gives a chain of `C¹` timelike arcs of `E` with the same ends, if they are different.
* Bernard–Suhr ask the timelike curve from `x` to `y` to be non constant. Here an arc may be constant where the open
  cone is the whole tangent space. In dimension at least 1 this gives the same `≪`: such a point is on a small
  timelike loop (argued, not formalized).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter MeasureTheory
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Locally Lipschitz curves -/

theorem lipschitzOnWith_congr {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {f g : X → Y}
    {K : ℝ≥0} {s : Set X} (h : LipschitzOnWith K f s) (he : ∀ x ∈ s, g x = f x) : LipschitzOnWith K g s :=
  fun x hx y hy ↦ by rw [he x hx, he y hy]; exact h hx hy

variable (E) in
/-- `γ` is continuous at `t` in `s`, and Lipschitz near `t` in `s` when read in the chart at `γ t`. -/
def LipAt (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : Prop :=
  ContinuousWithinAt γ s t ∧ ∃ K : ℝ≥0, ∃ N ∈ 𝓝[s] t, LipschitzOnWith K (fun σ ↦ chartAt E (γ t) (γ σ)) N

omit [NormedSpace ℝ E] in
theorem LipAt.mono {γ : ℝ → M} {s s' : Set ℝ} {t : ℝ} (h : LipAt E γ s t) (hs : s' ⊆ s) : LipAt E γ s' t := by
  obtain ⟨h1, K, N, hN, h2⟩ := h
  exact ⟨h1.mono hs, K, N, nhdsWithin_mono _ hs hN, h2⟩

omit [NormedSpace ℝ E] in
theorem LipAt.mono_nhds {γ : ℝ → M} {s s' : Set ℝ} {t : ℝ} (h : LipAt E γ s t) (hs : s ∈ 𝓝[s'] t) :
    LipAt E γ s' t := by
  obtain ⟨h1, K, N, hN, h2⟩ := h
  have : 𝓝[s'] t ≤ 𝓝[s] t := nhdsWithin_le_of_mem hs
  exact ⟨h1.mono_left this, K, N, this hN, h2⟩

omit [NormedSpace ℝ E] in
theorem LipAt.congr {γ γ' : ℝ → M} {s : Set ℝ} {t : ℝ} (h : LipAt E γ s t) (he : γ' =ᶠ[𝓝[s] t] γ)
    (ht : γ' t = γ t) : LipAt E γ' s t := by
  obtain ⟨h1, K, N, hN, h2⟩ := h
  refine ⟨h1.congr_of_eventuallyEq he ht, K, _, inter_mem hN he, ?_⟩
  rw [ht]
  exact lipschitzOnWith_congr (h2.mono inter_subset_left) fun σ hσ ↦ congrArg _ hσ.2

section Comp

variable [IsManifold 𝓘(ℝ, E) 1 M] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A `C¹` function of a locally Lipschitz curve is locally Lipschitz.** -/
theorem LipAt.comp_vec {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {f : M → F} (h : LipAt E γ s t)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f (γ t)) :
    ∃ K : ℝ≥0, ∃ N ∈ 𝓝[s] t, LipschitzOnWith K (fun σ ↦ f (γ σ)) N := by
  obtain ⟨h1, K, N, hN, h2⟩ := h
  set e := chartAt E (γ t) with he
  have hx : γ t ∈ e.source := mem_chart_source E (γ t)
  have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 e.symm (e (γ t)) :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (n := 1) (x := γ t)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
  have hg : ContDiffAt ℝ 1 (f ∘ e.symm) (e (γ t)) := by
    rw [← contMDiffAt_iff_contDiffAt]
    refine ContMDiffAt.comp _ ?_ hsymm
    rwa [e.left_inv hx]
  obtain ⟨K', T, hT, hlip⟩ := hg.exists_lipschitzOnWith
  have hcont : ContinuousWithinAt (fun σ ↦ e (γ σ)) s t := (e.continuousAt hx).comp_continuousWithinAt h1
  refine ⟨K' * K, N ∩ ((fun σ ↦ e (γ σ)) ⁻¹' T ∩ γ ⁻¹' e.source),
    inter_mem hN (inter_mem (hcont hT) (h1 (e.open_source.mem_nhds hx))), ?_⟩
  refine lipschitzOnWith_congr (hlip.comp (h2.mono inter_subset_left) fun σ hσ ↦ hσ.2.1) fun σ hσ ↦ ?_
  simp only [Function.comp_apply]
  rw [e.left_inv hσ.2.2]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N]

/-- **The image of a locally Lipschitz curve by a `C¹` map is locally Lipschitz.** -/
theorem LipAt.comp {γ : ℝ → M} {s : Set ℝ} {t : ℝ} {f : M → N} (h : LipAt E γ s t)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f (γ t)) : LipAt F (f ∘ γ) s t := by
  refine ⟨hf.continuousAt.comp_continuousWithinAt h.1, ?_⟩
  refine h.comp_vec (f := fun x ↦ chartAt F (f (γ t)) (f x)) ?_
  exact ((contMDiffOn_chart (I := 𝓘(ℝ, F)) (n := 1) (x := f (γ t))).contMDiffAt
    ((chartAt F (f (γ t))).open_source.mem_nhds (mem_chart_source F _))).comp _ hf

end Comp

/-- Two Lipschitz pieces that meet at `t`. -/
theorem lipschitzOnWith_union_of_le {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {K K' : ℝ≥0} {A B : Set ℝ} {t : ℝ}
    (hA : LipschitzOnWith K f A) (hB : LipschitzOnWith K' f B) (hAt : ∀ a ∈ A, a ≤ t) (hBt : ∀ b ∈ B, t ≤ b)
    (htA : t ∈ A) (htB : t ∈ B) : LipschitzOnWith (max K K') f (A ∪ B) := by
  have hA' := hA.weaken (le_max_left K K')
  have hB' := hB.weaken (le_max_right K K')
  have key : ∀ x ∈ A, ∀ y ∈ B, dist (f x) (f y) ≤ (max K K' : ℝ≥0) * dist x y := fun x hx y hy ↦ by
    have h1 := hA'.dist_le_mul x hx t htA
    have h2 := hB'.dist_le_mul t htB y hy
    have h3 : dist x y = dist x t + dist t y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [hAt x hx, hBt y hy]),
        abs_of_nonpos (by linarith [hAt x hx]), abs_of_nonpos (by linarith [hBt y hy])]
      ring
    calc _ ≤ _ := dist_triangle _ (f t) _
      _ ≤ _ := by rw [h3, mul_add]; exact add_le_add h1 h2
  refine LipschitzOnWith.of_dist_le_mul ?_
  rintro x (hx | hx) y (hy | hy)
  · exact hA'.dist_le_mul x hx y hy
  · exact key x hx y hy
  · rw [dist_comm (f x), dist_comm x]; exact key y hy x hx
  · exact hB'.dist_le_mul x hx y hy

omit [NormedSpace ℝ E] in
/-- `LipAt` on the left and on the right of `t`. -/
theorem LipAt.union {γ : ℝ → M} {a c t : ℝ} (h1 : LipAt E γ (Icc a t) t) (h2 : LipAt E γ (Icc t c) t)
    (ha : a ≤ t) (hc : t ≤ c) : LipAt E γ (Icc a c) t := by
  have hU : Icc a c = Icc a t ∪ Icc t c := (Icc_union_Icc_eq_Icc ha hc).symm
  obtain ⟨c1, K, N, hN, l1⟩ := h1
  obtain ⟨c2, K', N', hN', l2⟩ := h2
  refine ⟨hU ▸ c1.union c2, max K K', (N ∩ Icc a t) ∪ (N' ∩ Icc t c), ?_, ?_⟩
  · rw [hU, nhdsWithin_union]
    exact ⟨mem_of_superset (inter_mem hN self_mem_nhdsWithin) subset_union_left,
      mem_of_superset (inter_mem hN' self_mem_nhdsWithin) subset_union_right⟩
  · have m1 : t ∈ N ∩ Icc a t := ⟨mem_of_mem_nhdsWithin (right_mem_Icc.2 ha) hN, ha, le_rfl⟩
    have m2 : t ∈ N' ∩ Icc t c := ⟨mem_of_mem_nhdsWithin (left_mem_Icc.2 hc) hN', le_rfl, hc⟩
    exact lipschitzOnWith_union_of_le (l1.mono inter_subset_left) (l2.mono inter_subset_left)
      (fun _ h ↦ h.2.2) (fun _ h ↦ h.2.1) m1 m2

omit [NormedSpace ℝ E] in
/-- Change of parameter by a Lipschitz function. -/
theorem LipAt.comp_param {γ : ℝ → M} {s s' : Set ℝ} {t : ℝ} {φ : ℝ → ℝ} {K' : ℝ≥0} (hφ : LipschitzWith K' φ)
    (hs : MapsTo φ s' s) (h : LipAt E γ s (φ t)) : LipAt E (γ ∘ φ) s' t := by
  obtain ⟨h1, K, N, hN, h2⟩ := h
  have hc : Tendsto φ (𝓝[s'] t) (𝓝[s] (φ t)) :=
    tendsto_nhdsWithin_iff.2 ⟨hφ.continuous.continuousAt.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall hs⟩
  exact ⟨h1.tendsto.comp hc, K * K', φ ⁻¹' N, hc hN,
    h2.comp hφ.lipschitzOnWith fun _ h ↦ h⟩

/-! ### Velocities -/

variable (E) in
/-- The velocity of `γ` at `t`, a point of `T M` (the zero vector where `γ` is not differentiable). -/
def vel (γ : ℝ → M) (t : ℝ) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨γ t, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ)⟩

theorem vel_congr {γ γ' : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') : vel E γ t = vel E γ' t :=
  TotalSpace.ext h.self_of_nhds (heq_of_eq (congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h.mfderiv_eq))

theorem vel_eq_of_hasDerivAt {γ : ℝ → E} {t : ℝ} {v : E} (h : HasDerivAt γ v t) :
    vel E γ t = ⟨γ t, v⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) = v
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ γ t 1 = v
  rw [← h.deriv]; rfl

section Map

variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N]

/-- **The chain rule.** -/
theorem vel_comp {γ : ℝ → M} {t : ℝ} {f : M → N} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t) :
    vel F (f ∘ γ) t = tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f (vel E γ t) := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (f ∘ γ) t (1 : ℝ) = _
  rw [mfderiv_comp t hf hγ]
  rfl

end Map

theorem hasDerivAt_affine (k m t : ℝ) : HasDerivAt (fun t : ℝ ↦ k * t + m) k t := by
  simpa using ((hasDerivAt_id t).const_mul k).add_const m

theorem mdifferentiableAt_affine (k m t : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ ↦ k * t + m) t :=
  (hasDerivAt_affine k m t).differentiableAt.mdifferentiableAt

/-- The velocity after an affine change of parameter. -/
theorem vel_comp_affine {γ : ℝ → M} {k m t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (k * t + m)) :
    vel E (γ ∘ fun t ↦ k * t + m) t = ⟨γ (k * t + m), k • (vel E γ (k * t + m)).2⟩ := by
  refine TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (γ ∘ fun t ↦ k * t + m) t (1 : ℝ) = _
  rw [mfderiv_comp t hγ (mdifferentiableAt_affine k m t), mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (k * t + m) (fderiv ℝ (fun t : ℝ ↦ k * t + m) t 1) = _
  have : (fderiv ℝ (fun t : ℝ ↦ k * t + m) t 1 : ℝ) = k • (1 : ℝ) := by
    rw [smul_eq_mul, mul_one]; exact (hasDerivAt_affine k m t).deriv
  rw [this]
  exact map_smul (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (k * t + m) : ℝ →L[ℝ] E) k (1 : ℝ)

/-! ### Curves and arcs -/

/-- **A locally Lipschitz curve of `U` over `[a, b]` with velocity in `S` almost everywhere.** For
`S = C.withZero`, `C` a closed cone field: a causal curve of `C` (Bernard–Suhr, § 1). -/
structure IsLipCurve (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (γ : ℝ → M) (a b : ℝ) : Prop where
  le : a ≤ b
  mem : ∀ t ∈ Icc a b, γ t ∈ U
  lip : ∀ t ∈ Icc a b, LipAt E γ (Icc a b) t
  vel_mem : ∀ᵐ t : ℝ, t ∈ Ioo a b → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ∧ vel E γ t ∈ S

/-- **A `C¹` arc of `U` over `[a, b]`, `a < b`, with velocity in `S` everywhere.** For `S` an open cone field:
a timelike arc. -/
structure IsTimeArc (S : Set (TangentBundle 𝓘(ℝ, E) M)) (U : Set M) (γ : ℝ → M) (a b : ℝ) : Prop where
  lt : a < b
  mem : ∀ t ∈ Icc a b, γ t ∈ U
  contMDiffAt : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ t
  vel_mem : ∀ t ∈ Icc a b, vel E γ t ∈ S

variable {S S' : Set (TangentBundle 𝓘(ℝ, E) M)} {U U' : Set M} {γ γ' : ℝ → M} {a b c a' b' : ℝ}

namespace IsLipCurve

theorem continuousOn (h : IsLipCurve S U γ a b) : ContinuousOn γ (Icc a b) := fun t ht ↦ (h.lip t ht).1

theorem mono (h : IsLipCurve S U γ a b) (hS : S ⊆ S') (hU : U ⊆ U') : IsLipCurve S' U' γ a b :=
  ⟨h.le, fun t ht ↦ hU (h.mem t ht), h.lip, h.vel_mem.mono fun _ h ht ↦ (h ht).imp_right fun h ↦ hS h⟩

theorem subarc (h : IsLipCurve S U γ a b) (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b)
    (hU : ∀ t ∈ Icc a' b', γ t ∈ U') : IsLipCurve S U' γ a' b' :=
  ⟨hab, hU, fun t ht ↦ (h.lip t (Icc_subset_Icc ha hb ht)).mono (Icc_subset_Icc ha hb),
    h.vel_mem.mono fun _ h ht ↦ h (Ioo_subset_Ioo ha hb ht)⟩

theorem congr (h : IsLipCurve S U γ a b) (he : EqOn γ' γ (Icc a b)) : IsLipCurve S U γ' a b where
  le := h.le
  mem t ht := he ht ▸ h.mem t ht
  lip t ht := (h.lip t ht).congr (eventually_nhdsWithin_of_forall he) (he ht)
  vel_mem := h.vel_mem.mono fun t h ht ↦ by
    have he' : γ' =ᶠ[𝓝 t] γ := (he.mono Ioo_subset_Icc_self).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
    rw [vel_congr he']
    exact ⟨(h ht).1.congr_of_eventuallyEq he', (h ht).2⟩

/-- The constant curve over `[a, a]`. -/
theorem const {x : M} (hx : x ∈ U) (a : ℝ) : IsLipCurve S U (fun _ ↦ x) a a :=
  ⟨le_rfl, fun _ _ ↦ hx, fun _ _ ↦ ⟨continuousWithinAt_const, 0, univ, univ_mem, LipschitzWith.const _ |>.lipschitzOnWith⟩,
    Eventually.of_forall fun _ ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl _)⟩

/-- **Affine change of parameter**, increasing or decreasing: the velocities are multiplied by `k ≠ 0`. -/
theorem comp_affine (h : IsLipCurve S U γ a b) {k m : ℝ} (hk : k ≠ 0) (hab : a' ≤ b')
    (hm : MapsTo (fun t ↦ k * t + m) (Icc a' b') (Icc a b))
    (hm' : MapsTo (fun t ↦ k * t + m) (Ioo a' b') (Ioo a b))
    (hS : ∀ p ∈ S, (⟨p.1, k • p.2⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ S') :
    IsLipCurve S' U (γ ∘ fun t ↦ k * t + m) a' b' where
  le := hab
  mem t ht := h.mem _ (hm ht)
  lip t ht := by
    refine LipAt.comp_param (K' := ‖k‖₊) (LipschitzWith.of_dist_le_mul fun x y ↦ ?_) hm (h.lip _ (hm ht))
    rw [Real.dist_eq, Real.dist_eq, show k * x + m - (k * y + m) = k * (x - y) by ring, abs_mul, coe_nnnorm,
      Real.norm_eq_abs]
  vel_mem := by
    have hae : ∀ᵐ t : ℝ, k * t + m ∈ Ioo a b →
        MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (k * t + m) ∧ vel E γ (k * t + m) ∈ S := by
      have h0 := h.vel_mem
      rw [ae_iff] at h0 ⊢
      set A := {t : ℝ | ¬(t ∈ Ioo a b → MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ∧ vel E γ t ∈ S)}
      have : {t : ℝ | ¬(k * t + m ∈ Ioo a b →
          MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (k * t + m) ∧ vel E γ (k * t + m) ∈ S)} =
          (k * ·) ⁻¹' ((· + m) ⁻¹' A) := rfl
      rw [this, Real.volume_preimage_mul_left hk, measure_preimage_add_right, h0, mul_zero]
    filter_upwards [hae] with t ht ht'
    obtain ⟨h1, h2⟩ := ht (hm' ht')
    refine ⟨h1.comp t (mdifferentiableAt_affine k m t), ?_⟩
    rw [vel_comp_affine h1]
    exact hS _ h2

/-- Concatenation of two curves that follow one another. -/
theorem concat (h : IsLipCurve S U γ a b) (h' : IsLipCurve S U γ' b c) (hb : γ b = γ' b) :
    IsLipCurve S U (fun t ↦ if t ≤ b then γ t else γ' t) a c := by
  set δ : ℝ → M := fun t ↦ if t ≤ b then γ t else γ' t with hδ
  have e1 : EqOn δ γ (Icc a b) := fun t ht ↦ if_pos ht.2
  have e2 : EqOn δ γ' (Icc b c) := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | h
    · simp only [hδ, le_refl, if_true]; exact hb
    · exact if_neg (not_le.2 h)
  have k1 := h.congr e1
  have k2 := h'.congr e2
  refine ⟨h.le.trans h'.le, fun t ht ↦ ?_, fun t ht ↦ ?_, ?_⟩
  · rcases le_total t b with htb | htb
    exacts [k1.mem t ⟨ht.1, htb⟩, k2.mem t ⟨htb, ht.2⟩]
  · rcases lt_trichotomy t b with htb | rfl | htb
    · refine (k1.lip t ⟨ht.1, htb.le⟩).mono_nhds ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htb)] with s h1 h2
      exact ⟨h1.1, le_of_lt h2⟩
    · exact (k1.lip t ⟨h.le, le_rfl⟩).union (k2.lip t ⟨le_rfl, h'.le⟩) h.le h'.le
    · refine (k2.lip t ⟨htb.le, ht.2⟩).mono_nhds ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds htb)] with s h1 h2
      exact ⟨le_of_lt h2, h1.2⟩
  · have hne : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [k1.vel_mem, k2.vel_mem, hne] with t h1 h2 h3 ht
    rcases h3.lt_or_gt with h4 | h4
    exacts [h1 ⟨ht.1, h4⟩, h2 ⟨h4, ht.2⟩]

/-- **The image of a curve by a map `C¹` along it.** -/
theorem map [IsManifold 𝓘(ℝ, E) 1 M] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N]
    {f : M → N} {T : Set (TangentBundle 𝓘(ℝ, F) N)} {V : Set N}
    (h : IsLipCurve S U γ a b) (hf : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f (γ t))
    (hV : ∀ t ∈ Icc a b, f (γ t) ∈ V)
    (hT : ∀ t ∈ Icc a b, vel E γ t ∈ S → tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f (vel E γ t) ∈ T) :
    IsLipCurve T V (f ∘ γ) a b where
  le := h.le
  mem := hV
  lip t ht := (h.lip t ht).comp (hf t ht)
  vel_mem := h.vel_mem.mono fun t h ht ↦ by
    have h1 := (hf t (Ioo_subset_Icc_self ht)).mdifferentiableAt one_ne_zero
    exact ⟨h1.comp t (h ht).1, vel_comp h1 (h ht).1 ▸ hT t (Ioo_subset_Icc_self ht) (h ht).2⟩

end IsLipCurve

namespace IsTimeArc

theorem continuousOn (h : IsTimeArc S U γ a b) : ContinuousOn γ (Icc a b) := fun t ht ↦
  (h.contMDiffAt t ht).continuousAt.continuousWithinAt

theorem mono (h : IsTimeArc S U γ a b) (hS : S ⊆ S') (hU : U ⊆ U') : IsTimeArc S' U' γ a b :=
  ⟨h.lt, fun t ht ↦ hU (h.mem t ht), h.contMDiffAt, fun t ht ↦ hS (h.vel_mem t ht)⟩

theorem subarc (h : IsTimeArc S U γ a b) (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b)
    (hU : ∀ t ∈ Icc a' b', γ t ∈ U') : IsTimeArc S U' γ a' b' :=
  ⟨hab, hU, fun t ht ↦ h.contMDiffAt t (Icc_subset_Icc ha hb ht),
    fun t ht ↦ h.vel_mem t (Icc_subset_Icc ha hb ht)⟩

theorem comp_affine (h : IsTimeArc S U γ a b) {k m : ℝ} (hab : a' < b')
    (hm : MapsTo (fun t ↦ k * t + m) (Icc a' b') (Icc a b))
    (hS : ∀ p ∈ S, (⟨p.1, k • p.2⟩ : TangentBundle 𝓘(ℝ, E) M) ∈ S') :
    IsTimeArc S' U (γ ∘ fun t ↦ k * t + m) a' b' where
  lt := hab
  mem t ht := h.mem _ (hm ht)
  contMDiffAt t ht := (h.contMDiffAt _ (hm ht)).comp t
    (contMDiffAt_iff_contDiffAt.2 (by fun_prop) : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ ↦ k * t + m) t)
  vel_mem t ht := by
    rw [vel_comp_affine ((h.contMDiffAt _ (hm ht)).mdifferentiableAt one_ne_zero)]
    exact hS _ (h.vel_mem _ (hm ht))

/-- The image of a timelike arc by a map `C¹` along it. -/
theorem map {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {T : Set (TangentBundle 𝓘(ℝ, F) N)} {V : Set N}
    (h : IsTimeArc S U γ a b) (hf : ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f (γ t))
    (hV : ∀ t ∈ Icc a b, f (γ t) ∈ V)
    (hT : ∀ t ∈ Icc a b, vel E γ t ∈ S → tangentMap 𝓘(ℝ, E) 𝓘(ℝ, F) f (vel E γ t) ∈ T) :
    IsTimeArc T V (f ∘ γ) a b where
  lt := h.lt
  mem := hV
  contMDiffAt t ht := (hf t ht).comp t (h.contMDiffAt t ht)
  vel_mem t ht := by
    rw [vel_comp ((hf t ht).mdifferentiableAt one_ne_zero)
      ((h.contMDiffAt t ht).mdifferentiableAt one_ne_zero)]
    exact hT t ht (h.vel_mem t ht)

/-- **A timelike arc is a causal curve**: a `C¹` arc is locally Lipschitz. -/
theorem isLipCurve [IsManifold 𝓘(ℝ, E) 1 M] (h : IsTimeArc S U γ a b) : IsLipCurve S U γ a b where
  le := h.lt.le
  mem := h.mem
  lip t ht := by
    refine ⟨h.continuousOn t ht, ?_⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun σ ↦ chartAt E (γ t) (γ σ)) t :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := 1) (x := γ t)).contMDiffAt
        ((chartAt E (γ t)).open_source.mem_nhds (mem_chart_source E _))).comp t (h.contMDiffAt t ht)
    obtain ⟨K, N, hN, hK⟩ := (contMDiffAt_iff_contDiffAt.1 h1).exists_lipschitzOnWith
    exact ⟨K, N, mem_nhdsWithin_of_mem_nhds hN, hK⟩
  vel_mem := Eventually.of_forall fun t ht ↦
    ⟨(h.contMDiffAt t (Ioo_subset_Icc_self ht)).mdifferentiableAt one_ne_zero,
      h.vel_mem t (Ioo_subset_Icc_self ht)⟩

end IsTimeArc

end Causal
