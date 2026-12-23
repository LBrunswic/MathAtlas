import Lorentz.ExtendIsometry.MaximalGeodesic
import Lorentz.IsometryRigid.Morphism

/-!
# Causal convexity from a common Cauchy surface, in the sense of timelike curves

Target T-loc-vacuum-rigid-germ (`programme/roadmap.toml`; layer 3). No label is marked.

* `TimeOrientation.IsTimelikeCauchyOn.causallyConvexIn`: **an open `U` with a Cauchy surface `S` that is also one of
  the causal spacetime `N` is causally convex in `N`.** If `p ≤ r ≤ q` with `p, q ∈ U` and `r ∉ U`, a timelike curve
  through `p' ≪ r ≪ q'`, `p', q' ∈ U`, meets `S` before and after `r`, in one point, a chronological loop.
  lean-causal has the same for ETT's Cauchy surfaces (`Causal.IsCauchyInclusion.causallyConvexIn`).
* `TimeOrientation.IsTimelikeCauchyOn.exists_lt_or_lt`: every point outside `U` has a point of `U` in its
  chronological past or future.
* `TimeOrientation.IsTimelikeCauchyOn.image`: a morphism carries a Cauchy surface of `U` to one of `ψ(U)`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `U` globally hyperbolic | ⚠ weakened: not used |
| `N` globally hyperbolic | ⚠ weakened: causal |
| smooth | ⚠ weakened: C^n metric on a C^{n+1} manifold, curves piecewise C^m, `m + 1 ≤ n` |

## SCOPE (disclosed)

* `S` is any set: no hypersurface, no acausality.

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

namespace TimeOrientation

section Convex

variable {g : Metric E N} {τ : TimeOrientation g} [FiniteDimensional ℝ E] [T2Space N]
  {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k N] (hg : g.IsCkMetric n) {U : Opens N} {S : Set N}
include hm hmn hk hg

/-- **An open set `U` with a Cauchy surface that is one of `N` is causally convex**, for timelike curves: the
points of `U` are joined by causal curves of `U` only. `N` causal. -/
theorem IsTimelikeCauchyOn.causallyConvexIn (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hSU : τ.IsTimelikeCauchyOn m U S) (hcaus : τ.causality.IsCausal) :
    τ.causality.CausallyConvexIn (U : Set N) ⊤ := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hn2 := two_le_of_succ_le hm hmn
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  have hP : τ.causality.PushUp :=
    (Metric.IsCkMetric.causality_pushUp τ (by norm_num) (hg.of_le hn2)).2.1
  refine ⟨le_top, fun p hp q hq r hr ↦ ?_⟩
  obtain ⟨hpr, hrq⟩ := Causal.Causality.mem_diamond.1 hr
  by_contra hrU
  obtain ⟨p', hp', hpp'⟩ := τ.causality_chronalPastNeighbours U p hp
  obtain ⟨q', hq', hqq'⟩ := τ.causality_chronalFutureNeighbours U q hq
  have h1 : τ.causality.lt ⊤ p' r := hP.lt_of_lt_of_le (τ.causality.lt_mono le_top hpp') hpr
  have h2 : τ.causality.lt ⊤ r q' := hP.lt_of_le_of_lt hrq (τ.causality.lt_mono le_top hqq')
  obtain ⟨I, c, hc, t₁, ht₁, t₂, ht₂, t₃, ht₃, h12, h23, e1, e2, e3⟩ :=
    exists_isInextendibleTimelike_of_lt_of_lt hm hmn hk hg h1 h2
  -- a component in `U` at a time `t` meets `S`, on the side of `t` from `t₂`
  have key : ∀ t ∈ I, c t ∈ U → ∃ s ∈ I, c s ∈ S ∧ c s ∈ U ∧ (t < t₂ → s < t₂) ∧ (t₂ < t → t₂ < s) := by
    intro t ht htU
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hSU _ c (hc.component hm0 le_top ht htU)
    have hsub := ordConnectedComponent_subset (s := I ∩ c ⁻¹' (U : Set N)) (x := t)
    have hoc : (ordConnectedComponent (I ∩ c ⁻¹' (U : Set N)) t).OrdConnected := inferInstance
    have htJ := self_mem_ordConnectedComponent.2 (show t ∈ I ∩ c ⁻¹' (U : Set N) from ⟨ht, htU⟩)
    have hnot : t₂ ∉ ordConnectedComponent (I ∩ c ⁻¹' (U : Set N)) t := fun h ↦ hrU (by
      rw [← e2]; exact (hsub h).2)
    refine ⟨s, (hsub hs).1, hsS, (hsub hs).2, fun h ↦ ?_, fun h ↦ ?_⟩
    · by_contra h'; exact hnot (hoc.out htJ hs ⟨h.le, not_lt.1 h'⟩)
    · by_contra h'; exact hnot (hoc.out hs htJ ⟨not_lt.1 h', h.le⟩)
  obtain ⟨s, hs, hsS, hsU, hs2, -⟩ := key t₁ ht₁ (by rw [e1]; exact hp')
  obtain ⟨s', hs', hsS', -, -, hs2'⟩ := key t₃ ht₃ (by rw [e3]; exact hq')
  obtain ⟨z, -, hz⟩ := hS I c hc
  have heq : c s = c s' := (hz _ ⟨mem_image_of_mem c hs, hsS⟩).trans
    (hz _ ⟨mem_image_of_mem c hs', hsS'⟩).symm
  have h3 := hc.lt_of_lt hm0 hc.mapsTo hs ht₂ (hs2 h12)
  have h4 := hc.lt_of_lt hm0 hc.mapsTo ht₂ hs' (hs2' h23)
  rw [← heq] at h4
  have h5 := hcaus (τ.causality.le_of_lt h3) (τ.causality.le_of_lt h4)
  exact hrU (by rw [← e2, ← h5]; exact hsU)

/-- **Every point outside `U` is in the chronological future or past of a point of `U`**, for `U` containing a
Cauchy surface of `N`. -/
theorem IsTimelikeCauchyOn.exists_lt_or_lt (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hSU : S ⊆ U) {p : N}
    (hp : p ∉ U) : ∃ y ∈ U, τ.causality.lt ⊤ y p ∨ τ.causality.lt ⊤ p y := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I, c, hc, h0, hcp⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τ p
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I c hc
  refine ⟨c s, hSU hsS, ?_⟩
  rcases lt_trichotomy s 0 with h | h | h
  · exact .inl (hcp ▸ hc.lt_of_lt hm0 hc.mapsTo hs h0 h)
  · exact absurd (hSU hsS) (by rw [h, hcp]; exact hp)
  · exact .inr (hcp ▸ hc.lt_of_lt hm0 hc.mapsTo h0 hs h)

end Convex

/-! ### Transport by a morphism -/

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}
  {l : ℕ∞ω} {U : Opens N} {ψ : N → M} {n : ℕ∞ω}

/-- A morphism on `U` carries the timelike segments of `U` to timelike segments. -/
theorem IsTimelikeSegment.map (hn : n ≠ 0) (hnl : n ≤ l) (hψ : τN.IsMorOn τM l U ψ) {c : ℝ → N}
    {a b : ℝ} (hab : a < b) (h : τN.IsTimelikeSegment n c a b) (hU : MapsTo c (Icc a b) U) :
    τM.IsTimelikeSegment n (fun t ↦ ψ (c t)) a b := by
  have hl : l ≠ 0 := fun h0 ↦ hn (le_antisymm (h0 ▸ hnl) zero_le)
  refine ⟨(hψ.contMDiffOn.of_le hnl).comp h.1 hU, fun t ht ↦ ?_⟩
  have h1 := ((h.1 t ht).mdifferentiableWithinAt hn).hasMFDerivWithinAt
  have h2 := (hψ.mdifferentiableAt hl (hU ht)).hasMFDerivAt.comp_hasMFDerivWithinAt t h1
  have h3 : (Metric.velocityOn (E := E') (fun t ↦ ψ (c t)) (Icc a b) t : E') =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ (c t) (Metric.velocityOn (E := E) c (Icc a b) t) : E') := by
    refine Metric.velocityOn_of_hasMFDerivWithinAt (uniqueDiffOn_Icc hab t ht) (h2.congr_mfderiv ?_)
    ext
    let A : ℝ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c (Icc a b) t
    let B : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ψ (c t)
    change B (A 1) = ContinuousLinearMap.toSpanSingleton ℝ (B (A 1)) (1 : ℝ)
    simp
  exact (iff_of_eq (congrArg (fun q : E' ↦ τM.IsFutureTimelike (x := ψ (c t)) q) h3)).2
    ((hψ.isFutureTimelike_iff hl (hU ht)).2 (h.2 t ht))

theorem IsPiecewiseTimelike.map (hn : n ≠ 0) (hnl : n ≤ l) (hψ : τN.IsMorOn τM l U ψ) {c : ℝ → N}
    {I : Set ℝ} (h : τN.IsPiecewiseTimelike n I c) (hU : MapsTo c I U) :
    τM.IsPiecewiseTimelike n I (fun t ↦ ψ (c t)) :=
  ⟨h.1, fun t ht r hr hrt ↦ (h.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.map hn hnl hψ ha.1.2
      fun _ hx ↦ hU (h.1.out hr ht ⟨ha.1.1.trans hx.1, hx.2⟩)⟩,
    fun t ht r hr hrt ↦ (h.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.map hn hnl hψ ha.1.1
      fun _ hx ↦ hU (h.1.out ht hr ⟨hx.1, hx.2.trans ha.1.2⟩)⟩⟩

/-- **The image of a Cauchy surface by an injective morphism** is a Cauchy surface of the open image. -/
theorem IsTimelikeCauchyOn.image [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [Nonempty N]
    [IsManifold 𝓘(ℝ, E) n N] [IsManifold 𝓘(ℝ, E') n M]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E') (hn : n ≠ 0)
    (hψ : τN.IsMorOn τM n U ψ) (hinj : InjOn ψ U) {V : Opens M} (hVU : (V : Set M) = ψ '' U)
    {S : Set N} (hSU : S ⊆ U) (hS : τN.IsTimelikeCauchyOn n U S) :
    τM.IsTimelikeCauchyOn n V (ψ '' S) := by
  have hs := hψ.inv hdim hn hinj
  rw [show (hψ.isEMorphismOn hdim hn).imageOpens U le_rfl = V from Opens.ext hVU.symm] at hs
  set s := invFunOn ψ (U : Set N) with hsdef
  have hVU' : ∀ y ∈ V, y ∈ ψ '' U := fun y hy ↦ by rw [← hVU]; exact hy
  have hsV : MapsTo s V U := fun y hy ↦ invFunOn_mem (hVU' y hy)
  have hψs : ∀ y ∈ V, ψ (s y) = y := fun y hy ↦ invFunOn_eq (hVU' y hy)
  have hsψ : ∀ x ∈ U, s (ψ x) = x := fun x hx ↦ hinj.leftInvOn_invFunOn hx
  have hψV : ∀ x ∈ U, ψ x ∈ V := fun x hx ↦ by
    have : ψ x ∈ (V : Set M) := by rw [hVU]; exact mem_image_of_mem ψ hx
    exact this
  intro I c hc
  have hcont : ∀ x ∈ U, ∀ O ∈ 𝓝 (ψ x), ψ ⁻¹' O ∈ 𝓝 x := fun x hx O hO ↦
    (hψ.contMDiffAt hx).continuousAt hO
  have h1 : τN.IsInextendibleTimelike n U I (fun t ↦ s (c t)) :=
    { toIsPiecewiseTimelike := hc.toIsPiecewiseTimelike.map hn le_rfl hs hc.mapsTo
      nonempty := hc.nonempty
      mapsTo := fun t ht ↦ hsV (hc.mapsTo ht)
      not_isFutureEnd := fun y hy hf ↦ hc.not_isFutureEnd (ψ y) (hψV y hy) fun O hO ↦ by
        obtain ⟨t, ht, h2⟩ := hf _ (hcont y hy O hO)
        exact ⟨t, ht, fun r hr hrt ↦ by
          have h3 : ψ (s (c r)) ∈ O := h2 r hr hrt
          rwa [hψs _ (hc.mapsTo hr)] at h3⟩
      not_isPastEnd := fun y hy hf ↦ hc.not_isPastEnd (ψ y) (hψV y hy) fun O hO ↦ by
        obtain ⟨t, ht, h2⟩ := hf _ (hcont y hy O hO)
        exact ⟨t, ht, fun r hr hrt ↦ by
          have h3 : ψ (s (c r)) ∈ O := h2 r hr hrt
          rwa [hψs _ (hc.mapsTo hr)] at h3⟩ }
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, htS⟩, huniq⟩ := hS I _ h1
  refine ⟨c t, ⟨mem_image_of_mem c ht, ⟨_, htS, hψs _ (hc.mapsTo ht)⟩⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, ⟨x, hx, hxr⟩⟩
  have h2 : s (c r) ∈ S := by rw [← hxr, hsψ x (hSU hx)]; exact hx
  have h3 := huniq _ ⟨⟨r, hr, rfl⟩, h2⟩
  rw [← hψs _ (hc.mapsTo hr), ← hψs _ (hc.mapsTo ht)]
  exact congrArg ψ h3

end TimeOrientation

end Lorentz
