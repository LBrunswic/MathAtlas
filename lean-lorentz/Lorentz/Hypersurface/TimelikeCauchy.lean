import Lorentz.Hypersurface.Cauchy
import Lorentz.ExtendIsometry.MaximalGeodesic

/-!
# Morphisms that agree on a Cauchy surface: Sbierski's Cor 3.2

**`mghdcor:welldefined`** — `Maximal_GHD2.tex:452`

> Let $(M,g)$ be a globally hyperbolic, time oriented Lorentzian manifold with Cauchy surface $\Sigma$
> and $(M',g')$ another time oriented Lorentzian manifold. Moreover, say $U_1, U_2 \subseteq M$ are open
> and globally hyperbolic with Cauchy surface $\Sigma$, and $\psi_i : U_i \to M'$, $i=1,2$, are time
> orientation preserving isometric immersions that agree on $\Sigma$.
>
> Then $\psi_1$ and $\psi_2$ agree on $U_1 \cap U_2$.

Target T-lor-hypersurfaces (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`), part 3.

* `TimeOrientation.eq_of_eqOn_isTimelikeCauchyOn_opens`: **Cor 3.2**, for maps `ψᵢ : Uᵢ → M'`;
  `TimeOrientation.eqOn_inf_of_eqOn_isTimelikeCauchyOn` for maps on `M` of which only the values on `Uᵢ` are
  used. A Cauchy surface is a set met in exactly one point by every inextendible timelike curve
  (`IsTimelikeCauchyOn`): nothing excludes null pieces, which ETT's notion does.
* `TimeOrientation.exists_eqOn_of_eqOn_isTimelikeCauchyOn`: the statement of
  `Causal.CBG.DataDev.SurfaceRigid`, for every such surface.
* `TimeOrientation.IsTimelikeCauchyOn.hasNoTimelikeTangent`: such a surface has no timelike tangent.
* `TimeOrientation.IsPiecewiseTimelike.exists_prolongation`: a timelike curve over a segment lies on an
  inextendible one.
* `eqOn_inf_of_eqOn_isCauchySurface`, `eq_of_eqOn_isCauchySurface_opens`,
  `exists_eqOn_of_eqOn_isCauchySurface`: the corollaries for ETT's Cauchy surfaces.

**The proof.** A timelike arc from `a ≪ p` to `b ≫ p`, `p ∈ S`, meets `S`: prolonged to an inextendible curve
it meets `S` at a point `σ`; if `σ` is before the arc, `σ ≪ a ≪ p`, and the inextendible curve through these
three points meets `S` at `σ` and `p`, so `σ = p` and `p ≤ a ≤ p`; the same after it. So `S` has no timelike
tangent, and the differentials agree along `S` (`firstOrderEqAt_of_hasNoTimelikeTangent`). For
`x ∈ U₁ ∩ U₂`, an inextendible timelike curve of `M` through `x` meets `S` in one point `z`, and its component in
`Uᵢ` passes through `z`; so a piece of it joins `x` to `z` in `U₁ ∩ U₂`, and Lemma 3.1 applies on the component
of `x`. The connectedness of `U₁ ∩ U₂` is not used.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `Σ` a Cauchy surface of `M`, of `U₁`, of `U₂` | ✓ carried, for the piecewise C^m **timelike** curves; `m = ∞` is the notion of the paper's proofs (l.502, 699, 767, 815, by O'Neill Ch. 14, l.556) and asks least; ETT's implies it |
| `Σ` a spacelike hypersurface (used by the paper's proof, « the future normal of `Σ` ») | ⚠ weakened: not used |
| `M` globally hyperbolic | ⚠ weakened: causal |
| `U₁`, `U₂` globally hyperbolic | ⚠ weakened: not used |
| `M`, `M'` Hausdorff | ✓ carried (part of « manifold ») |
| second countable, connected, `d ≥ 1` | ⚠ weakened: not used |
| the same dimension (l.343) | ✓ carried: `finrank E = finrank E'` |
| `g`, `g'` smooth | ⚠ weakened: C^n on a C^{n+1} manifold, `m + 1 ≤ n`; `g'` C² on a C³ manifold |
| `ψᵢ` smooth isometric immersions preserving the time orientation | ⚠ weakened: C² morphisms; immersion derived |

## SCOPE (disclosed)

* The paper does not define « Cauchy surface ». The reading is O'Neill's, by timelike curves, future-directed
  here, a past-directed one having the same points. A set met once by every inextendible causal curve,
  piecewise smooth or ETT's, is in particular one for the timelike curves, so the theorem holds for those
  readings too (for ETT's: `isTimelikeCauchyOn_of_isCauchySurfaceOn`). OQ-184 does not matter here.
* `M` causal is `IsCausal` for the piecewise C¹ causal curves; the paper's global hyperbolicity speaks of piecewise
  smooth ones. The two agree for a smooth metric (`globallyHyperbolic_iff_ofClass`,
  `Lorentz.SmoothCausal.SmoothCurves`). The proof only uses that there is no closed timelike curve.
* `exists_eqOn_of_eqOn_isTimelikeCauchyOn` is not stated as `DataDev.SurfaceRigid`: a `Causal.CBG.DataDev` carries ETT's
  Cauchy surface. For those it is `Lorentz.classDataDev_surfaceRigid` (`Lorentz/VacuumGeometry/JetData`), at every
  development, for the smooth metrics of any class.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' v v'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM}

namespace TimeOrientation

/-- A C^m timelike arc is a piecewise C^m timelike curve over `[0, 1]`. -/
theorem IsArc.isPiecewiseTimelike {m : ℕ∞ω} (hm : m ≠ 0) {γ : ℝ → N} {a b : N}
    (h : IsArc (fun v ↦ τN.IsFutureTimelike v) ⊤ γ a b)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) m γ (Icc 0 1)) : τN.IsPiecewiseTimelike m (Icc 0 1) γ := by
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, r < t → τN.IsTimelikeSegment m γ r t := by
    intro r hr t ht hrt
    have hsub : Icc r t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hr.1 ht.2
    refine ⟨hγ.mono hsub, fun s hs ↦ ?_⟩
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc r t) s =
        mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Icc 0 1) s :=
      (((hγ s (hsub hs)).mdifferentiableWithinAt hm).hasMFDerivWithinAt.mono hsub).mfderivWithin
        (uniqueDiffOn_Icc hrt s hs).uniqueMDiffWithinAt
    have h2 : (Metric.velocityOn (E := E) γ (Icc r t) s : E) = Lorentz.velocity (E := E) γ s :=
      congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) h1
    exact (iff_of_eq (congrArg (fun q : E ↦ τN.IsFutureTimelike (x := γ s) q) h2)).2
      (h.velocity s (hsub hs))
  exact ⟨ordConnected_Icc, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩,
    fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩⟩

section Prolongation

variable [FiniteDimensional ℝ E] [T2Space N] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω}
  (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k N] (hg : gN.IsCkMetric n)
include hm hmn hk hg

/-- **A timelike curve over a segment lies on an inextendible timelike curve**: the maximal geodesics
through its ends are added. -/
theorem IsPiecewiseTimelike.exists_prolongation {c : ℝ → N} {a b : ℝ} (hab : a ≤ b)
    (hc : τN.IsPiecewiseTimelike m (Icc a b) c) :
    ∃ I f, τN.IsInextendibleTimelike m ⊤ I f ∧ Icc a b ⊆ I ∧ EqOn f c (Icc a b) := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I₁, c₁, h₁, h01, hx⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τN (c a)
  obtain ⟨I₄, c₄, h₄, h04, hz⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τN (c b)
  -- the past half of the first, its last time moved to `a`
  set P : Set ℝ := (fun s ↦ s + -a) ⁻¹' (I₁ ∩ Iic 0) with hP
  have hP' : ∀ s, s ∈ P ↔ s + -a ∈ I₁ ∧ s ≤ a := fun s ↦ by
    simp only [hP, mem_preimage, mem_inter_iff, mem_Iic]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hPc : τN.IsPiecewiseTimelike m P (fun s ↦ c₁ (s + -a)) :=
    (h₁.toIsPiecewiseTimelike.mono inter_subset_left (h₁.ordConnected.inter ordConnected_Iic)).comp_add
      hm0 (-a)
  have hPa : a ∈ P := (hP' a).2 ⟨by simpa using h01, le_rfl⟩
  have hG : IsGreatest P a := ⟨hPa, fun s hs ↦ ((hP' s).1 hs).2⟩
  obtain ⟨d, hd, hd1, hd2, -⟩ := hPc.exists_glue hm0 hc hG (isLeast_Icc hab) (by simpa using hx)
  simp only [sub_self, add_zero, preimage_id'] at hd hd2
  have hG' : IsGreatest (P ∪ Icc a b) b := ⟨.inr (right_mem_Icc.2 hab), by
    rintro s (hs | hs)
    exacts [(hG.2 hs).trans hab, hs.2]⟩
  -- the future half of the second
  have hL₄ : IsLeast (I₄ ∩ Ici 0) (0 : ℝ) := ⟨⟨h04, self_mem_Ici⟩, fun s hs ↦ hs.2⟩
  obtain ⟨f, hf, hf1, hf2, hfL⟩ := hd.exists_glue hm0 (h₄.toIsPiecewiseTimelike.mono inter_subset_left
    (h₄.ordConnected.inter ordConnected_Ici)) hG' hL₄ ((hd2 (right_mem_Icc.2 hab)).trans hz.symm)
  set Q : Set ℝ := (fun s ↦ s + (0 - b)) ⁻¹' (I₄ ∩ Ici 0) with hQ
  refine ⟨_, f, ⟨hf, ⟨a, .inl (.inl hPa)⟩, fun _ _ ↦ trivial, fun q _ hq ↦ ?_, fun q _ hq ↦ ?_⟩,
    fun s hs ↦ .inl (.inr hs), fun s hs ↦ (hf1 (.inr hs)).trans (hd2 hs)⟩
  · have h1 := hq.of_tail (J := Q) subset_union_right hfL.1 (fun s hs hs' ↦ by
      rcases hs with hs | hs
      · rw [le_antisymm (hG'.2 hs) hs']; exact hfL.1
      · exact hs) hf2.symm
    refine h₄.not_isFutureEnd q trivial (IsFutureEnd.of_subset (J := I₄ ∩ Ici 0) (c' := c₄) ?_
      inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans (show (0 : ℝ) ≤ j from hj.2) hjs⟩)
      fun _ _ ↦ rfl)
    intro O hO
    obtain ⟨t, ht, h2⟩ := h1 O hO
    refine ⟨_, ht, fun s hs hts ↦ ?_⟩
    have h3 := h2 (s - (0 - b)) (by
      change s - (0 - b) + (0 - b) ∈ I₄ ∩ Ici 0
      rwa [sub_add_cancel]) (by simp only at hts; linarith)
    simpa only [sub_add_cancel] using h3
  · have h1 := hq.of_tail (J := P) (c' := fun s ↦ c₁ (s + -a)) (fun s hs ↦ .inl (.inl hs)) hPa
      (fun s hs hs' ↦ by
        rcases hs with (hs | hs) | hs
        · exact hs
        · rw [le_antisymm hs' hs.1]; exact hPa
        · rw [le_antisymm hs' (hab.trans (hfL.2 hs))]; exact hPa)
      fun s hs ↦ ((hf1 (.inl hs)).trans (hd1 hs)).symm
    refine h₁.not_isPastEnd q trivial (IsPastEnd.of_subset (J := I₁ ∩ Iic 0) (c' := c₁) ?_
      inter_subset_left (fun j hj s hs hjs ↦ ⟨hs, le_trans hjs (show j ≤ (0 : ℝ) from hj.2)⟩)
      fun _ _ ↦ rfl)
    intro O hO
    obtain ⟨t, ht, h2⟩ := h1 O hO
    refine ⟨_, ht, fun s hs hts ↦ ?_⟩
    have h3 := h2 (s - -a) (by
      change s - -a + -a ∈ I₁ ∩ Iic 0
      rwa [sub_add_cancel]) (by simp only at hts; linarith)
    simpa only [sub_add_cancel] using h3

variable {S : Set N}

/-- Two points of a Cauchy surface are not in the relation `≪ ≪` through a third one, unless all are equal. -/
theorem IsTimelikeCauchyOn.eq_of_lt_of_lt (hS : τN.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τN.causality.IsCausal) {x y z : N} (hx : x ∈ S) (hz : z ∈ S)
    (hxy : τN.causality.lt ⊤ x y) (hyz : τN.causality.lt ⊤ y z) : x = y ∧ y = z := by
  obtain ⟨I, c, hc, t₁, ht₁, t₂, -, t₃, ht₃, -, -, rfl, -, rfl⟩ :=
    exists_isInextendibleTimelike_of_lt_of_lt hm hmn hk hg hxy hyz
  obtain ⟨w, -, hw⟩ := hS I c hc
  have h1 : c t₁ = c t₃ := (hw _ ⟨mem_image_of_mem c ht₁, hx⟩).trans
    (hw _ ⟨mem_image_of_mem c ht₃, hz⟩).symm
  have h2 := τN.causality.le_of_lt hxy
  have h3 := τN.causality.le_of_lt hyz
  have h4 : c t₁ = y := hcaus h2 (by rw [h1]; exact h3)
  exact ⟨h4, h4.symm.trans h1⟩

/-- **A Cauchy surface, in the sense of the timelike curves, has no timelike tangent.** -/
theorem IsTimelikeCauchyOn.hasNoTimelikeTangent (hS : τN.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τN.causality.IsCausal) {p : N} (hp : p ∈ S) : gN.HasNoTimelikeTangent S p := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  haveI : IsManifold 𝓘(ℝ, E) (m : ℕ∞ω) N := .of_le (le_self_add.trans (hmn.trans (le_self_add.trans hk)))
  refine hasNoTimelikeTangent_of_forall_arc (τN := τN) m hp fun a b γ hap hpb hγ hγm ↦ ?_
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨I, f, hf, hI, hfγ⟩ := (hγ.isPiecewiseTimelike hm0 hγm).exists_prolongation hm hmn hk hg zero_le_one
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I f hf
  rcases lt_or_ge s 0 with h1 | h1
  · have h2 := hf.lt_of_lt hm0 hf.mapsTo hs (hI h01) h1
    rw [hfγ h01, hγ.source] at h2
    have h3 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hsS hp h2 hap
    exact ⟨0, h01, by rw [hγ.source, h3.2]; exact hp⟩
  rcases lt_or_ge 1 s with h4 | h4
  · have h2 := hf.lt_of_lt hm0 hf.mapsTo (hI h11) hs h4
    rw [hfγ h11, hγ.target] at h2
    have h3 := hS.eq_of_lt_of_lt hm hmn hk hg hcaus hp hsS hpb h2
    exact ⟨1, h11, by rw [hγ.target, ← h3.1]; exact hp⟩
  · exact ⟨s, ⟨h1, h4⟩, by rw [← hfγ ⟨h1, h4⟩]; exact hsS⟩

/-- **Every point of `U₁ ∩ U₂` is joined to `S` in `U₁ ∩ U₂`**, for `S` a Cauchy surface of `N`, `U₁`, `U₂`. -/
theorem IsTimelikeCauchyOn.exists_mem_connectedComponentIn_inf {U₁ U₂ : Opens N}
    (hS : τN.IsTimelikeCauchyOn m ⊤ S) (hS₁ : τN.IsTimelikeCauchyOn m U₁ S)
    (hS₂ : τN.IsTimelikeCauchyOn m U₂ S) (hcaus : τN.causality.IsCausal) {x : N}
    (hx : x ∈ U₁ ⊓ U₂) : ∃ z ∈ S, z ∈ connectedComponentIn ((U₁ ⊓ U₂ : Opens N) : Set N) x := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  obtain ⟨I, c, hc, h0, rfl⟩ := exists_isInextendibleTimelike_through hm hmn hk hg τN x
  obtain ⟨w, -, hw⟩ := hS I c hc
  have key : ∀ U : Opens N, τN.IsTimelikeCauchyOn m U S → c 0 ∈ U →
      ∃ s ∈ I, c s ∈ S ∧ ∀ r ∈ uIcc 0 s, r ∈ I ∧ c r ∈ U := fun U hU h0U ↦ by
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hU _ c (hc.component hm0 le_top h0 h0U)
    have hsub := ordConnectedComponent_subset (s := I ∩ c ⁻¹' (U : Set N)) (x := 0)
    exact ⟨s, (hsub hs).1, hsS, fun r hr ↦ mem_ordConnectedComponent.1 hs hr⟩
  -- a piece of the curve in `U₁ ∩ U₂` from `x` to a point of `S`
  have fin : ∀ s : ℝ, c s ∈ S → (∀ r ∈ uIcc 0 s, r ∈ I ∧ c r ∈ U₁) → (∀ r ∈ uIcc 0 s, r ∈ I ∧ c r ∈ U₂) →
      ∃ z ∈ S, z ∈ connectedComponentIn ((U₁ ⊓ U₂ : Opens N) : Set N) (c 0) := fun s hsS h1 h2 ↦ by
    have h3 : IsPreconnected (c '' uIcc 0 s) :=
      isPreconnected_uIcc.image c ((hc.continuousOn hm0).mono fun r hr ↦ (h1 r hr).1)
    exact ⟨c s, hsS, h3.subset_connectedComponentIn ⟨0, left_mem_uIcc, rfl⟩
      (by rintro _ ⟨r, hr, rfl⟩; exact ⟨(h1 r hr).2, (h2 r hr).2⟩) ⟨s, right_mem_uIcc, rfl⟩⟩
  obtain ⟨s₁, hs₁, hsS₁, h1⟩ := key U₁ hS₁ hx.1
  obtain ⟨s₂, hs₂, hsS₂, h2⟩ := key U₂ hS₂ hx.2
  have heq : c s₁ = c s₂ := (hw _ ⟨mem_image_of_mem c hs₁, hsS₁⟩).trans
    (hw _ ⟨mem_image_of_mem c hs₂, hsS₂⟩).symm
  -- if the two times are on the two sides of `0`, `x` is in `S`
  have opp : ∀ s ∈ I, ∀ s' ∈ I, c s = c s' → c s ∈ S → s ≤ 0 → 0 ≤ s' → c 0 ∈ S := by
    intro s hs s' hs' he hsS h3 h4
    have h5 := (hc.causalCurveIn hm0 hc.mapsTo hc.nonempty).le_of_le hs h0 h3
    have h6 := (hc.causalCurveIn hm0 hc.mapsTo hc.nonempty).le_of_le h0 hs' h4
    rw [← he] at h6
    rw [← hcaus h5 h6]
    exact hsS
  have hself : c 0 ∈ S → ∃ z ∈ S, z ∈ connectedComponentIn ((U₁ ⊓ U₂ : Opens N) : Set N) (c 0) :=
    fun h ↦ ⟨_, h, mem_connectedComponentIn hx⟩
  rcases le_total s₁ 0 with h3 | h3 <;> rcases le_total s₂ 0 with h4 | h4
  · rcases le_total s₁ s₂ with h5 | h5
    · exact fin s₂ hsS₂ (fun r hr ↦ h1 r (by
        rw [uIcc_of_ge h4] at hr; rw [uIcc_of_ge h3]; exact ⟨h5.trans hr.1, hr.2⟩)) h2
    · exact fin s₁ hsS₁ h1 fun r hr ↦ h2 r (by
        rw [uIcc_of_ge h3] at hr; rw [uIcc_of_ge h4]; exact ⟨h5.trans hr.1, hr.2⟩)
  · exact hself (opp s₁ hs₁ s₂ hs₂ heq hsS₁ h3 h4)
  · exact hself (opp s₂ hs₂ s₁ hs₁ heq.symm hsS₂ h4 h3)
  · rcases le_total s₁ s₂ with h5 | h5
    · exact fin s₁ hsS₁ h1 fun r hr ↦ h2 r (by
        rw [uIcc_of_le h3] at hr; rw [uIcc_of_le h4]; exact ⟨hr.1, hr.2.trans h5⟩)
    · exact fin s₂ hsS₂ (fun r hr ↦ h1 r (by
        rw [uIcc_of_le h4] at hr; rw [uIcc_of_le h3]; exact ⟨hr.1, hr.2.trans h5⟩)) h2

end Prolongation

/-! ### Cor 3.2 -/

section Morphisms

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N] [T2Space M]
  (hdim : finrank ℝ E = finrank ℝ E') {S : Set N} {W : Opens N} {l : ℕ∞ω}

section Timelike

variable {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k N] [IsManifold 𝓘(ℝ, E') 3 M] (hgN : gN.IsCkMetric n) (hgM : gM.IsCkMetric 2)
  (hl : 2 ≤ l) (hcaus : τN.causality.IsCausal) (hS : τN.IsTimelikeCauchyOn m ⊤ S)
include hdim hm hmn hk hgN hgM hl hcaus hS

/-- Two C² morphisms that agree on a Cauchy surface `S` agree on every connected open set meeting `S`
where both are morphisms. -/
theorem eqOn_of_eqOn_isTimelikeCauchyOn_of_isPreconnected {V : Opens N}
    (hV : IsPreconnected (V : Set N)) {ψ₁ ψ₂ : N → M} (h₁ : τN.IsMorOn τM l V ψ₁)
    (h₂ : τN.IsMorOn τM l V ψ₂) (heq : EqOn ψ₁ ψ₂ S) {p : N} (hp : p ∈ S) (hpV : p ∈ V) :
    EqOn ψ₁ ψ₂ V := by
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (three_le_of_succ_le hm hmn hk)
  exact Metric.IsIsometricOn.eqOn_of_firstOrderEqAt hdim (hgN.of_le (two_le_of_succ_le hm hmn)) hgM hl hV
    h₁.1 h₂.1 hpV (firstOrderEqAt_of_hasNoTimelikeTangent hdim (lt_of_lt_of_le (by norm_num) hl).ne' h₁ h₂
      (hS.hasNoTimelikeTangent hm hmn hk hgN hcaus hp) hp hpV hpV (Eventually.of_forall heq))

/-- **`Causal.CBG.DataDev.SurfaceRigid`, in the terms of this package**: two morphisms on an open
neighbourhood `W` of a non-empty Cauchy surface `S`, with the same values on `S`, agree on some non-empty
open subset of `W`. Nothing is asked of `S` but that it is a Cauchy surface. -/
theorem exists_eqOn_of_eqOn_isTimelikeCauchyOn (hne : S.Nonempty) (hSW : S ⊆ W) {ψ₁ ψ₂ : N → M}
    (h₁ : τN.IsMorOn τM l W ψ₁) (h₂ : τN.IsMorOn τM l W ψ₂) (heq : EqOn ψ₁ ψ₂ S) :
    ∃ O : Opens N, O ≤ W ∧ (O : Set N).Nonempty ∧ EqOn ψ₁ ψ₂ O := by
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  obtain ⟨p, hp⟩ := hne
  have hO : IsOpen (connectedComponentIn (W : Set N) p) := W.isOpen.connectedComponentIn
  have hsub : (⟨_, hO⟩ : Opens N) ≤ W := connectedComponentIn_subset _ _
  exact ⟨⟨_, hO⟩, hsub, ⟨p, mem_connectedComponentIn (hSW hp)⟩,
    eqOn_of_eqOn_isTimelikeCauchyOn_of_isPreconnected hdim hm hmn hk hgN hgM hl hcaus hS
      isPreconnected_connectedComponentIn (h₁.mono hsub) (h₂.mono hsub) heq hp
      (mem_connectedComponentIn (hSW hp))⟩

/-- **Sbierski 1309.7591, Cor 3.2** (`Maximal_GHD2.tex:452`), with « Cauchy surface » in the sense of the
inextendible timelike curves, piecewise C^m, `m = ∞` included: let `M` (here `N`) be causal with Cauchy
surface `Σ`, `U₁`, `U₂` open in it with the same Cauchy surface, and `ψ₁`, `ψ₂` morphisms (isometric,
preserving the time orientation, C²) on `U₁`, `U₂` into a Hausdorff Lorentzian manifold of the same
dimension. If they agree on `Σ`, they agree on `U₁ ∩ U₂`. -/
theorem eqOn_inf_of_eqOn_isTimelikeCauchyOn {U₁ U₂ : Opens N} (hS₁ : τN.IsTimelikeCauchyOn m U₁ S)
    (hS₂ : τN.IsTimelikeCauchyOn m U₂ S) {ψ₁ ψ₂ : N → M} (h₁ : τN.IsMorOn τM l U₁ ψ₁)
    (h₂ : τN.IsMorOn τM l U₂ ψ₂) (heq : EqOn ψ₁ ψ₂ S) : EqOn ψ₁ ψ₂ (U₁ ⊓ U₂ : Opens N) := by
  haveI : LocallyConnectedSpace N := ChartedSpace.locallyConnectedSpace E N
  intro x hx
  obtain ⟨z, hz, hzx⟩ := hS.exists_mem_connectedComponentIn_inf hm hmn hk hgN hS₁ hS₂ hcaus hx
  have hO : IsOpen (connectedComponentIn ((U₁ ⊓ U₂ : Opens N) : Set N) x) :=
    (U₁ ⊓ U₂).isOpen.connectedComponentIn
  have hOV : (⟨_, hO⟩ : Opens N) ≤ U₁ ⊓ U₂ := connectedComponentIn_subset _ _
  exact eqOn_of_eqOn_isTimelikeCauchyOn_of_isPreconnected hdim hm hmn hk hgN hgM hl hcaus hS
    (V := ⟨_, hO⟩) isPreconnected_connectedComponentIn (h₁.mono (hOV.trans inf_le_left))
    (h₂.mono (hOV.trans inf_le_right)) heq hz hzx (mem_connectedComponentIn hx)

/-- **Cor 3.2 for maps `ψᵢ : Uᵢ → M'`**, as printed: `ψᵢ` is a morphism of the manifold `Uᵢ`. -/
theorem eq_of_eqOn_isTimelikeCauchyOn_opens {U₁ U₂ : Opens N} (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂)
    (hS₁ : τN.IsTimelikeCauchyOn m U₁ S) (hS₂ : τN.IsTimelikeCauchyOn m U₂ S)
    {ψ₁ : U₁ → M} {ψ₂ : U₂ → M} (h₁ : (τN.restrict U₁).IsMorOn τM l ⊤ ψ₁)
    (h₂ : (τN.restrict U₂).IsMorOn τM l ⊤ ψ₂)
    (heq : ∀ x (hx : x ∈ S), ψ₁ ⟨x, hSU₁ hx⟩ = ψ₂ ⟨x, hSU₂ hx⟩) (x : N) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) :
    ψ₁ ⟨x, hx₁⟩ = ψ₂ ⟨x, hx₂⟩ := by
  have hl0 : l ≠ 0 := (lt_of_lt_of_le (by norm_num) hl).ne'
  let φ₁ : N → M := Function.extend Subtype.val ψ₁ fun _ ↦ ψ₁ ⟨x, hx₁⟩
  let φ₂ : N → M := Function.extend Subtype.val ψ₂ fun _ ↦ ψ₁ ⟨x, hx₁⟩
  have e₁ : ∀ y : U₁, φ₁ y = ψ₁ y := fun y ↦ Subtype.val_injective.extend_apply _ _ y
  have e₂ : ∀ y : U₂, φ₂ y = ψ₂ y := fun y ↦ Subtype.val_injective.extend_apply _ _ y
  have h₁' : τN.IsMorOn τM l U₁ φ₁ :=
    (IsMorOn.restrict_iff hl0).2 (h₁.congr fun y _ ↦ (e₁ y).symm)
  have h₂' : τN.IsMorOn τM l U₂ φ₂ :=
    (IsMorOn.restrict_iff hl0).2 (h₂.congr fun y _ ↦ (e₂ y).symm)
  have h3 := eqOn_inf_of_eqOn_isTimelikeCauchyOn hdim hm hmn hk hgN hgM hl hcaus hS hS₁ hS₂ h₁' h₂'
    (fun y hy ↦ (e₁ ⟨y, hSU₁ hy⟩).trans ((heq y hy).trans (e₂ ⟨y, hSU₂ hy⟩).symm))
  exact (e₁ ⟨x, hx₁⟩).symm.trans ((h3 ⟨hx₁, hx₂⟩).trans (e₂ ⟨x, hx₂⟩))

end Timelike

/-! ### ETT's Cauchy surfaces -/

variable [IsManifold 𝓘(ℝ, E) 3 N] [IsManifold 𝓘(ℝ, E') 3 M] (hgN : gN.IsCkMetric 2)
  (hgM : gM.IsCkMetric 2) (hl : 2 ≤ l) (hcaus : τN.causality.IsCausal)
  (hS : τN.causality.IsCauchySurface S)
include hdim hgN hgM hl hcaus hS

/-- `exists_eqOn_of_eqOn_isTimelikeCauchyOn` for an ETT Cauchy surface. -/
theorem exists_eqOn_of_eqOn_isCauchySurface (hne : S.Nonempty) (hSW : S ⊆ W) {ψ₁ ψ₂ : N → M}
    (h₁ : τN.IsMorOn τM l W ψ₁) (h₂ : τN.IsMorOn τM l W ψ₂) (heq : EqOn ψ₁ ψ₂ S) :
    ∃ O : Opens N, O ≤ W ∧ (O : Set N).Nonempty ∧ EqOn ψ₁ ψ₂ O :=
  exists_eqOn_of_eqOn_isTimelikeCauchyOn hdim (m := 1) one_ne_zero (n := 2) (by norm_num) (k := 3)
    (by norm_num) hgN hgM hl hcaus (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS) hne hSW h₁ h₂ heq

/-- **Cor 3.2 for ETT's Cauchy surfaces.** -/
theorem eqOn_inf_of_eqOn_isCauchySurface {U₁ U₂ : Opens N}
    (hS₁ : τN.causality.IsCauchySurfaceOn U₁ S) (hS₂ : τN.causality.IsCauchySurfaceOn U₂ S)
    {ψ₁ ψ₂ : N → M} (h₁ : τN.IsMorOn τM l U₁ ψ₁) (h₂ : τN.IsMorOn τM l U₂ ψ₂) (heq : EqOn ψ₁ ψ₂ S) :
    EqOn ψ₁ ψ₂ (U₁ ⊓ U₂ : Opens N) :=
  eqOn_inf_of_eqOn_isTimelikeCauchyOn hdim (m := 1) one_ne_zero (n := 2) (by norm_num) (k := 3)
    (by norm_num) hgN hgM hl hcaus (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS)
    (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS₁)
    (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS₂) h₁ h₂ heq

/-- The same for maps `ψᵢ : Uᵢ → M'`. -/
theorem eq_of_eqOn_isCauchySurface_opens {U₁ U₂ : Opens N} (hSU₁ : S ⊆ U₁) (hSU₂ : S ⊆ U₂)
    (hS₁ : τN.causality.IsCauchySurfaceOn U₁ S) (hS₂ : τN.causality.IsCauchySurfaceOn U₂ S)
    {ψ₁ : U₁ → M} {ψ₂ : U₂ → M} (h₁ : (τN.restrict U₁).IsMorOn τM l ⊤ ψ₁)
    (h₂ : (τN.restrict U₂).IsMorOn τM l ⊤ ψ₂)
    (heq : ∀ x (hx : x ∈ S), ψ₁ ⟨x, hSU₁ hx⟩ = ψ₂ ⟨x, hSU₂ hx⟩) (x : N) (hx₁ : x ∈ U₁) (hx₂ : x ∈ U₂) :
    ψ₁ ⟨x, hx₁⟩ = ψ₂ ⟨x, hx₂⟩ :=
  eq_of_eqOn_isTimelikeCauchyOn_opens hdim (m := 1) one_ne_zero (n := 2) (by norm_num) (k := 3)
    (by norm_num) hgN hgM hl hcaus (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS) hSU₁ hSU₂
    (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS₁)
    (isTimelikeCauchyOn_of_isCauchySurfaceOn one_ne_zero hS₂) h₁ h₂ heq x hx₁ hx₂

end Morphisms

end TimeOrientation

end Lorentz
