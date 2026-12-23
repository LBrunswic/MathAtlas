import Lorentz.SmoothCausal
import Lorentz.Hypersurface
import Lorentz.ConvexCausality.Abstract
import Lorentz.TimelikeLines.Append
import Lorentz.VacuumRestart.LocalUniqueness
import Lorentz.AmbientReading.Metric

/-!
# A spacelike Cauchy surface of the timelike curves is one of ETT

Target T-lor-cauchy-notions (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked. It bears on OQ-184.

O'Neill's Cauchy surfaces, and those of Sbierski's proofs (arXiv:1309.7591, `Maximal_GHD2.tex:473, 502, 699, 767`), are met exactly
once by every inextendible **timelike** curve (`TimeOrientation.IsTimelikeCauchyOn`); ETT's by every inextensible **causal**
curve, only continuous (`Causal.Causality.IsCauchySurfaceOn`). ETT's have the first property. Conversely:

* `Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff`: **for an embedded spacelike hypersurface in a globally hyperbolic open
  set of a smooth spacetime, the two notions agree**; `isTimelikeCauchyOn_iff_of_class` in finite regularity.
* `TimeOrientation.isCauchySurfaceOn_iff_isTimelikeCauchyOn_and_isLocallyAcausal`: for any set `S`, ETT's notion is the
  timelike one together with local acausality (`TimeOrientation.IsLocallyAcausal`).
* `TimeOrientation.IsDevelopmentOf.isCauchySurfaceOn`: the Cauchy surface of a development of data on a spacelike hypersurface
  (Sbierski's Def 2.1, the field equation apart) is one of ETT. `IsCommonDevelopment.isCauchySurface_of_isSpacelikeHypersurface`: so
  are the three Cauchy surfaces of a common development. `isTimelikeCauchyOn_iff_ambient`: the form for a metric on an open set,
  read in the ambient space.
* `halfSpace_slice_isCauchySurfaceOn`: an instance with `W ≠ ⊤`. `nullStep_not_isLocallyAcausal`: what the null step lacks.

**The proof.** Acausal: if `p ≤ q` in `S`, `p ≠ q`, take `z ≠ q` on a causal curve from `p` to `q`, close to `q`. `z` is in `S`, in
`I⁺(S)` or in `I⁻(S)`. The first is against the local acausality; the second gives `σ ≪ q` by push-up, the third `p ≤ z ≪ σ`,
both against `J⁺(S) ∩ I⁻(S) = ∅`. Met: a causal curve that misses `S` stays in `I⁺(S)` or in `I⁻(S)`; its past half, or its
future half, is in a compact slab (`IsTimelikeCauchyOn.compactSlabs`), and an inextensible curve leaves every compact set.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| smooth | ✓ `isTimelikeCauchyOn_iff`; ⚠ weakened elsewhere: C^n metric on a C^(n+1) manifold, curves piecewise C^m, `1 ≤ m`, `m + 1 ≤ n`; so C² with `m = 1` |
| Hausdorff, finite dimension | ✓ carried |
| second countable | ✓ carried by the ambient `M`; Geroch's theorem gives it for a connected Hausdorff `M` (`Metric.secondCountableTopology`) |
| `W` globally hyperbolic | ✓ carried; ETT's sense, which is O'Neill's (`globallyHyperbolic_iff_ofClass`). Acausality uses « causal » only |
| `S` a spacelike hypersurface | ✓ the image of an injective C¹ map `ι` with `ι^* g` positive definite and `dim + 1`; used for the local acausality only |
| embedded | ✓ `IsEmbedding ι`, a topological embedding |
| `S` closed, connected, without edge | not asked: by hand, a surface with an edge has neither property |
| `S ⊆ W` | ✓ carried |

## SCOPE (disclosed)

* « Spacelike » cannot be dropped: `nullStep_isTimelikeCauchyOn`, `nullStep_not_isCauchySurface`. It is not necessary; local
  acausality is, and suffices.
* The timelike curves are **piecewise** C^m. If a Cauchy surface is asked to meet only the inextendible timelike curves without
  corners, the hypothesis asks less, and nothing is proved here.
* Global hyperbolicity is a hypothesis. That a Cauchy surface of the timelike curves implies it is not proved.
* Metrics below C² are not treated: the slabs and the trichotomy `M = S ∪ I⁺(S) ∪ I⁻(S)` use geodesics.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v w w'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]
  {g : Metric E M} {τ : TimeOrientation g}

/-- Every point of `S` has a neighbourhood `U` in which `S` is acausal. -/
def TimeOrientation.IsLocallyAcausal (τ : TimeOrientation g) (S : Set M) : Prop :=
  ∀ q ∈ S, ∃ U : Opens M, q ∈ U ∧ τ.causality.IsAcausalOn U (S ∩ U)

namespace TimeOrientation

variable {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M}
include hm hmn hk hg

/-- Step 1. A locally acausal Cauchy surface of the timelike curves is acausal. -/
theorem IsTimelikeCauchyOn.isAcausal_of_isLocallyAcausal (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hcaus : τ.causality.IsCausal) (hloc : τ.IsLocallyAcausal S) : τ.causality.IsAcausal S := by
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have hPU := (Metric.IsCkMetric.causality_pushUp τ (by norm_num)
    (hg.of_le (two_le_of_succ_le hm hmn))).2.1
  intro p hp q hq hpq
  by_contra hne
  obtain ⟨c, hc, h0, h1⟩ := (τ.causality_causallyArcConnected ⊤ le_rfl p q).1.1 hpq
  have hcc := Causal.CurveOn.continuousOn τ.causality.isRelFamily_le hc
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → τ.causality.le ⊤ (c s) (c t) :=
    fun s hs t ht h ↦ hc.le_of_le hs.1 h ht.2
  -- the first time at `q`
  let T : Set ℝ := Icc 0 1 ∩ c ⁻¹' {q}
  have hT : IsClosed T := hcc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbd : BddBelow T := ⟨0, fun s hs ↦ hs.1.1⟩
  have hs₁ : sInf T ∈ T := hT.csInf_mem ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩ hbd
  set s₁ := sInf T
  have hpos : 0 < s₁ := lt_of_le_of_ne hs₁.1.1 fun h ↦ hne (by rw [← h0, h]; exact hs₁.2)
  obtain ⟨U, hqU, hac⟩ := hloc q hq
  have hcs : c s₁ = q := hs₁.2
  obtain ⟨l, r, hl, hr, hrel⟩ := hc.rel s₁ hs₁.1 U le_top (by rw [hcs]; exact hqU)
  -- a point of the curve just before `q`
  obtain ⟨s, h2, h3⟩ := exists_between (max_lt hl hpos)
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(lt_of_le_of_lt (le_max_right _ _) h2).le, h3.le.trans hs₁.1.2⟩
  have hzq : τ.causality.le U (c s) q := by
    have := hrel s hsI s₁ hs₁.1 (lt_of_le_of_lt (le_max_left _ _) h2) h3 hr
    rwa [hcs] at this
  have hz : c s ≠ q := fun h ↦ absurd (csInf_le hbd (show s ∈ T from ⟨hsI, h⟩)) (not_le.2 h3)
  have hpz : τ.causality.le ⊤ p (c s) := h0 ▸ hle 0 ⟨le_rfl, zero_le_one⟩ s hsI hsI.1
  have hzq' : τ.causality.le ⊤ (c s) q := τ.causality.le_mono le_top hzq
  rcases hS.mem_or hm hmn hk hg (c s) with h | ⟨σ, hσ, h⟩ | h
  · exact hz (hac _ ⟨h, τ.causality.isRelFamily_le.mem_left hzq⟩ _ ⟨hq, hqU⟩ hzq)
  · exact hS.not_mem_Iminus hm hmn hk hg hcaus ⟨σ, hσ, τ.causality.le_refl trivial⟩
      ⟨q, hq, hPU.lt_of_lt_of_le h hzq'⟩
  · exact hS.not_mem_Iminus hm hmn hk hg hcaus ⟨p, hp, hpz⟩ h

/-- Step 2. An inextensible causal curve is not contained in `I⁺(S)`. -/
theorem IsTimelikeCauchyOn.not_mapsTo_Iplus [SecondCountableTopology M] (hS : τ.IsTimelikeCauchyOn m ⊤ S)
    (hG : τ.causality.GloballyHyperbolic) {I : Set ℝ} {c : ℝ → M} (hc : τ.causality.Inextensible ⊤ I c) :
    ¬ ∀ t ∈ I, c t ∈ τ.causality.Iplus ⊤ S := by
  intro h
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (three_le_of_succ_le hm hmn hk)
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  have hT := τ.causality_tarentin
  have hJp : ∀ p : M, τ.causality.Jplus ⊤ {p} ≠ {p} := fun p hp ↦ by
    obtain ⟨z, -, hz⟩ := τ.causality_chronalFutureNeighbours ⊤ p trivial
    have h1 : z = p := by
      have : z ∈ τ.causality.Jplus ⊤ {p} := ⟨p, rfl, τ.causality.le_of_lt hz⟩
      rwa [hp] at this
    exact not_lt_self_of_isCausal hG.1 p (h1 ▸ hz)
  have hJm : ∀ p : M, τ.causality.Jminus ⊤ {p} ≠ {p} := fun p hp ↦ by
    obtain ⟨z, -, hz⟩ := τ.causality_chronalPastNeighbours ⊤ p trivial
    have h1 : z = p := by
      have : z ∈ τ.causality.Jminus ⊤ {p} := ⟨p, rfl, τ.causality.le_of_lt hz⟩
      rwa [hp] at this
    exact not_lt_self_of_isCausal hG.1 p (h1 ▸ hz)
  have hcl := (isClosed_le_of_globallyHyperbolic hG).2
  -- the past half of the curve is in the compact slab `J⁻(c t₀) ∩ J⁺(S)`
  obtain ⟨-, t, ht, htt, hK⟩ := hc.exists_notMem_of_isCompact τ.causality_causallyArcConnected hG.1 (hG.stronglyCausal hT)
    (fun x ↦ (hcl {x} isCompact_singleton).1) (fun x ↦ (hcl {x} isCompact_singleton).2) hJm hJp
    (hS.compactSlabs hm hmn hk hg hG (c t₀)).1 ht₀
  exact hK ⟨⟨_, rfl, hc.1.le_of_le ht ht₀ htt⟩, Causal.Causality.Iplus_subset_Jplus (h t ht)⟩

/-- **A locally acausal Cauchy surface of the timelike curves is one of ETT**, on a globally hyperbolic `M`. -/
theorem IsTimelikeCauchyOn.isCauchySurface_of_isLocallyAcausal [SecondCountableTopology M]
    (hS : τ.IsTimelikeCauchyOn m ⊤ S) (hG : τ.causality.GloballyHyperbolic) (hloc : τ.IsLocallyAcausal S) :
    τ.causality.IsCauchySurface S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hac := hS.isAcausal_of_isLocallyAcausal hm hmn hk hg hG.1 hloc
  intro I c hc
  have hmeet : ∃ t ∈ I, c t ∈ S := by
    by_contra hno
    push Not at hno
    have hcon : IsPreconnected (c '' I) := hc.1.ordConnected.isPreconnected.image c
      hc.1.continuousOn
    have hsub : c '' I ⊆ τ.causality.Iplus ⊤ S ∪ τ.causality.Iminus ⊤ S := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hS.mem_or hm hmn hk hg (c t)).resolve_left (hno t ht)
    rcases hcon.subset_or_subset Causal.Causality.isOpen_Iplus Causal.Causality.isOpen_Iminus
      (disjoint_left.2 fun x hx ↦ hS.not_mem_Iminus hm hmn hk hg hG.1 (Causal.Causality.Iplus_subset_Jplus hx)) hsub
      with h | h
    · exact hS.not_mapsTo_Iplus hm hmn hk hg hG hc fun t ht ↦ h (mem_image_of_mem c ht)
    · refine (hS.reverse hm0).not_mapsTo_Iplus hm hmn hk hg (I := -I) (c := fun t ↦ c (-t))
        (by rw [reverse_causality]; exact Causal.Causality.dual_globallyHyperbolic.2 hG)
        (by rw [reverse_causality]; exact hc.dual_reverse) fun t ht ↦ ?_
      rw [reverse_causality]
      exact h (mem_image_of_mem c ht)
  obtain ⟨t, ht, htS⟩ := hmeet
  refine ⟨c t, ⟨mem_image_of_mem c ht, htS⟩, ?_⟩
  rintro _ ⟨⟨s, hs, rfl⟩, hsS⟩
  rcases le_total s t with h | h
  · exact hac _ hsS _ htS (hc.1.le_of_le hs ht h)
  · exact (hac _ htS _ hsS (hc.1.le_of_le ht hs h)).symm

/-- **The form on an open set `W`**. -/
theorem IsTimelikeCauchyOn.isCauchySurfaceOn_of_isLocallyAcausal [SecondCountableTopology M] {W : Opens M}
    (hSW : S ⊆ W) (hS : τ.IsTimelikeCauchyOn m W S) (hG : τ.causality.GloballyHyperbolicOn W)
    (hloc : τ.IsLocallyAcausal S) : τ.causality.IsCauchySurfaceOn W S := by
  have hm0 : (m : ℕ∞ω) ≠ 0 := by exact_mod_cast hm
  have hE := (IsMorOn.val τ m hm0 W ⊤).isEMorphismOn rfl hm0
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set W) = S := by
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hSW]
  rw [← himg]
  refine (hE.isCauchySurfaceOn_image_iff Subtype.val_injective.injOn le_rfl
    (by rw [Opens.coe_top, image_univ, Subtype.range_coe]) (subset_univ _)).1 ?_
  refine (hS.restrict hm0).isCauchySurface_of_isLocallyAcausal hm hmn hk (hg.restrict W)
    (by rw [restrict_causality]; exact Causal.Causality.globallyHyperbolic_toSubtype hG) fun q hq ↦ ?_
  obtain ⟨U, hU, hac⟩ := hloc q hq
  refine ⟨⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩, hU, ?_⟩
  rintro x ⟨hx, hxU⟩ y ⟨hy, hyU⟩ hxy
  refine Subtype.ext (hac _ ⟨hx, hxU⟩ _ ⟨hy, hyU⟩ ?_)
  have h1 := (τ.restrict_precausality_le_iff _ x y).1 hxy
  refine τ.causality.le_mono ?_ h1
  rintro _ ⟨z, hz, rfl⟩
  exact hz

end TimeOrientation

omit [T2Space M] in
/-- An embedded spacelike hypersurface is locally acausal. -/
theorem Metric.IsSpacelikeHypersurface.isLocallyAcausal {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] [IsManifold 𝓘(ℝ, F) 1 Sig] {ι : Sig → M}
    (h : g.IsSpacelikeHypersurface F ι) (hι : IsEmbedding ι) (τ : TimeOrientation g) :
    τ.IsLocallyAcausal (range ι) := by
  rintro _ ⟨x, rfl⟩
  exact h.exists_isAcausalOn_range hι τ x

/-- **For an embedded spacelike hypersurface of a globally hyperbolic open set of a smooth spacetime, the two notions of
Cauchy surface agree.** -/
theorem Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
    [IsManifold 𝓘(ℝ, F) 1 Sig] {ι : Sig → M} (h : g.IsSpacelikeHypersurface F ι) (hι : IsEmbedding ι)
    (hg : g.IsCkMetric ∞) {W : Opens M} (hW : range ι ⊆ W) (hG : τ.causality.GloballyHyperbolicOn W) :
    τ.IsTimelikeCauchyOn ∞ W (range ι) ↔ τ.causality.IsCauchySurfaceOn W (range ι) :=
  ⟨fun hS ↦ TimeOrientation.IsTimelikeCauchyOn.isCauchySurfaceOn_of_isLocallyAcausal (m := ⊤) (by simp) (n := ∞) (k := ∞)
    (by rfl) (by rfl) hg hW hS hG (h.isLocallyAcausal hι τ),
    fun hS ↦ TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by simp) hS⟩

/-! ### The exact condition, and the forms for the package's developments -/

namespace TimeOrientation

/-- **An ETT Cauchy surface is a Cauchy surface of the timelike curves that is locally acausal**, and conversely, in a
globally hyperbolic open set `W`, for a C² metric. So local acausality is exactly what separates the two notions. -/
theorem isCauchySurfaceOn_iff_isTimelikeCauchyOn_and_isLocallyAcausal [SecondCountableTopology M] {m : ℕ∞} (hm : m ≠ 0)
    {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M] (hg : g.IsCkMetric n) {S : Set M}
    {W : Opens M} (hSW : S ⊆ W) (hG : τ.causality.GloballyHyperbolicOn W) :
    τ.causality.IsCauchySurfaceOn W S ↔ τ.IsTimelikeCauchyOn m W S ∧ τ.IsLocallyAcausal S := by
  refine ⟨fun h ↦ ⟨isTimelikeCauchyOn_of_isCauchySurfaceOn (by exact_mod_cast hm) h, fun q hq ↦ ⟨W, hSW hq, ?_⟩⟩,
    fun h ↦ h.1.isCauchySurfaceOn_of_isLocallyAcausal hm hmn hk hg hSW hG h.2⟩
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
  exact h.isAcausalOn_of_t1_secondCountable (.mono τ.causality_causallyArcConnected le_top) x hx y hy hxy

end TimeOrientation

/-- **The two notions agree for an embedded spacelike hypersurface, in finite regularity**: a C^n metric on a C^{n+1} manifold
and the piecewise C^m timelike curves, `m + 1 ≤ n`. So the class `m` of the curves does not matter either. -/
theorem Metric.IsSpacelikeHypersurface.isTimelikeCauchyOn_iff_of_class [SecondCountableTopology M] {m : ℕ∞} (hm : m ≠ 0)
    {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k) [IsManifold 𝓘(ℝ, E) k M]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig]
    [IsManifold 𝓘(ℝ, F) 1 Sig] {ι : Sig → M} (h : g.IsSpacelikeHypersurface F ι) (hι : IsEmbedding ι)
    (hg : g.IsCkMetric n) {W : Opens M} (hW : range ι ⊆ W) (hG : τ.causality.GloballyHyperbolicOn W) :
    τ.IsTimelikeCauchyOn m W (range ι) ↔ τ.causality.IsCauchySurfaceOn W (range ι) :=
  ⟨fun hS ↦ hS.isCauchySurfaceOn_of_isLocallyAcausal hm hmn hk hg hW hG (h.isLocallyAcausal hι τ),
    fun hS ↦ TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn (by exact_mod_cast hm) hS⟩

section Smooth

variable [IsManifold 𝓘(ℝ, E) ∞ M] [SecondCountableTopology M] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Sig : Type w'} [TopologicalSpace Sig] [ChartedSpace F Sig] [IsManifold 𝓘(ℝ, F) 1 Sig] {ι : Sig → M}

/-- **The Cauchy surface of a development is one of ETT**: Sbierski's Def 2.1 (`Maximal_GHD2.tex:360–367`), the field equation
apart, asks `ι` to be a smooth embedding with `ι^* g` Riemannian, and `ι(Sig)` to be a Cauchy surface. -/
theorem TimeOrientation.IsDevelopmentOf.isCauchySurfaceOn (hg : g.IsCkMetric ∞) {W : Opens M}
    (h : τ.IsDevelopmentOf F W ι) : τ.causality.IsCauchySurfaceOn W (range ι) :=
  (h.isSpacelikeHypersurface.isTimelikeCauchyOn_iff h.isEmbedding hg h.range_subset h.globallyHyperbolicOn).1
    h.isTimelikeCauchyOn

/-- **The Cauchy surfaces of a common development are ETT's**, for the surface `S = ι(Sig)` of `M`, of the common
development `U`, and for its image in `M'`. So the hypotheses of the theorems on `IsCommonDevelopment` (Sbierski's Prop 3.7,
Lemmas 3.8, 3.9, Thm 3.6) are, for data on a spacelike hypersurface, the same in the two notions. -/
theorem TimeOrientation.IsCommonDevelopment.isCauchySurface_of_isSpacelikeHypersurface
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') 1 M'] [IsManifold 𝓘(ℝ, E') ∞ M'] [T2Space M'] [SecondCountableTopology M']
    {g' : Metric E' M'} {τ' : TimeOrientation g'} (hdim : finrank ℝ E = finrank ℝ E') (hg : g.IsCkMetric ∞)
    (hg' : g'.IsCkMetric ∞) {U : Opens M} {ψ : M → M'} (h : τ.IsCommonDevelopment τ' ∞ ∞ U ψ (range ι))
    (hs : g.IsSpacelikeHypersurface F ι) (hι : IsEmbedding ι) :
    τ.causality.IsCauchySurface (range ι) ∧ τ.causality.IsCauchySurfaceOn U (range ι) ∧
      τ'.causality.IsCauchySurface (ψ '' range ι) := by
  have hm : (⊤ : ℕ∞) ≠ 0 := by simp
  have h1 := (hs.isTimelikeCauchyOn_iff hι hg (W := ⊤) (subset_univ _)
    (Causal.Causality.globallyHyperbolicOn_top.2 h.globallyHyperbolic)).1 h.cauchy
  have hU := (h.causallyConvexIn (m := ⊤) hdim hm (n := ∞) (k := ∞) (by rfl) (by rfl) hg hg' le_rfl).1
  have h2 : τ.causality.IsCauchySurfaceOn U (range ι) :=
    Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn (B := ⊤) h1 hU h.subset
  -- the image of `S` is a Cauchy surface of the open set `ψ(U)`, so it is acausal there
  have hE := h.isMorOn.isEMorphismOn hdim (by simp)
  have h3 : τ'.causality.IsCauchySurfaceOn (hE.imageOpens U le_rfl) (ψ '' range ι) :=
    (hE.isCauchySurfaceOn_image_iff h.injOn le_rfl (hE.coe_imageOpens U le_rfl) h.subset).1 h2
  refine ⟨h1, h2, h.cauchy'.isCauchySurface_of_isLocallyAcausal hm (n := ∞) (k := ∞) (by rfl) (by rfl) hg'
    h.globallyHyperbolic' fun q hq ↦ ⟨hE.imageOpens U le_rfl, image_mono h.subset hq, ?_⟩⟩
  rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
  exact h3.isAcausalOn_of_t1_secondCountable (.mono τ'.causality_causallyArcConnected le_top) x hx y hy hxy

/-- **The form for a metric on an open `W ⊆ M`, read in `M`**, as for `g(u, du)` in ERS (arXiv:1802.03020): their GHDs
(`ghd_02_19.tex:814`) are globally hyperbolic open sets of `ℝ^{d+1}` with a spacelike Cauchy hypersurface. -/
theorem TimeOrientation.isTimelikeCauchyOn_iff_ambient {W : Opens M} {k : Metric E W} {σ : TimeOrientation k}
    (hk : k.IsCkMetric ∞) {κ : Sig → W} (h : k.IsSpacelikeHypersurface F κ) (hκ : IsEmbedding κ)
    (hG : σ.causality.GloballyHyperbolic) :
    σ.IsTimelikeCauchyOn ∞ ⊤ (range κ) ↔ σ.ambientCausality.IsCauchySurfaceOn W (Subtype.val '' range κ) := by
  rw [σ.ambientCausality_isCauchySurfaceOn_iff, preimage_image_eq _ Subtype.val_injective]
  exact h.isTimelikeCauchyOn_iff hκ hk (subset_univ _) (Causal.Causality.globallyHyperbolicOn_top.2 hG)

end Smooth

/-! ### Instances -/

/-- **An instance with `W ≠ ⊤`**: the slice `{t = 0}` of the half-space `{t < a}`, `a > 0`, of Minkowski space. That every
inextendible timelike curve meets it once is `isTimelikeCauchyOn_halfSpace`; so every inextensible causal curve does. -/
theorem halfSpace_slice_isCauchySurfaceOn {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {a : ℝ} (ha : 0 < a) : (minkowskiTime F).causality.IsCauchySurfaceOn (halfSpace F a) {z | z.1 = 0} := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hS := isTimelikeCauchyOn_halfSpace (F := F) hn ha
  have hr : range (graphMap (0 : F)) ⊆ halfSpace F a := by
    rw [range_graphMap_zero]; intro z hz; change z.1 < a; rw [show z.1 = 0 from hz]; exact ha
  have hG := minkowskiTime_globallyHyperbolic (F := F)
  have hT := TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn hn (minkowskiTime_isCauchySurface (F := F))
  have hGW : (minkowskiTime F).causality.GloballyHyperbolicOn (halfSpace F a) :=
    .of_causallyConvexIn (minkowskiTime F).causality_causallyArcConnected hG
      (hT.causallyConvexIn (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl) (minkowski_isCkMetric F ∞) hS hG.1)
  have hemb : IsEmbedding (graphMap (0 : F)) :=
    (Topology.IsEmbedding.of_leftInverse (f := Prod.snd) (fun x ↦ rfl) continuous_snd (graphMap (0 : F)).continuous)
  rw [← range_graphMap_zero] at hS ⊢
  exact ((minkowski_slice_isSpacelikeHypersurface (F := F)).isTimelikeCauchyOn_iff hemb (minkowski_isCkMetric F ∞) hr hGW).1 hS

/-- **The null step is not locally acausal**: this is the hypothesis it lacks. -/
theorem nullStep_not_isLocallyAcausal : ¬ (minkowskiTime ℝ).IsLocallyAcausal nullStep := fun h ↦
  nullStep_not_isCauchySurface ((nullStep_isTimelikeCauchyOn (W := ⊤) (by simp) (fun _ _ ↦ trivial) fun _ _ _ _ ↦
    trivial).isCauchySurface_of_isLocallyAcausal (m := ⊤) (by simp) (n := ∞) (k := ∞) (by rfl) (by rfl)
      (minkowski_isCkMetric ℝ ∞) minkowskiTime_globallyHyperbolic h)

end Lorentz
