import Lorentz.NoUGHDFlat.Bounded
import Lorentz.ConvexCausality
import Lorentz.CauchyNotions

/-!
# The product of a globally hyperbolic Lorentzian manifold with a Euclidean space

Programme target T-loc-quasilinear-no-ughd-flat (`programme/roadmap.toml`; layer 3, model `quasilinear`). **No label is marked.** A general lemma, used in
`Lorentz.NoUGHDFlat`; no statement of a paper.

`F` is a real inner product space of finite dimension. `TimeOrientation.IsProductWith τN τM π f`: the manifold `N` is, by `x ↦ (π x, f x)`, the product `M × F` with the metric
`g_N = π^* g_M + |df|²` and the time orientation of `M`. It is stated with the two projections, so `N` can have any charts.

* **`IsProductWith.globallyHyperbolic`: `N` is globally hyperbolic when `M` is.** `IsProductWith.isCauchySurface`: `π⁻¹(S) = S × F` is a Cauchy surface when `S` is one, for the
  continuous causal curves (ETT's notion); `IsProductWith.isTimelikeCauchyOn`: so it is for the timelike curves, piecewise of any class.
* `euclProdTime_facts`: the same for the metric `G + |dw|²` on `W × F`, `W` open in a normed space of finite dimension.

That the product of a globally hyperbolic Lorentzian manifold with a complete Riemannian one is globally hyperbolic is classical; here the factor is Euclidean. No completeness of `M` is
asked and none is used: a causal curve of `N` with projection in a compact set of `M` goes a bounded distance in `F` (`exists_cone_bound`: near a point of `M`,
`√(-g_M(v, v)) ≤ ℓ(v)` on the causal vectors, `ℓ` linear in a chart).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `g_M` | continuous; `M` of class C¹, Hausdorff, second countable, of finite dimension |
| `g_N` | C², `N` of class C³: the local closedness of `≤` is that of convex neighbourhoods |
| `M` connected | not used |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u u' v v' w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {F : Type w} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Causal vectors near a point -/

/-- **Near a point of `M`, `-g(v, v) ≤ ℓ(v)²` on the future causal vectors**, `ℓ` a linear form read in the chart. -/
theorem exists_cone_bound [FiniteDimensional ℝ E'] {g : Metric E' M} (τ : TimeOrientation g) (m : M) :
    ∃ U : Opens M, m ∈ U ∧ (U : Set M) ⊆ (chartAt E' m).source ∧ ∃ ℓ : E' →L[ℝ] ℝ, ∀ x ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E') x, τ.IsFutureCausal v →
      0 ≤ ℓ (Metric.dchart (chartAt E' m) x v) ∧ -(g.val x v v) ≤ ℓ (Metric.dchart (chartAt E' m) x v) ^ 2 := by
  set e := chartAt E' m with he
  have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M := IsManifold.chart_mem_maximalAtlas m
  have hm : m ∈ e.source := mem_chart_source E' m
  obtain ⟨S, -, -, hSv, K, hK, hKS⟩ := exists_lensForm (g.form m) (g.symm m) (T := τ.field m)
    (τ.timelike m) fun v hv hv0 ↦ (τ.timelike m).pos_of_orthogonal (x := m) hv hv0
  have hc : ContinuousAt (g.coordIn e) (e m) :=
    (g.isCkMetric_zero.contDiffAt_coordIn (k := 1) (by norm_num) hea (e.map_source hm)).continuousAt
  set C : ℝ := ‖g.coordIn e (e m)‖ + 1
  have hC : 0 < C := by positivity
  have h1 : ∀ᶠ x in 𝓝 m, ‖g.coordIn e (e x)‖ < C :=
    (e.continuousAt hm).eventually (hc.norm.eventually_lt continuousAt_const (by simp [C]))
  obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 (h1.and ((Metric.eventually_cone τ m hSv).and (e.open_source.mem_nhds hm)))
  refine ⟨⟨U, hUo⟩, hmU, fun x hx ↦ (hU x hx).2.2, √(5 * C * K) • -g.form m (τ.field m), fun x hx v hv ↦ ?_⟩
  obtain ⟨h2, h3, h4⟩ := hU x hx
  obtain ⟨h5, h6⟩ := h3 v hv
  set a := Metric.dchart e x v
  set l := -g.form m (τ.field m) a with hl
  have e1 : (√(5 * C * K) • -g.form m (τ.field m)) a = √(5 * C * K) * l := rfl
  rw [e1, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) h5.le, ?_⟩
  have h7 : g.val x v v = g.coordIn e (e x) a a := g.val_eq_coordIn hea h4 v v
  have h8 : -(g.coordIn e (e x) a a) ≤ C * ‖a‖ ^ 2 := by
    refine (neg_le_abs _).trans (((g.coordIn e (e x)).le_opNorm₂ a a).trans ?_)
    rw [mul_assoc, ← sq]
    gcongr
  have h9 := hKS a
  have h10 : g.form m (τ.field m) a ^ 2 = l ^ 2 := by rw [hl, neg_sq]
  rw [h10] at h9
  rw [h7]
  calc -(g.coordIn e (e x) a a) ≤ C * ‖a‖ ^ 2 := h8
    _ ≤ C * (K * (S a a + l ^ 2)) := by gcongr
    _ ≤ C * (K * (4 * l ^ 2 + l ^ 2)) := by gcongr
    _ = 5 * C * K * l ^ 2 := by ring

/-! ### The product -/

/-- The differential of a function with values in a vector space, as a linear map to that space. -/
def dval (f : N → F) (x : N) : E →L[ℝ] F := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x

/-- **`N` is the product of `M` with the Euclidean space `F`**, by `x ↦ (π x, f x)`: a homeomorphism on `M × F`, of class C¹, with `g_N = π^* g_M + |df|²`, and the time orientation of `M`:
the field of `N` has no component in `F`, and its projection is future-directed. -/
structure TimeOrientation.IsProductWith {gN : Metric E N} {gM : Metric E' M} (τN : TimeOrientation gN) (τM : TimeOrientation gM) (π : N → M) (f : N → F) :
    Prop where
  isHomeomorph : IsHomeomorph fun x ↦ (π x, f x)
  contMDiff_fst : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') 1 π
  contMDiff_snd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 f
  val_eq : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x), gN.val x v w =
    gM.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x w) +
      inner ℝ (dval (E := E) f x v) (dval (E := E) f x w)
  field_snd : ∀ x, dval (E := E) f x (τN.field x) = 0
  field_fst : ∀ x, gM.val (π x) (τM.field (π x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x (τN.field x)) < 0

namespace TimeOrientation.IsProductWith

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM} {π : N → M} {f : N → F} (h : τN.IsProductWith τM π f)
include h

theorem continuous_fst : Continuous π := h.contMDiff_fst.continuous

/-- A future causal vector of `N` has a future causal projection `a`, and its component `b` in `F` has `|b|² ≤ -g_M(a, a)`. -/
theorem cone {x : N} {v : TangentSpace 𝓘(ℝ, E) x} (hv : τN.IsFutureCausal v) :
    τM.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v) ∧
      ‖dval (E := E) f x v‖ ^ 2 ≤ -(gM.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v)) := by
  obtain ⟨⟨hv0, hvv⟩, hTv⟩ := hv
  have hTT := τN.timelike x
  unfold Metric.IsTimelike at hTT
  rw [h.val_eq, h.field_snd, inner_zero_left, add_zero] at hTv hTT
  have h1 := h.val_eq x v v
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : ‖dval (E := E) f x v‖ ^ 2 ≤
      -(gM.val (π x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v)) := by linarith
  have h3 : gM.IsCausalVector (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π x v) := by
    refine ⟨fun h0 ↦ ?_, by linarith [sq_nonneg ‖dval (E := E) f x v‖]⟩
    rw [h0] at hTv
    simp at hTv
  exact ⟨⟨h3, gM.val_neg_of_val_neg hTT (τM.timelike (π x)) (by rw [gM.symm]; exact h.field_fst x) h3 hTv⟩, h2⟩

/-- **Causal curves of the product go no farther in `F` than in `M`.** -/
theorem hasBoundedFibres [FiniteDimensional ℝ E'] :
    HasBoundedFibres τN.causality τM.causality ⟨π, h.continuous_fst⟩ f where
  isClosedEmbedding := h.isHomeomorph.isClosedEmbedding
  map_le U x y := by
    rintro (⟨rfl, hx⟩ | hxy)
    · exact τM.causality.le_refl hx
    · refine Or.inr (hxy.lift π fun a b ⟨γ, hγ⟩ ↦ ⟨π ∘ γ, ?_⟩)
      exact hγ.map h.contMDiff_fst (fun x v hv ↦ (h.cone hv).1) (fun z hz ↦ hz)
  bound m := by
    obtain ⟨U, hmU, hUs, ℓ, hℓ⟩ := exists_cone_bound τM m
    set e := chartAt E' m with he
    have hea : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E') 1 M := IsManifold.chart_mem_maximalAtlas m
    refine ⟨U, hmU, fun z ↦ ℓ (e z), ℓ.continuous.continuousAt.comp (e.continuousAt (hUs hmU)), fun x y hxy ↦ ?_⟩
    have hstep : ∀ {x y : N}, τN.CausalStep (Opens.comap ⟨π, h.continuous_fst⟩ U) x y → ‖f y - f x‖ ≤ ℓ (e (π y)) - ℓ (e (π x)) := by
      rintro x y ⟨γ, hγ⟩
      have hmem : ∀ t ∈ Icc (0 : ℝ) 1, π (γ t) ∈ U := hγ.mem
      have hπ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ ℓ (e (π (γ s))))
          (ℓ (Metric.dchart e (π (γ t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π (γ t) (velocity (E := E) γ t)))) (Icc 0 1) t := fun t ht ↦ by
        have h1 : HasMFDerivAt 𝓘(ℝ, E') 𝓘(ℝ, E') e (π (γ t)) (Metric.dchart (E := E') e (π (γ t))) :=
          ((Metric.mdifferentiable_of_mem_maximalAtlas hea).mdifferentiableAt (hUs (hmem t ht))).hasMFDerivAt
        have h2 := (h.contMDiff_fst.mdifferentiable one_ne_zero (γ t)).hasMFDerivAt
        have h3 := hasDerivWithinAt_comp_of_isArc (G := E') hγ ht (h1.comp (γ t) h2)
        exact ℓ.hasFDerivAt.comp_hasDerivWithinAt t h3
      have hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s ↦ f (γ s))
          (dval (E := E) f (γ t) (velocity (E := E) γ t)) (Icc 0 1) t := fun t ht ↦
        hasDerivWithinAt_comp_of_isArc (G := F) hγ ht (h.contMDiff_snd.mdifferentiable one_ne_zero (γ t)).hasMFDerivAt
      have hr : ∀ t ∈ Ico (0 : ℝ) 1, Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t := fun t ht ↦ Icc_mem_nhdsGE_of_mem ht
      have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := 1)
        (f := fun t ↦ f (γ t) - f (γ 0)) (f' := fun t ↦ (dval (E := E) f (γ t) (velocity (E := E) γ t)))
        (B := fun t ↦ ℓ (e (π (γ t))) - ℓ (e (π (γ 0))))
        (B' := fun t ↦ ℓ (Metric.dchart e (π (γ t)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') π (γ t) (velocity (E := E) γ t))))
        (fun t ht ↦ ((hf t ht).sub_const _).continuousWithinAt)
        (fun t ht ↦ ((hf t (Ico_subset_Icc_self ht)).sub_const _).mono_of_mem_nhdsWithin (hr t ht))
        (by simp) (fun t ht ↦ ((hπ t ht).sub_const _).continuousWithinAt)
        (fun t ht ↦ ((hπ t (Ico_subset_Icc_self ht)).sub_const _).mono_of_mem_nhdsWithin (hr t ht))
        (fun t ht ↦ by
          have ht' := Ico_subset_Icc_self ht
          obtain ⟨h1, h2⟩ := h.cone (hγ.velocity t ht')
          obtain ⟨h3, h4⟩ := hℓ _ (hmem t ht') _ h1
          exact (pow_le_pow_iff_left₀ (norm_nonneg _) h3 two_ne_zero).1 (h2.trans h4)) (right_mem_Icc.2 zero_le_one)
      simpa only [hγ.source, hγ.target] using key
    rcases hxy with ⟨rfl, -⟩ | hxy
    · simp
    · induction hxy with
      | single h1 => exact hstep h1
      | @tail b c _ h1 ih =>
        have h2 := hstep h1
        have ih : ‖f b - f x‖ ≤ ℓ (e (π b)) - ℓ (e (π x)) := ih
        change _ ≤ ℓ (e (π c)) - ℓ (e (π x))
        have h3 := norm_sub_le_norm_sub_add_norm_sub (f c) (f b) (f x)
        linarith

end TimeOrientation.IsProductWith

/-! ### Two facts on one manifold -/

/-- `≤` is locally closed, by the convex neighbourhoods. -/
theorem isLocallyClosedLE_causality [FiniteDimensional ℝ E] [T2Space N] [IsManifold 𝓘(ℝ, E) 3 N] {g : Metric E N} (hg : g.IsCkMetric 2) (τ : TimeOrientation g) :
    IsLocallyClosedLE τ.causality := fun x ↦ by
  obtain ⟨V, hx, -, -, -, ⟨w, hw⟩, -⟩ := Metric.exists_isConvexNormal_globallyHyperbolic (m := 1) one_ne_zero (n := 2) (k := 3) (by norm_num) (by norm_num) hg τ x univ_mem
  exact ⟨V, hx, fun a ha b hb hab ↦ hw.le_of_mem_closure (by norm_num) hg ha hb hab⟩

/-- In a causal spacetime no point is its own causal future, nor its own causal past. -/
theorem Jplus_Jminus_ne_singleton [IsManifold 𝓘(ℝ, E) 2 N] {g : Metric E N} {τ : TimeOrientation g} (hc : τ.causality.IsCausal) (x : N) :
    τ.causality.Jplus ⊤ {x} ≠ {x} ∧ τ.causality.Jminus ⊤ {x} ≠ {x} := by
  obtain ⟨⟨q, hq⟩, p, hp⟩ := τ.causality_nonemptyChronalCones x
  have h2 := Causal.Precausality.mem_Iplus_singleton.1 hq
  have h1 := Causal.Precausality.mem_Iminus_singleton.1 hp
  constructor
  · intro he
    have h3 : q ∈ τ.causality.Jplus ⊤ {x} := Causal.Precausality.mem_Jplus_singleton.2 (τ.causality.le_of_lt h2)
    rw [he, mem_singleton_iff] at h3
    exact τ.not_lt_self_of_isCausal hc x (h3 ▸ h2)
  · intro he
    have h3 : p ∈ τ.causality.Jminus ⊤ {x} := Causal.Precausality.mem_Jminus_singleton.2 (τ.causality.le_of_lt h1)
    rw [he, mem_singleton_iff] at h3
    exact τ.not_lt_self_of_isCausal hc x (h3 ▸ h1)

/-! ### Global hyperbolicity of the product -/

namespace TimeOrientation.IsProductWith

variable {gN : Metric E N} {gM : Metric E' M} {τN : TimeOrientation gN} {τM : TimeOrientation gM} {π : N → M} {f : N → F} (h : τN.IsProductWith τM π f)
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, E) 3 N] (hg : gN.IsCkMetric 2)
  (hG : τM.causality.GloballyHyperbolic)
include h hg hG

/-- **The product of a globally hyperbolic Lorentzian manifold with a Euclidean space is globally hyperbolic.** -/
theorem globallyHyperbolic : τN.causality.GloballyHyperbolic := by
  haveI := FiniteDimensional.proper ℝ F
  haveI : T2Space N := .of_injective_continuous h.isHomeomorph.injective h.isHomeomorph.continuous
  exact h.hasBoundedFibres.globallyHyperbolic τN.causality_causallyArcConnected τM.causality_tarentin hG (isLocallyClosedLE_causality hg τN)

/-- **`S × F` is a Cauchy surface of the product when `S` is one of `M`**, for the continuous causal curves (ETT's notion). -/
theorem isCauchySurface {S : Set M} (hS : τM.causality.IsCauchySurface S) : τN.causality.IsCauchySurface (π ⁻¹' S) := by
  haveI := FiniteDimensional.proper ℝ F
  haveI : T2Space N := .of_injective_continuous h.isHomeomorph.injective h.isHomeomorph.continuous
  haveI : IsManifold 𝓘(ℝ, E) 2 N := .of_le (n := 3) (by norm_num)
  have hc := (h.globallyHyperbolic hg hG).1
  exact h.hasBoundedFibres.isCauchySurface τN.causality_causallyArcConnected τM.causality_tarentin hG (isLocallyClosedLE_causality hg τN)
    τM.causality_causallyArcConnected (fun x ↦ (Jplus_Jminus_ne_singleton hc x).1) (fun x ↦ (Jplus_Jminus_ne_singleton hc x).2) τN.causality_tarentin hS

/-- **`S × F` is a Cauchy surface of the product for the timelike curves**, piecewise of class C^n, `n ≠ 0`, when `S` is a Cauchy surface of `M` for ETT's notion. -/
theorem isTimelikeCauchyOn {S : Set M} (hS : τM.causality.IsCauchySurface S) {n : ℕ∞ω} (hn : n ≠ 0) : τN.IsTimelikeCauchyOn n ⊤ (π ⁻¹' S) :=
  isTimelikeCauchyOn_of_isCauchySurfaceOn hn (h.isCauchySurface hg hG hS)

end TimeOrientation.IsProductWith

/-! ### `G + |dw|²` on `W × F` -/

section Open

variable {W : Opens E'} {G : E' → E' →L[ℝ] E' →L[ℝ] ℝ} (hL : ∀ x ∈ W, IsLorentzForm (G x))

/-- The form `b + |dw|²` on `E' × F`. -/
def euclProdForm (b : E' →L[ℝ] E' →L[ℝ] ℝ) : (E' × F) →L[ℝ] (E' × F) →L[ℝ] ℝ :=
  b.bilinearComp (ContinuousLinearMap.fst ℝ E' F) (ContinuousLinearMap.fst ℝ E' F) +
    (innerForm F).bilinearComp (ContinuousLinearMap.snd ℝ E' F) (ContinuousLinearMap.snd ℝ E' F)

@[simp] theorem euclProdForm_apply (b : E' →L[ℝ] E' →L[ℝ] ℝ) (v w : E' × F) : euclProdForm (F := F) b v w = b v.1 w.1 + inner ℝ v.2 w.2 := rfl

theorem euclProdForm_isLorentzForm {b : E' →L[ℝ] E' →L[ℝ] ℝ} (hb : IsLorentzForm b) : IsLorentzForm (euclProdForm (F := F) b) := by
  obtain ⟨t, h1, h2⟩ := hb.signature
  refine ⟨fun v w ↦ by rw [euclProdForm_apply, euclProdForm_apply, hb.symm, real_inner_comm], (t, 0), by simpa using h1, fun v hv hv0 ↦ ?_⟩
  have hv : b t v.1 = 0 := by simpa using hv
  rw [euclProdForm_apply]
  by_cases h0 : v.1 = 0
  · have h3 : v.2 ≠ 0 := fun h ↦ hv0 (Prod.ext h0 h)
    rw [h0, map_zero, zero_add]
    exact real_inner_self_pos.2 h3
  · exact add_pos_of_pos_of_nonneg (h2 _ hv h0) real_inner_self_nonneg

theorem contDiff_euclProdForm : ContDiff ℝ ∞ fun b : E' →L[ℝ] E' →L[ℝ] ℝ ↦ euclProdForm (F := F) b := by
  have h1 : ContDiff ℝ ∞ fun b : E' →L[ℝ] E' →L[ℝ] ℝ ↦ b ∘L ContinuousLinearMap.fst ℝ E' F := contDiff_id.clm_comp contDiff_const
  exact ((contDiff_const (c := (ContinuousLinearMap.compL ℝ (E' × F) E' ℝ).flip (ContinuousLinearMap.fst ℝ E' F))).clm_comp h1).add contDiff_const

variable (F) in
/-- `W × F`. -/
def euclProdOpens (W : Opens E') : Opens (E' × F) := ⟨{p | p.1 ∈ W}, W.isOpen.preimage continuous_fst⟩

variable (hc : ContinuousOn G W)

variable (F) in
/-- **The metric `G + |dw|²` on `W × F`.** -/
def euclProdMetric : Metric (E' × F) (euclProdOpens F W) :=
  Metric.ofFormOn (euclProdOpens F W) (fun p ↦ euclProdForm (F := F) (G p.1)) (fun p hp ↦ euclProdForm_isLorentzForm (hL p.1 hp))
    ((contDiff_euclProdForm (E' := E') (F := F)).continuous.comp_continuousOn (hc.comp continuous_fst.continuousOn fun _ hp ↦ hp))

variable {T : E' → E'} (hTc : ContinuousOn T W) (hT : ∀ x : W, (Metric.ofFormOn W G hL hc).form x (T x) (T x) < 0)

variable (F) in
/-- Its time orientation by `(T, 0)`. -/
def euclProdTime : TimeOrientation (euclProdMetric F hL hc) :=
  TimeOrientation.ofFieldOn (fun p ↦ (T p.1, 0)) ((hTc.comp continuous_fst.continuousOn fun _ hp ↦ hp).prodMk continuousOn_const) fun x ↦ by
    have h : G x.1.1 (T x.1.1) (T x.1.1) < 0 := hT ⟨x.1.1, x.2⟩
    change euclProdForm (F := F) (G x.1.1) (T x.1.1, 0) (T x.1.1, 0) < 0
    simpa using h

theorem euclProdTime_isProductWith : (euclProdTime F hL hc hTc hT).IsProductWith (TimeOrientation.ofFieldOn T hTc hT)
    (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) (fun p ↦ p.1.2) := by
  have h1 : ContMDiff 𝓘(ℝ, E' × F) 𝓘(ℝ, E') 1 (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) := fun p ↦ contMDiffAt_opens_val_comp_iff.1
    (contMDiffAt_subtype_iff.2 (contDiff_fst.contMDiff.contMDiffAt (x := p.1)))
  have h2 : ContMDiff 𝓘(ℝ, E' × F) 𝓘(ℝ, F) 1 (fun p : euclProdOpens F W ↦ p.1.2) := fun p ↦ contMDiffAt_subtype_iff.2 (contDiff_snd.contMDiff.contMDiffAt (x := p.1))
  have e1 : ∀ (p : euclProdOpens F W) (v : E' × F), (mfderiv 𝓘(ℝ, E' × F) 𝓘(ℝ, E') (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) p v : E') = v.1 := fun p v ↦ by
    refine (mfderiv_opens_val_comp (h1.mdifferentiable one_ne_zero p) v).symm.trans ?_
    refine (mfderiv_comp_opens_val (W := euclProdOpens F W) (f := Prod.fst) differentiableAt_fst.mdifferentiableAt v).trans ?_
    rw [mfderiv_eq_fderiv, fderiv_fst]; rfl
  have e2 : ∀ (p : euclProdOpens F W) (v : E' × F), dval (E := E' × F) (fun p : euclProdOpens F W ↦ p.1.2) p v = v.2 := fun p v ↦ by
    refine (mfderiv_comp_opens_val (W := euclProdOpens F W) (f := Prod.snd) differentiableAt_snd.mdifferentiableAt v).trans ?_
    rw [mfderiv_eq_fderiv, fderiv_snd]; rfl
  refine ⟨?_, h1, h2, fun p v w ↦ ?_, fun p ↦ e2 p _, fun p ↦ ?_⟩
  · let e : euclProdOpens F W ≃ₜ W × F :=
      { toFun := fun p ↦ (⟨p.1.1, p.2⟩, p.1.2)
        invFun := fun q ↦ ⟨(q.1.1, q.2), q.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.isHomeomorph
  · rw [e2, e2]
    change euclProdForm (F := F) (G p.1.1) v w = G p.1.1 (mfderiv 𝓘(ℝ, E' × F) 𝓘(ℝ, E') (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) p v : E')
      (mfderiv 𝓘(ℝ, E' × F) 𝓘(ℝ, E') (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) p w : E') + _
    rw [e1, e1]; rfl
  · change G p.1.1 (T p.1.1) (mfderiv 𝓘(ℝ, E' × F) 𝓘(ℝ, E') (fun p : euclProdOpens F W ↦ (⟨p.1.1, p.2⟩ : W)) p ((T p.1.1, 0) : E' × F) : E') < 0
    rw [e1]
    exact hT ⟨p.1.1, p.2⟩

/-- **`(W × F, G + |dw|²)` is globally hyperbolic with Cauchy surface `S × F`** when `(W, G)` is globally hyperbolic with Cauchy surface `S`; `G` is of class C², `E'` and `F` have
finite dimension. The Cauchy surface is one for the continuous causal curves, and for the timelike curves piecewise of any class. -/
theorem euclProdTime_facts [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F] (hG2 : ContDiffOn ℝ 2 G W)
    (hG : (TimeOrientation.ofFieldOn (g := Metric.ofFormOn W G hL hc) T hTc hT).causality.GloballyHyperbolic) {S : Set E'}
    (hS : (TimeOrientation.ofFieldOn (g := Metric.ofFormOn W G hL hc) T hTc hT).causality.IsCauchySurface (Subtype.val ⁻¹' S)) :
    (euclProdTime F hL hc hTc hT).causality.GloballyHyperbolic ∧
      (euclProdTime F hL hc hTc hT).causality.IsCauchySurface (Subtype.val ⁻¹' {p : E' × F | p.1 ∈ S}) ∧
        ∀ n : ℕ∞ω, n ≠ 0 → (euclProdTime F hL hc hTc hT).IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' {p : E' × F | p.1 ∈ S}) := by
  haveI := FiniteDimensional.proper ℝ E'
  have h := euclProdTime_isProductWith (F := F) hL hc hTc hT
  have hg : (euclProdMetric F hL hc).IsCkMetric 2 := (Metric.ofFormOn_isCkMetric_iff _ _ _ 2).2
    (((contDiff_euclProdForm (E' := E') (F := F)).of_le (by norm_cast)).comp_contDiffOn (hG2.comp contDiff_fst.contDiffOn fun _ hp ↦ hp))
  exact ⟨h.globallyHyperbolic hg hG, h.isCauchySurface hg hG hS, fun n hn ↦ h.isTimelikeCauchyOn hg hG hS hn⟩

end Open

end Lorentz
