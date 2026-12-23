import Lorentz.QuasilinearEquation.Theorems
import Lorentz.StructureGlue.Descent
import Causal.Flat.Achronal

/-!
# The overlap of two developments, `S` achronal: ERS Lemma 4.72 and Remark 4.74

Programme target T-loc-quasilinear-achronal-overlap (`programme/roadmap.toml`; layer 3, model `quasilinear`).
Source: Eperon–Reall–Sbierski 1802.03020, `papers/ers-predictability/legacy/orig/ghd_02_19.tex`, `:974–984`, `:993–995`.

**`erslem:two_ghds_subluminal_quasilinear`** (Lemma 4.72, `:976–978`, proof `:980–984`):
`Lorentz.Quasilinear.WaveData.ers_lemma_4_72_printed`. Remark 4.74 is in `SubluminalUniqueness`.

> we say that a GHD of a subluminal quasilinear wave equation is a \emph{$m$-GHD} iff it is also globally hyperbolic with respect to
> the Minkowski metric with Cauchy hypersurface $S$. (`:974`)

> Let $u_1 : U_1 \to \R$ and $u_2 : U_2 \to \R$ be two GHDs of a subluminal quasilinear wave equation \eqref{QuasilinearEq}
> arising from the same initial data given on a connected hypersurface $S$ that is achronal with respect to the Minkowski metric
> $m$. Assume, moreover, that $u_1 : U_1 \to \R$ is a $m$-GHD. Then $U_1 \cap U_2$ is connected. (Lemma 4.72, `:977`)

> Let us remark that better bounds on the light cones of $g^{\mu \nu}(u, du)$ translate into an improvement of the uniqueness
> results. (Remark 4.74, `ersrem:us_remark_better_bounds`, `:994`)

1. `TimeOrientation.IsTimelikeCauchyOn.mapsTo_of_isAchronal`: the step of the proof, for any continuous metric.
2. `TimeOrientation.exists_contDiffOn_isFutureTimelike`: a time orientation of a continuous metric on an open set of a space of finite
   dimension is given by a smooth field. `isPiecewiseTimelike_flow`: its integral curves are timelike curves.
3. `isPreconnected_inter_of_isAchronal`: Lemma 4.72 for two continuous metrics, one with wider cones.
4. `TimeOrientation.IsTimelikeCauchyOn.of_cones`, `isAchronal_of_cones`: a Cauchy surface for the timelike curves of `g`, or an achronal set, is
   one for any metric with narrower cones.
5. `Quasilinear.ers_lemma_4_72_of_isAchronal`; `Quasilinear.WaveData.ers_lemma_4_72_printed`, **Lemma 4.72 as printed**.
6. `Quasilinear.ers_remark_4_74_isConnected_inter`, `WaveData.ers_remark_4_74`: the lemma with a better bound `m'` in place of
   Minkowski's metric. `ers_remark_4_74_of_minkowski`: what holds of `S` and `U₁` for Minkowski's metric holds for `m'`.

The proof is the paper's with one change. Let `x ∈ U₁ ∩ U₂`, and let `γ` be an integral curve through `x` of a smooth timelike field of `g(u₂, du₂)`; it
meets `S` at `s`, in the past of `x` for `m`, say. If `γ` from `s` to `x` left `U₁`, its last part in `U₁`, continued in `U₁` to the future
of `x`, would be an inextendible timelike curve of `(U₁, m)`. It would meet `S`, at a point in the chronological future of `s`.
So it is not needed to compare the futures of `S` in `U₁` and in `U₂`, and nothing is used of `u₁`.

## Hypothesis checklist

| paper | here |
|---|---|
| `g`, `F` smooth, `g` Lorentz metric valued, `F(0, 0) = 0` | ⚠ weakened: not asked; `g(u₂, du₂)` is continuous and Lorentzian on `U₂` (`IsHyperbolicOn`, part of `IsGHD`) |
| subluminal (`:102`, `:973`) | ✓ `IsSubluminal g`; ⚠ weakened to `IsSubluminalOn g u₂ U₂` in 5, first form |
| `u₁`, `u₂` GHDs of the same initial data (`:814`) | ✓ `D.IsGHD`, for one `D : WaveData g K Sig`; ⚠ weakened in 3, 5, first form, and 6: no equation, no data, no global hyperbolicity |
| `u₁` an m-GHD (`:974`) | ✓ `D.IsMGHD`; used: `S ⊆ U₁`, and every inextendible timelike curve of `(U₁, m)` meets `S` |
| « Cauchy hypersurface » | ✓ met in exactly one point by every inextendible timelike curve, piecewise smooth (`IsTimelikeCauchyOn`), for `m` in `U₁` and for `g(u₂, du₂)` in `U₂`; no comparison with ETT's notion is used |
| `S` a connected hypersurface | ✓ `[ConnectedSpace Sig]`, `S` the image of an embedding; ⚠ weakened to a connected set in 5, first form, and 6 |
| `S` achronal for `m` | ✓ `Causal.Causality.IsAchronal`: no two points of `S` are joined by a timelike curve of `ℝ^{d+1}` |
| `ℝ^{d+1}` | ✓ `ℝ × F`, `F` a real inner product space of finite dimension; for `m'`, any normed space of finite dimension |
| `U₁ ∩ U₂` connected | ✓ `IsConnected`, nonempty included |
| Remark 4.74: a better bound on the light cones | ✓ a metric `m'` on an open `W ⊇ U₁ ∪ U₂` whose causal cones contain those of `g(u₂, du₂)`, at the points of `U₂`; ⚠ weakened: `m'` continuous, neither C² nor causal |

## SCOPE (disclosed)

* The paper does not define « Cauchy hypersurface ». The reading is O'Neill's, by timelike curves, as in `ers_lemma_4_70_printed`.
  Read by all causal curves, ETT's notion, the hypothesis is stronger (`TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn`) and the theorem
  applies. So the mark depends on neither OQ-114 nor OQ-184, and OQ-41 (c), `S` acausal, does not arise.
* Timelike curves are piecewise smooth, corners allowed. The curve that gives the contradiction in `U₁` has a corner at `x`. For `g(u₂, du₂)` only curves
  without corners are used (`MeetsTimelikeCurvesOn`).
* No time orientation is prescribed, of `g(u₂, du₂)` or of `m'`.
* Remark 4.74 states no theorem. What is here is Lemma 4.72 with a better bound; the uniqueness results that follow need Theorem 4.64, as
  Corollary 4.73 does, and are in `SubluminalUniqueness`. Both follow from Theorem 4.64 for the two developments, `U₁ ∩ U₂` being connected.
* Instances: `Lorentz.AchronalOverlap.Examples`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w

/-! ## 1. A timelike curve that starts on an achronal Cauchy surface stays in its domain -/

namespace TimeOrientation

section Core

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {g : Metric E M} {τ : TimeOrientation g} {n : ℕ∞ω} {U : Opens M} {S : Set M}

/-- **The step of the proof of ERS Lemma 4.72**: `S` is achronal and met by the inextendible timelike curves of `U`.
A timelike curve `c` from a point of `S` to a point of `U`, over `[a, 0]`, stays in `U`, provided that some timelike curve `e` of
`U` without future end point in `U` starts at `c(0)`. -/
theorem IsTimelikeCauchyOn.mapsTo_of_isAchronal [T2Space M] (hn : n ≠ 0) (hC : τ.IsTimelikeCauchyOn n U S)
    (hA : τ.causality.IsAchronal S) {a : ℝ} {c : ℝ → M} (hc : τ.IsPiecewiseTimelike n (Icc a 0) c)
    (ha : c a ∈ S) (h0 : c 0 ∈ U) {I : Set ℝ} {e : ℝ → M} (he : τ.IsPiecewiseTimelike n I e)
    (hI : IsLeast I 0) (he0 : e 0 = c 0) (heU : MapsTo e I U) (hend : ∀ y ∈ U, ¬ IsFutureEnd I e y) :
    MapsTo c (Icc a 0) U := by
  intro t₂ ht₂
  by_contra hout
  have h20 : t₂ < 0 := lt_of_le_of_ne ht₂.2 fun h ↦ hout (h ▸ h0)
  have ha0 : a < 0 := ht₂.1.trans_lt h20
  have hc2 := hc.mono (Icc_subset_Icc_left ht₂.1) ordConnected_Icc
  have h0I : (0 : ℝ) ∈ Icc t₂ 0 := ⟨h20.le, le_rfl⟩
  set J := ordConnectedComponent (Icc t₂ 0 ∩ c ⁻¹' (U : Set M)) 0 with hJ
  have hJs : J ⊆ Icc t₂ 0 ∩ c ⁻¹' (U : Set M) := ordConnectedComponent_subset
  have h0J : (0 : ℝ) ∈ J := self_mem_ordConnectedComponent.2 ⟨h0I, h0⟩
  have hcJ : τ.IsPiecewiseTimelike n J c := hc2.mono (fun t ht ↦ (hJs ht).1) inferInstance
  have hJg : IsGreatest J 0 := ⟨h0J, fun t ht ↦ (hJs ht).1.2⟩
  have hpast : ∀ y ∈ U, ¬ IsPastEnd J c y := by
    intro y hy h
    have h1 : IsPastEnd (Icc t₂ 0) c y :=
      h.of_ordConnectedComponent ordConnected_Icc (hc2.continuousOn hn) U.isOpen h0I h0 hy
    refine hout ?_
    have h2 : c t₂ = y := by
      by_contra hne
      obtain ⟨t, ht, h3⟩ := h1 {c t₂}ᶜ (isOpen_compl_singleton.mem_nhds fun h ↦ hne h.symm)
      exact h3 t₂ ⟨le_rfl, h20.le⟩ ht.1 rfl
    exact h2 ▸ hy
  obtain ⟨d, hd, hdc, hde, hL⟩ := hcJ.exists_glue hn he hJg hI he0.symm
  simp only [sub_self, add_zero, preimage_id'] at hd hde hL
  have hinx : τ.IsInextendibleTimelike n U (J ∪ I) d :=
    { toIsPiecewiseTimelike := hd
      nonempty := ⟨0, .inl h0J⟩
      mapsTo := by
        rintro t (ht | ht)
        · rw [hdc ht]; exact (hJs ht).2
        · rw [hde ht]; exact heU ht
      not_isFutureEnd := fun y hy h ↦ hend y hy (h.of_tail subset_union_right hI.1 (fun s hs h0s ↦ by
        rcases hs with hs | hs
        · exact le_antisymm (hJg.2 hs) h0s ▸ hI.1
        · exact hs) hde.symm)
      not_isPastEnd := fun y hy h ↦ hpast y hy (h.of_tail subset_union_left h0J (fun s hs h0s ↦ by
        rcases hs with hs | hs
        · exact hs
        · exact le_antisymm h0s (hI.2 hs) ▸ h0J) hdc.symm) }
  obtain ⟨_, ⟨⟨r, hr, rfl⟩, hrS⟩, -⟩ := hC _ _ hinx
  have hfull : ∀ r ∈ J, τ.causality.lt ⊤ (c a) (c r) := fun r hr ↦
    hc.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) ⟨le_rfl, ha0.le⟩ ⟨ht₂.1.trans (hJs hr).1.1, hJg.2 hr⟩
      (ht₂.1.trans_lt (lt_of_le_of_ne (hJs hr).1.1 fun h ↦ hout (h ▸ (hJs hr).2)))
  refine hA _ ha _ hrS ?_
  rcases hr with hr | hr
  · rw [hdc hr]; exact hfull r hr
  · rw [hde hr]
    rcases (hI.2 hr).eq_or_lt with h | h
    · subst h; change τ.causality.lt ⊤ (c a) (e 0); rw [he0]; exact hfull 0 h0J
    · exact τ.causality.lt_trans (he0 ▸ hfull 0 h0J) (he.lt_of_lt hn (W := ⊤) (fun _ _ ↦ trivial) hI.1 hr h)

end Core

/-! ## 2. Smooth timelike fields, and the timelike curves they give -/

section Field

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {W U : Opens E} {k : Metric E W}

/-- **A time orientation of a continuous metric is given by a smooth field**, `E` of finite dimension. -/
theorem exists_contDiffOn_isFutureTimelike [FiniteDimensional ℝ E] (τ : TimeOrientation k) :
    ∃ T : E → E, ContDiffOn ℝ ∞ T W ∧ ∀ x : W, τ.IsFutureTimelike (x := x) (T x : E) := by
  haveI := FiniteDimensional.proper ℝ E
  haveI : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  obtain ⟨T, hT⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (I := 𝓘(ℝ, E)) (n := ⊤)
    (t := fun x : W ↦ {v : E | τ.IsFutureTimelike (x := x) v}) (fun x ↦ τ.convex_isFutureTimelike x) fun x ↦ by
      refine ⟨(τ.field x : E), ?_⟩
      have h1 : Continuous fun y : W ↦ k.form y (τ.field x : E) (τ.field x : E) :=
        (k.continuous_form.clm_apply continuous_const).clm_apply continuous_const
      have h2 : Continuous fun y : W ↦ k.form y (τ.field y : E) (τ.field x : E) :=
        (k.continuous_form.clm_apply τ.continuous_field_opens_model).clm_apply continuous_const
      exact ((h1.continuousAt (x := x)).eventually_lt continuousAt_const (τ.timelike x)).and
        ((h2.continuousAt (x := x)).eventually_lt continuousAt_const (τ.timelike x))
  classical
  refine ⟨fun x ↦ if hx : x ∈ W then T ⟨x, hx⟩ else 0, fun x hx ↦ ContDiffAt.contDiffWithinAt ?_, fun x ↦ ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : W ↦ if hx : x.1 ∈ W then T ⟨x, hx⟩ else 0) ⟨x, hx⟩ :=
      (T.contMDiff ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
    exact contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_subtype_iff (U := W) (f := fun x : E ↦ if hx : x ∈ W then T ⟨x, hx⟩ else 0)).1 h1)
  · have := hT x
    simpa using this

/-- **The integral curves of a field `T` on `U ⊆ W`, future timelike for a metric on `W`, are timelike curves of `W`.** -/
theorem isPiecewiseTimelike_flow [CompleteSpace E] {τ : TimeOrientation k} {n : ℕ∞} (hn : n ≠ 0) {T : E → E}
    (hT : ContDiffOn ℝ n T U) {x : E} {J : Set ℝ} (hJ : J.OrdConnected)
    (hJd : ∀ s ∈ J, (s, x) ∈ ODE.flowDomain T U) {γ : ℝ → W} (hγ : ∀ s ∈ J, (γ s).1 = ODE.flow T U (s, x))
    (hF : ∀ s ∈ J, τ.IsFutureTimelike (x := γ s) (T (γ s) : E)) : τ.IsPiecewiseTimelike n J γ := by
  have hT1 : ContDiffOn ℝ 1 T U := hT.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have hsm : ContDiffOn ℝ n (fun s ↦ ODE.flow T U (s, x)) J :=
    (ODE.contDiffOn_flow hn U.isOpen hT).comp (by fun_prop : ContDiffOn ℝ n (fun s : ℝ ↦ (s, x)) J) hJd
  have hseg : ∀ a ∈ J, ∀ b ∈ J, a < b → τ.IsTimelikeSegment n γ a b := fun a ha b hb hab ↦ by
    have hsub := hJ.out ha hb
    exact isTimelikeSegment_of_hasDerivWithinAt (by exact_mod_cast hn) (w := fun s ↦ T (γ s)) hab
      (fun t h ↦ hγ t (hsub h)) (hsm.mono hsub)
      (fun t h ↦ by
        have := (ODE.hasDerivAt_flow U.isOpen hT1 (hJd t (hsub h))).hasDerivWithinAt (s := Icc a b)
        rwa [← hγ t (hsub h)] at this) fun t h ↦ hF t (hsub h)
  exact ⟨hJ, fun t ht r hr hrt ↦ ⟨r, ⟨le_rfl, hrt⟩, hseg r hr t ht hrt⟩,
    fun t ht r hr hrt ↦ ⟨r, ⟨hrt, le_rfl⟩, hseg t ht r hr hrt⟩⟩

end Field

end TimeOrientation

/-! ## 3. The overlap of two domains, for two metrics -/

section Overlap

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {W U₁ U₂ : Opens E}
  {m : Metric E W} {τ : TimeOrientation m} {S : Set E} {n : ℕ∞}

/-- The integral curve of `T`, `T` timelike for `m`, from `s ∈ S` at a time `t₁ ≤ 0` to `x ∈ U₁` at the time `0`, stays in `U₁`. -/
theorem flow_mem_of_isAchronal (hn : n ≠ 0) (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W)
    (hC : τ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁) (Subtype.val ⁻¹' S))
    (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' S)) {T : E → E} (hT : ContDiffOn ℝ n T U₂)
    (ht : ∀ y : W, y.1 ∈ U₂ → m.form y (T y) (T y) < 0) {x : E} (hx : x ∈ U₁) {t₁ : ℝ} (ht₁ : t₁ ≤ 0)
    (hd : (t₁, x) ∈ ODE.flowDomain T U₂) (hS : ODE.flow T U₂ (t₁, x) ∈ S) :
    ∀ s ∈ Icc t₁ 0, ODE.flow T U₂ (s, x) ∈ U₁ := by
  classical
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have hT1 : ContDiffOn ℝ 1 T U₂ := hT.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have hx₂ : x ∈ U₂ := ODE.mem_of_mem_flowDomain hd
  have hJd : ∀ s ∈ Icc t₁ 0, (s, x) ∈ ODE.flowDomain T U₂ := fun s hs ↦
    (ODE.ordConnected_flowDomain x).out hd (ODE.zero_mem_flowDomain.2 hx₂) hs
  have hU : ∀ s ∈ Icc t₁ 0, ODE.flow T U₂ (s, x) ∈ U₂ := fun s hs ↦ ODE.flow_mem U₂.isOpen hT1 (hJd s hs)
  set γ : ℝ → W := fun s ↦ if hs : s ∈ Icc t₁ 0 then ⟨_, h₂ (hU s hs)⟩ else ⟨x, h₁ hx⟩ with hγdef
  have hγ : ∀ s ∈ Icc t₁ 0, (γ s).1 = ODE.flow T U₂ (s, x) := fun s hs ↦ by simp only [hγdef, dif_pos hs]
  have hγc : ContinuousOn γ (Icc t₁ 0) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ hγ
    exact (ODE.isIntegralCurveOn_flow U₂.isOpen hT1 x).continuousOn.mono hJd
  -- the claim for a time orientation of `m` for which `T` is future-directed along the curve
  have key : ∀ τ : TimeOrientation m,
      τ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁) (Subtype.val ⁻¹' S) →
      τ.causality.IsAchronal (Subtype.val ⁻¹' S) →
      (∀ s ∈ Icc t₁ 0, τ.IsFutureTimelike (x := γ s) (T (γ s) : E)) →
      ∀ s ∈ Icc t₁ 0, ODE.flow T U₂ (s, x) ∈ U₁ := by
    intro τ hC hA hF
    have h0m : (0 : ℝ) ∈ Icc t₁ 0 := ⟨ht₁, le_rfl⟩
    have e0 : (γ 0).1 = x := (hγ 0 h0m).trans (ODE.flow_zero x)
    -- a timelike curve of `U₁` to the future of `x`
    obtain ⟨T', hT', hT'F⟩ := τ.exists_contDiffOn_isFutureTimelike
    have hT'U : ContDiffOn ℝ n T' U₁ := (hT'.mono h₁).of_le (by exact_mod_cast le_top)
    have hT'1 : ContDiffOn ℝ 1 T' U₁ := hT'U.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
    set I : Set ℝ := {s | (s, x) ∈ ODE.flowDomain T' U₁} ∩ Ici 0 with hI
    have hIU : ∀ s ∈ I, ODE.flow T' U₁ (s, x) ∈ U₁ := fun s hs ↦ ODE.flow_mem U₁.isOpen hT'1 hs.1
    set e : ℝ → W := fun s ↦ if hs : s ∈ I then ⟨_, h₁ (hIU s hs)⟩ else ⟨x, h₁ hx⟩ with hedef
    have he : ∀ s ∈ I, (e s).1 = ODE.flow T' U₁ (s, x) := fun s hs ↦ by simp only [hedef, dif_pos hs]
    have h0I : (0 : ℝ) ∈ I := ⟨ODE.zero_mem_flowDomain.2 hx, self_mem_Ici⟩
    have hmaps := hC.mapsTo_of_isAchronal hn' hA
      (TimeOrientation.isPiecewiseTimelike_flow hn hT ordConnected_Icc hJd hγ hF)
      (by change (γ t₁).1 ∈ S; rw [hγ t₁ ⟨le_rfl, ht₁⟩]; exact hS) (by change (γ 0).1 ∈ U₁; rw [e0]; exact hx)
      (TimeOrientation.isPiecewiseTimelike_flow (τ := τ) hn hT'U
        ((ODE.ordConnected_flowDomain x).inter ordConnected_Ici) (fun s hs ↦ hs.1) he fun s _ ↦ hT'F (e s))
      ⟨h0I, fun s hs ↦ hs.2⟩ (Subtype.ext ((he 0 h0I).trans ((ODE.flow_zero x).trans e0.symm)))
      (fun s hs ↦ by change (e s).1 ∈ U₁; rw [he s hs]; exact hIU s hs) fun y hy hend ↦ by
        have hy0 : T' y ≠ 0 := fun h ↦ by
          have h1 : m.form y (T' y) (T' y) < 0 := (hT'F y).1
          rw [h] at h1; simp at h1
        refine not_isFutureEnd_flow (x := x) U₁.isOpen hT'1 hy hy0 fun O hO ↦ ?_
        obtain ⟨t, ht, h1⟩ := hend _ (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
        exact ⟨t, ht.1, fun s hs hts ↦ by
          have h2 : s ∈ I := ⟨hs, ht.2.trans hts⟩
          have h3 : (e s).1 ∈ O := h1 s h2 hts
          rwa [he s h2] at h3⟩
    intro s hs
    rw [← hγ s hs]
    exact hmaps hs
  -- `T` is future-directed all along the curve, or past-directed all along it
  have hγU : ∀ s ∈ Icc t₁ 0, (γ s).1 ∈ U₂ := fun s hs ↦ by rw [hγ s hs]; exact hU s hs
  let G : ℝ → ℝ := fun s ↦ m.form (γ s) (τ.field (γ s) : E) (T (γ s))
  have hGc : ContinuousOn G (Icc t₁ 0) :=
    ((m.continuous_form.comp_continuousOn hγc).clm_apply (τ.continuous_field_opens_model.comp_continuousOn hγc)).clm_apply
      (hT1.continuousOn.comp (continuous_subtype_val.comp_continuousOn hγc) hγU)
  have hG0 : ∀ s ∈ Icc t₁ 0, G s ≠ 0 := fun s hs ↦
    τ.val_field_ne_zero (Metric.IsTimelike.isCausalVector (ht _ (hγU s hs)))
  by_cases hsgn : ∀ s ∈ Icc t₁ 0, G s < 0
  · exact key τ hC hA fun s hs ↦ ⟨ht _ (hγU s hs), hsgn s hs⟩
  · push Not at hsgn
    obtain ⟨b, hb, hb0⟩ := hsgn
    refine key τ.reverse (hC.reverse hn') (by rw [τ.reverse_causality]; exact Causal.Causality.dual_isAchronal.2 hA)
      fun s hs ↦ ⟨ht _ (hγU s hs), ?_⟩
    have hpos : 0 < G s := by
      by_contra h
      obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value hs hb hGc ⟨not_lt.1 h, hb0⟩
      exact hG0 c hc hc0
    have h2 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (v w : E), B (-v) w = -B v w := fun B v w ↦ by simp
    exact (h2 (m.form (γ s)) (τ.field (γ s)) (T (γ s))).trans_lt (neg_lt_zero.2 hpos)

/-- **ERS Lemma 4.72 and Remark 4.74 for two metrics**, `m` on `W ⊇ U₁ ∪ U₂`, `k` on `U₂`, only continuous, with any time
orientations, the vectors timelike for `k` being timelike for `m`. `S`, contained in `U₁` and in `U₂`, is preconnected and achronal for `m`;
the inextendible timelike curves of `U₁` for `m` and of `U₂` for `k` meet it. Then `U₁ ∩ U₂` is preconnected. -/
theorem isPreconnected_inter_of_isAchronal (hn : n ≠ 0) {k : Metric E U₂} {σ : TimeOrientation k} (h₁ : U₁ ≤ W)
    (h₂ : U₂ ≤ W) (hcone : ∀ (x : U₂) (v : E), k.form x v v < 0 → m.form ⟨x, h₂ x.2⟩ v v < 0)
    (hS : IsPreconnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂) (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' S))
    (hC₁ : τ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁) (Subtype.val ⁻¹' S))
    (hC₂ : σ.MeetsTimelikeCurvesOn n S) : IsPreconnected ((U₁ : Set E) ∩ U₂) := by
  haveI := FiniteDimensional.complete ℝ E
  obtain ⟨T, hT, hTF⟩ := σ.exists_contDiffOn_isFutureTimelike
  have hTn : ContDiffOn ℝ n T U₂ := hT.of_le (by exact_mod_cast le_top)
  have hT1 : ContDiffOn ℝ 1 T U₂ := hTn.of_le (by exact_mod_cast Order.one_le_iff_ne_zero.2 hn)
  have ht : ∀ y : W, y.1 ∈ U₂ → m.form y (T y) (T y) < 0 := fun y hy ↦ hcone ⟨y, hy⟩ _ (hTF ⟨y, hy⟩).1
  refine Causal.Causality.isPreconnected_of_segments hS (fun s hs ↦ ⟨hS₁ hs, hS₂ hs⟩) fun x hx ↦ ?_
  obtain ⟨t₁, hd, h1⟩ := TimeOrientation.exists_flow_mem hn hTn (fun y ↦ (hTF y).1) hC₂ hx.2
  have hdom := (ODE.ordConnected_flowDomain (f := T) (U := (U₂ : Set E)) x).uIcc_subset
    (ODE.zero_mem_flowDomain.2 hx.2) hd
  refine ⟨fun s ↦ ODE.flow T U₂ (s, x), 0, t₁, (ODE.isIntegralCurveOn_flow U₂.isOpen hT1 x).continuousOn.mono hdom,
    ODE.flow_zero x, h1, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  refine ⟨?_, ODE.flow_mem U₂.isOpen hT1 (hdom hs)⟩
  rcases le_total t₁ 0 with h | h
  · rw [uIcc_of_ge h] at hs
    exact flow_mem_of_isAchronal hn h₁ h₂ hC₁ hA hTn ht hx.1 h hd h1 s hs
  · rw [uIcc_of_le h] at hs
    have := flow_mem_of_isAchronal (T := -T) hn h₁ h₂ hC₁ hA hTn.neg
      (fun y hy ↦ by
        have h2 : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (w : E), B (-w) (-w) = B w w := fun B w ↦ by simp
        exact (h2 (m.form y) (T y)).trans_lt (ht y hy)) hx.1 (neg_nonpos.2 h) (mem_flowDomain_neg.2 (by simpa using hd))
      (by rw [flow_neg U₂.isOpen hT1, neg_neg]; exact h1) (-s) ⟨neg_le_neg hs.2, neg_nonpos.2 hs.1⟩
    rwa [flow_neg U₂.isOpen hT1, neg_neg] at this

end Overlap

/-! ## 4. Cauchy surfaces and achronal sets for a metric with narrower cones -/

namespace TimeOrientation

section Cones

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {W U : Opens M}
  {g : Metric E M} {τ : TimeOrientation g} {k : Metric E W} {σ : TimeOrientation k} {n : ℕ∞ω} {S : Set M}

/-- **A timelike curve of a metric `k` on `W` with narrower cones than `g` is timelike for `g`.** -/
theorem IsPiecewiseTimelike.of_cones (hn : n ≠ 0)
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v) {I : Set ℝ} {c : ℝ → W}
    (hc : σ.IsPiecewiseTimelike n I c) : τ.IsPiecewiseTimelike n I (fun t ↦ (c t).1) := by
  have h1 : (τ.restrict W).IsPiecewiseTimelike n I c :=
    ⟨hc.1, fun t ht r hr hrt ↦ (hc.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.1, fun s hs ↦
        isFutureTimelike_of_forall_isFutureCausal (τ₂ := τ.restrict W) (h (c s)) (ha.2.2 s hs)⟩,
      fun t ht r hr hrt ↦ (hc.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, ha.2.1, fun s hs ↦
        isFutureTimelike_of_forall_isFutureCausal (τ₂ := τ.restrict W) (h (c s)) (ha.2.2 s hs)⟩⟩
  exact h1.map hn le_rfl (IsMorOn.val τ n hn W ⊤) fun _ _ ↦ trivial

/-- **A Cauchy surface of `U` for `g` is one for a metric `k` with narrower cones**, for the timelike curves.
`IsTimelikeCauchyOn.restrict` (`Lorentz.SmoothCausal.TimelikeSlabs`) is the case `U = W`, `k = g.restrict W`. -/
theorem IsTimelikeCauchyOn.of_cones (hn : n ≠ 0)
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v) (hUW : U ≤ W)
    (hC : τ.IsTimelikeCauchyOn n U S) :
    σ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U) (Subtype.val ⁻¹' S) := by
  intro I c hc
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, htS⟩, hu⟩ := hC I (fun t ↦ (c t).1)
    { toIsPiecewiseTimelike := hc.toIsPiecewiseTimelike.of_cones hn h
      nonempty := hc.nonempty
      mapsTo := hc.mapsTo
      not_isFutureEnd := fun y hy hf ↦ hc.not_isFutureEnd ⟨y, hUW hy⟩ hy fun O hO ↦ by
        obtain ⟨O', hO', h1⟩ := mem_nhds_subtype _ _ _ |>.1 hO
        obtain ⟨t, ht, h2⟩ := hf O' hO'
        exact ⟨t, ht, fun r hr hrt ↦ h1 (h2 r hr hrt)⟩
      not_isPastEnd := fun y hy hf ↦ hc.not_isPastEnd ⟨y, hUW hy⟩ hy fun O hO ↦ by
        obtain ⟨O', hO', h1⟩ := mem_nhds_subtype _ _ _ |>.1 hO
        obtain ⟨t, ht, h2⟩ := hf O' hO'
        exact ⟨t, ht, fun r hr hrt ↦ h1 (h2 r hr hrt)⟩ }
  exact ⟨c t, ⟨mem_image_of_mem c ht, htS⟩, fun y ⟨⟨s, hs, hy⟩, hyS⟩ ↦
    Subtype.ext (hu y.1 ⟨⟨s, hs, congrArg Subtype.val hy⟩, hyS⟩)⟩

/-- **An achronal set for `g` is achronal for a metric `k` with narrower cones.** -/
theorem isAchronal_of_cones
    (h : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, E) x), σ.IsFutureCausal v → τ.IsFutureCausal (x := x.1) v)
    (hA : τ.causality.IsAchronal S) : σ.causality.IsAchronal (Subtype.val ⁻¹' S) := fun x hx y hy hxy ↦
  hA x hx y hy (τ.causality.lt_mono le_top ((precausality_of_cones_opens h ⊤ x y).2 hxy))

end Cones

end TimeOrientation

/-! ## 5. ERS Lemma 4.72 and Remark 4.74 for `g(u, du)` -/

/-- **A vector timelike for `B` is timelike for `C`** when the causal cone of `B` is contained in that of `C`. -/
theorem IsLorentzForm.neg_of_causal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B C : E →L[ℝ] E →L[ℝ] ℝ}
    (hC : IsLorentzForm C) (h : ∀ v ≠ 0, B v v ≤ 0 → C v v ≤ 0) {v : E} (hv : B v v < 0) : C v v < 0 := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  refine lt_of_le_of_ne (h v hv0 hv.le) fun h0 ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w, C v w < 0 := by
    by_contra hcon
    push Not at hcon
    refine hv0 (hC.injective (ContinuousLinearMap.ext fun w ↦ ?_))
    have h2 := hcon (-w)
    rw [map_neg, neg_nonneg] at h2
    exact (le_antisymm h2 (hcon w)).trans (by simp)
  -- `C(v - ε w, v - ε w) = -2 ε C(v, w) + ε² C(w, w) > 0` for small `ε > 0`
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, B (v - ε • w) (v - ε • w) < 0 := by
    have hc : Continuous fun ε : ℝ ↦ B (v - ε • w) (v - ε • w) := by
      have h1 : Continuous fun ε : ℝ ↦ v - ε • w := by fun_prop
      exact (B.continuous.comp h1).clm_apply h1
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hv)
  have e2 : ∀ᶠ ε : ℝ in 𝓝 0, 2 * C v w - ε * C w w < 0 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp; linarith)
  obtain ⟨ε, ⟨h3, h4⟩, h5⟩ := (((e1.and e2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h5 : 0 < ε := h5
  have h6 := h _ (fun h0 ↦ by rw [h0] at h3; simp at h3) h3.le
  have h7 : C (v - ε • w) (v - ε • w) = -ε * (2 * C v w - ε * C w w) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hC.symm w v, h0]
    ring
  rw [h7] at h6
  nlinarith [mul_pos_of_neg_of_neg (neg_lt_zero.2 h5) h4]

namespace Quasilinear

section Remark

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {u₂ : V → ℝ} {W U₁ U₂ : Opens V} {m' : Metric V W}
  {τ : TimeOrientation m'} {S : Set V} {n : ℕ∞}

/-- **ERS Remark 4.74** (`ghd_02_19.tex:993`), the form of Lemma 4.72 that it announces: `m'` is any metric, on an open
`W ⊇ U₁ ∪ U₂`, whose causal cones contain those of `g(u₂, du₂)`, a better bound than Minkowski's. `S` is connected, contained in `U₁` and in `U₂`, achronal for
`m'`, and met in exactly one point by every inextendible timelike curve of `(U₁, m')` and of `(U₂, g(u₂, du₂))`. Then
`U₁ ∩ U₂` is connected. -/
theorem ers_remark_4_74_isConnected_inter (hn : n ≠ 0) {h : IsHyperbolicOn g u₂ U₂} (σ : TimeOrientation (metric h))
    (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W)
    (hcone : ∀ (x : U₂) (v : V), v ≠ 0 → field g u₂ x v v ≤ 0 → m'.form ⟨x, h₂ x.2⟩ v v ≤ 0)
    (hS : IsConnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂) (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' S))
    (hC₁ : τ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁) (Subtype.val ⁻¹' S))
    (hC₂ : σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) : IsConnected ((U₁ : Set V) ∩ U₂) :=
  ⟨hS.nonempty.mono (subset_inter hS₁ hS₂), isPreconnected_inter_of_isAchronal hn (σ := σ) h₁ h₂
    (fun x _ hv ↦ (m'.isLorentzForm_form ⟨x, h₂ x.2⟩).neg_of_causal (B := field g u₂ x) (hcone x) hv) hS.isPreconnected hS₁ hS₂ hA hC₁
      hC₂.meetsTimelikeCurvesOn⟩

end Remark

section Printed

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {u₂ : ℝ × F → ℝ} {W U₁ U₂ : Opens (ℝ × F)}
  {S : Set (ℝ × F)} {n : ℕ∞}

/-- **ERS Lemma 4.72, `S` achronal and Cauchy surfaces by the timelike curves** (`ghd_02_19.tex:976`): `g(u₂, du₂)` is
subluminal; `S` is connected, contained in `U₁` and in `U₂`, achronal for Minkowski's metric `m`, and met in exactly one
point by every inextendible timelike curve of `(U₁, m)` and of `(U₂, g(u₂, du₂))`. Then `U₁ ∩ U₂` is connected. -/
theorem ers_lemma_4_72_of_isAchronal (hn : n ≠ 0) {h : IsHyperbolicOn g u₂ U₂} (hs : IsSubluminalOn g u₂ U₂)
    (σ : TimeOrientation (metric h)) (hS : IsConnected S) (hS₁ : S ⊆ U₁) (hS₂ : S ⊆ U₂)
    (hA : (minkowskiTime F).causality.IsAchronal S) (hC₁ : (minkowskiTime F).IsTimelikeCauchyOn n U₁ S)
    (hC₂ : σ.IsTimelikeCauchyOn n ⊤ (Subtype.val ⁻¹' S)) : IsConnected ((U₁ : Set (ℝ × F)) ∩ U₂) := by
  have h0 : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have key : ∀ (x : (⊤ : Opens (ℝ × F))) (v : TangentSpace 𝓘(ℝ, ℝ × F) x),
      ((minkowskiTime F).restrict ⊤).IsFutureCausal v → (minkowskiTime F).IsFutureCausal (x := x.1) v := fun _ _ hv ↦ hv
  have h1 := TimeOrientation.isAchronal_of_cones key hA
  have h2 := hC₁.of_cones h0 key le_top
  have h3 : ∀ (x : U₂) (v : ℝ × F), v ≠ 0 → field g u₂ x v v ≤ 0 →
      ((minkowski F).restrict ⊤).form ⟨x, le_top (a := U₂) x.2⟩ v v ≤ 0 := fun x v hv0 hv ↦ by
    change minkowskiForm F v v ≤ 0
    exact hs x x.2 v hv0 hv
  exact ers_remark_4_74_isConnected_inter (V := ℝ × F) (W := ⊤) (m' := (minkowski F).restrict ⊤)
    (τ := (minkowskiTime F).restrict ⊤) (n := n) hn σ le_top le_top h3 hS hS₁ hS₂ h1 h2 hC₂

omit [FiniteDimensional ℝ F] in
/-- **A better bound applies whenever Minkowski's does** (Remark 4.74): if the future cones of `m'` on `W ⊇ U₁` lie in those of Minkowski, a
set that is achronal, and a Cauchy surface of `U₁`, for Minkowski's metric is so for `m'`. -/
theorem ers_remark_4_74_of_minkowski (hn : n ≠ 0) {m' : Metric (ℝ × F) W} {τ : TimeOrientation m'} (h₁ : U₁ ≤ W)
    (hcone : ∀ (x : W) (v : TangentSpace 𝓘(ℝ, ℝ × F) x), τ.IsFutureCausal v → (minkowskiTime F).IsFutureCausal (x := x.1) v)
    (hA : (minkowskiTime F).causality.IsAchronal S) (hC₁ : (minkowskiTime F).IsTimelikeCauchyOn n U₁ S) :
    τ.causality.IsAchronal (Subtype.val ⁻¹' S) ∧
      τ.IsTimelikeCauchyOn n (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁) (Subtype.val ⁻¹' S) :=
  ⟨TimeOrientation.isAchronal_of_cones hcone hA, hC₁.of_cones (by exact_mod_cast hn) hcone h₁⟩

namespace WaveData

variable {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w} [TopologicalSpace Sig] [ChartedSpace K Sig]
  [IsManifold 𝓘(ℝ, K) ∞ Sig] {f : ℝ → ((ℝ × F) →L[ℝ] ℝ) → ℝ} {u₁ : ℝ × F → ℝ}

/-- **ERS Lemma 4.72 as printed** (`ghd_02_19.tex:976`): `u₁` on `U₁` and `u₂` on `U₂` are GHDs of the same initial data for a
subluminal equation (4.61), given on a connected hypersurface `S` that is achronal for Minkowski's metric; `u₁` is an m-GHD. Then
`U₁ ∩ U₂` is connected. -/
theorem ers_lemma_4_72_printed [ConnectedSpace Sig] (D : WaveData g K Sig) (hsub : IsSubluminal g)
    (hA : (minkowskiTime F).causality.IsAchronal D.surface) (h₁ : D.IsMGHD f U₁ u₁) (h₂ : D.IsGHD f U₂ u₂) :
    IsConnected ((U₁ : Set (ℝ × F)) ∩ U₂) := by
  obtain ⟨-, hS₂, h, σ, -, hC₂⟩ := h₂
  exact ers_lemma_4_72_of_isAchronal (n := ⊤) (by simp) (hsub.isSubluminalOn h) σ
    (isConnected_range D.isEmbedding.continuous) h₁.1.2.1 hS₂ hA h₁.2.2 hC₂

end WaveData

end Printed

section RemarkData

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {g : ℝ → (V →L[ℝ] ℝ) → V →L[ℝ] V →L[ℝ] ℝ} {K : Type v} [NormedAddCommGroup K] [NormedSpace ℝ K] {Sig : Type w}
  [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] {f : ℝ → (V →L[ℝ] ℝ) → ℝ} {u₂ : V → ℝ}
  {W U₁ U₂ : Opens V} {m' : Metric V W} {τ : TimeOrientation m'}

/-- **Remark 4.74 for the GHDs of the same data**: `ers_remark_4_74_isConnected_inter` with `u₂` a GHD, and `S` a Cauchy
surface of `U₁` for `m'` in place of Minkowski's metric. -/
theorem WaveData.ers_remark_4_74 [ConnectedSpace Sig] (D : WaveData g K Sig) (h₁ : U₁ ≤ W) (h₂ : U₂ ≤ W)
    (hcone : ∀ (x : U₂) (v : V), v ≠ 0 → field g u₂ x v v ≤ 0 → m'.form ⟨x, h₂ x.2⟩ v v ≤ 0)
    (hA : τ.causality.IsAchronal (Subtype.val ⁻¹' D.surface)) (hS₁ : D.surface ⊆ U₁)
    (hC₁ : τ.IsTimelikeCauchyOn ∞ (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) U₁)
      (Subtype.val ⁻¹' D.surface)) (hG₂ : D.IsGHD f U₂ u₂) : IsConnected ((U₁ : Set V) ∩ U₂) := by
  obtain ⟨-, hS₂, h, σ, -, hC₂⟩ := hG₂
  exact ers_remark_4_74_isConnected_inter (n := ⊤) (by simp) σ h₁ h₂ hcone
    (isConnected_range D.isEmbedding.continuous) hS₁ hS₂ hA hC₁ hC₂

end RemarkData

end Quasilinear

end Lorentz
