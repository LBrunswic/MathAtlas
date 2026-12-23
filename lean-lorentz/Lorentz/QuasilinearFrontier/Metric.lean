import Lorentz.AmbientReading.Metric
import Lorentz.NullGeodesic.Achronal
import Lorentz.QuasilinearFrontier.Abstract

/-!
# Two metrics on two open sets that agree on `V`: the frontier of `V`

Programme target T-loc-quasilinear-frontier (`programme/roadmap.toml`; layer 3), for two metrics `k₁` on `U₁` and `k₂`
on `U₂`, open sets of a manifold `M`. Source: ERS 1802.03020, proof of Theorem 4.64, Step 2 (`ghd_02_19.tex:879-880`).
No label is marked.

1. `Metric.restrictOfLE`, `TimeOrientation.restrictOfLE`: a metric on `U ⊆ M` restricted to an open `W ⊆ U` of `M`; same
   class, same relations in the open subsets of `W` (`TimeOrientation.restrictOfLE_ambientCausality_iff`).
2. `TimeOrientation.ambientCausality_le_iff_arcs`, `_lt_iff_arcs`: the relations of a metric on `U`, read in `M`, by
   the C¹ arcs of `M`; `ambientCausality_le_of_cones`, `_lt_of_cones` compare two metrics on two open sets.
   `TimeOrientation.ambientCausality_causalCurveIn_iff`: the causal curves of the space `U` and those of `M` in `U`.
3. `TimeOrientation.val_field_neg_of_isCauchySurfaceOn`: two time orientations that agree at the points of a Cauchy
   surface `S` of `V` agree on `V`, connected or not. `TimeOrientation.sameFutureOn_or_reverse`: on a connected set they
   agree up to reversing one of them.
4. `TimeOrientation.frontierTransfer`: the two properties of `Causal.Causality.FrontierTransfer`, from the null
   geodesics of T-lor-null-geodesics.
5. `TimeOrientation.frontierStaysIn`: **the frontier of `V` below a point of `L` stays in `L`**.

## Hypothesis checklist

| paper | here |
|---|---|
| `g(u₁)` smooth on `U₁` | ⚠ weakened: C², `M` Hausdorff, second countable, of class C³ and finite dimension |
| `g(u₂)` smooth on `U₂` | ⚠ weakened: continuous |
| `U₁`, `U₂` globally hyperbolic with Cauchy surface `S` | `S` in ETT's sense; the notion of the timelike curves is in `QuasilinearFrontier.Ers` |
| `g(u₁) = g(u₂)` on `V` | ✓ |
| the normal of `S` is future-directed for both (`ghd_02_19.tex:915`) | ✓ the two orienting fields are in the same cone at the points of `S ∩ V` |

## SCOPE (disclosed)

* The time orientations are compared by `g(σ₁, σ₂) < 0`. For a spacelike `S` this is that one unit normal is
  future-directed for both, since the metrics agree on `S`; this equivalence is not stated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Relation Filter
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-! ## 1. Restriction from an open set to a smaller one -/

section RestrictOfLE

variable {U W : Opens M}

namespace Metric

theorem contMDiffAt_formSection_of_le (k : Metric E U) (h : W ≤ U) (n : ℕ∞ω) (x : W) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n
        (formSection fun y : W ↦ k.form ⟨y, h y.2⟩) x ↔
      ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) n (formSection k.form) ⟨x, h x.2⟩ := by
  classical
  let B : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦ if hy : y ∈ U then k.form ⟨y, hy⟩ else 0
  have h1 : (fun y : W ↦ k.form ⟨y, h y.2⟩) = fun y : W ↦ B y := funext fun y ↦ by
    simp only [B, dif_pos (h y.2)]
  have h2 : k.form = fun y : U ↦ B y := funext fun y ↦ by simp only [B, dif_pos y.2]
  rw [h1, h2]
  exact (contMDiffAt_formSection_opens B n x).trans (contMDiffAt_formSection_opens B n ⟨x, h x.2⟩).symm

/-- **The restriction to `W ⊆ U` of a metric given on `U`**, both open in `M`. -/
def restrictOfLE (k : Metric E U) (h : W ≤ U) : Metric E W where
  val x := k.val ⟨x, h x.2⟩
  symm x := k.symm ⟨x, h x.2⟩
  signature x := k.signature ⟨x, h x.2⟩
  contMDiff_zero x := (k.contMDiffAt_formSection_of_le h 0 x).2 (k.contMDiff_zero _)

@[simp] theorem form_restrictOfLE (k : Metric E U) (h : W ≤ U) (x : W) :
    (k.restrictOfLE h).form x = k.form ⟨x, h x.2⟩ := rfl

theorem IsCkMetric.restrictOfLE {k : Metric E U} {n : ℕ∞ω} (hk : k.IsCkMetric n) (h : W ≤ U) :
    (k.restrictOfLE h).IsCkMetric n := fun x ↦ (k.contMDiffAt_formSection_of_le h n x).2 (hk _)

end Metric

/-- The restriction of a time orientation to `W ⊆ U`. -/
def TimeOrientation.restrictOfLE {k : Metric E U} (σ : TimeOrientation k) (h : W ≤ U) :
    TimeOrientation (k.restrictOfLE h) where
  field x := σ.field ⟨x, h x.2⟩
  continuous_field := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun x ↦ by
    classical
    let X : M → E := fun y ↦ if hy : y ∈ U then σ.field ⟨y, hy⟩ else 0
    have h2 : (fun y : U ↦ (⟨y, σ.field y⟩ : TangentBundle 𝓘(ℝ, E) U)) =
        fun y : U ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) U) := funext fun y ↦ by simp only [X, dif_pos y.2]
    have h1 : (fun y : W ↦ (⟨y, σ.field ⟨y, h y.2⟩⟩ : TangentBundle 𝓘(ℝ, E) W)) =
        fun y : W ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) W) := funext fun y ↦ by simp only [X, dif_pos (h y.2)]
    have h3 := (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).2 σ.continuous_field ⟨x, h x.2⟩
    rw [h2] at h3
    rw [h1]
    exact (contMDiffAt_field_opens (W := W) X 0 x).2 ((contMDiffAt_field_opens (W := U) X 0 ⟨x, h x.2⟩).1 h3)
  timelike x := σ.timelike ⟨x, h x.2⟩

end RestrictOfLE

namespace TimeOrientation

/-! ## 2. The relations by the arcs of `M` -/

section Arcs

variable {U U' N : Opens M} {k : Metric E U} {k' : Metric E U'} (σ : TimeOrientation k) (σ' : TimeOrientation k')

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem IsArc.imp {P Q : ∀ {x : M}, TangentSpace 𝓘(ℝ, E) x → Prop} {γ : ℝ → M} {x y : M}
    (h : IsArc P N γ x y) (hPQ : ∀ z ∈ N, ∀ v : TangentSpace 𝓘(ℝ, E) z, P v → Q v) : IsArc Q N γ x y :=
  ⟨h.contMDiffOn, h.mem, fun t ht ↦ hPQ _ (h.mem t ht) _ (h.velocity t ht), h.source, h.target⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem isArc_opens_iff_exists {P : ∀ {x : U}, TangentSpace 𝓘(ℝ, E) x → Prop} (hN : N ≤ U) (x y : U) :
    (∃ γ, IsArc (M := U) P (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) N) γ x y) ↔
      ∃ γ, IsArc (M := M) (fun {z} v ↦ ∃ hz : z ∈ U, P (x := ⟨z, hz⟩) v) N γ x.1 y.1 := by
  have e : Causal.imageOpens (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) N) = N := by
    rw [imageOpens_preimageOpens, inf_eq_left.2 hN]
  constructor
  · rintro ⟨γ, h⟩
    have h1 : IsArc (M := U) (fun {z} v ↦ ∃ hz : z.1 ∈ U, P (x := ⟨z.1, hz⟩) v)
        (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) N) γ x y :=
      ⟨h.contMDiffOn, h.mem, fun t ht ↦ ⟨(γ t).2, h.velocity t ht⟩, h.source, h.target⟩
    have h2 := (isArc_opens_iff (P := fun {z} v ↦ ∃ hz : z ∈ U, P (x := ⟨z, hz⟩) v)).1 h1
    rw [e] at h2
    exact ⟨_, h2⟩
  · rintro ⟨γ, h⟩
    rw [← e] at h
    obtain ⟨δ, h1⟩ := exists_isArc_opens (P := fun {z} v ↦ ∃ hz : z ∈ U, P (x := ⟨z, hz⟩) v) h
    exact ⟨δ, h1.contMDiffOn, h1.mem, fun t ht ↦ (h1.velocity t ht).2, h1.source, h1.target⟩

/-- **The causal relation of a metric given on `U`, read in `M`, is that of the C¹ causal arcs of `M` in `N`.** -/
theorem ambientCausality_le_iff_arcs (hN : N ≤ U) {x y : M} : σ.ambientCausality.le N x y ↔ (x = y ∧ x ∈ N) ∨
    TransGen (fun a b ↦ ∃ γ, IsArc (M := M) (fun {z} v ↦ ∃ hz : z ∈ U, σ.IsFutureCausal (x := ⟨z, hz⟩) v)
      N γ a b) x y := by
  have key : ∀ x y : U, σ.ambientCausality.le N x y ↔ (x.1 = y.1 ∧ x.1 ∈ N) ∨
      TransGen (fun a b ↦ ∃ γ, IsArc (M := M) (fun {z} v ↦ ∃ hz : z ∈ U, σ.IsFutureCausal (x := ⟨z, hz⟩) v)
        N γ a b) x.1 y.1 := fun x y ↦ by
    rw [ambientCausality_le_iff σ hN]
    refine or_congr (and_congr Subtype.ext_iff Iff.rfl) ?_
    exact transGen_opens_iff (fun a b ⟨γ, h⟩ ↦ hN (h.source ▸ h.mem 0 (by simp)))
      fun a b ↦ isArc_opens_iff_exists (P := fun v ↦ σ.IsFutureCausal v) hN a b
  constructor
  · intro h
    exact (key ⟨x, hN (σ.ambientCausality.le_mem_left h)⟩ ⟨y, hN (σ.ambientCausality.le_mem_right h)⟩).1 h
  · intro h
    have hxy : x ∈ U ∧ y ∈ U := by
      rcases h with ⟨rfl, h⟩ | h
      · exact ⟨hN h, hN h⟩
      · obtain ⟨h1, h2⟩ := transGen_mem (U := N)
          (fun ⟨γ, h⟩ ↦ h.source ▸ h.mem 0 (by simp)) (fun ⟨γ, h⟩ ↦ h.target ▸ h.mem 1 (by simp)) h
        exact ⟨hN h1, hN h2⟩
    exact (key ⟨x, hxy.1⟩ ⟨y, hxy.2⟩).2 h

theorem ambientCausality_lt_iff_arcs (hN : N ≤ U) {x y : M} : σ.ambientCausality.lt N x y ↔
    TransGen (fun a b ↦ ∃ γ, IsArc (M := M) (fun {z} v ↦ ∃ hz : z ∈ U, σ.IsFutureTimelike (x := ⟨z, hz⟩) v)
      N γ a b) x y := by
  have key : ∀ x y : U, σ.ambientCausality.lt N x y ↔
      TransGen (fun a b ↦ ∃ γ, IsArc (M := M) (fun {z} v ↦ ∃ hz : z ∈ U, σ.IsFutureTimelike (x := ⟨z, hz⟩) v)
        N γ a b) x.1 y.1 := fun x y ↦ by
    rw [ambientCausality_lt_iff σ hN]
    exact transGen_opens_iff (fun a b ⟨γ, h⟩ ↦ hN (h.source ▸ h.mem 0 (by simp)))
      fun a b ↦ isArc_opens_iff_exists (P := fun v ↦ σ.IsFutureTimelike v) hN a b
  constructor
  · intro h
    exact (key ⟨x, hN (σ.ambientCausality.lt_mem_left h)⟩ ⟨y, hN (σ.ambientCausality.lt_mem_right h)⟩).1 h
  · intro h
    obtain ⟨h1, h2⟩ := transGen_mem (U := N)
      (fun ⟨γ, h⟩ ↦ h.source ▸ h.mem 0 (by simp)) (fun ⟨γ, h⟩ ↦ h.target ▸ h.mem 1 (by simp)) h
    exact (key ⟨x, hN h1⟩ ⟨y, hN h2⟩).2 h

variable {σ σ'} in
/-- **Two metrics on two open sets**: if at the points of `N ⊆ U ∩ U'` the future causal vectors of the first are
future causal for the second, then so are the relations in `N`. -/
theorem ambientCausality_le_of_cones (hN : N ≤ U) (hN' : N ≤ U')
    (h : ∀ (z : M) (hz : z ∈ U) (hz' : z ∈ U'), z ∈ N → ∀ v : E,
      σ.IsFutureCausal (x := ⟨z, hz⟩) v → σ'.IsFutureCausal (x := ⟨z, hz'⟩) v) {x y : M}
    (hxy : σ.ambientCausality.le N x y) : σ'.ambientCausality.le N x y :=
  (σ'.ambientCausality_le_iff_arcs hN').2 (((σ.ambientCausality_le_iff_arcs hN).1 hxy).imp id
    (TransGen.mono fun _ _ ⟨γ, hγ⟩ ↦ ⟨γ, hγ.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hN' hz, h z h1 (hN' hz) hz v h2⟩⟩))

variable {σ σ'} in
/-- The same for the timelike vectors and `≪`. -/
theorem ambientCausality_lt_of_cones (hN : N ≤ U) (hN' : N ≤ U')
    (h : ∀ (z : M) (hz : z ∈ U) (hz' : z ∈ U'), z ∈ N → ∀ v : E,
      σ.IsFutureTimelike (x := ⟨z, hz⟩) v → σ'.IsFutureTimelike (x := ⟨z, hz'⟩) v) {x y : M}
    (hxy : σ.ambientCausality.lt N x y) : σ'.ambientCausality.lt N x y :=
  (σ'.ambientCausality_lt_iff_arcs hN').2 (TransGen.mono (fun _ _ ⟨γ, hγ⟩ ↦
    ⟨γ, hγ.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hN' hz, h z h1 (hN' hz) hz v h2⟩⟩) ((σ.ambientCausality_lt_iff_arcs hN).1 hxy))

/-- The restriction to `W ⊆ U` has the relations of the metric in the open subsets of `W`. -/
theorem restrictOfLE_ambientCausality_iff {W : Opens M} (hW : W ≤ U) (hN : N ≤ W) (x y : M) :
    ((σ.restrictOfLE hW).ambientCausality.le N x y ↔ σ.ambientCausality.le N x y) ∧
      ((σ.restrictOfLE hW).ambientCausality.lt N x y ↔ σ.ambientCausality.lt N x y) := by
  rw [ambientCausality_le_iff_arcs _ hN, ambientCausality_le_iff_arcs _ (hN.trans hW),
    ambientCausality_lt_iff_arcs _ hN, ambientCausality_lt_iff_arcs _ (hN.trans hW)]
  constructor
  · refine or_congr Iff.rfl ⟨?_, ?_⟩
    · exact TransGen.mono fun _ _ ⟨γ, h⟩ ↦ ⟨γ, h.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hW h1, h2⟩⟩
    · exact TransGen.mono fun _ _ ⟨γ, h⟩ ↦ ⟨γ, h.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hN hz, h2⟩⟩
  · refine ⟨?_, ?_⟩
    · exact TransGen.mono fun _ _ ⟨γ, h⟩ ↦ ⟨γ, h.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hW h1, h2⟩⟩
    · exact TransGen.mono fun _ _ ⟨γ, h⟩ ↦ ⟨γ, h.imp fun z hz v ⟨h1, h2⟩ ↦ ⟨hN hz, h2⟩⟩

/-- **The causal curves of the space `U` are those of `M` in `U`.** -/
theorem ambientCausality_causalCurveIn_iff {I : Set ℝ} {d : ℝ → U} :
    σ.ambientCausality.CausalCurveIn U I (fun t ↦ (d t).1) ↔ σ.causality.CausalCurveIn ⊤ I d := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.ordConnected, fun a ha b hb ↦ ⟨fun _ _ ↦ trivial, fun t ht N _ htN ↦ ?_⟩⟩,
    fun h ↦ ⟨h.nonempty, h.ordConnected, fun a ha b hb ↦ ⟨fun t _ ↦ (d t).2, fun t ht N hN htN ↦ ?_⟩⟩⟩
  · obtain ⟨l, u, hl, hu, hr⟩ := (h.curve a ha b hb).rel t ht (Causal.imageOpens N) (Causal.imageOpens_le N)
      ⟨d t, htN, rfl⟩
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦ ?_⟩
    have e : Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) (Causal.imageOpens N) = N := by
      ext x
      exact ⟨fun ⟨z, hz, hzx⟩ ↦ Subtype.ext hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have := (σ.ambientCausality_le_iff (Causal.imageOpens_le N) _ _).1 (hr s hs s' hs' h1 h2 h3)
    rwa [e] at this
  · obtain ⟨l, u, hl, hu, hr⟩ := (h.curve a ha b hb).rel t ht
      (Causal.preimageOpens (continuous_subtype_val (p := (· ∈ U))) N) le_top htN
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 ↦
      (σ.ambientCausality_le_iff hN _ _).2 (hr s hs s' hs' h1 h2 h3)⟩

end Arcs

/-! ## 3. Two metrics that agree on `V` -/

section Two

variable {U₁ U₂ V : Opens M} {k₁ : Metric E U₁} {k₂ : Metric E U₂} {σ₁ : TimeOrientation k₁}
  {σ₂ : TimeOrientation k₂} {S L : Set M}

/-- **The two metrics agree at the points of `V`**, as bilinear forms on the model space. -/
def _root_.Lorentz.Metric.AgreeOn (k₁ : Metric E U₁) (k₂ : Metric E U₂) (V : Opens M) :
    Prop :=
  ∀ (x : M) (h₁ : x ∈ U₁) (h₂ : x ∈ U₂), x ∈ V → k₁.form ⟨x, h₁⟩ = k₂.form ⟨x, h₂⟩

variable (σ₁ σ₂) in
/-- **The two time orientations agree at the points of `A`**: the two orienting fields are in the same cone of the
first metric. -/
def SameFutureOn (A : Set M) : Prop :=
  ∀ (x : M) (h₁ : x ∈ U₁) (h₂ : x ∈ U₂), x ∈ A →
    k₁.form ⟨x, h₁⟩ (σ₁.field ⟨x, h₁⟩ : E) (σ₂.field ⟨x, h₂⟩ : E) < 0

/-- **On a preconnected set where the metrics agree, a time orientation of the second metric, or the opposite one, agrees
with that of the first.** -/
theorem sameFutureOn_or_reverse {A : Set M} (hA : IsPreconnected A) (hAV : A ⊆ V) (hVU : V ≤ U₁ ⊓ U₂)
    (hk : k₁.AgreeOn k₂ V) : σ₁.SameFutureOn σ₂ A ∨ σ₁.SameFutureOn σ₂.reverse A := by
  set τ₁ := σ₁.restrictOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  set τ₂ := σ₂.restrictOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  let f : (U₁ ⊓ U₂ : Opens M) → ℝ := fun z ↦ (k₁.restrictOfLE inf_le_left).val z (τ₁.field z) (τ₂.field z)
  have hf : Continuous f := τ₁.continuous_val_field.comp τ₂.continuous_field
  have hne : ∀ z : (U₁ ⊓ U₂ : Opens M), z.1 ∈ V → f z ≠ 0 := fun z hz ↦ by
    refine τ₁.val_field_ne_zero (v := τ₂.field z) (Metric.IsTimelike.isCausalVector ?_)
    have h3 : k₁.form ⟨z, z.2.1⟩ = k₂.form ⟨z, z.2.2⟩ := hk z z.2.1 z.2.2 hz
    change k₁.form ⟨z, z.2.1⟩ (σ₂.field ⟨z, z.2.2⟩ : E) (σ₂.field ⟨z, z.2.2⟩ : E) < 0
    rw [h3]
    exact σ₂.timelike ⟨z, z.2.2⟩
  have hA' : IsPreconnected (Subtype.val ⁻¹' A : Set (U₁ ⊓ U₂ : Opens M)) :=
    hA.preimage_of_isOpenMap Subtype.val_injective (U₁ ⊓ U₂).isOpen.isOpenMap_subtype_val
      (by rw [Subtype.range_coe]; exact hAV.trans hVU)
  have hneg : ∀ x (h₁ : x ∈ U₁) (h₂ : x ∈ U₂), k₁.form ⟨x, h₁⟩ (σ₁.field ⟨x, h₁⟩ : E) (σ₂.reverse.field ⟨x, h₂⟩ : E) =
      -f ⟨x, h₁, h₂⟩ := fun x h₁ h₂ ↦ (k₁.form ⟨x, h₁⟩ (σ₁.field ⟨x, h₁⟩ : E)).map_neg _
  have hord := (hA'.image f hf.continuousOn).ordConnected
  by_cases h : ∃ z : (U₁ ⊓ U₂ : Opens M), z.1 ∈ A ∧ f z < 0
  · obtain ⟨z, hz, hz0⟩ := h
    refine .inl fun x h₁ h₂ hx ↦ ?_
    by_contra hn
    obtain ⟨y, hy, h0⟩ := hord.out (mem_image_of_mem f hz) (mem_image_of_mem f (show (⟨x, h₁, h₂⟩ : (U₁ ⊓ U₂ : Opens M)) ∈
      Subtype.val ⁻¹' A from hx)) (show (0 : ℝ) ∈ Icc _ _ from ⟨hz0.le, not_lt.1 hn⟩)
    exact hne y (hAV hy) h0
  · push Not at h
    refine .inr fun x h₁ h₂ hx ↦ ?_
    rw [hneg]
    exact neg_lt_zero.2 (lt_of_le_of_ne (h ⟨x, h₁, h₂⟩ hx) (hne ⟨x, h₁, h₂⟩ (hAV hx)).symm)

/-- **Two time orientations that agree on a Cauchy surface `S` of `V` agree on `V`.** `V` is not asked to be connected:
each of its points is on an inextensible curve of `V`, which meets `S`. -/
theorem val_field_neg_of_isCauchySurfaceOn [T1Space M] [SecondCountableTopology M] (hVU : V ≤ U₁ ⊓ U₂)
    (hk : k₁.AgreeOn k₂ V) (hS : σ₁.ambientCausality.IsCauchySurfaceOn V S) (hσ : σ₁.SameFutureOn σ₂ (S ∩ V)) :
    σ₁.SameFutureOn σ₂ V := by
  intro x h₁ h₂ hx
  set τ₁ := σ₁.restrictOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)
  set τ₂ := σ₂.restrictOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)
  let f : (U₁ ⊓ U₂ : Opens M) → ℝ := fun z ↦ (k₁.restrictOfLE inf_le_left).val z (τ₁.field z) (τ₂.field z)
  have hf : Continuous f := τ₁.continuous_val_field.comp τ₂.continuous_field
  have hne : ∀ z : (U₁ ⊓ U₂ : Opens M), z.1 ∈ V → f z ≠ 0 := fun z hz ↦ by
    refine τ₁.val_field_ne_zero (v := τ₂.field z) (Metric.IsTimelike.isCausalVector ?_)
    have h3 : k₁.form ⟨z, z.2.1⟩ = k₂.form ⟨z, z.2.2⟩ := hk z z.2.1 z.2.2 hz
    change k₁.form ⟨z, z.2.1⟩ (σ₂.field ⟨z, z.2.2⟩ : E) (σ₂.field ⟨z, z.2.2⟩ : E) < 0
    rw [h3]
    exact σ₂.timelike ⟨z, z.2.2⟩
  obtain ⟨I, c, hc, t, ht, rfl⟩ := Causal.Causality.inextensibleThrough_of_t1_secondCountable
    σ₁.ambientCausality V x hx
  obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS I c hc
  -- `f` along the curve, from `s` to `t`
  have hsub : uIcc s t ⊆ I := hc.1.ordConnected.uIcc_subset hs ht
  have hcV : ∀ r ∈ uIcc s t, c r ∈ V := fun r hr ↦ hc.1.mem (hsub hr)
  classical
  let d : ℝ → (U₁ ⊓ U₂ : Opens M) := fun r ↦ if h : c r ∈ U₁ ⊓ U₂ then ⟨c r, h⟩ else ⟨c t, hVU hx⟩
  have hd : ∀ r ∈ uIcc s t, (d r).1 = c r := fun r hr ↦ by simp only [d, dif_pos (hVU (hcV r hr))]
  have hdc : ContinuousOn d (uIcc s t) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    exact (hc.1.continuousOn_uIcc hs ht).congr hd
  have hconn : IsPreconnected ((f ∘ d) '' uIcc s t) := isPreconnected_uIcc.image _ (hf.comp_continuousOn hdc)
  have hsval : (f ∘ d) s < 0 := by
    have e : d s = ⟨c s, hVU (hcV s left_mem_uIcc)⟩ := Subtype.ext (hd s left_mem_uIcc)
    change f (d s) < 0
    rw [e]
    exact hσ (c s) (hVU (hcV s left_mem_uIcc)).1 (hVU (hcV s left_mem_uIcc)).2 ⟨hsS, hcV s left_mem_uIcc⟩
  have ht' : (f ∘ d) t < 0 := by
    by_contra hn
    obtain ⟨r, hr, h0⟩ := hconn.ordConnected.out (mem_image_of_mem _ left_mem_uIcc)
      (mem_image_of_mem _ right_mem_uIcc) (show (0 : ℝ) ∈ Icc _ _ from ⟨hsval.le, not_lt.1 hn⟩)
    exact hne (d r) (by rw [hd r hr]; exact hcV r hr) h0
  have e : d t = ⟨c t, h₁, h₂⟩ := Subtype.ext (hd t right_mem_uIcc)
  change f (d t) < 0 at ht'
  rw [e] at ht'
  exact ht'

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) 3 M]

/-- **The transfer of the frontier**: `k₁` of class C², `k₂` continuous, equal on `V`, with the same time orientation there.
A causal curve of `k₁` in `∂V ∩ U₁ ∩ U₂`, achronal in `U₁`, is a null geodesic of `k₁` up to its parameter, so it is
causal for `k₂`, the two metrics being equal on the closure of `V` (`TimeOrientation.causalCurveIn_of_mem_closure`). -/
theorem frontierTransfer (hk₁ : k₁.IsCkMetric 2) (hVU : V ≤ U₁ ⊓ U₂) (hk : k₁.AgreeOn k₂ V)
    (hσ : σ₁.SameFutureOn σ₂ V) : σ₁.ambientCausality.FrontierTransfer σ₂.ambientCausality U₁ U₂ V := by
  refine ⟨fun x y hxy ↦ ?_, fun I c hc hcV hac ↦ ?_⟩
  · refine ambientCausality_le_of_cones (hVU.trans inf_le_left) (hVU.trans inf_le_right) (fun z h₁ h₂ hz v hv ↦ ?_) hxy
    have e := hk z h₁ h₂ hz
    have h3 : k₁.IsTimelike (x := ⟨z, h₁⟩) (σ₂.field ⟨z, h₂⟩ : E) := by
      change k₁.form ⟨z, h₁⟩ (σ₂.field ⟨z, h₂⟩ : E) (σ₂.field ⟨z, h₂⟩ : E) < 0
      rw [e]; exact σ₂.timelike ⟨z, h₂⟩
    have h4 := k₁.val_neg_of_val_neg (σ₁.timelike ⟨z, h₁⟩) h3 (hσ z h₁ h₂ hz) hv.1 hv.2
    refine ⟨⟨hv.1.1, ?_⟩, ?_⟩
    · change k₂.form ⟨z, h₂⟩ v v ≤ 0
      rw [← e]; exact hv.1.2
    · change k₂.form ⟨z, h₂⟩ (σ₂.field ⟨z, h₂⟩ : E) v < 0
      rw [← e]; exact h4
  · set W := U₁ ⊓ U₂ with hW
    set τ₁ := σ₁.restrictOfLE (inf_le_left : W ≤ U₁) with hτ₁
    set τ₂ := σ₂.restrictOfLE (inf_le_right : W ≤ U₂) with hτ₂
    obtain ⟨t₀, ht₀⟩ := hc.nonempty
    classical
    let d : ℝ → W := fun r ↦ if h : c r ∈ W then ⟨c r, h⟩ else ⟨c t₀, hc.mem ht₀⟩
    have hd : ∀ r ∈ I, c r = (d r).1 := fun r hr ↦ by simp only [d, dif_pos (hc.mem hr)]
    have hcongr : ∀ {A : Causal.Causality M} {c c' : ℝ → M}, A.CausalCurveIn W I c → EqOn c c' I →
        A.CausalCurveIn W I c' := fun h he ↦ ⟨h.nonempty, h.ordConnected, fun a ha b hb ↦
      (h.curve a ha b hb).congr (he.mono (h.ordConnected.out ha hb))⟩
    have h1 : τ₁.causality.CausalCurveIn ⊤ I d := τ₁.ambientCausality_causalCurveIn_iff.1
      ((Causal.Causality.causalCurveIn_congr_causality fun N hN x y ↦
        (σ₁.restrictOfLE_ambientCausality_iff inf_le_left hN x y).1).2 (hcongr hc hd))
    have hle : ∀ x y : W, τ₁.causality.lt ⊤ x y → σ₁.ambientCausality.lt U₁ x y := fun x y h ↦ by
      refine σ₁.ambientCausality.lt_mono inf_le_left
        ((σ₁.restrictOfLE_ambientCausality_iff inf_le_left le_rfl x y).2.1 ((τ₁.ambientCausality_lt_iff le_rfl x y).2 ?_))
      convert h using 1
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ z.2⟩
    have hval : ∀ x ∈ Subtype.val ⁻¹' (V : Set M), (k₁.restrictOfLE (inf_le_left : W ≤ U₁)).val x =
        (k₂.restrictOfLE (inf_le_right : W ≤ U₂)).val x := fun x hx ↦ hk x x.2.1 x.2.2 hx
    have hcl : ∀ t ∈ I, d t ∈ closure (Subtype.val ⁻¹' (V : Set M) : Set W) := fun t ht ↦ by
      rw [closure_subtype, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hVU, ← hd t ht]
      exact (hcV ht).1
    have h2 : τ₂.causality.CausalCurveIn ⊤ I d := causalCurveIn_of_mem_closure (τ := τ₁) (U := ⊤) (A := d '' I)
      (hk₁.restrictOfLE _) hval (by rintro _ ⟨t, ht, rfl⟩; exact hcl t ht)
      (by
        rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hlt
        have := hle _ _ hlt
        rw [← hd s hs, ← hd t ht] at this
        exact hac s hs t ht this)
      h1 (fun t ht ↦ mem_image_of_mem d ht) (fun _ _ ↦ trivial)
      fun t ht ↦ val_field_neg_of_mem_closure (τ := τ₁) (τ₂ := τ₂) hval
        (fun x hx ↦ hσ x x.2.1 x.2.2 hx) (hcl t ht)
    exact hcongr ((Causal.Causality.causalCurveIn_congr_causality fun N hN x y ↦
      (σ₂.restrictOfLE_ambientCausality_iff inf_le_right hN x y).1).1 (τ₂.ambientCausality_causalCurveIn_iff.2 h2))
      fun t ht ↦ (hd t ht).symm

/-- **The frontier of a common development `V` below a point of `L` stays in `L`** (ERS, Theorem 4.64, Step 2,
`ghd_02_19.tex:879-880`). `U₁` and `U₂` are globally hyperbolic open sets of `M` for the metrics `k₁`, of class C², and
`k₂`, continuous, with the same Cauchy surface `S`; `V ⊆ U₁ ∩ U₂` is open, with `S` as Cauchy surface; the metrics
agree on `V`, the time orientations on `S`. `L` is a union of components of `U₁ ∩ U₂`, with `S ∩ L ⊆ V`. -/
theorem frontierStaysIn [SecondCountableTopology M] (hk₁ : k₁.IsCkMetric 2) (hG₁ : σ₁.causality.GloballyHyperbolic)
    (hS₁ : σ₁.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hG₂ : σ₂.causality.GloballyHyperbolic)
    (hS₂ : σ₂.causality.IsCauchySurface (Subtype.val ⁻¹' S)) (hVU : V ≤ U₁ ⊓ U₂)
    (hS : σ₁.ambientCausality.IsCauchySurfaceOn V S) (hk : k₁.AgreeOn k₂ V) (hσ : σ₁.SameFutureOn σ₂ (S ∩ V))
    (hSV : S ∩ L ⊆ V) (hLU : L ⊆ (U₁ ⊓ U₂ : Opens M))
    (hL : ∀ x ∈ L, connectedComponentIn ((U₁ ⊓ U₂ : Opens M) : Set M) x ⊆ L) :
    σ₁.ambientCausality.FrontierStaysIn U₁ S V L := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  exact Causal.Causality.frontierStaysIn_of_transfer
    (frontierTransfer hk₁ hVU hk (val_field_neg_of_isCauchySurfaceOn hVU hk hS hσ))
    (σ₁.ambientCausality_globallyHyperbolicOn_iff.2 hG₁) (σ₁.ambientCausality_causallyArcConnectedOn U₁)
    (σ₁.ambientCausality_pushUpOn (hk₁.isLocallyLipschitz_of_one_le (by norm_num)) U₁)
    σ₁.ambientCausality_chronalNeighboursOn (σ₁.ambientCausality_isCauchySurfaceOn_iff.2 hS₁)
    (σ₂.ambientCausality_globallyHyperbolicOn_iff.2 hG₂) (σ₂.ambientCausality_causallyArcConnectedOn U₂)
    σ₂.ambientCausality_chronalNeighboursOn (σ₂.ambientCausality_isCauchySurfaceOn_iff.2 hS₂) hVU hS hSV hLU hL

end Two

end TimeOrientation

end Lorentz
