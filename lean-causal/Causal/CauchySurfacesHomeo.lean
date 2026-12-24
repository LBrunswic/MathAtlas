import Causal.CauchySeparation
import Mathlib.Dynamics.Flow

/-!
# Two Cauchy surfaces of a causal spacetime with a complete causal flow are homeomorphic

Programme target T-abs-cauchy-surfaces-homeomorphic (`programme/roadmap.toml`; layer 1, no model).
**No label is marked.** Cited: `theo:geroch_mr` (`ETT.tex:1002–1009`), whose last sentence this
completes.

> Moreover, if these properties hold, then $M$ is homeomorphic to $\Sigma\times \RR$.
> (`ETT.tex:1007`)

The splittings along `S` and `S'` give `S × ℝ ≃ₜ S' × ℝ`. That `S ≃ₜ S'` is proved here from the
flow itself: `x ∈ S` goes to the point where its orbit meets `S'`.

`M` is a topological space with a causality `C`, causal, and `φ` a continuous action of `ℝ` on `M`
(mathlib's `Flow ℝ M`) whose orbits are inextensible causal curves (`hin`), none constant (`hns`).
`hin` and `hns` are the two fields of `Causality.IsCausalFlow`, written out because its module
`Causal.Splitting` imports Minkowski space. A Cauchy surface is a subset met exactly once by each
inextensible causal curve (`def:cauchy_surface`, DEC-14).

## What is proved (no `sorry` in this file)

* **`Causality.IsCauchySurface.nonempty_homeomorph_of_flow`**: `S ≃ₜ S'` when `S`, `S'` are acausal
  and `J^±(S)`, `J^±(S')` are closed. **`…_of_chronalFlow`**: when the orbits are chronal curves no
  closedness is asked. **`…_of_flow_of_t1_secondCountable`**,
  **`…_of_chronalFlow_of_t1_secondCountable`**: on a T1, second countable, causally arc-connected
  spacetime acausality is not asked either.
* The topology, with no causality: `IsFlowSection φ S`, every orbit meets `S` at exactly one time,
  its `hitTime`, and the homeomorphism **`IsFlowSection.slide`** between two sections, from the
  continuity of each hitting time on the other section only. It is functorial (`slide_self`,
  `slide_trans`, `slide_symm`) and carries `S ∩ A` onto `S' ∩ A` for `A` invariant under the flow
  (`slide_apply_mem_iff`).
* `Causality.IsCauchySurface.isFlowSection`: a Cauchy surface is a section;
  `Causality.IsCauchySurface.continuous_hitTime_iff`: if it is acausal, its hitting time is continuous
  **iff** `J^±(S)` are closed.

## Hypothesis checklist

| in `Lorentz.TimeOrientation.nonempty_homeomorph_isCauchySurface` | here |
|---|---|
| a causal Lorentzian manifold, `g` continuous | ⚠ weakened: a causal causality on a topological space |
| the flow of a complete timelike field (derived there) | ⚠ named: `φ`, `hin`, `hns`; and chronal orbits, or `J^±(S)`, `J^±(S')` closed |
| `S`, `S'` Cauchy surfaces | ✓ carried |
| acausality of `S`, `S'` (derived there) | ⚠ named; derived for T1, second countable, causally arc-connected |

## SCOPE (disclosed)

* The argument is that of `lean-lorentz/Lorentz/SmoothGeroch/Hypersurface.lean`, which uses the
  metric only through its flow (T-loc-smooth-geroch-splitting, audit AUDIT-1, `hoist`).
* The section « Cauchy surfaces are sections of causal flows » re-proves, for the two fields `hin` and
  `hns`, results of `Causal.Splitting`, which a layer-1 module cannot import: `IsCausalFlow.injective`,
  `.existsUnique_apply_mem`, `.apply_mem_Jplus_iff`, `.apply_mem_Jminus_iff`, `.continuous_hitTime`,
  `.isClosed_Jplus`, `.isClosed_Jminus`. New there: the converse in `continuous_hitTime_iff`, for the
  hitting time.
* The closedness of `J^±(S')` cannot be dropped for a flow whose orbits are not chronal. Example, not in
  this library: the plane `{(t, x)}` with `p ≤_U q` when the vertical segment from `p` up to `q` lies
  in `U`, and `≪` empty. The graph `{t = f(x)}` of every function `f`, continuous or not, is a Cauchy
  surface, and the vertical translation is a causal flow. For `f = 0` the graph is a line; for `f(0) = 1`
  and `f = 0` elsewhere it is not connected.
* The existence of the flow is a hypothesis; the models prove it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function

universe u

variable {M : Type u} [TopologicalSpace M] {φ : Flow ℝ M} {S S' S'' : Set M}

/-! ### Sections of a flow -/

/-- `S` is a **section** of the flow `φ`: every orbit meets `S` at exactly one time. -/
def IsFlowSection (φ : Flow ℝ M) (S : Set M) : Prop := ∀ p, ∃! t : ℝ, φ t p ∈ S

/-- Flowing for a time and back. -/
theorem flow_neg_apply_apply (φ : Flow ℝ M) (t : ℝ) (x : M) : φ (-t) (φ t x) = x := by
  rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

namespace IsFlowSection

/-- The time at which the orbit of `p` meets the section. -/
noncomputable def hitTime (h : IsFlowSection φ S) (p : M) : ℝ := (h p).choose

theorem apply_hitTime_mem (h : IsFlowSection φ S) (p : M) : φ (h.hitTime p) p ∈ S :=
  (h p).choose_spec.1

theorem hitTime_eq (h : IsFlowSection φ S) {p : M} {t : ℝ} (ht : φ t p ∈ S) : h.hitTime p = t :=
  (h p).unique (h.apply_hitTime_mem p) ht

/-- The hitting time along an orbit. -/
theorem hitTime_apply (h : IsFlowSection φ S) (t : ℝ) (p : M) :
    h.hitTime (φ t p) = h.hitTime p - t :=
  h.hitTime_eq (by rw [← Flow.map_add, sub_add_cancel]; exact h.apply_hitTime_mem p)

theorem hitTime_eq_zero_iff (h : IsFlowSection φ S) {p : M} : h.hitTime p = 0 ↔ p ∈ S := by
  constructor
  · intro h0
    have := h.apply_hitTime_mem p
    rwa [h0, Flow.map_zero_apply] at this
  · intro hp
    exact h.hitTime_eq (by rwa [Flow.map_zero_apply])

/-- **Sliding along the flow from a section to another**, a homeomorphism as soon as each hitting
time is continuous on the other section. -/
noncomputable def slide (h : IsFlowSection φ S) (h' : IsFlowSection φ S')
    (hc' : ContinuousOn h'.hitTime S) (hc : ContinuousOn h.hitTime S') : S ≃ₜ S' where
  toFun x := ⟨φ (h'.hitTime x) x, h'.apply_hitTime_mem x⟩
  invFun x := ⟨φ (h.hitTime x) x, h.apply_hitTime_mem x⟩
  left_inv x := Subtype.ext <| by
    simp only [h.hitTime_apply, h.hitTime_eq_zero_iff.2 x.2, zero_sub, flow_neg_apply_apply]
  right_inv x := Subtype.ext <| by
    simp only [h'.hitTime_apply, h'.hitTime_eq_zero_iff.2 x.2, zero_sub, flow_neg_apply_apply]
  continuous_toFun :=
    (φ.continuous (continuousOn_iff_continuous_restrict.1 hc') continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (φ.continuous (continuousOn_iff_continuous_restrict.1 hc) continuous_subtype_val).subtype_mk _

variable (h : IsFlowSection φ S) (h' : IsFlowSection φ S') (h'' : IsFlowSection φ S'')

theorem slide_apply (hc' : ContinuousOn h'.hitTime S) (hc : ContinuousOn h.hitTime S') (x : S) :
    (h.slide h' hc' hc x : M) = φ (h'.hitTime x) x := rfl

/-- A point of `S` goes to the point of `S'` on its orbit. -/
theorem slide_apply_eq (hc' : ContinuousOn h'.hitTime S) (hc : ContinuousOn h.hitTime S') (x : S)
    {t : ℝ} (ht : φ t x ∈ S') : (h.slide h' hc' hc x : M) = φ t x := by
  rw [slide_apply, h'.hitTime_eq ht]

theorem slide_symm (hc' : ContinuousOn h'.hitTime S) (hc : ContinuousOn h.hitTime S') :
    (h.slide h' hc' hc).symm = h'.slide h hc hc' := rfl

theorem slide_self (hc hc' : ContinuousOn h.hitTime S) :
    h.slide h hc hc' = Homeomorph.refl S := by
  ext x
  rw [h.slide_apply_eq h hc hc' x (t := 0) (by rw [Flow.map_zero_apply]; exact x.2),
    Flow.map_zero_apply]
  rfl

theorem slide_trans (h₁ : ContinuousOn h'.hitTime S) (h₂ : ContinuousOn h.hitTime S')
    (h₃ : ContinuousOn h''.hitTime S') (h₄ : ContinuousOn h'.hitTime S'')
    (h₅ : ContinuousOn h''.hitTime S) (h₆ : ContinuousOn h.hitTime S'') :
    (h.slide h' h₁ h₂).trans (h'.slide h'' h₃ h₄) = h.slide h'' h₅ h₆ := by
  ext x
  have h1 : ((h.slide h' h₁ h₂).trans (h'.slide h'' h₃ h₄) x : M) =
      φ (h''.hitTime (φ (h'.hitTime x) x) + h'.hitTime x) x := by
    rw [Flow.map_add]; rfl
  rw [h1]
  refine (h.slide_apply_eq h'' h₅ h₆ x ?_).symm
  rw [Flow.map_add]
  exact h''.apply_hitTime_mem _

/-- The homeomorphism carries `S ∩ A` onto `S' ∩ A` when `A` is invariant under the flow. -/
theorem slide_apply_mem_iff (hc' : ContinuousOn h'.hitTime S) (hc : ContinuousOn h.hitTime S')
    {A : Set M} (hA : ∀ x ∈ A, ∀ t, φ t x ∈ A) (x : S) :
    (h.slide h' hc' hc x : M) ∈ A ↔ (x : M) ∈ A := by
  rw [slide_apply]
  refine ⟨fun hx => ?_, fun hx => hA _ hx _⟩
  have := hA _ hx (-h'.hitTime x)
  rwa [flow_neg_apply_apply] at this

end IsFlowSection

/-! ### Cauchy surfaces are sections of causal flows -/

namespace Causality

variable {C : Causality M}

/-- In a causal spacetime an orbit which is a causal curve and is not constant is injective. -/
theorem injective_of_flow (hcaus : C.IsCausal)
    (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x) (hns : ∀ x, ∃ t, φ t x ≠ x) (x : M) :
    Injective fun t => φ t x := by
  have hle : ∀ (y : M) {s t : ℝ}, s ≤ t → C.le ⊤ (φ s y) (φ t y) := fun y s t hst =>
    (hin y).1.le_of_le trivial trivial hst
  -- a point of period `T > 0` is fixed by every `φ t`
  have key : ∀ (y : M) (T : ℝ), 0 < T → φ T y ≠ y := by
    intro y T hT hTy
    obtain ⟨t, ht⟩ := hns y
    have hper : Periodic (fun s => φ s y) T := fun s => by
      show φ (s + T) y = φ s y
      rw [Flow.map_add, hTy]
    obtain ⟨s, hs, hst⟩ := hper.exists_mem_Ico₀ hT t
    have h1 := hle y hs.1
    have h2 := hle y hs.2.le
    rw [Flow.map_zero_apply] at h1
    rw [hTy] at h2
    exact ht (hst.trans (hcaus h2 h1))
  intro s t hst
  simp only at hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · refine key (φ s x) (t - s) (sub_pos.2 h) ?_
    rw [← Flow.map_add, sub_add_cancel, hst]
  · refine key (φ t x) (s - t) (sub_pos.2 h) ?_
    rw [← Flow.map_add, sub_add_cancel, hst]

namespace IsCauchySurface

/-- **A Cauchy surface is a section** of every flow whose orbits are inextensible causal curves, none
constant, in a causal spacetime. -/
theorem isFlowSection (hS : C.IsCauchySurface S) (hcaus : C.IsCausal)
    (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x) (hns : ∀ x, ∃ t, φ t x ≠ x) :
    IsFlowSection φ S := by
  intro p
  obtain ⟨_, ⟨⟨t, -, rfl⟩, ht⟩, huniq⟩ := hS univ _ (hin p)
  exact ⟨t, ht, fun s hs => injective_of_flow hcaus hin hns p (huniq _ ⟨⟨s, trivial, rfl⟩, hs⟩)⟩

section Causal

variable (hcaus : C.IsCausal) (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x)
  (h : IsFlowSection φ S)

include hcaus hin in
/-- The causal future of an acausal section is where the hitting time is `≤ 0`. -/
theorem mem_Jplus_iff_hitTime (hac : C.IsAcausal S) (p : M) :
    p ∈ C.Jplus ⊤ S ↔ h.hitTime p ≤ 0 := by
  have hle : ∀ {s t : ℝ}, s ≤ t → C.le ⊤ (φ s p) (φ t p) := fun hst =>
    (hin p).1.le_of_le trivial trivial hst
  constructor
  · rintro ⟨z, hz, hzp⟩
    by_contra hlt
    push Not at hlt
    have h1 := hle hlt.le
    rw [Flow.map_zero_apply] at h1
    have h2 : z = φ (h.hitTime p) p := hac z hz _ (h.apply_hitTime_mem p) (C.le_trans hzp h1)
    rw [← h2] at h1
    exact hlt.ne' (h.hitTime_eq_zero_iff.2 (hcaus h1 hzp ▸ hz))
  · intro h0
    have h1 := hle h0
    rw [Flow.map_zero_apply] at h1
    exact ⟨_, h.apply_hitTime_mem p, h1⟩

include hcaus hin in
/-- The causal past of an acausal section is where the hitting time is `≥ 0`. -/
theorem mem_Jminus_iff_hitTime (hac : C.IsAcausal S) (p : M) :
    p ∈ C.Jminus ⊤ S ↔ 0 ≤ h.hitTime p := by
  have hle : ∀ {s t : ℝ}, s ≤ t → C.le ⊤ (φ s p) (φ t p) := fun hst =>
    (hin p).1.le_of_le trivial trivial hst
  constructor
  · rintro ⟨z, hz, hpz⟩
    by_contra hlt
    push Not at hlt
    have h1 := hle hlt.le
    rw [Flow.map_zero_apply] at h1
    have h2 : φ (h.hitTime p) p = z := hac _ (h.apply_hitTime_mem p) z hz (C.le_trans h1 hpz)
    rw [h2] at h1
    exact hlt.ne (h.hitTime_eq_zero_iff.2 (hcaus h1 hpz ▸ hz))
  · intro h0
    have h1 := hle h0
    rw [Flow.map_zero_apply] at h1
    exact ⟨_, h.apply_hitTime_mem p, h1⟩

include hcaus hin in
/-- **The hitting time of an acausal section is continuous iff `J^±(S)` are closed.** -/
theorem continuous_hitTime_iff (hac : C.IsAcausal S) :
    Continuous h.hitTime ↔ IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) := by
  have hp : C.Jplus ⊤ S = h.hitTime ⁻¹' Iic 0 := ext (mem_Jplus_iff_hitTime hcaus hin h hac)
  have hm : C.Jminus ⊤ S = h.hitTime ⁻¹' Ici 0 := ext (mem_Jminus_iff_hitTime hcaus hin h hac)
  constructor
  · intro hc
    rw [hp, hm]
    exact ⟨isClosed_Iic.preimage hc, isClosed_Ici.preimage hc⟩
  · rintro ⟨hJp, hJm⟩
    have hflow : ∀ a : ℝ, Continuous fun q => φ a q := fun a =>
      φ.continuous continuous_const continuous_id
    refine continuous_iff_continuousAt.2 fun p => tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have he : {q | a < h.hitTime q} = (fun q => φ a q) ⁻¹' (C.Jplus ⊤ S)ᶜ := by
        ext q; simp [hp, h.hitTime_apply]
      exact (he ▸ hJp.isOpen_compl.preimage (hflow a) : IsOpen {q | a < h.hitTime q}).mem_nhds ha
    · have he : {q | h.hitTime q < a} = (fun q => φ a q) ⁻¹' (C.Jminus ⊤ S)ᶜ := by
        ext q; simp [hm, h.hitTime_apply]
      exact (he ▸ hJm.isOpen_compl.preimage (hflow a) : IsOpen {q | h.hitTime q < a}).mem_nhds ha

include hcaus hin h in
/-- **When the orbits are chronal curves, `J^±(S)` are closed**, `S` an acausal section. -/
theorem isClosed_of_chronalFlow (hch : ∀ x a b, C.ChronalCurveOn ⊤ (fun t => φ t x) a b)
    (hac : C.IsAcausal S) : IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) := by
  have hlt : ∀ (p : M) {s t : ℝ}, s < t → C.lt ⊤ (φ s p) (φ t p) := fun p s t hst =>
    (hch p s t).lt_of_lt le_rfl hst le_rfl
  constructor
  · refine isClosed_of_closure_subset fun p hp => ?_
    by_contra hpJ
    rw [mem_Jplus_iff_hitTime hcaus hin h hac, not_le] at hpJ
    have h1 := hlt p (half_pos hpJ)
    rw [Flow.map_zero_apply] at h1
    obtain ⟨q, hq, z, hz, hzq⟩ := mem_closure_iff_nhds.1 hp _
      ((isOpen_Iminus (C := C) (U := ⊤) (A := {φ (h.hitTime p / 2) p})).mem_nhds (by simpa using h1))
    have hq' : C.lt ⊤ q (φ (h.hitTime p / 2) p) := by simpa using hq
    have h2 := (mem_Jplus_iff_hitTime hcaus hin h hac (φ (h.hitTime p / 2) p)).1
      ⟨z, hz, C.le_trans hzq (C.le_of_lt hq')⟩
    rw [h.hitTime_apply] at h2
    linarith
  · refine isClosed_of_closure_subset fun p hp => ?_
    by_contra hpJ
    rw [mem_Jminus_iff_hitTime hcaus hin h hac, not_le] at hpJ
    have h1 := hlt p (show h.hitTime p / 2 < 0 by linarith)
    rw [Flow.map_zero_apply] at h1
    obtain ⟨q, hq, z, hz, hqz⟩ := mem_closure_iff_nhds.1 hp _
      ((isOpen_Iplus (C := C) (U := ⊤) (A := {φ (h.hitTime p / 2) p})).mem_nhds (by simpa using h1))
    have hq' : C.lt ⊤ (φ (h.hitTime p / 2) p) q := by simpa using hq
    have h2 := (mem_Jminus_iff_hitTime hcaus hin h hac (φ (h.hitTime p / 2) p)).1
      ⟨z, hz, C.le_trans (C.le_of_lt hq') hqz⟩
    rw [h.hitTime_apply] at h2
    linarith

end Causal

/-! ### The homeomorphism -/

/-- **Two Cauchy surfaces of a causal spacetime with a causal flow are homeomorphic**, when they are
acausal and `J^±(S)`, `J^±(S')` are closed: follow the orbits from one to the other. -/
theorem nonempty_homeomorph_of_flow (hS : C.IsCauchySurface S) (hS' : C.IsCauchySurface S')
    (hcaus : C.IsCausal) (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x)
    (hns : ∀ x, ∃ t, φ t x ≠ x) (hac : C.IsAcausal S) (hac' : C.IsAcausal S')
    (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S))
    (hJp' : IsClosed (C.Jplus ⊤ S')) (hJm' : IsClosed (C.Jminus ⊤ S')) : Nonempty (S ≃ₜ S') :=
  have h := hS.isFlowSection hcaus hin hns
  have h' := hS'.isFlowSection hcaus hin hns
  ⟨h.slide h' ((continuous_hitTime_iff hcaus hin h' hac').2 ⟨hJp', hJm'⟩).continuousOn
    ((continuous_hitTime_iff hcaus hin h hac).2 ⟨hJp, hJm⟩).continuousOn⟩

/-- **When the orbits of the flow are chronal no closedness is asked.** -/
theorem nonempty_homeomorph_of_chronalFlow (hS : C.IsCauchySurface S) (hS' : C.IsCauchySurface S')
    (hcaus : C.IsCausal) (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x)
    (hns : ∀ x, ∃ t, φ t x ≠ x) (hch : ∀ x a b, C.ChronalCurveOn ⊤ (fun t => φ t x) a b)
    (hac : C.IsAcausal S) (hac' : C.IsAcausal S') : Nonempty (S ≃ₜ S') :=
  have h := isClosed_of_chronalFlow hcaus hin (hS.isFlowSection hcaus hin hns) hch hac
  have h' := isClosed_of_chronalFlow hcaus hin (hS'.isFlowSection hcaus hin hns) hch hac'
  hS.nonempty_homeomorph_of_flow hS' hcaus hin hns hac hac' h.1 h.2 h'.1 h'.2

/-- On a T1, second countable, causally arc-connected spacetime a Cauchy surface is acausal
(`isAcausal_of_t1_secondCountable`): only the closedness is left. -/
theorem nonempty_homeomorph_of_flow_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hS' : C.IsCauchySurface S') (harc : C.CausallyArcConnected)
    (hcaus : C.IsCausal) (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x)
    (hns : ∀ x, ∃ t, φ t x ≠ x) (hJp : IsClosed (C.Jplus ⊤ S)) (hJm : IsClosed (C.Jminus ⊤ S))
    (hJp' : IsClosed (C.Jplus ⊤ S')) (hJm' : IsClosed (C.Jminus ⊤ S')) : Nonempty (S ≃ₜ S') :=
  hS.nonempty_homeomorph_of_flow hS' hcaus hin hns (hS.isAcausal_of_t1_secondCountable harc)
    (hS'.isAcausal_of_t1_secondCountable harc) hJp hJm hJp' hJm'

/-- **Any two Cauchy surfaces** of a T1, second countable, causally arc-connected, causal spacetime
with a complete flow by chronal, inextensible curves are homeomorphic. -/
theorem nonempty_homeomorph_of_chronalFlow_of_t1_secondCountable [T1Space M]
    [SecondCountableTopology M] (hS : C.IsCauchySurface S) (hS' : C.IsCauchySurface S')
    (harc : C.CausallyArcConnected) (hcaus : C.IsCausal)
    (hin : ∀ x, C.Inextensible ⊤ univ fun t => φ t x) (hns : ∀ x, ∃ t, φ t x ≠ x)
    (hch : ∀ x a b, C.ChronalCurveOn ⊤ (fun t => φ t x) a b) : Nonempty (S ≃ₜ S') :=
  hS.nonempty_homeomorph_of_chronalFlow hS' hcaus hin hns hch
    (hS.isAcausal_of_t1_secondCountable harc) (hS'.isAcausal_of_t1_secondCountable harc)

end IsCauchySurface

end Causality

end Causal
