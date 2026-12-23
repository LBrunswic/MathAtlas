import Causal.Remarks.SingularVecteur
import Causal.Remarks.SingularRowsSplitting

/-!
# Every `E_{≥0}`-manifold has a complete causal flow

Programme target T-loc-singular-flow (layer 3, the singular flat models).
**`lem:Sigma_separe`** — `ETT.tex:2062`. Cited, unmarked: `theo:geroch_sing` — `ETT.tex:1771`, its
« Moreover » (l.1778, proof l.1787–1795).

> Moreover, if $\Sigma$ is a Cauchy surface of $M$, then $M$ is homeomorphic to
> $\Sigma\times \RR$. (`theo:geroch_sing`, `ETT.tex:1778`)

> Let $X$ be a vector field given by Lemma \ref{lem:vecteur}; up to multiplying it by a positive
> scalar field we may assume its flow to be complete. (`ETT.tex:1788–1789`)

> let $\psi:\Sigma\times \RR\rightarrow M$ be the homeomorphism of Theorem
> \ref{theo:geroch_sing}. Then
> $J^+(\Sigma)=\psi\left(\Sigma\times \RR_+\right)$ and
> $J^-(\Sigma)=\psi\left(\Sigma\times \RR_-\right)$. [In particular `J^±(Σ)` are closed, they meet in
> `Σ`, and `J⁺(Σ)` is a neighbourhood of each of its points outside `Σ`.] (`lem:Sigma_separe`,
> `ETT.tex:2063–2068`)

**Which `ψ`.** The proof of `theo:geroch_sing` defines it: `ψ (x, t) = φ t x`, `φ` the complete flow of a
field given by `lem:vecteur`, up to a positive factor (l.1788–1791). It is constructed here
(`exists_vecteur_splitting`), and the equalities hold for the `ψ` of every causal flow
(`sigma_separe_of_flow`). For an arbitrary homeomorphism `Σ × ℝ ≃ₜ M` they can fail (reverse the time).

## The argument

* Completeness: `exists_complete_rescaling_continuous` (`Causal.Splitting`) on the field of
  `exists_vecteur`.
* At a regular point the orbit has future causal velocity in a flat chart, so its chords are future causal
  (`chord_le_of_hasDerivAt`: the timelike lemma for `γ + εσ(1, 0)`, `ε → 0`), hence `≤` in small open sets.
* At a singular point the field is tangent to the line, so the line carries an integral curve, and by
  uniqueness the orbit is in the line near that time (`eventually_mem_sing`); there `t` increases along
  it, and `≤` on the axis of a model follows `t` (`model_axis_le`). So an orbit which meets the singular
  locus lies in it (`forall_mem_sing`).
* A flow with causal orbits and no fixed point has inextensible orbits (`IsCausalFlow.of_causalCurveIn`).

## What is proved (no `sorry` in this file)

* **`exists_vecteur_isCausalFlow`**: a field `X` as in `lem:vecteur`, a smooth `f > 0`, and the complete
  flow of `f • X`, an `IsCausalFlow` which preserves the singular locus. **`exists_isCausalFlow`**: every
  Hausdorff, second countable `E_{≥0}`-manifold has a causal flow, with no causality condition.
* **`exists_splitting`**, `nonempty_homeomorph`: the « Moreover » and `lem:Sigma_separe`, with no flow
  assumed, on a causal `M`. `sigma_separe_of_flow`: the two equalities for the `ψ` of any causal flow.
* **`exists_vecteur_splitting`**: the same as the paper builds it, for the natural causality: one field
  as in `lem:vecteur`, its rescaled flow, and for every Cauchy surface the `ψ` of that flow.
* Instances with a singular point and a Cauchy surface: `flow_nonvacuous_e0`, `flow_nonvacuous_epi`.

## Hypothesis checklist

| paper | here |
|---|---|
| a singular flat spacetime | ✓ as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25`, which is the natural causality (`isAtlasCausality_of_isoChartsCover`); ⚠ weakened: connected not used |
| Hausdorff, second countable | ✓ carried |
| strongly causal (DEC-18); globally hyperbolic (`lem:Sigma_separe`) | ⚠ weakened: causal; the flow needs nothing |
| `Σ` a Cauchy surface | ✓ carried (DEC-14) |
| `ψ`, « the homeomorphism of `theo:geroch_sing` » | ✓ `ψ (x, t) = φ t x`, `φ` the flow; its existence is proved |

## SCOPE (disclosed)

* `ψ` is a homeomorphism, as the statement asks. The proof's « local diffeomorphism » is not claimed: `Σ`
  is a closed set here, with no smooth structure.
* The flow is causal, not chronal: with a BTZ point none is (`SingularFlatAxioms.not_isChronalFlow`).
* The equivalence (i) ⇔ (ii) ⇔ (iii) of `theo:geroch_sing` is not here (T-loc-singular-geroch).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Complex Manifold Bundle
open scoped ContDiff

universe u

namespace SingularSmooth

open MassAModelsInstance

/-! ### A curve of `E^{1,2}` with future causal velocity -/

/-- **The chord of a curve with future causal velocity is future causal**: apply the timelike chord
lemma to `γ(σ) + εσ(1, 0)` and let `ε → 0`. -/
theorem chord_le_of_hasDerivAt {γ w : ℝ → Minkowski 2} {s s' : ℝ} (hss' : s < s')
    (hγ : ∀ σ ∈ Icc s s', HasDerivAt γ (w σ) σ)
    (hw : ∀ σ ∈ Icc s s', Flat.IsFutureCausal (w σ) ∧ w σ ≠ 0) :
    ‖(γ s').2 - (γ s).2‖ ≤ (γ s').1 - (γ s).1 := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set δ := ε / (s' - s) with hδ
  have hss : 0 < s' - s := sub_pos.2 hss'
  have hδ0 : 0 < δ := div_pos hε hss
  have h := Flat.FlowField.chord_lt_of_hasDerivAt' (γ := fun σ => γ σ + (σ * δ) • ((1, 0) : Minkowski 2))
    (w := fun σ => w σ + δ • ((1, 0) : Minkowski 2)) hss' (fun σ hσ => ?_) (fun σ hσ => ?_)
  · have h2 : (s' - s) * δ = ε := by rw [hδ]; field_simp
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_zero, add_zero,
      smul_eq_mul, mul_one] at h
    nlinarith
  · refine (hγ σ hσ).add ?_
    have h1 : HasDerivAt (fun σ : ℝ => σ * δ) δ σ := by
      simpa using (hasDerivAt_id σ).mul_const δ
    exact h1.smul_const _
  · rw [Flat.FlowField.isFutureTimelike_iff]
    have h1 := futureCausal_ne_zero_iff.1 (hw σ hσ)
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, smul_zero, add_zero,
      smul_eq_mul, mul_one]
    linarith [h1.1]

/-! ### The singular line of a model -/

/-- On the axis of a model, `≤` in an open set follows the time along a segment of the axis. -/
theorem model_axis_le : ∀ (o : Option {κ : ℝ // 0 < κ}) (W : Opens (MassAModel o)) {t t' : ℝ},
    t ≤ t' → (∀ τ ∈ Icc t t', (modelCoord o).symm (τ, 0) ∈ W) →
      (massAModelCausality o).le W ((modelCoord o).symm (t, 0)) ((modelCoord o).symm (t', 0))
  | none, W, t, t', htt, hW => by
    have h1 : E0.causality.CausalCurveOn W (E0.axisLine ((t, 0) : E0)) 0 (t' - t) :=
      E0.axis_causalCurveOn _ W fun τ hτ => hW (t + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2 := h1.le_of_le le_rfl (sub_nonneg.2 htt) le_rfl
    have e1 : E0.axisLine ((t, 0) : E0) 0 = ((t, 0) : E0) := Prod.ext (add_zero t) rfl
    have e2 : E0.axisLine ((t, 0) : E0) (t' - t) = ((t', 0) : E0) :=
      Prod.ext (add_sub_cancel t t') rfl
    rw [e1, e2] at h2
    exact h2
  | some κ, W, t, t', htt, hW => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    have hs : ∀ τ : ℝ, (modelCoord (some κ)).symm (τ, 0) = ((τ, Cone.apex) : Massive κ.1) := fun τ =>
      (Homeomorph.symm_apply_eq _).2 (Prod.ext rfl (coneCoord_eq_zero.2 rfl).symm)
    have h1 : (massive κ.1).ChronalCurveOn W (fun τ => (τ, (Cone.apex : Cone κ.1))) t t' :=
      singLine_chronalCurveOn fun τ hτ => by
        have := hW τ hτ
        rwa [hs] at this
    rw [hs, hs]
    exact h1.causalCurveOn.le_of_le le_rfl htt le_rfl

/-- A change of coordinates translates the axis. -/
theorem AxisChange.symm_axis (h : AxisChange) (t : ℝ) :
    h.toHomeo.symm (t, 0) = (t - (h.toHomeo (0, 0)).1, 0) := by
  rw [Homeomorph.symm_apply_eq]
  have h1 := h.map_screw (t - (h.toHomeo (0, 0)).1) 1 norm_one (0, 0)
  simp only [zero_add, one_mul] at h1
  rw [h1]
  refine Prod.ext (by simp) ?_
  exact ((h.snd_eq_zero (0, 0)).2 rfl).symm

/-- The derivative of a curve from its Fréchet derivative `L ∘ (r ↦ r • u)`. -/
theorem hasDerivAt_of_comp_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F}
    {s : ℝ} {L : (ℝ × ℂ) →L[ℝ] F} {u : ℝ × ℂ}
    (h : HasFDerivAt g (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight u)) s) : HasDerivAt g (L u) s := by
  simpa using h.hasDerivAt

/-! ### The orbits of a future causal field, parallel to the singular lines -/

section Orbits

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {h : AxisChange}

omit [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] in
/-- The velocity of an integral curve, read by a coordinate map. -/
theorem hasDerivAt_comp_of_hasMFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ : ℝ → M} {s : ℝ} {v : TangentSpace 𝓘(ℝ, ℝ × ℂ) (γ s)} {b : M → F}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight v))
    (hb : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) b (γ s)) :
    HasDerivAt (fun σ => b (γ σ)) (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) b (γ s) v : F) s := by
  exact hasDerivAt_of_comp_smulRight (F := F) (g := fun σ => b (γ σ))
    (L := (mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, F) b (γ s) : (ℝ × ℂ) →L[ℝ] F)) (u := (v : ℝ × ℂ))
    (HasMFDerivAt.comp s hb.hasMFDerivAt hγ).hasFDerivAt

/-- A flat chart is differentiable on its source. -/
theorem mdifferentiableAt_flat (hat : atlas (ℝ × ℂ) M = smoothAtlas M h)
    {e : OpenPartialHomeomorph M (Minkowski 2)} (he : e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M)
    {x : M} (hx : x ∈ e.source) : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, Minkowski 2) e x := by
  have ha : flatChart e ∈ atlas (ℝ × ℂ) M := hat ▸ Or.inl ⟨e, he, rfl⟩
  obtain ⟨L, hL, -⟩ := hasMFDerivAt_of_compatAt ha (by rwa [flatChart_source])
    (compatAt_planeCoord e x).symm
  exact hL.mdifferentiableAt

/-- **At a singular point the orbit stays in the singular line for a while**: the field is tangent to
the line, so the line carries an integral curve, and integral curves are unique. -/
theorem eventually_mem_sing (hat : atlas (ℝ × ℂ) M = smoothAtlas M h)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hw : haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
      ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent 1
        (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)))
    (hv : ∀ x, IsFutureParallel h x (w x)) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {t₀ : ℝ}
    (h0 : γ t₀ ∈ Sing (Flat.isom 2) (Minkowski 2) M) :
    ∀ᶠ t in 𝓝 t₀, γ t ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  set x := γ t₀ with hx
  set c := chartAt (ℝ × ℂ) x with hc
  have hxc : x ∈ c.source := mem_chart_source _ x
  have hcA : c ∈ atlas (ℝ × ℂ) M := chart_mem_atlas _ x
  have hc' : c ∈ smoothAtlas M h := hat ▸ hcA
  obtain ⟨o, f, ho, hf, hcf⟩ : ∃ (o : Option {κ : ℝ // 0 < κ})
      (f : OpenPartialHomeomorph M (MassAModel o)), o ≠ some twoPi ∧
        IsAEChart (Flat.isom 2) (Minkowski 2) f ∧ c = modelChart h f := by
    rcases hc' with ⟨e, he, hce⟩ | h1
    · rw [hce, flatChart_source] at hxc
      exact absurd (mem_support.2 ⟨e, he, hxc⟩) h0
    · exact h1
  have hsing : ∀ y ∈ c.source, y ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (c y).2 = 0 := fun y hy => by
    rw [hcf] at hy ⊢
    rw [modelChart_source] at hy
    exact mem_sing_iff_modelChart h ho hf hy
  have hx2 : (c x).2 = 0 := (hsing x hxc).1 h0
  obtain ⟨hE1, hE2, hE3, hE4⟩ := Causal.ODEFlow.extChartAt_self_facts (E := ℝ × ℂ) x
  -- the field on the line, in the chart
  set g : ℝ → ℝ := fun τ => (Causal.ODEFlow.chartField w x (τ, 0)).1 with hg
  have hxT : ((c x).1, (0 : ℂ)) ∈ c.target := by
    have := c.map_source hxc
    rwa [show c x = ((c x).1, (0 : ℂ)) from Prod.ext rfl hx2] at this
  have hfield : ∀ τ : ℝ, (τ, (0 : ℂ)) ∈ c.target →
      Causal.ODEFlow.chartField w x (τ, 0) = (g τ, (0 : ℂ)) := by
    intro τ hτ
    refine Prod.ext rfl ?_
    set y := c.symm (τ, 0) with hy
    have hys : y ∈ c.source := c.map_target hτ
    have hyS : y ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
      rw [hsing y hys, hy, c.right_inv hτ]
    have h1 := (hv y).2 hyS o f hf (by rw [hcf, modelChart_source] at hys; exact hys)
    rw [← hcf, hc, mfderiv_chartAt_eq_tangentCoordChange hys] at h1
    have h2 : Causal.ODEFlow.chartField w x (τ, 0) =
        tangentCoordChange 𝓘(ℝ, ℝ × ℂ) y x y (w y) := by
      unfold Causal.ODEFlow.chartField
      rw [hE2]
    rw [h2]
    exact h1.2
  have hgd : ContDiffAt ℝ 1 g (c x).1 := by
    have h1 := Causal.ODEFlow.contDiffOn_chartField hw x
    rw [hE4] at h1
    have h2 : ContDiffAt ℝ 1 (Causal.ODEFlow.chartField w x) ((c x).1, (0 : ℂ)) :=
      h1.contDiffAt (c.open_target.mem_nhds hxT)
    have h3 : ContDiffAt ℝ 1 (fun τ : ℝ => ((τ, (0 : ℂ)) : ℝ × ℂ)) (c x).1 :=
      contDiffAt_id.prodMk contDiffAt_const
    have h4 : ContDiffAt ℝ 1 (fun τ : ℝ => Causal.ODEFlow.chartField w x (τ, 0)) (c x).1 :=
      ContDiffAt.comp (g := Causal.ODEFlow.chartField w x) (c x).1 h2 h3
    exact h4.fst
  obtain ⟨τ, hτ0, ε, hε, hτ⟩ :=
    hgd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hIoo : Ioo (t₀ - ε) (t₀ + ε) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hτc : ContinuousAt (fun t => ((τ t, (0 : ℂ)) : ℝ × ℂ)) t₀ :=
    ((hτ t₀ ⟨by linarith, by linarith⟩).continuousAt).prodMk continuousAt_const
  have hτT : ∀ᶠ t in 𝓝 t₀, ((τ t, (0 : ℂ)) : ℝ × ℂ) ∈ c.target :=
    hτc.eventually_mem (c.open_target.mem_nhds (by rw [hτ0]; exact hxT))
  -- the integral curve carried by the line
  have hβ : IsMIntegralCurveAt ((extChartAt 𝓘(ℝ, ℝ × ℂ) x).symm ∘ fun t => ((τ t, (0 : ℂ)) : ℝ × ℂ))
      w t₀ := by
    filter_upwards [hτT, hIoo] with t h1 h2
    refine Causal.ODEFlow.hasMFDerivAt_symm_comp ?_ (by rw [hE4]; exact h1)
    rw [hfield _ h1]
    exact (hτ t h2).prodMk (hasDerivAt_const t (0 : ℂ))
  have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (t₀ := t₀)
    (hw.contMDiffAt) (hγ.isMIntegralCurveAt t₀) hβ (by
      show x = (extChartAt 𝓘(ℝ, ℝ × ℂ) x).symm (τ t₀, 0)
      rw [hE2, hτ0, show ((c x).1, (0 : ℂ)) = c x from Prod.ext rfl hx2.symm]
      exact (c.left_inv hxc).symm)
  filter_upwards [heq, hτT] with t h1 h2
  rw [h1]
  show (extChartAt 𝓘(ℝ, ℝ × ℂ) x).symm (τ t, 0) ∈ _
  rw [hE2, hsing _ (c.map_target h2), c.right_inv h2]

/-- **An orbit which meets the singular locus stays in it.** -/
theorem forall_mem_sing (hat : atlas (ℝ × ℂ) M = smoothAtlas M h)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hw : haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
      ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent 1
        (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)))
    (hv : ∀ x, IsFutureParallel h x (w x)) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {t₀ : ℝ}
    (h0 : γ t₀ ∈ Sing (Flat.isom 2) (Minkowski 2) M) (t : ℝ) :
    γ t ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).1
  have hcl : IsClopen (γ ⁻¹' Sing (Flat.isom 2) (Minkowski 2) M) :=
    ⟨(isOpen_reg (Flat.isom 2) (Minkowski 2) M).isClosed_compl.preimage hcont,
      isOpen_iff_mem_nhds.2 fun s hs => eventually_mem_sing hat hw hv hγ hs⟩
  have := hcl.eq_univ ⟨t₀, h0⟩
  exact this.ge (mem_univ t)

/-- **The orbits are causal curves**, for the natural causality. At a regular point, in a flat chart,
by the chord lemma; at a singular point the orbit runs along the line, towards the future. -/
theorem causalCurveOn_of_isMIntegralCurve (hat : atlas (ℝ × ℂ) M = smoothAtlas M h)
    (hcov : SFALocal.MassACovered M) {C : Causality M}
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hw : haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
      ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent 1
        (fun x => (⟨x, w x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)))
    (hv : ∀ x, IsFutureParallel h x (w x)) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (a b : ℝ) :
    C.CausalCurveOn ⊤ γ a b := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).1
  refine ⟨fun _ _ => trivial, fun t _ N _ htN => ?_⟩
  by_cases ht : γ t ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hte⟩ := mem_support.1 ht
    set U : Opens M := N ⊓ chartSource e
    have hU : U ≤ chartSource e := inf_le_right
    have htU : γ t ∈ U := ⟨htN, hte⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (chartImage e U).isOpen _
      (mem_chartImage_of_mem hte htU)
    have hO : IsOpen (γ ⁻¹' ((e.source ∩ e ⁻¹' Metric.ball (e (γ t)) ρ) ∩ U)) :=
      ((e.isOpen_inter_preimage Metric.isOpen_ball).inter U.isOpen).preimage hcont
    have htO : t ∈ γ ⁻¹' ((e.source ∩ e ⁻¹' Metric.ball (e (γ t)) ρ) ∩ U) :=
      ⟨⟨hte, Metric.mem_ball_self hρ⟩, htU⟩
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds htO)
    refine ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ?_⟩
    have hIcc : ∀ σ ∈ Icc s s', γ σ ∈ (e.source ∩ e ⁻¹' Metric.ball (e (γ t)) ρ) ∩ U :=
      fun σ hσ => hsub ⟨h1.trans_le hσ.1, hσ.2.trans_lt h3⟩
    have hs := hIcc s (left_mem_Icc.2 h2.le)
    have hs' := hIcc s' (right_mem_Icc.2 h2.le)
    have hchord := chord_le_of_hasDerivAt (γ := fun σ => e (γ σ)) h2
      (fun σ hσ => hasDerivAt_comp_of_hasMFDerivAt (hγ σ)
        (mdifferentiableAt_flat hat he (hIcc σ hσ).1.1))
      fun σ hσ => (hv (γ σ)).1 e he (hIcc σ hσ).1.1
    set V : Opens (Minkowski 2) := ⟨Metric.ball (e (γ t)) ρ, Metric.isOpen_ball⟩
    have hle : (minkowski 2).le V (e (γ s)) (e (γ s')) :=
      (Flat.le_iff_of_convex (V := V) (convex_ball _ _)).2
        ⟨hs.1.2, hs'.1.2, minkowski_le_top_iff.2 hchord⟩
    have hle' : (minkowski 2).le (chartImage e U) (e (γ s)) (e (γ s')) :=
      (minkowski 2).le_mono (show V ≤ chartImage e U from hball) hle
    exact C.le_mono inf_le_left ((hC.1 e he U hU (γ s) hs.2 (γ s') hs'.2).1.2 hle')
  · obtain ⟨o, f, ho, hf, htf⟩ := exists_modelChart_of_mem_sing hcov ht
    have haA : modelChart h f ∈ atlas (ℝ × ℂ) M := hat ▸ Or.inr ⟨o, f, ho, hf, rfl⟩
    set U : Opens M := N ⊓ chartSource f
    have hU : U ≤ chartSource f := inf_le_right
    have htU : γ t ∈ U := ⟨htN, htf⟩
    set k := (h.toHomeo (0, 0)).1 with hk
    -- the points of the line, read in the model
    have hread : ∀ y ∈ f.source, y ∈ Sing (Flat.isom 2) (Minkowski 2) M →
        f y = (modelCoord o).symm ((modelChart h f y).1 - k, 0) := by
      intro y hy hyS
      have h2 := (mem_sing_iff_modelChart h ho hf hy).1 hyS
      rw [← h.symm_axis, ← h2, Prod.mk.eta, modelChart_apply, Homeomorph.symm_apply_apply,
        Homeomorph.symm_apply_apply]
    set τ : ℝ → ℝ := fun σ => (modelChart h f (γ σ)).1 with hτ
    have hline : Continuous fun r : ℝ => (modelCoord o).symm (r - k, 0) :=
      (modelCoord o).symm.continuous.comp (by fun_prop)
    have hP : (fun r : ℝ => (modelCoord o).symm (r - k, 0)) ⁻¹' (chartImage f U) ∈ 𝓝 (τ t) := by
      refine hline.continuousAt.preimage_mem_nhds ((chartImage f U).isOpen.mem_nhds ?_)
      show (modelCoord o).symm (τ t - k, 0) ∈ chartImage f U
      rw [← hread (γ t) htf ht]
      exact mem_chartImage_of_mem htf htU
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hP
    have hτc : ContinuousAt τ t := by
      have hm : γ t ∈ (modelChart h f).source := by rwa [modelChart_source]
      exact continuousAt_fst.comp
        (((modelChart h f).continuousAt hm).comp hcont.continuousAt)
    have hO : ∀ᶠ σ in 𝓝 t, (γ σ ∈ U ∧ γ σ ∈ Sing (Flat.isom 2) (Minkowski 2) M) ∧
        τ σ ∈ Metric.ball (τ t) ρ :=
      ((hcont.continuousAt.eventually_mem (U.isOpen.mem_nhds htU)).and
        (eventually_mem_sing hat hw hv hγ ht)).and (hτc.eventually_mem (Metric.ball_mem_nhds _ hρ))
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
    refine ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ?_⟩
    have hIcc : ∀ σ ∈ Icc s s', (γ σ ∈ U ∧ γ σ ∈ Sing (Flat.isom 2) (Minkowski 2) M) ∧
        τ σ ∈ Metric.ball (τ t) ρ := fun σ hσ => hsub ⟨h1.trans_le hσ.1, hσ.2.trans_lt h3⟩
    have hs := hIcc s (left_mem_Icc.2 h2.le)
    have hs' := hIcc s' (right_mem_Icc.2 h2.le)
    -- the time increases
    have hder : ∀ σ ∈ Icc s s', ∃ v, 0 < v ∧ HasDerivAt τ v σ := by
      intro σ hσ
      obtain ⟨⟨hσU, hσS⟩, -⟩ := hIcc σ hσ
      have hm : γ σ ∈ (modelChart h f).source := by rw [modelChart_source]; exact hU hσU
      have h4 := hasDerivAt_comp_of_hasMFDerivAt (hγ σ)
        (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ × ℂ)) haA hm)
      exact ⟨_, ((hv (γ σ)).2 hσS o f hf (hU hσU)).1, h4.fst⟩
    have hmono : τ s ≤ τ s' := by
      choose! v hv0 hvd using hder
      refine (monotoneOn_of_deriv_nonneg (convex_Icc s s')
        (fun σ hσ => (hvd σ hσ).continuousAt.continuousWithinAt)
        (fun σ hσ => (hvd σ (interior_subset hσ)).differentiableAt.differentiableWithinAt)
        fun σ hσ => ?_) (left_mem_Icc.2 h2.le) (right_mem_Icc.2 h2.le) h2.le
      rw [(hvd σ (interior_subset hσ)).deriv]
      exact (hv0 σ (interior_subset hσ)).le
    have hle : (massAModelCausality o).le (chartImage f U) (f (γ s)) (f (γ s')) := by
      rw [hread _ (hU hs.1.1) hs.1.2, hread _ (hU hs'.1.1) hs'.1.2]
      refine model_axis_le o _ (by linarith) fun r hr => ?_
      have hr' : r + k ∈ Metric.ball (τ t) ρ :=
        (convex_ball (τ t) ρ).ordConnected.out hs.2 hs'.2
          ⟨by have := hr.1; linarith, by have := hr.2; linarith⟩
      have h5 : (modelCoord o).symm (r + k - k, 0) ∈ chartImage f U := hball hr'
      rwa [add_sub_cancel_right] at h5
    exact C.le_mono inf_le_left ((hC.2.1 o f hf U hU (γ s) hs.1.1 (γ s') hs'.1.1).1.2 hle)

/-- **The orbits are not constant.** -/
theorem exists_ne_of_isMIntegralCurve (hat : atlas (ℝ × ℂ) M = smoothAtlas M h)
    (hcov : SFALocal.MassACovered M) {w : (x : M) → TangentSpace 𝓘(ℝ, ℝ × ℂ) x}
    (hv : ∀ x, IsFutureParallel h x (w x)) {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) (t₀ : ℝ) :
    ∃ t, γ t ≠ γ t₀ := by
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  by_contra hcon
  push Not at hcon
  by_cases hx : γ t₀ ∈ Reg (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    have h1 := hasDerivAt_comp_of_hasMFDerivAt (hγ t₀) (mdifferentiableAt_flat hat he hxe)
    simp only [hcon] at h1
    exact ((hv (γ t₀)).1 e he hxe).2 (h1.unique (hasDerivAt_const t₀ _))
  · obtain ⟨o, f, ho, hf, hxf⟩ := exists_modelChart_of_mem_sing hcov hx
    have haA : modelChart h f ∈ atlas (ℝ × ℂ) M := hat ▸ Or.inr ⟨o, f, ho, hf, rfl⟩
    have h1 := hasDerivAt_comp_of_hasMFDerivAt (hγ t₀)
      (mdifferentiableAt_atlas (I := 𝓘(ℝ, ℝ × ℂ)) haA (by rwa [modelChart_source]))
    simp only [hcon] at h1
    have h2 := ((hv (γ t₀)).2 hx o f hf hxf).1
    rw [h1.unique (hasDerivAt_const t₀ _)] at h2
    exact lt_irrefl _ h2

end Orbits

/-! ### The flow, the « Moreover » of `theo:geroch_sing`, `lem:Sigma_separe` -/

section Flow

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {C : Causality M}

/-- A causality with an isomorphic chart at each point is the natural one, for which every chart is an
isomorphism (every `Causality` is absolutely minimal, DEC-167). -/
theorem isAtlasCausality_of_isoChartsCover
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality := by
  obtain ⟨C', hC', -, huniq⟩ :=
    EModelsBPrime.massA_causalite_models (SFALocal.massACovered_of_isoChartsCover hC)
  rwa [huniq C C.absolutelyMinimal hC]

/-- **The complete flow of a future causal field** (`ETT.tex:1788–1789`): on a Hausdorff, second
countable `E_{≥0}`-manifold there are a smooth field `X` as in `exists_vecteur`, a smooth `f > 0`, and
a flow `φ` of `M` whose orbits are the integral curves of `f • X`, defined for all times; the orbits
are inextensible causal curves and none is constant (`IsCausalFlow`); and an orbit which meets the
singular locus lies in it. -/
theorem exists_vecteur_isCausalFlow [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (h : AxisChange) :
    letI := smoothStructure (SFALocal.massACovered_of_isoChartsCover hC) h
    haveI := isManifold_infty (SFALocal.massACovered_of_isoChartsCover hC) h
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ (X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℂ); ℝ × ℂ, (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)⟯)
      (f : C^∞⟮𝓘(ℝ, ℝ × ℂ), M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : Flow ℝ M),
      (∀ x : M, X x ≠ 0 ∧ IsFutureParallel h x (X x)) ∧ (∀ x, 0 < f x) ∧
      (∀ x, IsMIntegralCurve (fun t => φ t x) fun y => f y • X y) ∧ C.IsCausalFlow φ ∧
      ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, ∀ t,
        φ t x ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
  have hcov := SFALocal.massACovered_of_isoChartsCover hC
  letI := smoothStructure hcov h
  haveI := isManifold_infty hcov h
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ℝ × ℂ) M
  obtain ⟨X, hX⟩ := exists_section_isFutureParallel (M := M) (h := h) rfl
  obtain ⟨f, hf, Φ, h0, hΦ, hcont⟩ := exists_complete_rescaling_continuous X
  have hw : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent 1
      (fun x => (⟨x, f x • X x⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) M)) :=
    (f.contMDiff.smul_section X.contMDiff).of_le (by norm_cast)
  obtain ⟨φ, hφ⟩ := exists_flow_of_isMIntegralCurve hw h0 hΦ hcont
  have hint : ∀ x, IsMIntegralCurve (fun t => φ t x) fun y => f y • X y := fun x => by
    have : (fun t => φ t x) = fun t => Φ t x := funext fun t => hφ t x
    rw [this]; exact hΦ x
  have hv : ∀ x, IsFutureParallel h x (f x • X x) := fun x => (hX x).smul (hf x)
  have hatlas := isAtlasCausality_of_isoChartsCover hC
  have hcurve : ∀ x, C.CausalCurveIn ⊤ univ (fun t => φ t x) := fun x =>
    ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ =>
      causalCurveOn_of_isMIntegralCurve (h := h) rfl hcov hatlas hw hv (hint x) a b⟩
  have hns : ∀ x, ∃ t, φ t x ≠ x := fun x => by
    obtain ⟨t, ht⟩ := exists_ne_of_isMIntegralCurve (h := h) rfl hcov hv (hint x) 0
    exact ⟨t, by simpa [Flow.map_zero_apply] using ht⟩
  refine ⟨X, f, φ, fun x => ⟨(hX x).ne_zero hcov, hX x⟩, hf, hint,
    Causality.IsCausalFlow.of_causalCurveIn hcurve hns, fun x hx t => ?_⟩
  exact forall_mem_sing (h := h) rfl hw hv (hint x) (t₀ := 0)
    (by simpa [Flow.map_zero_apply] using hx) t

/-- **Every Hausdorff, second countable `E_{≥0}`-manifold has a complete causal flow.** No causality
condition on `M`. -/
theorem exists_isCausalFlow [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    ∃ φ : Flow ℝ M, C.IsCausalFlow φ := by
  obtain ⟨-, -, φ, -, -, -, hφ, -⟩ := exists_vecteur_isCausalFlow hC AxisChange.refl
  exact ⟨φ, hφ⟩

/-- The « Moreover » of `theo:geroch_sing` (`ETT.tex:1778`) and `lem:Sigma_separe` (`ETT.tex:2062`),
**with no flow assumed**: at a causal, Hausdorff, second countable `E_{≥0}`-manifold with a Cauchy
surface `S` there is a causal flow `φ` for which `ψ (x, t) = φ t x` is a homeomorphism `S × ℝ ≃ₜ M`,
`J⁺(S) = ψ(S × ℝ₊)`, `J⁻(S) = ψ(S × ℝ₋)`, both closed, meeting in `S`, and `J⁺(S)` is a neighbourhood
of each of its points outside `S`. -/
theorem exists_splitting [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal)
    {S : Set M} (hS : C.IsCauchySurface S) :
    ∃ φ : Flow ℝ M, C.IsCausalFlow φ ∧ ∃ ψ : S × ℝ ≃ₜ M,
      (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) ∧ C.IsCauchySplitting S ψ ∧
      C.Jplus ⊤ S = ψ '' (univ ×ˢ Ici 0) ∧ C.Jminus ⊤ S = ψ '' (univ ×ˢ Iic 0) ∧
      IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) ∧ C.Jplus ⊤ S ∩ C.Jminus ⊤ S = S ∧
      ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y := by
  obtain ⟨φ, hφ⟩ := exists_isCausalFlow hC
  exact ⟨φ, hφ, SingularRowsSplitting.exists_sigma_separe_of_isCausalFlow C.absolutelyMinimal hC hc hφ hS⟩

/-- The « Moreover » as printed: `M` is homeomorphic to `S × ℝ`. -/
theorem nonempty_homeomorph [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal)
    {S : Set M} (hS : C.IsCauchySurface S) : Nonempty (S × ℝ ≃ₜ M) := by
  obtain ⟨-, -, ψ, -⟩ := exists_splitting hC hc hS
  exact ⟨ψ⟩

/-- `lem:Sigma_separe` for the homeomorphism `ψ` of **any** causal flow: its two equalities. -/
theorem sigma_separe_of_flow [T2Space M] [SecondCountableTopology M]
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal)
    {S : Set M} (hS : C.IsCauchySurface S) :
    ∀ φ : Flow ℝ M, C.IsCausalFlow φ → ∀ ψ : S × ℝ ≃ₜ M, (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) →
      C.Jplus ⊤ S = ψ '' (univ ×ˢ Ici 0) ∧ C.Jminus ⊤ S = ψ '' (univ ×ˢ Iic 0) :=
  fun _ hφ _ hψ =>
    let h := SingularRowsSplitting.sigma_separe_of_isCausalFlow C.absolutelyMinimal hC hc hφ hS hψ
    ⟨h.1, h.2.1⟩

/-- **`lem:Sigma_separe` with the `ψ` the paper builds** (`ETT.tex:1788–1791, 2062–2068`), for the natural
causality: one field `X` as in `lem:vecteur`, a smooth `f > 0` and the complete flow `φ` of `f • X`; and,
when `M` is causal, for every Cauchy surface `S` the map `ψ (x, t) = φ t x` is a homeomorphism
`S × ℝ ≃ₜ M` with the two equalities and the « In particular ». -/
theorem exists_vecteur_splitting [T2Space M] [SecondCountableTopology M] (hcov : SFALocal.MassACovered M)
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) :
    letI := smoothStructure hcov AxisChange.refl
    haveI := isManifold_infty hcov AxisChange.refl
    haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) 1 M := IsManifold.of_le (n := ∞) (by norm_cast)
    ∃ (X : Cₛ^∞⟮𝓘(ℝ, ℝ × ℂ); ℝ × ℂ, (TangentSpace 𝓘(ℝ, ℝ × ℂ) : M → Type _)⟯)
      (f : C^∞⟮𝓘(ℝ, ℝ × ℂ), M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : Flow ℝ M),
      (∀ x : M, X x ≠ 0 ∧ IsFutureParallel AxisChange.refl x (X x)) ∧ (∀ x, 0 < f x) ∧
      (∀ x, IsMIntegralCurve (fun t => φ t x) fun y => f y • X y) ∧
      (C.IsCausal → ∀ S : Set M, C.IsCauchySurface S → ∃ ψ : S × ℝ ≃ₜ M,
        (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) ∧
        C.Jplus ⊤ S = ψ '' (univ ×ˢ Ici 0) ∧ C.Jminus ⊤ S = ψ '' (univ ×ˢ Iic 0) ∧
        IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) ∧ C.Jplus ⊤ S ∩ C.Jminus ⊤ S = S ∧
        ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y) := by
  obtain ⟨hmin, hC'⟩ := SFALocal.of_isAtlasCausalityDEC25 hcov hC
  obtain ⟨X, f, φ, hX, hf, hint, hφ, -⟩ := exists_vecteur_isCausalFlow hC' AxisChange.refl
  refine ⟨X, f, φ, hX, hf, hint, fun hc S hS => ?_⟩
  obtain ⟨ψ, h1, -, h2⟩ := SingularRowsSplitting.exists_sigma_separe_of_isCausalFlow hmin hC' hc hφ hS
  exact ⟨ψ, h1, h2⟩

end Flow

/-! ### Instances -/

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- **`E₀`**, with its BTZ line, has a Cauchy surface and every hypothesis of `exists_splitting`; the
splitting out of it. -/
theorem flow_nonvacuous_e0 : (SFALocal.sing E0 0).Nonempty ∧ ∃ S : Set E0,
    E0.causality.IsCauchySurface S ∧ ∃ φ : Flow ℝ E0, E0.causality.IsCausalFlow φ ∧
      ∃ ψ : S × ℝ ≃ₜ E0, (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) ∧
        E0.causality.IsCauchySplitting S ψ := by
  obtain ⟨hmin, hC, -, hne⟩ := SFALocal.nonvacuous_e0
  obtain ⟨S, hS⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii hmin hC E0.globallyHyperbolic
  obtain ⟨φ, hφ, ψ, h1, h2, -⟩ := exists_splitting hC E0.isCausal hS
  exact ⟨hne, S, hS, φ, hφ, ψ, h1, h2⟩

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- The same for **`E_π`**, with its massive line. -/
theorem flow_nonvacuous_epi : (SFALocal.sing (Massive Real.pi) Real.pi).Nonempty ∧
    ∃ S : Set (Massive Real.pi), (massive Real.pi).IsCauchySurface S ∧
      ∃ φ : Flow ℝ (Massive Real.pi), (massive Real.pi).IsCausalFlow φ ∧
        ∃ ψ : S × ℝ ≃ₜ Massive Real.pi, (∀ (x : S) (t : ℝ), ψ (x, t) = φ t x) ∧
          (massive Real.pi).IsCauchySplitting S ψ := by
  haveI : SecondCountableTopology (Massive Real.pi) := vecteur_nonvacuous_epi.2.1
  obtain ⟨hmin, hC, -, hne, -⟩ := SFALocal.nonvacuous_epi
  obtain ⟨S, hS⟩ := SingularRowsGeroch.geroch_sing_i_imp_iii hmin hC massive_globallyHyperbolic
  obtain ⟨φ, hφ, ψ, h1, h2, -⟩ := exists_splitting hC massive_globallyHyperbolic.1 hS
  exact ⟨hne, S, hS, φ, hφ, ψ, h1, h2⟩

end WitnessEPi

end SingularSmooth

end Causal
