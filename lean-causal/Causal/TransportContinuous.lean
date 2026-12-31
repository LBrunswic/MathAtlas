import Causal.Cone.DominatingInvariants
import Causal.Cone.Pullback
import Causal.Ode.Transport

/-!
# Transport by a velocity which is only continuous

Target `T-loc-transport-continuous` (`programme/roadmap.toml`). **No label is marked**: no label of `ETT.tex`. Lecture notes: the remark on
the causality of the equation in `lectures/ett/14-ode.tex`, section « A bound on the speed », `ex:transport` of `lectures/ett/15-determination.tex`,
and `lectures/ett/16-dominating.tex`.

> For $E=\R^n$, the causality of the equation is that of the closed cone field $C(t,x)=\{\lambda(1,f(t,x)):\lambda>0\}$, with the empty open
> cone field inside it […]. This has a meaning if $f$ is only continuous, when there may be several solutions with the same
> initial condition. The causal curves are then the curves $s\mapsto(\tau(s),\xi(\tau(s)))$, where $\xi$ is a solution and $\tau$ is locally
> Lipschitz and non-decreasing; […]. So, for $p\neq q$, $p\leq_Uq$ if and only if one of the solutions goes from $p$ to $q$ in $U$.

## What is proved

The domination is that of `Causal.Cone.DominatingInvariants`, for any closed cone field with no full and no empty fibre, on a manifold: it has
the equations `Causality.invariants`, `Causality.continuousInvariants` and `ConePair.annihilated`, and the proof.

**For the half-lines of `(1, f)`**, `Ω` open in `ℝ × E`, `f` continuous on `Ω`:

* `halfLineField Ω f hf`: the closed cone field `{k (1, f p) : k > 0}` on `Ω`; its fibres are regular and not empty; `halfLinePair`: with no
  timelike vector.
* **`isLipCurve_halfLine_iff`**: its causal curves are, up to the parameter, the solutions of `x' = f(t, x)`.
  **`halfLinePair_le_iff`**: `p ≤_U q` iff a solution goes from `p` to `q` in `U`.
* `halfLinePair_causality_eq`: if `f` is locally Lipschitz in `x`, this is the causality `Causal.Ode.causality` of the equation: the first
  sentence of the remark. `continuousInvariants_halfLine_eq`: and the equation is `Causal.Ode.transport`.
* **`dominatesEquation_halfLine`**, `dominatesEquation_halfLine_annihilated`: the domination, for the continuous functions which are constant along
  the solutions, and for the `u` of class `C¹` with `∂ₜu + f · ∇ₓu = 0` (`mem_annihilated_halfLine_iff`).
* `mem_invariants_halfLine_iff_fderiv`: a differentiable `u` is constant along the solutions iff `∂ₜu + f · ∇ₓu = 0`.

## Hypothesis checklist

| the target | here |
|---|---|
| `E` of finite dimension | ✓ for the domination; not used for the causal curves (any normed space) |
| `Ω` open in `ℝ × E`, `f` continuous | ✓ `ContinuousOn f Ω` |
| `u` continuous | ⚠ weakened: not used for the domination |
| `u` of class `C¹` constant along the curves | ⚠ weakened: `u` differentiable (`mem_invariants_halfLine_iff_fderiv`) |

## SCOPE (disclosed)

* Nothing on the solutions in the sense of distributions, nor on the slowest dominating causality.
* The examples, with several curves through an event, are in `Causal.Model.TransportContinuous`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Type w}

/-! ### The curves of an open set of a normed space -/

section OpenSet

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Opens V}

/-- A tangent vector of an open set of a normed space, as a vector. -/
def openVec (z : TangentBundle 𝓘(ℝ, V) W) : V := z.2

theorem continuous_openVec : Continuous (openVec : TangentBundle 𝓘(ℝ, V) W → V) := by
  have h := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := W)).continuous_tangentMap le_rfl
  have h2 := continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous.comp h)
  exact h2.congr fun z => mfderiv_subtype_val_apply W z.1 z.2

/-- The velocity of a curve of an open set is the derivative. -/
theorem hasDerivAt_val_of_mdifferentiableAt {γ : ℝ → W} {t : ℝ} (h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t) :
    HasDerivAt (fun t => (γ t : V)) (openVec (vel V γ t)) t := by
  have h1 := (contMDiff_subtype_val (I := 𝓘(ℝ, V)) (n := 1) (U := W)).mdifferentiable one_ne_zero (γ t)
  have h2 := (mdifferentiableAt_iff_differentiableAt.1 (h1.comp t h)).hasDerivAt
  have h3 := vel_comp h1 h
  rw [vel_eq_of_hasDerivAt h2] at h3
  have h4 : deriv (Subtype.val ∘ γ) t = openVec (vel V γ t) :=
    (congrArg (fun z : TangentBundle 𝓘(ℝ, V) V => tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V) z |>.2) h3).trans
      (mfderiv_subtype_val_apply W (γ t) (openVec (vel V γ t)))
  rw [h4] at h2
  exact h2

theorem mdifferentiableAt_of_hasDerivAt_val {γ : ℝ → W} {t : ℝ} {w : V} (h : HasDerivAt (fun t => (γ t : V)) w t) :
    MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) γ t := by
  set e := chartAt V (γ t) with he
  have hcoe : ∀ x : W, e x = (x : V) := fun _ => rfl
  have hs : γ t ∈ e.source := mem_chart_source V _
  have h1 : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) e.symm (γ t : V) :=
    (contMDiffAt_chart_symm (M := W) (y := γ t) (by rw [← hcoe]; exact e.map_source hs)).mdifferentiableAt one_ne_zero
  refine (h1.comp t h.differentiableAt.mdifferentiableAt).congr_of_eventuallyEq ?_
  have hc : ContinuousAt γ t := Topology.IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt
  filter_upwards [hc (e.open_source.mem_nhds hs)] with s hs'
  exact (e.left_inv hs').symm

/-- **The curves of an open set `W` of a normed space**: locally Lipschitz, with derivative in `S` almost everywhere. -/
theorem isLipCurve_opens_iff {S : Set (TangentBundle 𝓘(ℝ, V) W)} {U : Set W} {γ : ℝ → W} {a b : ℝ} :
    IsLipCurve S U γ a b ↔ a ≤ b ∧ (∀ t ∈ Icc a b, γ t ∈ U) ∧ LocallyLipschitzOn (Icc a b) (fun t => (γ t : V)) ∧
      ∀ᵐ t : ℝ, t ∈ Ioo a b → ∃ w : V, HasDerivAt (fun t => (γ t : V)) w t ∧ (⟨γ t, w⟩ : TangentBundle 𝓘(ℝ, V) W) ∈ S := by
  constructor
  · intro h
    refine ⟨h.le, h.mem, fun t ht => (h.lip t ht).2, h.vel_mem.mono fun t h ht => ?_⟩
    exact ⟨_, hasDerivAt_val_of_mdifferentiableAt (h ht).1, (h ht).2⟩
  · rintro ⟨hab, hU, hl, hd⟩
    refine ⟨hab, hU, fun t ht => ⟨?_, hl ht⟩, hd.mono fun t h ht => ?_⟩
    · exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2 (hl.continuousOn t ht)
    · obtain ⟨w, h1, h2⟩ := h ht
      have h3 := mdifferentiableAt_of_hasDerivAt_val h1
      have h4 : openVec (vel V γ t) = w := (hasDerivAt_val_of_mdifferentiableAt h3).unique h1
      refine ⟨h3, ?_⟩
      rw [← h4] at h2
      exact h2

end OpenSet

/-! ### The half-lines of `(1, f)` -/

section HalfLine

variable {Ω : Opens (ℝ × E)} {f : ℝ × E → E}

/-- **The half-lines of `(1, f)`**, `f` continuous on the open set `Ω` of `ℝ × E`: the closed cone field `{k (1, f p) : k > 0}` on `Ω`
(`mem_halfLineField_iff`). -/
def halfLineField (Ω : Opens (ℝ × E)) (f : ℝ × E → E) (hf : ContinuousOn f Ω) : ClosedConeField (ℝ × E) Ω where
  carrier := {z | 0 < (openVec z).1 ∧ (openVec z).2 = (openVec z).1 • f z.1}
  isCone p := by
    refine ⟨fun k v hk hv => ⟨mul_pos hk hv.1, ?_⟩, fun v w hv hw => ⟨add_pos hv.1 hw.1, ?_⟩⟩
    · exact (congrArg (k • ·) hv.2).trans (smul_smul _ _ _)
    · exact (congrArg₂ (· + ·) hv.2 hw.2).trans (add_smul _ _ _).symm
  full_or_regular p := Or.inr ⟨ContinuousLinearMap.fst ℝ ℝ E, fun _ hv => hv.1⟩
  isClosed := by
    have : {z : TangentBundle 𝓘(ℝ, ℝ × E) Ω | 0 < (openVec z).1 ∧ (openVec z).2 = (openVec z).1 • f z.1} ∪ zeroVec (ℝ × E) Ω =
        {z | 0 ≤ (openVec z).1 ∧ (openVec z).2 = (openVec z).1 • f z.1} := by
      ext z
      constructor
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨h1.le, h2⟩
        · have h : openVec z = 0 := h
          rw [mem_setOf_eq, h]; simp
      · rintro ⟨h1, h2⟩
        rcases h1.eq_or_lt with h | h
        · rw [← h, zero_smul] at h2
          exact Or.inr (show openVec z = 0 from Prod.ext h.symm h2)
        · exact Or.inl ⟨h, h2⟩
    rw [this]
    have h1 : Continuous fun z : TangentBundle 𝓘(ℝ, ℝ × E) Ω => f z.1 :=
      (continuousOn_iff_continuous_restrict.1 hf).comp (FiberBundle.continuous_proj (ℝ × E) (TangentSpace 𝓘(ℝ, ℝ × E) (M := Ω)))
    have h2 := continuous_openVec (W := Ω)
    have h3 : Continuous fun z : TangentBundle 𝓘(ℝ, ℝ × E) Ω => (openVec z).1 := continuous_fst.comp h2
    exact (isClosed_le continuous_const h3).inter (isClosed_eq (continuous_snd.comp h2) (h3.smul h1))

variable {hf : ContinuousOn f Ω}

theorem mem_halfLineField {p : Ω} {z : ℝ × E} : ⟨p, z⟩ ∈ (halfLineField Ω f hf).carrier ↔ 0 < z.1 ∧ z.2 = z.1 • f p := Iff.rfl

/-- The vectors of the field at `p` are the `k (1, f p)`, `k > 0`. -/
theorem mem_halfLineField_iff {p : Ω} {z : ℝ × E} :
    ⟨p, z⟩ ∈ (halfLineField Ω f hf).carrier ↔ ∃ k : ℝ, 0 < k ∧ z = k • ((1 : ℝ), f p) := by
  rw [mem_halfLineField]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨z.1, h1, Prod.ext (by simp) h2⟩
  · rintro ⟨k, hk, rfl⟩
    simp [hk]

theorem mem_withZero_halfLineField {p : Ω} {z : ℝ × E} : (⟨p, z⟩ : TangentBundle 𝓘(ℝ, ℝ × E) Ω) ∈ (halfLineField Ω f hf).withZero ↔
    0 ≤ z.1 ∧ z.2 = z.1 • f p := by
  constructor
  · rintro (h | h)
    · exact ⟨h.1.le, h.2⟩
    · have h : z = 0 := h
      rw [h]; simp
  · rintro ⟨h1, h2⟩
    rcases h1.eq_or_lt with h | h
    · rw [← h, zero_smul] at h2
      exact Or.inr (show z = 0 from Prod.ext h.symm h2)
    · exact Or.inl ⟨h, h2⟩

theorem halfLineField_regular (p : Ω) : IsRegularCone (coneAt (halfLineField Ω f hf).carrier p) :=
  ⟨ContinuousLinearMap.fst ℝ ℝ E, fun _ hv => hv.1⟩

theorem halfLineField_nonempty (p : Ω) : (coneAt (halfLineField Ω f hf).carrier p).Nonempty :=
  ⟨((1, f p) : ℝ × E), one_pos, (one_smul _ _).symm⟩

/-- The half-lines of `(1, f)`, with the empty open cone field inside. -/
def halfLinePair (Ω : Opens (ℝ × E)) (f : ℝ × E → E) (hf : ContinuousOn f Ω) : ConePair (ℝ × E) Ω := .ofClosed (halfLineField Ω f hf)

/-- **The estimate**: along a causal curve, where `f` is at distance at most `ε` from `v`, the displacement is `(Δt) v` up to `ε Δt`. -/
theorem norm_sub_smul_le_of_halfLine {U : Set Ω} {γ : ℝ → Ω} {a b : ℝ} (h : IsLipCurve (halfLineField Ω f hf).withZero U γ a b) {v : E} {ε : ℝ}
    (hv : ∀ t ∈ Icc a b, ‖f (γ t) - v‖ ≤ ε) :
    ‖(γ b).1.2 - (γ a).1.2 - ((γ b).1.1 - (γ a).1.1) • v‖ ≤ ε * ((γ b).1.1 - (γ a).1.1) := by
  obtain ⟨hab, -, hl, hd⟩ := isLipCurve_opens_iff.1 h
  obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ ((γ b).1.2 - (γ a).1.2 - ((γ b).1.1 - (γ a).1.1) • v)
  -- the form `ε t - g (x - t v)` does not decrease
  set L : ℝ × E →L[ℝ] ℝ := (ε + g v) • ContinuousLinearMap.fst ℝ ℝ E - g.comp (ContinuousLinearMap.snd ℝ ℝ E) with hL
  have hLa : ∀ z : ℝ × E, L z = (ε + g v) * z.1 - g z.2 := fun z => by simp [hL]
  have hmono : MonotoneOn (fun t => L (γ t)) (Icc a b) := by
    refine monotoneOn_of_ae_deriv_nonneg (fun t ht => ?_) ?_
    · obtain ⟨K, N, hN, hK⟩ := hl ht
      exact ⟨_, N, hN, L.lipschitz.comp_lipschitzOnWith hK⟩
    · filter_upwards [hd] with t h ht
      obtain ⟨w, h1, h2⟩ := h ht
      obtain ⟨h3, h4⟩ := mem_withZero_halfLineField.1 h2
      have h5 : HasDerivAt (fun t => L (γ t)) (L w) t := L.hasFDerivAt.comp_hasDerivAt t h1
      rw [h5.deriv, hLa, h4, map_smul, smul_eq_mul]
      have h6 : g (f (γ t) - v) ≤ ε := (le_abs_self _).trans ((g.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) hg1).trans (hv t (Ioo_subset_Icc_self ht))))
      rw [map_sub] at h6
      nlinarith
  have h1 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [hLa] at h1
  rw [map_sub, map_sub, map_smul, smul_eq_mul] at hg2
  have h2 : g (γ b).1.2 - g (γ a).1.2 - ((γ b).1.1 - (γ a).1.1) * g v = ‖(γ b).1.2 - (γ a).1.2 - ((γ b).1.1 - (γ a).1.1) • v‖ := hg2
  rw [← h2]
  linarith

/-- **The causal curves of the half-lines of `(1, f)` are, up to the parameter, the solutions of `x' = f(t, x)`**: `γ` is causal iff its time `τ`
is non-decreasing and locally Lipschitz, and `γ(s) = (τ(s), ξ(τ(s)))` for a solution `ξ` on the interval of the times. -/
theorem isLipCurve_halfLine_iff {U : Set Ω} {γ : ℝ → Ω} {a b : ℝ} : IsLipCurve (halfLineField Ω f hf).withZero U γ a b ↔
    a ≤ b ∧ (∀ s ∈ Icc a b, γ s ∈ U) ∧ MonotoneOn (fun s => (γ s).1.1) (Icc a b) ∧ LocallyLipschitzOn (Icc a b) (fun s => (γ s).1.1) ∧
      ∃ ξ : ℝ → E, (∀ s ∈ Icc a b, (γ s).1.2 = ξ (γ s).1.1) ∧
        ∀ t ∈ Icc (γ a).1.1 (γ b).1.1, ∃ m ∈ U, m.1 = (t, ξ t) ∧ HasDerivWithinAt ξ (f m) (Icc (γ a).1.1 (γ b).1.1) t := by
  constructor
  · intro h
    have hab := h.le
    have hIa : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hIb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hsub : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → IsLipCurve (halfLineField Ω f hf).withZero U γ s s' := fun s hs s' hs' hss' =>
      h.subarc hs.1 hss' hs'.2 fun r hr => h.mem r ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩
    obtain ⟨-, -, hl, -⟩ := isLipCurve_opens_iff.1 h
    have hcont : ContinuousOn (fun s => (γ s : ℝ × E)) (Icc a b) := hl.continuousOn
    have hτc : ContinuousOn (fun s => (γ s).1.1) (Icc a b) := continuous_fst.comp_continuousOn hcont
    -- a bound on the speed
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ s ∈ Icc a b, ‖f (γ s) - 0‖ ≤ K := by
      have h1 : ContinuousOn (fun s => ‖f (γ s) - 0‖) (Icc a b) := ((hf.comp hcont fun s _ => (γ s).2).sub continuousOn_const).norm
      obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image h1
      exact ⟨K, fun s hs => hK (mem_image_of_mem _ hs)⟩
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK a hIa)
    have hmono : MonotoneOn (fun s => (γ s).1.1) (Icc a b) := by
      intro s hs s' hs' hss'
      have h1 := norm_sub_smul_le_of_halfLine (hsub s hs s' hs' hss') (v := 0) (ε := K + 1) fun r hr =>
        (hK r ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩).trans (by linarith)
      have h2 := (norm_nonneg _).trans h1
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right h2 (by linarith))
    have hbd : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, ‖(γ s').1.2 - (γ s).1.2‖ ≤ K * |(γ s').1.1 - (γ s).1.1| := by
      have key : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → ‖(γ s').1.2 - (γ s).1.2‖ ≤ K * |(γ s').1.1 - (γ s).1.1| := fun s hs s' hs' hss' => by
        have h1 := norm_sub_smul_le_of_halfLine (hsub s hs s' hs' hss') (v := 0) (ε := K) fun r hr => hK r ⟨hs.1.trans hr.1, hr.2.trans hs'.2⟩
        rwa [smul_zero, sub_zero, ← abs_of_nonneg (sub_nonneg.2 (hmono hs hs' hss'))] at h1
      intro s hs s' hs'
      rcases le_total s s' with hss' | hss'
      · exact key s hs s' hs' hss'
      · rw [norm_sub_rev, abs_sub_comm]; exact key s' hs' s hs hss'
    -- the solution
    have hsurj : ∀ t ∈ Icc (γ a).1.1 (γ b).1.1, ∃ s ∈ Icc a b, (γ s).1.1 = t := fun t ht => intermediate_value_Icc hab hτc ht
    classical
    set ξ : ℝ → E := fun t => if h : ∃ s ∈ Icc a b, (γ s).1.1 = t then (γ h.choose).1.2 else 0 with hξ
    have hξγ : ∀ s ∈ Icc a b, (γ s).1.2 = ξ (γ s).1.1 := fun s hs => by
      have hex : ∃ s' ∈ Icc a b, (γ s').1.1 = (γ s).1.1 := ⟨s, hs, rfl⟩
      have h1 := hbd _ hex.choose_spec.1 s hs
      rw [hex.choose_spec.2, sub_self, abs_zero, mul_zero] at h1
      have h2 := sub_eq_zero.1 (norm_le_zero_iff.1 h1)
      rw [h2]
      simp only [hξ]
      rw [dif_pos hex]
    refine ⟨hab, h.mem, hmono, fun s hs => ?_, ξ, hξγ, fun t ht => ?_⟩
    · obtain ⟨K', N, hN, hK'⟩ := hl hs
      exact ⟨_, N, hN, LipschitzWith.prod_fst.comp_lipschitzOnWith hK'⟩
    obtain ⟨s₀, hs₀, rfl⟩ := hsurj t ht
    refine ⟨γ s₀, h.mem s₀ hs₀, Prod.ext rfl (hξγ s₀ hs₀), ?_⟩
    rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    -- `f` is near its value at `γ s₀`
    have hfc : ContinuousAt f (γ s₀) := hf.continuousAt (Ω.isOpen.mem_nhds (γ s₀).2)
    obtain ⟨η, hη, hfη⟩ := Metric.continuousAt_iff.1 hfc ε hε
    have hη' : 0 < η / (K + 1) := by positivity
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη')] with t ht htη
    obtain ⟨s, hs, rfl⟩ := hsurj t ht
    rw [← hξγ s hs, ← hξγ s₀ hs₀]
    rw [Metric.mem_ball, Real.dist_eq] at htη
    -- between the two parameters `f ∘ γ` is near `f (γ s₀)`
    have hnear : ∀ r ∈ Icc a b, |(γ r).1.1 - (γ s₀).1.1| ≤ |(γ s).1.1 - (γ s₀).1.1| → ‖f (γ r) - f (γ s₀)‖ ≤ ε := fun r hr h1 => by
      rw [← dist_eq_norm]
      refine (hfη ?_).le
      have h2 := hbd s₀ hs₀ r hr
      have h3 : |(γ r).1.1 - (γ s₀).1.1| * (K + 1) < η := (lt_div_iff₀ (by linarith)).1 (h1.trans_lt htη)
      have h4 := abs_nonneg ((γ r).1.1 - (γ s₀).1.1)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
      constructor
      · nlinarith
      · nlinarith
    rcases le_total s₀ s with hle | hle
    · have h1 := norm_sub_smul_le_of_halfLine (hsub s₀ hs₀ s hs hle) (v := f (γ s₀)) (ε := ε) fun r hr => by
        have hrI : r ∈ Icc a b := ⟨hs₀.1.trans hr.1, hr.2.trans hs.2⟩
        have k1 := hmono hs₀ hrI hr.1
        have k2 := hmono hrI hs hr.2
        simp only at k1 k2
        exact hnear r hrI (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hmono hs₀ hs hle))]
    · have h1 := norm_sub_smul_le_of_halfLine (hsub s hs s₀ hs₀ hle) (v := f (γ s₀)) (ε := ε) fun r hr => by
        have hrI : r ∈ Icc a b := ⟨hs.1.trans hr.1, hr.2.trans hs₀.2⟩
        have k1 := hmono hs hrI hr.1
        have k2 := hmono hrI hs₀ hr.2
        simp only at k1 k2
        exact hnear r hrI (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hmono hs hs₀ hle)), ← norm_neg]
      have h2 : -((γ s).1.2 - (γ s₀).1.2 - ((γ s).1.1 - (γ s₀).1.1) • f (γ s₀)) =
          (γ s₀).1.2 - (γ s).1.2 - ((γ s₀).1.1 - (γ s).1.1) • f (γ s₀) := by module
      rw [h2]
      exact h1
  · rintro ⟨hab, hU, hmono, hl, ξ, hξ, hd⟩
    have hIa : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hIb : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have hmaps : MapsTo (fun s => (γ s).1.1) (Icc a b) (Icc (γ a).1.1 (γ b).1.1) := fun s hs => ⟨hmono hIa hs hs.1, hmono hs hIb hs.2⟩
    have hd' : ∀ s ∈ Icc a b, HasDerivWithinAt ξ (f (γ s)) (Icc (γ a).1.1 (γ b).1.1) (γ s).1.1 := fun s hs => by
      obtain ⟨m, -, hm, h1⟩ := hd _ (hmaps hs)
      rwa [show m = γ s from Subtype.ext (hm.trans (Prod.ext rfl (hξ s hs).symm))] at h1
    have hξc : ContinuousOn ξ (Icc (γ a).1.1 (γ b).1.1) := fun t ht => by
      obtain ⟨m, -, -, h1⟩ := hd t ht
      exact h1.continuousWithinAt
    -- a bound on the speed
    have hgc : ContinuousOn (fun t => ((t, ξ t) : ℝ × E)) (Icc (γ a).1.1 (γ b).1.1) := continuousOn_id.prodMk hξc
    have hgΩ : MapsTo (fun t => ((t, ξ t) : ℝ × E)) (Icc (γ a).1.1 (γ b).1.1) Ω := fun t ht => by
      obtain ⟨m, -, hm, -⟩ := hd t ht
      have := m.2
      rwa [hm] at this
    obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ t ∈ Icc (γ a).1.1 (γ b).1.1, ‖f (t, ξ t)‖ ≤ K := by
      obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image (hf.comp hgc hgΩ).norm
      exact ⟨K, fun t ht => hK (mem_image_of_mem _ ht)⟩
    have hξL : LipschitzOnWith (Real.toNNReal K) ξ (Icc (γ a).1.1 (γ b).1.1) := by
      refine (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (f' := fun t => f (t, ξ t)) (fun t ht => ?_) fun t ht => ?_
      · obtain ⟨m, -, hm, h1⟩ := hd t ht
        rwa [hm] at h1
      · rw [← NNReal.coe_le_coe, coe_nnnorm]
        exact (hK t ht).trans (Real.le_coe_toNNReal K)
    refine isLipCurve_opens_iff.2 ⟨hab, hU, fun s hs => ?_, ?_⟩
    · obtain ⟨K', N, hN, hK'⟩ := hl hs
      refine ⟨max K' (Real.toNNReal K * K'), N ∩ Icc a b, inter_mem hN self_mem_nhdsWithin, ?_⟩
      have h1 : LipschitzOnWith K' (fun s => (γ s).1.1) (N ∩ Icc a b) := hK'.mono inter_subset_left
      refine lipschitzOnWith_congr (h1.prodMk (hξL.comp h1 fun r hr => hmaps hr.2)) fun r hr => ?_
      exact Prod.ext rfl (hξ r hr.2)
    · have hl' : LocallyLipschitzOn (Icc a b) fun s => (γ s).1.1 := hl
      obtain ⟨K', hK'⟩ := hl'.exists_lipschitzOnWith_of_compact isCompact_Icc
      filter_upwards [hK'.ae_differentiableWithinAt_of_mem_real] with s h1 hs
      have hsI := Ioo_subset_Icc_self hs
      have hn : Icc a b ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have h2 := (h1 hsI).hasDerivWithinAt
      have h3 := (hd' s hsI).scomp s h2 hmaps
      have h4 := (h2.prodMk h3).hasDerivAt hn
      refine ⟨_, h4.congr_of_eventuallyEq ?_, mem_withZero_halfLineField.2 ⟨hmono.derivWithin_nonneg, rfl⟩⟩
      filter_upwards [hn] with r hr
      exact Prod.ext rfl (hξ r hr)

/-- **`p ≤_U q` iff a solution of `x' = f(t, x)` goes from `p` to `q` in `U`.** The last sentence of the remark of the notes. -/
theorem halfLinePair_le_iff {U : Opens Ω} {p q : Ω} : (halfLinePair Ω f hf).causality.le U p q ↔ p.1.1 ≤ q.1.1 ∧ ∃ ξ : ℝ → E,
    ξ p.1.1 = p.1.2 ∧ ξ q.1.1 = q.1.2 ∧
      ∀ t ∈ Icc p.1.1 q.1.1, ∃ m ∈ U, m.1 = (t, ξ t) ∧ HasDerivWithinAt ξ (f m) (Icc p.1.1 q.1.1) t := by
  constructor
  · rintro ⟨γ, a, b, h, rfl, rfl⟩
    obtain ⟨hab, -, hmono, -, ξ, h1, h2⟩ := (isLipCurve_halfLine_iff (hf := hf)).1 h
    exact ⟨hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab, ξ, (h1 a ⟨le_rfl, hab⟩).symm, (h1 b ⟨hab, le_rfl⟩).symm, h2⟩
  · rintro ⟨hle, ξ, hp, hq, h⟩
    haveI : Nonempty Ω := ⟨p⟩
    choose! m hmU hm hmd using h
    have hIp : p.1.1 ∈ Icc p.1.1 q.1.1 := ⟨le_rfl, hle⟩
    have hIq : q.1.1 ∈ Icc p.1.1 q.1.1 := ⟨hle, le_rfl⟩
    have hmp : m p.1.1 = p := Subtype.ext ((hm _ hIp).trans (Prod.ext rfl hp))
    have hmq : m q.1.1 = q := Subtype.ext ((hm _ hIq).trans (Prod.ext rfl hq))
    have ht : ∀ s ∈ Icc p.1.1 q.1.1, (m s).1.1 = s := fun s hs => by rw [hm s hs]
    refine ⟨m, p.1.1, q.1.1, (isLipCurve_halfLine_iff (hf := hf)).2 ⟨hle, hmU, fun s hs s' hs' hss' => ?_, fun s hs => ?_, ξ, fun s hs => ?_, ?_⟩, hmp, hmq⟩
    · simp only [ht s hs, ht s' hs']; exact hss'
    · exact ⟨1, Icc p.1.1 q.1.1, self_mem_nhdsWithin, lipschitzOnWith_congr (f := id) LipschitzWith.id.lipschitzOnWith ht⟩
    · rw [ht s hs, hm s hs]
    · rw [hmp, hmq]
      exact fun t ht' => ⟨m t, hmU t ht', hm t ht', hmd t ht'⟩

/-- **If `f` is locally Lipschitz in `x`, the causality of the half-lines is that of the equation** (`Causal.Ode.causality`), in every normed space. -/
theorem halfLinePair_causality_eq (F : Ode.Field E) : (halfLinePair F.dom F F.continuousOn).causality = Ode.causality F := by
  refine causality_eq_of_toPrecausality (Precausality.ext ?_ ?_)
  · funext U p q
    refine propext (halfLinePair_le_iff.trans (and_congr_right fun _ => exists_congr fun ξ => and_congr_right fun _ => and_congr_right fun _ => ?_))
    constructor
    · intro h
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · obtain ⟨m, -, hm, h1⟩ := h t ht
        rw [← hm]
        exact ⟨m.2, h1⟩
      · obtain ⟨m, hmU, hm, -⟩ := h t ht
        exact ⟨m, hmU, hm⟩
    · rintro ⟨h1, h2⟩ t ht
      obtain ⟨m, hmU, hm⟩ := h2 t ht
      refine ⟨m, hmU, hm, ?_⟩
      rw [hm]
      exact (h1 t ht).2
  · funext U p q
    refine propext ⟨fun h => ?_, fun h => h.elim⟩
    exact ConePair.not_lt_of_coneAt_eq_empty_left (P := halfLinePair F.dom F F.continuousOn) rfl h

/-- The equation is then `Causal.Ode.transport`. -/
theorem continuousInvariants_halfLine_eq (F : Ode.Field E) (U : Opens F.dom) :
    ((halfLinePair F.dom F F.continuousOn).causality.continuousInvariants ℝ).Sol U = (Ode.transport F).Sol U := by
  rw [halfLinePair_causality_eq]; rfl

/-! ### Differentiable functions -/

section Deriv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **`∂ₜu + f · ∇ₓu = 0` gives a function which is constant along each solution**, `u` being only differentiable. -/
theorem mem_invariants_halfLine_of_fderiv {U : Opens Ω} {u : ℝ × E → G} (hu : ∀ p ∈ U, DifferentiableAt ℝ u p.1)
    (h : ∀ p ∈ U, fderiv ℝ u p.1 (1, f p.1) = 0) : (fun x : U => u x.1.1) ∈ ((halfLinePair Ω f hf).causality.invariants G).Sol U := by
  intro x y hxy
  obtain ⟨hle, ξ, ex, ey, hξ⟩ := halfLinePair_le_iff.1 hxy
  have h1 : ∀ s ∈ Icc x.1.1.1 y.1.1.1, HasDerivWithinAt (fun r => u (r, ξ r)) 0 (Icc x.1.1.1 y.1.1.1) s := fun s hs => by
    obtain ⟨m, hmU, hm, hd⟩ := hξ s hs
    have h2 : HasFDerivAt u (fderiv ℝ u m.1) (s, ξ s) := by rw [← hm]; exact (hu m hmU).hasFDerivAt
    exact (h2.comp_hasDerivWithinAt s ((hasDerivWithinAt_id s _).prodMk hd)).congr_deriv (h m hmU)
  have h2 := (convex_Icc x.1.1.1 y.1.1.1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (fun _ _ => by simp)
    ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, ex, ey] at h2
  exact h2.symm

/-- **The equation `∂ₜu + f · ∇ₓu = 0`** for the `u` of class `C¹`: this is `ConePair.annihilated` for the half-lines of `(1, f)`. A map on `U`
is the restriction of its extension by `0`. -/
theorem mem_annihilated_halfLine_iff {U : Opens Ω} {u : ℝ × E → G} : (fun x : U => u x.1.1) ∈ ((halfLinePair Ω f hf).annihilated G).Sol U ↔
    ∀ p ∈ U, ContDiffAt ℝ 1 u p.1 ∧ fderiv ℝ u p.1 (1, f p.1) = 0 := by
  refine (ConePair.mem_annihilated_iff (P := halfLinePair Ω f hf) (u := fun p : Ω => u p.1)).trans (forall₂_congr fun p _ => ?_)
  have hval := (contMDiff_subtype_val (I := 𝓘(ℝ, ℝ × E)) (n := 1) (U := Ω)) p
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, G) 1 (fun p : Ω => u p.1) p ↔ ContDiffAt ℝ 1 u p.1 := by
    refine ⟨fun h => ?_, fun h => (contMDiffAt_iff_contDiffAt.2 h).comp p hval⟩
    rw [← contMDiffAt_iff_contDiffAt]
    set e := chartAt (ℝ × E) p with he
    have hs : p ∈ e.source := mem_chart_source (ℝ × E) p
    have ht : p.1 ∈ e.target := e.map_source hs
    have h2 : e.symm p.1 = p := e.left_inv hs
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, G) 1 (fun p : Ω => u p.1) (e.symm p.1) := by rwa [h2]
    refine (h3.comp p.1 (contMDiffAt_chart_symm (M := Ω) (y := p) ht)).congr_of_eventuallyEq ?_
    filter_upwards [e.open_target.mem_nhds ht] with q hq
    exact congrArg u (e.right_inv hq).symm
  rw [h1]
  refine and_congr_right fun hc => ?_
  have h4 : ∀ z : ℝ × E, mfderiv 𝓘(ℝ, ℝ × E) 𝓘(ℝ, G) (fun p : Ω => u p.1) p z = fderiv ℝ u p.1 z := fun z => by
    have h5 := mfderiv_comp p (g := u) (hc.differentiableAt one_ne_zero).mdifferentiableAt (hval.mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv] at h5
    refine (congrArg (fun L : (ℝ × E) →L[ℝ] G => L z) h5).trans ?_
    exact congrArg (fderiv ℝ u p.1) (mfderiv_subtype_val_apply Ω p z)
  constructor
  · intro h
    rw [← h4]
    exact h _ ((mem_halfLineField (hf := hf)).2 ⟨one_pos, (one_smul _ _).symm⟩)
  · intro h v hv
    obtain ⟨k, -, rfl⟩ := (mem_halfLineField_iff (hf := hf)).1 hv
    refine (h4 _).trans ?_
    rw [map_smul, h]
    exact smul_zero (A := G) k

end Deriv

/-! ### The domination for the half-lines -/

section Domination

variable [FiniteDimensional ℝ E]

/-- An open set of `ℝ × E`, `E` of finite dimension, is σ-compact. Local: the instance is used in this section only. -/
local instance sigmaCompactSpace_opens_prod (Ω : Opens (ℝ × E)) : SigmaCompactSpace Ω := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  infer_instance

/-- **Transport by a velocity `f` which is only continuous**: the maps on `Ω ⊆ ℝ × E` which are constant along each solution of `x' = f(t, x)` are
determined by the past and by the future, for the half-lines of `(1, f)`. Several solutions may go through one event. -/
theorem dominatesEquation_halfLine_invariants (hf : ContinuousOn f Ω) :
    (halfLinePair Ω f hf).causality.DominatesEquation ((halfLinePair Ω f hf).causality.invariants B) :=
  ConePair.dominatesEquation_invariants (P := halfLinePair Ω f hf) (halfLineField_regular (hf := hf)) (halfLineField_nonempty (hf := hf))

/-- **The same for the continuous maps which are constant along each solution.** -/
theorem dominatesEquation_halfLine [TopologicalSpace B] (hf : ContinuousOn f Ω) :
    (halfLinePair Ω f hf).causality.DominatesEquation ((halfLinePair Ω f hf).causality.continuousInvariants B) :=
  ConePair.dominatesEquation_continuousInvariants (P := halfLinePair Ω f hf) (halfLineField_regular (hf := hf)) (halfLineField_nonempty (hf := hf))

/-- **The same for the maps `u` of class `C¹` with `∂ₜu + f · ∇ₓu = 0`** (`mem_annihilated_halfLine_iff`). -/
theorem dominatesEquation_halfLine_annihilated {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hf : ContinuousOn f Ω) :
    (halfLinePair Ω f hf).causality.DominatesEquation ((halfLinePair Ω f hf).annihilated G) :=
  ConePair.dominatesEquation_annihilated (P := halfLinePair Ω f hf) (halfLineField_regular (hf := hf)) (halfLineField_nonempty (hf := hf))

/-- **Peano**: a solution comes to every event `q` from an earlier event, in every open set which contains `q`. -/
theorem exists_solution_to (hf : ContinuousOn f Ω) {U : Opens Ω} {q : Ω} (hq : q ∈ U) : ∃ p : Ω, p.1.1 < q.1.1 ∧ (halfLinePair Ω f hf).causality.le U p q := by
  obtain ⟨z₀, ⟨γ, a, b, hγ, rfl, rfl⟩, hz₀⟩ := (halfLineField Ω f hf).exists_ne_coneLe_left halfLineField_regular halfLineField_nonempty q
  obtain ⟨p, hp, hne⟩ := hγ.exists_ne_near hz₀ (U.isOpen.mem_nhds hq)
  have h : (halfLinePair Ω f hf).causality.le U p (γ b) := hp
  refine ⟨p, ?_, h⟩
  obtain ⟨hle, ξ, h1, h2, -⟩ := halfLinePair_le_iff.1 h
  exact hle.lt_of_ne fun h3 => hne (Subtype.ext (Prod.ext h3 (by rw [← h1, ← h2, h3])))

/-- **For a differentiable `u`, « constant along each solution of `x' = f(t, x)` » is `∂ₜu + f · ∇ₓu = 0`.** This is
`Causal.Ode.mem_transport_iff_fderiv` for `f` only continuous, in finite dimension. -/
theorem mem_invariants_halfLine_iff_fderiv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Opens Ω} {u : ℝ × E → G}
    (hu : ∀ p ∈ U, DifferentiableAt ℝ u p.1) :
    (fun x : U => u x.1.1) ∈ ((halfLinePair Ω f hf).causality.invariants G).Sol U ↔ ∀ p ∈ U, fderiv ℝ u p.1 (1, f p.1) = 0 := by
  refine ⟨fun h q hq => ?_, mem_invariants_halfLine_of_fderiv hu⟩
  obtain ⟨p, hlt, hpq⟩ := exists_solution_to hf hq
  obtain ⟨hle, ξ, h1, h2, h3⟩ := halfLinePair_le_iff.1 hpq
  have hI : q.1.1 ∈ Icc p.1.1 q.1.1 := ⟨hle, le_rfl⟩
  obtain ⟨m, -, hm, hd⟩ := h3 _ hI
  have hmq : m = q := Subtype.ext (hm.trans (Prod.ext rfl h2))
  subst hmq
  have hfd : HasFDerivAt u (fderiv ℝ u m.1) (m.1.1, ξ m.1.1) := by rw [← hm]; exact (hu m hq).hasFDerivAt
  have h4 := hfd.comp_hasDerivWithinAt m.1.1 ((hasDerivWithinAt_id m.1.1 _).prodMk hd)
  -- `u` is constant along `ξ`
  have h5 : ∀ s ∈ Icc p.1.1 m.1.1, u (s, ξ s) = u m.1 := fun s hs => by
    obtain ⟨n, hnU, hn, -⟩ := h3 s hs
    have h6 : (halfLinePair Ω f hf).causality.le U n m := by
      have hn1 : n.1.1 = s := by rw [hn]
      refine halfLinePair_le_iff.2 ⟨by rw [hn1]; exact hs.2, ξ, by rw [hn], h2, fun t ht => ?_⟩
      rw [hn1] at ht ⊢
      obtain ⟨k, hkU, hk, hkd⟩ := h3 t ⟨hs.1.trans ht.1, ht.2⟩
      exact ⟨k, hkU, hk, hkd.mono (Icc_subset_Icc hs.1 le_rfl)⟩
    rw [← hn]
    exact h ⟨n, hnU⟩ ⟨m, hq⟩ h6
  have h6 : HasDerivWithinAt (fun s => u (s, ξ s)) 0 (Icc p.1.1 m.1.1) m.1.1 :=
    (hasDerivWithinAt_const _ _ (u m.1)).congr h5 (h5 _ hI)
  exact (uniqueDiffOn_Icc hlt m.1.1 hI).eq_deriv _ h4 h6

end Domination

end HalfLine

end Causal
