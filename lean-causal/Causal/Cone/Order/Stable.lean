import Causal.Cone.Stable
import Causal.Cone.Time.Converse

/-!
# On a hyperbolic cone field the causal order is the stable one

Target `T-cone-order-from-times`, first half. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410:

> Theorem 3. […] Then, the relations J_C and F_C are identical.

`F_C⁺(x)` is `x` with the intersection of the futures `I_E⁺(x)` over the open cone fields `E` which contain `C`.

* `ClosedConeField.StableLe C x y`: `x = y`, or `x ≪_Ω y` for every open cone field `Ω ⊇ C`. This is `y ∈ F_C⁺(x)`.
* **`ClosedConeField.eq_or_coneLt_of_coneLe`**: `C ⊆ Ω`; a causal curve of `C` from `x` to `y ≠ x` gives a chain of `C¹` timelike arcs of `Ω` from `x` to
  `y`. Every closed cone field, full and empty cones included: `J_C ⊆ F_C` always (`stableLe_of_coneLe`).
* **`IsHyperbolic.coneLe_of_forall_hull`**: `C` hyperbolic; if `x ≤ y` for the hull of every open `Ω ⊇ C`, then `x ≤ y` for `C`.
* **`IsHyperbolic.stableLe_iff`**: `C` hyperbolic: `F_C = J_C`.
* `IsHyperbolic.exists_separating_enlargement`: when `x ≰ y`, some open `Ω ⊇ C` with a hyperbolic hull has `x ≰ y` too.

## Hypothesis checklist

| Bernard–Suhr, Theorem 3 | here |
|---|---|
| `C` hyperbolic, empty cones allowed | ✓ |
| « all open enlargements » of `C`: the open cone fields wider than `C` | ✓ |
| `I_E⁺(x)`: non-constant piecewise smooth timelike curves | ⚠ another form: chains of `C¹` arcs, as in `Causal.Cone.Curves`; the same futures by the source's Lemma 2.11, not in Lean |
| a complete Riemannian metric | ⚠ weakened: absent |

## SCOPE (disclosed)

* `F_C` is not studied for a field which is not hyperbolic, but for the inclusion `J_C ⊆ F_C`.
* With `Causal.Cone.Time.Theorem` this is all of Theorem 3, « steep with respect to a complete Riemannian metric » being replaced by « steep for a proper function »; that the two are the same is by hand (`Causal.Cone.Time.Steep`, SCOPE).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace Relation
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {C : ClosedConeField E M} {Ω : OpenConeField E M}

namespace ClosedConeField

/-- **The stable relation** `y ∈ F_C⁺(x)` (Bernard–Suhr, § 1): `x = y`, or `x ≪_Ω y` for every open cone field `Ω` around `C`. -/
def StableLe (C : ClosedConeField E M) (x y : M) : Prop :=
  x = y ∨ ∀ Ω : OpenConeField E M, C.carrier ⊆ Ω.carrier → ConeLt Ω.carrier univ x y

variable [FiniteDimensional ℝ E]

/-- Near a point, the ends of a causal curve of `C` are equal or joined by a timelike segment of `Ω`. -/
private theorem exists_opens_segment (hCΩ : C.carrier ⊆ Ω.carrier) (p : M) :
    ∃ W : Opens M, p ∈ W ∧ ∀ a b, ConeLe C.withZero (W : Set M) a b → a ≠ b → ConeLt Ω.carrier univ a b := by
  set e := chartAt E p with he
  have hps : p ∈ e.source := mem_chart_source E p
  have hpt : e p ∈ e.target := e.map_source hps
  -- it is enough that the increments are in the open cones over a ball
  suffices h : ∃ r > 0, Metric.ball (e p) r ⊆ e.target ∧ ∀ a b,
      ConeLe C.withZero (e.source ∩ e ⁻¹' Metric.ball (e p) r) a b → a ≠ b → ∀ q ∈ Metric.ball (e p) r,
        chartVec p (q, e b - e a) ∈ Ω.carrier by
    obtain ⟨r, hr, hball, hdir⟩ := h
    refine ⟨⟨_, e.isOpen_inter_preimage Metric.isOpen_ball⟩, ⟨hps, Metric.mem_ball_self hr⟩, fun a b hab hne ↦ ?_⟩
    have ha := hab.mem_left
    have hb := hab.mem_right
    have h1 := coneLt_of_segment (S := Ω.carrier) (y := p) (a := e a) (b := e b) fun t ht ↦ by
      have hq := (convex_ball (e p) r).add_smul_sub_mem ha.2 hb.2 ht
      exact ⟨hball hq, hdir a b hab hne _ hq⟩
    rwa [← he, e.left_inv ha.1, e.left_inv hb.1] at h1
  rcases C.full_or_regular p with hfull | hreg
  · -- the cones of `Ω` are full near `p`
    have h1 := Ω.eventually_full (hCΩ (eq_univ_iff_forall.1 hfull 0))
    have h2 : ∀ᶠ q in 𝓝 (e p), coneAt Ω.carrier (e.symm q) = univ :=
      (e.continuousAt_symm hpt).eventually (by rwa [e.left_inv hps])
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h2 (e.open_target.mem_nhds hpt))
    exact ⟨r, hr, fun q hq ↦ (hball hq).2, fun a b _ _ q hq ↦ eq_univ_iff_forall.1 (hball hq).1 _⟩
  · obtain ⟨L, -, hL1, hL2⟩ := exists_forms_margin (C := C) (Ω := Ω) (x := p) (fun v hv ↦ hCΩ hv) hreg
    set Q : Set E := Metric.sphere 0 1 ∩ {w | ∀ l ∈ L, -1 ≤ l w} with hQ
    have hQc : IsCompact Q := by
      haveI : ProperSpace E := FiniteDimensional.proper_real E
      refine (isCompact_sphere 0 1).inter_right ?_
      simp only [setOf_forall]
      exact isClosed_biInter fun l _ ↦ isClosed_le continuous_const l.continuous
    have hE1 : ∀ᶠ q in 𝓝 (e p), ∀ l ∈ L, ∀ w ∈ C.inChart p q, 0 < l w :=
      (Finset.eventually_all L).2 fun l hl ↦ C.eventually_pos (G := fun _ ↦ l) hpt continuousAt_const (hL1 l hl)
    have hE2 : ∀ᶠ q in 𝓝 (e p), ∀ w ∈ Q, chartVec p (q, w) ∈ Ω.carrier := by
      refine hQc.eventually_forall_of_forall_eventually fun w hw ↦ ?_
      have ht : e.target ×ˢ (univ : Set E) ∈ 𝓝 (e p, w) := (e.open_target.prod isOpen_univ).mem_nhds ⟨hpt, trivial⟩
      exact ((continuousOn_chartVec p).continuousAt ht).eventually (Ω.isOpen.mem_nhds (hL2 w (by simpa using hw.1) hw.2))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hE1 hE2) (e.open_target.mem_nhds hpt))
    refine ⟨r, hr, fun q hq ↦ (hball hq).2, ?_⟩
    rintro _ _ ⟨γ, s, t, hγ, rfl, rfl⟩ hne q hq
    have hs := hγ.mem s ⟨le_rfl, hγ.le⟩
    have ht := hγ.mem t ⟨hγ.le, le_rfl⟩
    have hΔ : 0 < ‖e (γ t) - e (γ s)‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hne (e.injOn hs.1 ht.1 h.symm))
    have h1 : ‖e (γ t) - e (γ s)‖⁻¹ • (e (γ t) - e (γ s)) ∈ Q := by
      refine ⟨by simp [norm_smul, hΔ.ne'], fun l hl ↦ ?_⟩
      have h2 := hγ.monotoneOn_form (y := p) (p := l) (fun σ hσ ↦ (hγ.mem σ hσ).1) (fun σ hσ w hw ↦ by
        rcases (C.mem_withZero_iff_inChart (hball (hγ.mem σ hσ).2).2).1 hw with h | h
        · exact ((hball (hγ.mem σ hσ).2).1.1 l hl w h).le
        · rw [show w = 0 from h, map_zero]) (left_mem_Icc.2 hγ.le) (right_mem_Icc.2 hγ.le) hγ.le
      rw [map_smul, smul_eq_mul, map_sub]
      have h3 : 0 ≤ ‖e (γ t) - e (γ s)‖⁻¹ * (l (e (γ t)) - l (e (γ s))) := mul_nonneg (inv_pos.2 hΔ).le (sub_nonneg.2 h2)
      linarith
    have h2 := Ω.smul_chartVec_mem hΔ ((hball hq).1.2 _ h1)
    rwa [smul_inv_smul₀ hΔ.ne'] at h2

/-- **A causal curve of `C` between two different points gives a timelike chain of every open field around `C`.** Full and empty cones are allowed. -/
theorem eq_or_coneLt_of_coneLe (hCΩ : C.carrier ⊆ Ω.carrier) {x y : M} (h : ConeLe C.withZero univ x y) :
    x = y ∨ ConeLt Ω.carrier univ x y := by
  let r' : Opens M → M → M → Prop := fun U a b ↦ a ∈ U ∧ b ∈ U ∧ (a = b ∨ ConeLt Ω.carrier univ a b)
  have hr' : IsRelFamily r' := by
    refine ⟨fun h ↦ h.1, fun h ↦ h.2.1, ?_, fun hN _ _ h ↦ ⟨hN h.1, hN h.2.1, h.2.2⟩⟩
    rintro N a b c ⟨h1, -, h2⟩ ⟨-, h3, h4⟩
    refine ⟨h1, h3, ?_⟩
    rcases h2 with rfl | h2
    · exact h4
    · rcases h4 with rfl | h4
      exacts [Or.inr h2, Or.inr (TransGen.trans h2 h4)]
  refine (le_imp_of_local (r := (ConePair.ofClosed C).causality.le) hr' (fun U a b h ↦ (ConePair.ofClosed C).exists_curveOn_le U a b h)
    (fun p ↦ ?_) (U := ⊤) h).2.2
  obtain ⟨W, hW, h1⟩ := exists_opens_segment hCΩ p
  refine ⟨W, hW, fun U hU a b hab ↦ ⟨hab.mem_left, hab.mem_right, ?_⟩⟩
  by_cases hne : a = b
  · exact Or.inl hne
  · exact Or.inr (h1 a b (hab.mono Subset.rfl hU) hne)

/-- `J_C ⊆ F_C`, for every closed cone field. -/
theorem stableLe_of_coneLe {x y : M} (h : ConeLe C.withZero univ x y) : C.StableLe x y := by
  by_cases hne : x = y
  · exact Or.inl hne
  · exact Or.inr fun Ω hΩ ↦ (eq_or_coneLt_of_coneLe hΩ h).resolve_left hne

variable [T2Space M] [SigmaCompactSpace M]

namespace IsHyperbolic

/-- **Separation by an enlargement.** `C` hyperbolic, `x ≰ y`: there is an open cone field `Ω ⊇ C` with a hyperbolic hull for which `x ≰ y`. -/
theorem exists_separating_enlargement (hC : C.IsHyperbolic) {x y : M} (hxy : ¬ ConeLe C.withZero univ x y) :
    ∃ Ω : OpenConeField E M, C.carrier ⊆ Ω.carrier ∧ (ClosedConeField.hull Ω.carrier).IsHyperbolic ∧
      ¬ ConeLe (ClosedConeField.hull Ω.carrier).withZero univ x y := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨Ω₀, h0, hΩ₀⟩ := hC.exists_enlargement
  obtain ⟨Ω, hΩ, h1, h2⟩ := C.exists_isEnlarging Ω₀ h0
  have hD : ∀ m n, m ≤ n → (ClosedConeField.hull (Ω n).carrier).carrier ⊆ (ClosedConeField.hull (Ω m).carrier).carrier :=
    fun _ _ h ↦ hΩ.hull_antitone h
  have hsub : ∀ n, (ClosedConeField.hull (Ω n).carrier).carrier ⊆ Ω₀.carrier := fun n ↦ (hD 0 n (Nat.zero_le n)).trans h1
  by_contra hcon
  push Not at hcon
  -- the curves stay in the compact `J(x, y)` of the hull of `Ω₀`
  set K := (ClosedConeField.hull Ω₀.carrier).causality.Jplus ⊤ {x} ∩ (ClosedConeField.hull Ω₀.carrier).causality.Jminus ⊤ {y} with hK
  have hKc : IsCompact K := hΩ₀.compactJ {x} {y} isCompact_singleton isCompact_singleton
  have h3 : ∀ n, ConeLe (ClosedConeField.hull (Ω n).carrier).withZero K x y := fun n ↦ by
    obtain ⟨γ, a, b, hγ, rfl, rfl⟩ := hcon (Ω n) (hΩ.subset n) (.of_enlargement (hsub n) hΩ₀)
    have hγ' : IsLipCurve (ClosedConeField.hull Ω₀.carrier).withZero univ γ a b :=
      hγ.mono (union_subset_union_left _ ((hsub n).trans (subset_hull _))) Subset.rfl
    refine ⟨γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ ⟨⟨γ a, rfl, ?_⟩, γ b, rfl, ?_⟩, rfl, rfl⟩
    · exact ⟨γ, a, t, hγ'.subarc le_rfl ht.1 ht.2 fun _ _ ↦ trivial, rfl, rfl⟩
    · exact ⟨γ, t, b, hγ'.subarc ht.1 ht.2 le_rfl fun _ _ ↦ trivial, rfl, rfl⟩
  exact hxy ((hC.coneLe_of_mem_closure (D := fun n ↦ .hull (Ω n).carrier) hD hΩ.iInter_hull.subset hKc (fun x _ ↦ h2 hC.regular 0 x)
    fun n ↦ subset_closure (h3 n)).mono Subset.rfl (subset_univ _))

/-- **`J_C` is the intersection of the orders of the hulls of the enlargements.** -/
theorem coneLe_of_forall_hull (hC : C.IsHyperbolic) {x y : M}
    (h : ∀ Ω : OpenConeField E M, C.carrier ⊆ Ω.carrier → ConeLe (ClosedConeField.hull Ω.carrier).withZero univ x y) :
    ConeLe C.withZero univ x y := by
  by_contra hxy
  obtain ⟨Ω, h1, -, h2⟩ := hC.exists_separating_enlargement hxy
  exact h2 (h Ω h1)

/-- **Bernard–Suhr, Theorem 3, last sentence**: on a hyperbolic closed cone field, `F_C = J_C`. -/
theorem stableLe_iff (hC : C.IsHyperbolic) {x y : M} : C.StableLe x y ↔ ConeLe C.withZero univ x y := by
  refine ⟨?_, stableLe_of_coneLe⟩
  rintro (rfl | h)
  · exact .refl trivial
  · exact hC.coneLe_of_forall_hull fun Ω hΩ ↦ (h Ω hΩ).coneLe.mono ((subset_hull _).trans subset_union_left) Subset.rfl

end IsHyperbolic

end ClosedConeField

end Causal
