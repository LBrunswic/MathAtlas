import Causal.Cone.Time.Steep

/-!
# A steep function for a proper function makes the field hyperbolic

Target `T-cone-smooth-cauchy-time`, the converse. No label of ETT is certified. Compare Bernard–Suhr, arXiv 1512.08410, Theorem 3 and
§ 5.4: the field is hyperbolic as soon as it has a function which is steep with respect to a complete Riemannian metric. For « `ρ` proper » in place of the metric see `Steep`.

* `exists_coneLe_of_sub_lt`: `T` with `dT > 0` on `C`; near a point `x₀`, a causal curve along which `T` increases by less than some `ε` stays in a
  given neighbourhood of `x₀`. (A bump function `b` at `x₀` has `|db| ≤ a dT` on `C`.)
* **`IsSteep.isHyperbolic`**: `T` steep for a proper `ρ`: `C` is hyperbolic.
* **`exists_isSteep_iff`**: for a field with an open enlargement whose hull is hyperbolic as soon as it is itself hyperbolic, hyperbolic is « there are
  `ρ` proper and `T` steep for `ρ` ».
* `ClosedConeField.IsHyperbolic.of_enlargement`: a field inside an open one with a hyperbolic hull is hyperbolic.

The proof that `≤` is closed. `x_k → x`, `y_k → y`, `x_k ≤ y_k`. The curves stay in one compact set, by `ρ`; they are cut in a bounded number
of steps along which `T` increases by `ε / 2`; each step passes to the limit by the local closedness of `≤` (`exists_opens_closure_coneLe`).

## Hypothesis checklist

| Bernard–Suhr, Theorem 3 | here |
|---|---|
| hyperbolic ⇐ a steep function | ✓ `IsSteep.isHyperbolic`, with no enlargement; `ρ` and `T` of class `C¹` |
| hyperbolic ⇒ a steep function | ⚠ strengthened: `hstab` (Corollary 1.7) is assumed |
| empty cones allowed | ✓ |

## SCOPE (disclosed)

* « Hyperbolic gives a hyperbolic enlargement » is a hypothesis of `exists_isSteep_iff`: it is `T-cone-hyperbolic-stable`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {C : ClosedConeField E M}
  [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] {ρ T : M → ℝ}

/-- **Small increments of `T` give small curves.** -/
theorem exists_coneLe_of_sub_lt (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hinc : ∀ x, IncAt C T x) {x₀ : M} {N : Set M}
    (hN : N ∈ 𝓝 x₀) : ∃ W ∈ 𝓝 x₀, ∃ ε > 0, ∀ y ∈ W, ∀ z, ConeLe C.withZero univ y z → T z - T y < ε →
      ConeLe C.withZero N y z := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨S, hS, hSN, hSc⟩ := local_compact_nhds hN
  obtain ⟨W, hW, hWS, hWc⟩ := local_compact_nhds (interior_mem_nhds.2 hS)
  have hA : IsFutureSet (OpenConeField.empty E M) W := fun a _ y hy ↦ by
    obtain ⟨_, ⟨γ, a, b, hγ, -, -⟩, -⟩ := Relation.TransGen.head'_iff.1 hy
    exact (hγ.vel_mem a ⟨le_rfl, hγ.lt.le⟩).elim
  obtain ⟨b, hb, -, hb1, hb0, -⟩ := hA.exists_step (n := 1) (C := ClosedConeField.empty E M) le_rfl
    (by exact_mod_cast le_top) (fun _ _ _ h ↦ h.elim) isOpen_interior (hWc.isClosed.frontier_subset.trans hWS)
  obtain ⟨a, ha, hab⟩ := exists_mul_of_incAt_compact C hT hb hSc fun x _ ↦ hinc x
  have hdT : ∀ z, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) T z := fun z ↦ (hT z).mdifferentiableAt one_ne_zero
  have hle : ∀ z, ∀ v ∈ coneAt C.carrier z, |dAt b ⟨z, v⟩| ≤ dAt (fun z ↦ a * T z) ⟨z, v⟩ := fun z v hv ↦ by
    rw [dAt_mul_left a (hdT z)]
    by_cases hz : z ∈ S
    · exact hab a le_rfl z hz v hv
    · have h1 : b =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hz] with y hy
        exact hb0 y (fun h ↦ hy (interior_subset (hWS h))) fun h ↦ hy (interior_subset h)
      rw [dAt_congr h1, dAt_const, abs_zero]
      exact mul_nonneg ha.le (hinc z v hv).le
  have haT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 fun z ↦ a * T z := contMDiff_const.mul hT
  refine ⟨W, hW, 1 / a, by positivity, ?_⟩
  rintro y hy z ⟨γ, s, t, hγ, rfl, rfl⟩ hlt
  refine ⟨γ, s, t, hγ.subarc le_rfl hγ.le le_rfl fun σ hσ ↦ ?_, rfl, rfl⟩
  have h1 : ConeLe C.withZero univ (γ s) (γ σ) := ⟨γ, s, σ, hγ.subarc le_rfl hσ.1 hσ.2 fun _ _ ↦ trivial, rfl, rfl⟩
  have h2 : ConeLe C.withZero univ (γ σ) (γ t) := ⟨γ, σ, t, hγ.subarc hσ.1 hσ.2 le_rfl fun _ _ ↦ trivial, rfl, rfl⟩
  have h3 := abs_sub_le_of_coneLe (U := univ) haT hb (fun z _ ↦ hle z) h1
  have h4 := le_of_coneLe hT (fun z _ ↦ (hinc z).nondecAt) h2
  rw [hb1 _ (subset_closure hy)] at h3
  have h5 : a * (T (γ t) - T (γ s)) < 1 := by
    have := mul_lt_mul_of_pos_left hlt ha
    rwa [mul_one_div_cancel ha.ne'] at this
  have h6 : a * T (γ σ) - a * T (γ s) < 1 := by nlinarith
  by_contra hσN
  rw [hb0 (γ σ) (fun h ↦ hσN (hSN (interior_subset (hWS h)))) fun h ↦ hσN (hSN (interior_subset h))] at h3
  rw [zero_sub, abs_neg, abs_one] at h3
  linarith

/-- The causal order passes to the limit near a point, when `T` increases little. -/
private theorem local_limit (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hinc : ∀ x, IncAt C T x)
    (hreg : ∀ x, IsRegularCone (coneAt C.carrier x)) (x₀ : M) :
    ∃ W ∈ 𝓝 x₀, ∃ ε > 0, ∀ x ∈ W, ∀ (y : M) (𝒰 : Ultrafilter (M × M)), {z : M × M | ConeLe C.withZero univ z.1 z.2} ∈ 𝒰 →
      (𝒰 : Filter (M × M)) ≤ 𝓝 (x, y) → T y - T x < ε → ConeLe C.withZero univ x y := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨U, -, hx₀, -, -, hcl, -⟩ := C.exists_opens_closure_coneLe (hreg x₀) (N := univ) univ_mem
  obtain ⟨S, hS, hSU, hSc⟩ := local_compact_nhds (U.isOpen.mem_nhds hx₀)
  obtain ⟨W, hW, ε, hε, h⟩ := exists_coneLe_of_sub_lt hT hinc hS
  refine ⟨interior W ∩ interior S, inter_mem (interior_mem_nhds.2 hW) (interior_mem_nhds.2 hS), ε, hε,
    fun x hx y 𝒰 hR hlim hxy ↦ ?_⟩
  have h1 : ∀ᶠ z in (𝒰 : Filter (M × M)), z.1 ∈ W :=
    hlim ((continuous_fst.tendsto (x, y)) (mem_interior_iff_mem_nhds.1 hx.1))
  have h2 : ∀ᶠ z in (𝒰 : Filter (M × M)), T z.2 - T z.1 < ε :=
    hlim (((hT.continuous.comp continuous_snd).sub (hT.continuous.comp continuous_fst)).continuousAt.eventually
      (gt_mem_nhds hxy))
  have h3 : ∀ᶠ z in (𝒰 : Filter (M × M)), ConeLe C.withZero S z.1 z.2 := by
    filter_upwards [hR, h1, h2] with z k1 k2 k3 using h _ k2 _ k1 k3
  have hy : y ∈ S := hSc.isClosed.mem_of_tendsto ((continuous_snd.tendsto (x, y)).mono_left hlim)
    (h3.mono fun z hz ↦ hz.mem_right)
  have h4 : (x, y) ∈ closure {z : M × M | ConeLe C.withZero (U : Set M) z.1 z.2} :=
    mem_closure_iff_ultrafilter.2 ⟨𝒰, h3.mono fun z hz ↦ hz.mono Subset.rfl hSU, hlim⟩
  exact ConeLe.mono (hcl ⟨h4, hSU (interior_subset hx.2), hSU hy⟩) Subset.rfl (subset_univ _)

/-- **The causal order of a field with a steep function for a proper function is closed.** -/
theorem IsSteep.isClosed_le (h : IsSteep C ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ)
    (hprop : IsProperMap ρ) : IsClosed {z : M × M | ConeLe C.withZero univ z.1 z.2} := by
  refine isClosed_of_closure_subset ?_
  rintro ⟨x, y⟩ hxy
  obtain ⟨𝒰, hR, hlim⟩ := mem_closure_iff_ultrafilter.1 hxy
  have hTc := hT.continuous
  have hρc := hρ.continuous
  set B := T y - T x with hB
  -- everything happens over `L`
  set L := ρ ⁻¹' Icc (ρ y - (B + 2)) (ρ y + (B + 2)) with hL
  have hLc : IsCompact L := hprop.isCompact_preimage isCompact_Icc
  obtain ⟨ε, hε, hloc⟩ : ∃ ε > 0, ∀ x ∈ L, ∀ (y : M) (𝒰 : Ultrafilter (M × M)),
      {z : M × M | ConeLe C.withZero univ z.1 z.2} ∈ 𝒰 → (𝒰 : Filter (M × M)) ≤ 𝓝 (x, y) → T y - T x < ε →
        ConeLe C.withZero univ x y := by
    refine hLc.induction_on (p := fun s ↦ ∃ ε > 0, ∀ x ∈ s, ∀ (y : M) (𝒰 : Ultrafilter (M × M)),
      {z : M × M | ConeLe C.withZero univ z.1 z.2} ∈ 𝒰 → (𝒰 : Filter (M × M)) ≤ 𝓝 (x, y) → T y - T x < ε →
        ConeLe C.withZero univ x y) ⟨1, one_pos, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨ε, h0, h1⟩
      exact ⟨ε, h0, fun x hx ↦ h1 x (hst hx)⟩
    · rintro s t ⟨ε, h0, h1⟩ ⟨ε', h0', h1'⟩
      refine ⟨min ε ε', lt_min h0 h0', fun x hx y 𝒰 hR hl hlt ↦ ?_⟩
      rcases hx with hx | hx
      exacts [h1 x hx y 𝒰 hR hl (hlt.trans_le (min_le_left _ _)), h1' x hx y 𝒰 hR hl (hlt.trans_le (min_le_right _ _))]
    · intro x₀ _
      obtain ⟨W, hW, ε, h0, h1⟩ := local_limit hT h.incAt h.isRegular x₀
      exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, ε, h0, h1⟩
  -- the pairs that tend to `(x', y)`
  have key : ∀ (m : ℕ) (x' : M) (𝒰 : Ultrafilter (M × M)), {z : M × M | ConeLe C.withZero univ z.1 z.2} ∈ 𝒰 →
      (𝒰 : Filter (M × M)) ≤ 𝓝 (x', y) → T y - T x' ≤ B → T y - T x' ≤ m * (ε / 2) → ConeLe C.withZero univ x' y := by
    intro m
    induction m with
    | zero =>
      intro x' 𝒰 hR hl h1 h2
      have h3 : |ρ y - ρ x'| ≤ T y - T x' := by
        refine le_of_tendsto_of_tendsto
          ((((hρc.comp continuous_snd).sub (hρc.comp continuous_fst)).abs.tendsto (x', y)).mono_left hl)
          ((((hTc.comp continuous_snd).sub (hTc.comp continuous_fst)).tendsto (x', y)).mono_left hl) ?_
        filter_upwards [hR] with z hz using h.abs_sub_le hT hρ hz
      have h4 := abs_le.1 h3
      refine hloc x' ⟨by linarith [h4.2], by linarith [h4.1]⟩ y 𝒰 hR hl ?_
      push_cast at h2
      linarith
    | succ m ih =>
      intro x' 𝒰 hR hl h1 h2
      have hx'L : x' ∈ L := by
        have h3 : |ρ y - ρ x'| ≤ T y - T x' := by
          refine le_of_tendsto_of_tendsto
            ((((hρc.comp continuous_snd).sub (hρc.comp continuous_fst)).abs.tendsto (x', y)).mono_left hl)
            ((((hTc.comp continuous_snd).sub (hTc.comp continuous_fst)).tendsto (x', y)).mono_left hl) ?_
          filter_upwards [hR] with z hz using h.abs_sub_le hT hρ hz
        have h4 := abs_le.1 h3
        exact ⟨by linarith [h4.2], by linarith [h4.1]⟩
      rcases lt_or_ge (T y - T x') ε with hlt | hge
      · exact hloc x' hx'L y 𝒰 hR hl hlt
      -- the point where `T` has increased by `ε / 2`
      have hmid : ∀ z : M × M, ∃ w, ConeLe C.withZero univ z.1 z.2 → ε / 2 ≤ T z.2 - T z.1 →
          ConeLe C.withZero univ z.1 w ∧ ConeLe C.withZero univ w z.2 ∧ T w = T z.1 + ε / 2 := by
        rintro ⟨a, b⟩
        by_cases hab : ConeLe C.withZero univ a b ∧ ε / 2 ≤ T b - T a
        · obtain ⟨⟨γ, s, t, hγ, rfl, rfl⟩, h3⟩ := hab
          obtain ⟨σ, hσ, h4⟩ := intermediate_value_Icc hγ.le (hTc.comp_continuousOn hγ.continuousOn)
            (show T (γ s) + ε / 2 ∈ Icc (T (γ s)) (T (γ t)) from ⟨by linarith, by linarith⟩)
          exact ⟨γ σ, fun _ _ ↦ ⟨⟨γ, s, σ, hγ.subarc le_rfl hσ.1 hσ.2 fun _ _ ↦ trivial, rfl, rfl⟩,
            ⟨γ, σ, t, hγ.subarc hσ.1 hσ.2 le_rfl fun _ _ ↦ trivial, rfl, rfl⟩, h4⟩⟩
        · exact ⟨a, fun h3 h4 ↦ absurd ⟨h3, h4⟩ hab⟩
      choose w hw using hmid
      have h3 : ∀ᶠ z in (𝒰 : Filter (M × M)), ε / 2 ≤ T z.2 - T z.1 ∧ T z.2 - T z.1 < B + 1 := by
        have hc : ContinuousAt (fun z : M × M ↦ T z.2 - T z.1) (x', y) :=
          ((hTc.comp continuous_snd).sub (hTc.comp continuous_fst)).continuousAt
        exact hl ((hc.eventually (lt_mem_nhds (show ε / 2 < T y - T x' by linarith))).and
          (hc.eventually (gt_mem_nhds (show T y - T x' < B + 1 by linarith))) |>.mono fun z hz ↦ ⟨hz.1.le, hz.2⟩)
      have h4 : ∀ᶠ z in (𝒰 : Filter (M × M)), ConeLe C.withZero univ z.1 (w z) ∧ ConeLe C.withZero univ (w z) z.2 ∧
          T (w z) = T z.1 + ε / 2 := by
        filter_upwards [hR, h3] with z k1 k2 using hw z k1 k2.1
      have h5 : ∀ᶠ z in (𝒰 : Filter (M × M)), w z ∈ L := by
        have hc : ∀ᶠ z in (𝒰 : Filter (M × M)), |ρ z.2 - ρ y| < 1 := by
          have hc : ContinuousAt (fun z : M × M ↦ |ρ z.2 - ρ y|) (x', y) :=
            ((hρc.comp continuous_snd).sub continuous_const).abs.continuousAt
          exact hl (hc.eventually (gt_mem_nhds (by simp)))
        filter_upwards [h3, h4, hc] with z k1 k2 k3
        have k4 := abs_le.1 (h.abs_sub_le hT hρ k2.2.1)
        have k5 := abs_lt.1 k3
        exact ⟨by linarith [k4.2, k5.1, k1.2, k2.2.2], by linarith [k4.1, k5.2, k1.2, k2.2.2]⟩
      obtain ⟨w₀, -, hw₀⟩ := hLc.ultrafilter_le_nhds (𝒰.map w) (le_principal_iff.2 h5)
      have hw₀' : Tendsto w 𝒰 (𝓝 w₀) := hw₀
      have hTw : T w₀ = T x' + ε / 2 := by
        refine tendsto_nhds_unique ((hTc.tendsto w₀).comp hw₀')
          (Tendsto.congr' (h4.mono fun z hz ↦ hz.2.2.symm) ?_)
        exact (((hTc.comp continuous_fst).add continuous_const).tendsto (x', y)).mono_left hl
      have hl1 : Tendsto Prod.fst (𝒰 : Filter (M × M)) (𝓝 x') := (continuous_fst.tendsto (x', y)).mono_left hl
      have hl2 : Tendsto Prod.snd (𝒰 : Filter (M × M)) (𝓝 y) := (continuous_snd.tendsto (x', y)).mono_left hl
      have h6 : ConeLe C.withZero univ x' w₀ := by
        refine hloc x' hx'L w₀ (𝒰.map fun z : M × M ↦ (z.1, w z)) (show ∀ᶠ z in (𝒰 : Filter (M × M)), ConeLe C.withZero univ z.1 (w z) from h4.mono fun z hz ↦ hz.1) ?_ (by linarith)
        rw [nhds_prod_eq]
        exact hl1.prodMk hw₀'
      have h7 : ConeLe C.withZero univ w₀ y := by
        refine ih w₀ (𝒰.map fun z : M × M ↦ (w z, z.2)) (show ∀ᶠ z in (𝒰 : Filter (M × M)), ConeLe C.withZero univ (w z) z.2 from h4.mono fun z hz ↦ hz.2.1) ?_ (by linarith) ?_
        · rw [nhds_prod_eq]
          exact hw₀'.prodMk hl2
        · push_cast at h2
          linarith
      exact h6.trans h7
  obtain ⟨m, hm⟩ := exists_nat_ge (B / (ε / 2))
  exact key m x 𝒰 hR hlim le_rfl ((div_le_iff₀ (by positivity)).1 hm)

/-- **A field with a steep function for a proper function is hyperbolic.** -/
theorem IsSteep.isHyperbolic (h : IsSteep C ρ T) (hT : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 T) (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 1 ρ)
    (hprop : IsProperMap ρ) : C.IsHyperbolic := by
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  refine ClosedConeField.isHyperbolic_iff.2 ⟨h.isRegular, fun x y hxy hyx ↦ ?_, h.isClosed_le hT hρ hprop, fun K hK ↦ ?_⟩
  · by_contra hne
    exact lt_asymm (h.lt_of_coneLe hT hxy hne) (h.lt_of_coneLe hT hyx (Ne.symm hne))
  · obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn hT.continuous.continuousOn
    obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
    refine ⟨ρ ⁻¹' Icc (-(r + 2 * c)) (r + 2 * c), hprop.isCompact_preimage isCompact_Icc, ?_⟩
    rintro z ⟨⟨x, hx, hxz⟩, y, hy, hzy⟩
    have h1 := abs_le.1 (h.abs_sub_le hT hρ hxz)
    have h2 := le_of_coneLe hT (fun z _ ↦ (h.incAt z).nondecAt) hzy
    have h3 := abs_le.1 (hc x hx)
    have h4 := abs_le.1 (hc y hy)
    have h5 := abs_le.1 (hr x hx)
    exact ⟨by linarith [h1.1, h3.1, h4.2, h5.1], by linarith [h1.2, h3.1, h4.2, h5.2]⟩

/-- **A field inside an open one with a hyperbolic hull is hyperbolic.** -/
theorem ClosedConeField.IsHyperbolic.of_enlargement {Ω : OpenConeField E M} (hCΩ : C.carrier ⊆ Ω.carrier)
    (hΩ : (ClosedConeField.hull Ω.carrier).IsHyperbolic) : C.IsHyperbolic := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap E M (n := 1) le_rfl h1
  obtain ⟨T, hT, h⟩ := exists_isSteep (n := 1) le_rfl h1 hCΩ hΩ hρ
  exact h.isHyperbolic hT hρ hprop

/-- **Hyperbolic is « there are a proper `ρ` and a `T` steep for it »**, both of the class of the manifold. The hypothesis `hstab` is the stability of
hyperbolicity (Bernard–Suhr, Corollary 1.7), used in one direction. -/
theorem exists_isSteep_iff {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] (hn1 : 1 ≤ n) (hn : n ≤ ∞)
    (hstab : C.IsHyperbolic → ∃ Ω : OpenConeField E M, C.carrier ⊆ Ω.carrier ∧
      (ClosedConeField.hull Ω.carrier).IsHyperbolic) :
    C.IsHyperbolic ↔ ∃ ρ T : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n ρ ∧ IsProperMap ρ ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) n T ∧ IsSteep C ρ T := by
  constructor
  · intro h
    obtain ⟨Ω, hCΩ, hΩ⟩ := hstab h
    obtain ⟨ρ, hρ, -, hprop⟩ := exists_contMDiff_isProperMap E M hn1 hn
    obtain ⟨T, hT, h⟩ := exists_isSteep hn1 hn hCΩ hΩ (hρ.of_le hn1)
    exact ⟨ρ, T, hρ, hprop, hT, h⟩
  · rintro ⟨ρ, T, hρ, hprop, hT, h⟩
    exact h.isHyperbolic (hT.of_le hn1) (hρ.of_le hn1) hprop

end Causal
