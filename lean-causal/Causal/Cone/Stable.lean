import Causal.Cone.Stable.Curves

/-!
# Hyperbolicity is stable

Target `T-cone-hyperbolic-stable`. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, Corollary 1.7.

> Each hyperbolic cone field admits a hyperbolic enlargement. Especially globally hyperbolic cone fields have globally hyperbolic
> enlargements.

* **`ClosedConeField.IsHyperbolic.exists_enlargement`**: `M` Hausdorff, σ-compact, `C¹` of finite dimension, `C` a hyperbolic closed cone field. There is an
  open cone field `Ω' ⊇ C` whose closed hull is hyperbolic. If no cone of `C` is empty, no cone of `Ω'` is.
* `ConePair` form: `ClosedConeField.IsHyperbolic.exists_globallyHyperbolic_pair`: when no cone of `C` is empty, the pair `Ω' ⊆ hull Ω'` is globally hyperbolic in
  ETT's sense.

## The argument

The paper deduces this from a steep function. Here it comes first. `K j` is a compact exhaustion with `J_C(K j, K j)` in the interior of `K (j+1)`, `Ω` an
enlarging sequence, and `n j` a rank from which the curves of `hull (Ω n)` in `K (j+2)` have a bounded number of steps, are not closed, and stay in the interior of
`K (j+1)` when their ends are in `K j` (`Causal.Cone.Count`). `Ω'` is patched from the `Ω (n j)`
(`ClosedConeField.exists_patched_enlargement`), `D = hull Ω'`; off the interior of `K j` it is inside `hull (Ω (n j))`.

1. A curve of `D` in `K (j+2)` with ends in `K j` stays in the interior of `K (j+1)`; so `J_D(K i, K i)` is in the interior of `K (i+1)`.
2. A closed curve of `D` is constant: take the first `K i` that it meets.
3. « Joined by a curve of `D` in `K (j+1)` » is a closed relation, by induction on `j`: such a curve goes to `K (j-1)`, moves in `K j`, and leaves, the two ends being
   off the interior of `K (j-1)`, where the steps are bounded. By 1, `≤_D` is closed.

## Hypothesis checklist

| Bernard–Suhr, Corollary 1.7 | here |
|---|---|
| `M` with a complete Riemannian metric | ⚠ weakened: Hausdorff, σ-compact, `C¹`, finite dimension |
| `C` hyperbolic, empty cones allowed | ✓ |
| « globally hyperbolic », in the paper hyperbolic with no empty cone | ✓ kept: no cone of `Ω'` is empty when no cone of `C` is |

## SCOPE (disclosed)

* Only existence: `Ω'` depends on the exhaustion and on the sequence. That a narrower enlargement is hyperbolic too is not stated.
* No steep function here; the paper's route is the other way round.
* `ConeStable.Data` is a tool for the proof, not a notion.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [T2Space M]

namespace ConeStable

/-- What the patched hull `D` is asked, with the exhaustion `K` and the closed fields `G j` around `D` off the interior of `K j`. -/
structure Data (D : ClosedConeField E M) (K : CompactExhaustion M) (G : ℕ → ClosedConeField E M) : Prop where
  /-- `D` is in `G 0`. -/
  zero : D.carrier ⊆ (G 0).carrier
  /-- Off the interior of `K j`, `D` is in `G j`. -/
  off : ∀ j, ∀ p ∈ D.carrier, p.1 ∉ interior (K j) → p ∈ (G j).carrier
  /-- Curves of `G j` in `K (j+2)` with ends in `K j` stay in the interior of `K (j+1)`. -/
  keep : ∀ j (γ : ℝ → M) (a b : ℝ), IsLipCurve (G j).withZero (K (j + 2)) γ a b → γ a ∈ K j → γ b ∈ K j → ∀ t ∈ Icc a b, γ t ∈ interior (K (j + 1))
  /-- Closed curves of `G j` in `K (j+2)` are constant. -/
  loop : ∀ j (γ : ℝ → M) (a b : ℝ), IsLipCurve (G j).withZero (K (j + 2)) γ a b → γ a = γ b → ∀ t ∈ Icc a b, γ t = γ a
  /-- The curves of `G j` in `K (j+2)` have boundedly many full steps, in finitely many chart balls. -/
  steps : ∀ j, ∃ (m : ℕ) (σ : Fin m → StepChart E M) (N : ℕ), (∀ i, (σ i).Bounds (G j) (K (j + 2))) ∧ K (j + 2) ⊆ ⋃ i, (σ i).ball (σ i).r ∧
    ∀ x y, ¬ IsRelChain (FullStep σ (G j).withZero (K (j + 2))) N x y

variable {D : ClosedConeField E M} {K : CompactExhaustion M} {G : ℕ → ClosedConeField E M}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A curve of `D` that avoids the interior of `K j` is a curve of `G j`. -/
theorem Data.of_avoid (h : Data D K G) {j : ℕ} {U : Set M} {γ : ℝ → M} {a b : ℝ} (hγ : IsLipCurve D.withZero U γ a b)
    (hj : ∀ t ∈ Icc a b, γ t ∉ interior (K j)) : IsLipCurve (G j).withZero U γ a b :=
  hγ.mono_of_avoid hj fun p hp hpj ↦ hp.imp (fun hp ↦ h.off j p hp hpj) id

omit [FiniteDimensional ℝ E] in
/-- A curve of `D` in `K (j+2)` with ends in `K j` stays in the interior of `K (j+1)`. -/
theorem Data.keep_step (h : Data D K G) (j : ℕ) {γ : ℝ → M} {a b : ℝ} (hγ : IsLipCurve D.withZero (K (j + 2)) γ a b) (ha : γ a ∈ K j)
    (hb : γ b ∈ K j) {t : ℝ} (ht : t ∈ Icc a b) : γ t ∈ interior (K (j + 1)) := by
  by_contra hc
  have hoff : γ t ∉ K j := fun h' ↦ hc (K.subset_interior_succ j h')
  obtain ⟨s, s', h1, h2, h3, h4, h5, h6, h7⟩ := hγ.exists_last_first (K.isCompact j).isClosed ha hb ht hoff
  exact hc (h.keep j γ s s' (h.of_avoid (hγ.subarc h1 (h2.trans h3).le h4 fun r hr ↦ hγ.mem r ⟨h1.trans hr.1, hr.2.trans h4⟩) h7) h5 h6 t
    ⟨h2.le, h3.le⟩)

omit [FiniteDimensional ℝ E] in
/-- **Curves of `D` with ends in `K i` stay in the interior of `K (i+1)`.** -/
theorem Data.keep_all (h : Data D K G) (i : ℕ) {γ : ℝ → M} {a b : ℝ} (hγ : IsLipCurve D.withZero univ γ a b) (ha : γ a ∈ K i)
    (hb : γ b ∈ K i) : ∀ t ∈ Icc a b, γ t ∈ interior (K (i + 1)) := by
  -- the curve is in some `K (i + 2 + m)`
  have key : ∀ m, (∀ t ∈ Icc a b, γ t ∈ K (i + 2 + m)) → ∀ t ∈ Icc a b, γ t ∈ interior (K (i + 1)) := by
    intro m
    induction m with
    | zero => exact fun hm t ht ↦ h.keep_step i (hγ.subarc le_rfl hγ.le le_rfl hm) ha hb ht
    | succ m ih =>
      refine fun hm ↦ ih fun t ht ↦ ?_
      have h1 : IsLipCurve D.withZero (K (i + 1 + m + 2)) γ a b := hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ by
        have := hm t ht
        rwa [show i + 2 + (m + 1) = i + 1 + m + 2 by ring] at this
      have h2 := interior_subset (h.keep_step (i + 1 + m) h1 (K.subset (by omega) ha) (K.subset (by omega) hb) ht)
      rwa [show i + 1 + m + 1 = i + 2 + m by ring] at h2
  have hc : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n ↦ interior (K n)) (fun _ ↦ isOpen_interior) (fun x _ ↦ by
      obtain ⟨n, hn⟩ := K.exists_mem_nhds x
      exact mem_iUnion.2 ⟨n, mem_interior_iff_mem_nhds.2 hn⟩) (Monotone.directed_le fun _ _ hmn ↦ interior_mono (K.subset hmn))
  exact key n fun t ht ↦ K.subset (by omega) (interior_subset (hn (mem_image_of_mem _ ht)))

omit [FiniteDimensional ℝ E] in
/-- A point between two points of `K i` is in the interior of `K (i+1)`, and the relations are realised there. -/
theorem Data.between (h : Data D K G) (i : ℕ) {x w y : M} (hx : x ∈ K i) (hy : y ∈ K i) (hxw : ConeLe D.withZero univ x w)
    (hwy : ConeLe D.withZero univ w y) : w ∈ interior (K (i + 1)) := by
  obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_concat_three hxw hwy
  exact h1 ▸ h.keep_all i hγ (h0 ▸ hx) (h2 ▸ hy) 1 ⟨zero_le_one, one_le_two⟩

omit [FiniteDimensional ℝ E] in
/-- **`D` is causal.** -/
theorem Data.isCausal (h : Data D K G) : D.causality.IsCausal := by
  -- a closed curve of `G j` in `K (j+2)` is constant: relational form
  have hrel : ∀ j {U : Set M}, U ⊆ K (j + 2) → (∀ x ∈ U, ∀ p ∈ D.carrier, p.1 = x → p ∈ (G j).carrier) → ∀ x y, ConeLe D.withZero U x y →
      ConeLe D.withZero U y x → x = y := by
    intro j U hU hD x y hxy hyx
    obtain ⟨γ, hγ, h0, h1, h2⟩ := exists_concat_three hxy hyx
    have hγ' : IsLipCurve (G j).withZero (K (j + 2)) γ 0 2 :=
      ⟨hγ.le, fun t ht ↦ hU (hγ.mem t ht), hγ.lip, hγ.vel_mem.mono fun t ht' ht ↦
        ⟨(ht' ht).1, (ht' ht).2.imp (fun hp ↦ hD _ (hγ.mem t (Ioo_subset_Icc_self ht)) _ hp rfl) id⟩⟩
    have h3 := h.loop j γ 0 2 hγ' (h0.trans h2.symm) 1 ⟨zero_le_one, one_le_two⟩
    rw [← h0, ← h1, h3]
  refine ClosedConeField.isCausal_iff.2 fun γ a b hγ hab s hs ↦ ?_
  have ha : a ∈ Icc a b := ⟨le_rfl, hγ.le⟩
  -- the first `K i` met by the curve
  have hex : ∃ i, ∃ t ∈ Icc a b, γ t ∈ K i := by
    obtain ⟨i, hi⟩ := K.exists_mem (γ a); exact ⟨i, a, ha, hi⟩
  classical
  obtain ⟨t, ht, hti⟩ := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ∀ t ∈ Icc a b, γ t ∉ K j := fun j hj t ht h' ↦ Nat.find_min hex hj ⟨t, ht, h'⟩
  set i := Nat.find hex with hi
  have hsub : γ '' Icc a b ⊆ K (i + 1) := by
    rintro _ ⟨r, hr, rfl⟩
    exact interior_subset (h.between i hti hti ((hγ.coneLe_of_loop hab ht hr).mono Subset.rfl (subset_univ _))
      ((hγ.coneLe_of_loop hab hr ht).mono Subset.rfl (subset_univ _)))
  have hloop : ∀ j, K (i + 1) ⊆ K (j + 2) → (∀ x ∈ γ '' Icc a b, ∀ p ∈ D.carrier, p.1 = x → p ∈ (G j).carrier) → γ s = γ a := fun j h1 h2 ↦
    hrel j (hsub.trans h1) h2 _ _ (hγ.coneLe_of_loop hab hs ha) (hγ.coneLe_of_loop hab ha hs)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · exact hloop 0 (K.subset (by omega)) fun _ _ p hp _ ↦ h.zero hp
  · refine hloop (i - 1) (K.subset (by omega)) ?_
    rintro _ ⟨r, hr, rfl⟩ p hp hpr
    exact h.off _ p hp fun h' ↦ hmin (i - 1) (by omega) r hr (hpr ▸ interior_subset h')

/-- « Joined by a curve of `D` in `F` » is closed, for a compact `F ⊆ K (j+2)` over which `D` is in `G j`. -/
theorem Data.isClosed_joined (h : Data D K G) (j : ℕ) {F : Set M} (hF : IsCompact F) (hFK : F ⊆ K (j + 2))
    (hFD : ∀ p ∈ D.carrier, p.1 ∈ F → p ∈ (G j).carrier) : IsClosed {z : M × M | ConeLe D.withZero F z.1 z.2} := by
  obtain ⟨m, σ, N, h1, h2, h3⟩ := h.steps j
  have hsub : ∀ {U : Set M} {x y : M}, U ⊆ F → ConeLe D.withZero U x y → ConeLe (G j).withZero U x y := by
    rintro U x y hU ⟨γ, a, b, hγ, hx, hy⟩
    exact ⟨γ, a, b, ⟨hγ.le, hγ.mem, hγ.lip, hγ.vel_mem.mono fun t ht' ht ↦
      ⟨(ht' ht).1, (ht' ht).2.imp (fun hp ↦ hFD _ hp (hU (hγ.mem t (Ioo_subset_Icc_self ht)))) id⟩⟩, hx, hy⟩
  refine ClosedConeField.isClosed_coneLe_of_joinedIn hF (σ := σ) (N := N) (fun i ↦ (h1 i).mono hFD hFK) ?_
  rintro _ _ ⟨γ, a, b, hγ, rfl, rfl⟩
  rcases hγ.exists_cut (hFK.trans h2) N with ⟨k, hk, z, h4, h5⟩ | ⟨z, h4⟩
  · exact ⟨k + 1, hk, (h4.mono fun _ _ h ↦ h.anyStep).snoc h5⟩
  · refine absurd (h4.mono fun x y hxy ↦ ?_) (h3 _ _)
    obtain ⟨i, h6, h7⟩ := hxy
    exact ⟨i, (hsub inter_subset_left h6).mono Subset.rfl (inter_subset_inter_left _ hFK), h7⟩

/-- **« Joined by a curve of `D` in `K (j+1)` » is closed.** -/
theorem Data.isClosed_joined_exhaustion (h : Data D K G) (j : ℕ) : IsClosed {z : M × M | ConeLe D.withZero (K (j + 1)) z.1 z.2} := by
  induction j with
  | zero => exact h.isClosed_joined 0 (K.isCompact 1) (K.subset (by omega)) fun p hp _ ↦ h.zero hp
  | succ j ih =>
    -- the part of `K (j+2)` off the interior of `K j`
    set F : Set M := K (j + 2) \ interior (K j) with hF
    have hFc : IsCompact F := (K.isCompact _).diff isOpen_interior
    have hG : IsClosed {z : M × M | ConeLe D.withZero F z.1 z.2} := h.isClosed_joined j hFc sdiff_subset fun p hp hpF ↦ h.off j p hp hpF.2
    set A : Set (M × M) := {z | ConeLe D.withZero F z.1 z.2} ∪ {z | z.1 = z.2} with hA
    have hAc : IsClosed A := hG.union (isClosed_eq continuous_fst continuous_snd)
    have hKj : IsCompact (K (j + 1)) := K.isCompact _
    -- to `K j`, inside `K (j+1)`, and away
    have h1 := isClosed_comp hAc (isClosed_comp ih hAc hKj) hKj
    have hFK : F ⊆ K (j + 1 + 1) := sdiff_subset
    have hKK : K (j + 1) ⊆ K (j + 1 + 1) := K.subset (by omega)
    refine isClosed_of_closure_subset ?_
    have hsub : {z : M × M | ConeLe D.withZero (K (j + 1 + 1)) z.1 z.2} ⊆ {z | ConeLe D.withZero F z.1 z.2} ∪
        {z : M × M | ∃ y ∈ K (j + 1), (z.1, y) ∈ A ∧ (y, z.2) ∈ {z : M × M | ∃ y ∈ K (j + 1), (z.1, y) ∈ {z : M × M | ConeLe D.withZero (K (j + 1)) z.1 z.2} ∧
          (y, z.2) ∈ A}} := by
      rintro ⟨x, y⟩ ⟨γ, a, b, hγ, rfl, rfl⟩
      have hT : IsCompact (Icc a b ∩ γ ⁻¹' (K j)) := isCompact_Icc.of_isClosed_subset
        (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc (K.isCompact j).isClosed) inter_subset_left
      rcases (Icc a b ∩ γ ⁻¹' (K j)).eq_empty_or_nonempty with he | hne
      · refine Or.inl ⟨γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ ⟨hγ.mem t ht, fun h' ↦ ?_⟩, rfl, rfl⟩
        have h'' : γ t ∈ K j := interior_subset h'
        exact eq_empty_iff_forall_notMem.1 he t ⟨ht, h''⟩
      · obtain ⟨s, ⟨hs, hsK⟩, hsmin⟩ := hT.exists_isLeast hne
        obtain ⟨t, ⟨ht, htK⟩, htmax⟩ := hT.exists_isGreatest hne
        have hst : s ≤ t := hsmin ⟨ht, htK⟩
        have hKj' : K j ⊆ K (j + 1) := K.subset (by omega)
        -- before `s` and after `t` the curve is off the interior of `K j`
        have hside : ∀ c d, a ≤ c → d ≤ b → c < d → (∀ r ∈ Ioo c d, γ r ∉ K j) → ConeLe D.withZero F (γ c) (γ d) := by
          intro c d hc hd hcd hoff
          refine ⟨γ, c, d, hγ.subarc hc hcd.le hd fun r hr ↦ ⟨hγ.mem r ⟨hc.trans hr.1, hr.2.trans hd⟩, fun h' ↦ ?_⟩, rfl, rfl⟩
          have hcont : ContinuousWithinAt γ (Ioo c d) r :=
            (hγ.continuousOn r ⟨hc.trans hr.1, hr.2.trans hd⟩).mono fun q hq ↦ ⟨hc.trans hq.1.le, hq.2.le.trans hd⟩
          haveI : (𝓝[Ioo c d] r).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hcd.ne]; exact hr
          obtain ⟨q, hq1, hq2⟩ := Filter.nonempty_of_mem (inter_mem (show γ ⁻¹' interior (K j) ∈ 𝓝[Ioo c d] r from hcont (isOpen_interior.mem_nhds h')) self_mem_nhdsWithin)
          exact hoff q hq2 (interior_subset hq1)
        have hfirst : (γ a, γ s) ∈ A := by
          rcases hs.1.eq_or_lt with h' | h'
          · exact Or.inr (by change γ a = γ s; rw [h'])
          · exact Or.inl (hside a s le_rfl hs.2 h' fun r hr hrK ↦ absurd (hsmin ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, hrK⟩) (not_le.2 hr.2))
        have hlast : (γ t, γ b) ∈ A := by
          rcases ht.2.eq_or_lt with h' | h'
          · exact Or.inr (by change γ t = γ b; rw [h'])
          · exact Or.inl (hside t b ht.1 le_rfl h' fun r hr hrK ↦ absurd (htmax ⟨⟨ht.1.trans hr.1.le, hr.2.le⟩, hrK⟩) (not_le.2 hr.1))
        have hmid : ConeLe D.withZero (K (j + 1)) (γ s) (γ t) := by
          have h2 := hγ.subarc (U' := K (j + 2)) hs.1 hst ht.2 fun r hr ↦ hγ.mem r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
          refine ⟨γ, s, t, h2.subarc le_rfl hst le_rfl fun r hr ↦ ?_, rfl, rfl⟩
          exact interior_subset (s := K (j + 1)) (h.keep_step j h2 hsK htK hr)
        refine Or.inr ⟨γ s, hKj' hsK, hfirst, ?_⟩
        exact ⟨γ t, hKj' htK, hmid, hlast⟩
    intro z hz
    -- the converse: such a composition is a curve of `K (j+2)`, for `z` in `K (j+2)²`
    have hzK : z ∈ K (j + 1 + 1) ×ˢ K (j + 1 + 1) := by
      have h2 : {z : M × M | ConeLe D.withZero (K (j + 1 + 1)) z.1 z.2} ⊆ K (j + 1 + 1) ×ˢ K (j + 1 + 1) := by
        rintro z ⟨γ, a, b, hγ, h3, h4⟩
        exact ⟨h3 ▸ hγ.mem a ⟨le_rfl, hγ.le⟩, h4 ▸ hγ.mem b ⟨hγ.le, le_rfl⟩⟩
      exact closure_minimal h2 ((K.isCompact _).isClosed.prod (K.isCompact _).isClosed) hz
    have hAle : ∀ x y, x ∈ K (j + 1 + 1) → (x, y) ∈ A → ConeLe D.withZero (K (j + 1 + 1)) x y := by
      rintro x y hx (h' | h')
      · exact h'.mono Subset.rfl hFK
      · obtain rfl : x = y := h'
        exact .refl hx
    rcases closure_minimal hsub (hG.union h1) hz with h' | ⟨y, hy, h2, y', hy', h3, h4⟩
    · exact h'.mono Subset.rfl hFK
    · exact ((hAle _ _ hzK.1 h2).trans (h3.mono Subset.rfl hKK)).trans (hAle _ _ (hKK hy') h4)

/-- **`D` is hyperbolic.** -/
theorem Data.isHyperbolic (h : Data D K G) (hreg : ∀ x, IsRegularCone (coneAt D.carrier x)) : D.IsHyperbolic := by
  refine ClosedConeField.isHyperbolic_of_exhaustion K hreg h.isCausal ?_ fun i ↦ ⟨K (i + 1), K.isCompact _, ?_⟩
  · refine isClosed_of_closure_subset ?_
    rintro ⟨x, y⟩ hxy
    -- `x` and `y` are in the interior of some `K i`
    obtain ⟨i₁, h1⟩ := K.exists_mem_nhds x
    obtain ⟨i₂, h2⟩ := K.exists_mem_nhds y
    set i := max i₁ i₂
    have hx : (K i : Set M) ∈ 𝓝 x := mem_of_superset h1 (K.subset (le_max_left _ _))
    have hy : (K i : Set M) ∈ 𝓝 y := mem_of_superset h2 (K.subset (le_max_right _ _))
    have h3 : (x, y) ∈ closure {z : M × M | ConeLe D.withZero (K (i + 1)) z.1 z.2} := by
      refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
      obtain ⟨⟨x', y'⟩, ⟨hV', hx', hy'⟩, γ, a, b, hγ, rfl, rfl⟩ := mem_closure_iff_nhds.1 hxy _ (inter_mem hV (prod_mem_nhds hx hy))
      exact ⟨_, hV', γ, a, b, hγ.subarc le_rfl hγ.le le_rfl fun t ht ↦ interior_subset (h.keep_all i hγ hx' hy' t ht), rfl, rfl⟩
    rw [(h.isClosed_joined_exhaustion i).closure_eq] at h3
    exact h3.mono Subset.rfl (subset_univ _)
  · rintro w ⟨⟨x, hx, hxw⟩, y, hy, hwy⟩
    exact interior_subset (h.between i hx hy hxw hwy)

end ConeStable

variable [SigmaCompactSpace M]

/-- **Hyperbolicity is stable** (Bernard–Suhr, Corollary 1.7): a hyperbolic closed cone field `C` lies in an open cone field whose closed hull is
hyperbolic. -/
theorem ClosedConeField.IsHyperbolic.exists_enlargement {C : ClosedConeField E M} (hC : C.IsHyperbolic) :
    ∃ Ω' : OpenConeField E M, C.carrier ⊆ Ω'.carrier ∧ (ClosedConeField.hull Ω'.carrier).IsHyperbolic := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, hK⟩ := hC.exists_exhaustion
  obtain ⟨Ω, hΩ, -, hΩreg⟩ := C.exists_isEnlarging (.full E M) (subset_univ _)
  have hreg := hΩreg hC.regular
  have hD : ∀ m n, m ≤ n → (ClosedConeField.hull (Ω n).carrier).carrier ⊆ (ClosedConeField.hull (Ω m).carrier).carrier :=
    fun _ _ h ↦ hΩ.hull_antitone h
  have hDC := hΩ.iInter_hull.subset
  -- the rank for `K (j+2)`
  have hrank : ∀ j, ∃ n, (∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve (ClosedConeField.hull (Ω n).carrier).withZero (K (j + 2)) γ a b → γ a ∈ K j →
      γ b ∈ K j → ∀ t ∈ Icc a b, γ t ∈ interior (K (j + 1))) ∧
      (∀ (γ : ℝ → M) (a b : ℝ), IsLipCurve (ClosedConeField.hull (Ω n).carrier).withZero (K (j + 2)) γ a b → γ a = γ b →
        ∀ t ∈ Icc a b, γ t = γ a) ∧
      ∃ (m : ℕ) (σ : Fin m → StepChart E M) (N : ℕ), (∀ i, (σ i).Bounds (ClosedConeField.hull (Ω n).carrier) (K (j + 2))) ∧
        K (j + 2) ⊆ ⋃ i, (σ i).ball (σ i).r ∧
        ∀ x y, ¬ IsRelChain (FullStep σ (ClosedConeField.hull (Ω n).carrier).withZero (K (j + 2))) N x y := by
    intro j
    have hKc := K.isCompact (j + 2)
    obtain ⟨N₁, h1⟩ := hC.exists_J_subset (D := fun n ↦ .hull (Ω n).carrier) hD hDC hKc (fun x _ ↦ hreg 0 x) (K.isCompact j)
      isOpen_interior (hK j)
    obtain ⟨N₂, h2⟩ := hC.exists_no_loop (D := fun n ↦ .hull (Ω n).carrier) hD hDC hKc fun x _ ↦ hreg 0 x
    obtain ⟨m, σ, hσ, hcov⟩ := (ClosedConeField.hull (Ω 0).carrier).exists_stepCharts hKc fun x _ ↦ hreg 0 x
    obtain ⟨N₃, h3⟩ := hC.exists_bound (D := fun n ↦ .hull (Ω n).carrier) hD hDC hKc
      fun i ↦ (hσ i).mono (fun _ hp _ ↦ hp) (subset_univ _)
    set n := max N₁ (max N₂ N₃)
    exact ⟨n, h1 n (le_max_left _ _), h2 n ((le_max_left _ _).trans (le_max_right _ _)), m, σ, N₃,
      fun i ↦ (hσ i).mono (fun _ hp _ ↦ hD 0 n (Nat.zero_le n) hp) (subset_univ _), hcov,
      h3 n ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose n hn1 hn2 hn3 using hrank
  obtain ⟨Ω', h1, h2, h3, h4⟩ := C.exists_patched_enlargement (fun j ↦ Ω (n j)) (fun j ↦ hΩ.subset _) K K.locallyFinite_compl_interior
  refine ⟨Ω', h1, ConeStable.Data.isHyperbolic (K := K) (G := fun j ↦ .hull (Ω (n j)).carrier)
    ⟨h2.trans (ClosedConeField.subset_hull _), fun j p hp hj ↦ ClosedConeField.subset_hull _ (h3 j p hp hj), hn1, hn2, hn3⟩ (h4 hC.regular)⟩

/-- **When no cone of `C` is empty, the enlargement gives a globally hyperbolic cone pair**, in ETT's sense, tarentin, with nowhere empty open cones. -/
theorem ClosedConeField.IsHyperbolic.exists_globallyHyperbolic_pair {C : ClosedConeField E M} (hC : C.IsHyperbolic)
    (hne : ∀ x, (coneAt C.carrier x).Nonempty) : ∃ P : ConePair E M, C.carrier ⊆ P.timelike.carrier ∧ P.causal.IsHyperbolic ∧
      (∀ x, (coneAt P.timelike.carrier x).Nonempty) ∧ P.causality.Tarentin ∧ P.causality.GloballyHyperbolic := by
  obtain ⟨Ω', h1, h2⟩ := hC.exists_enlargement
  have h3 : ∀ x, (coneAt Ω'.carrier x).Nonempty := fun x ↦ (hne x).mono fun _ hv ↦ h1 hv
  exact ⟨.ofOpen Ω', h1, h2, h3, ConePair.tarentin h3, h2.globallyHyperbolic (ConePair.ofOpen Ω').hasOrder⟩

end Causal
