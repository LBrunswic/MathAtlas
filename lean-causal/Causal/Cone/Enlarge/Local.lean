import Causal.Cone.Reparam
import Causal.Cone.Chart

/-!
# Cone fields between a closed and an open one, near a point

Target `T-cone-enlargements`. No label of ETT is certified. Source: Bernard–Suhr, arXiv 1512.08410, § 2.1.

`C` is a closed cone field, `Ω` an open one containing it, `M` a `C¹` manifold of finite dimension.

* `chartCoord y p`: the coordinate of a tangent vector `p` in the chart at `y`.
* `ClosedConeField.exists_nhds_form_pos`: a linear form positive on the cone of `C` at `y` is positive on its cones near `y`.
* **`ClosedConeField.exists_forms`**: at a point where the cone of `C` is regular, finitely many linear forms `l` separate it
  from `Ω`: near `y`, the `l` are positive on `C`, and a non-zero vector on which all the `l` are `≥ 0` is in `Ω`. One of the
  forms is positive on these vectors.
* `OpenConeField.piece`, `ClosedConeField.piece`: the vectors with all `l > 0` over a closed set `B` of the chart, and every
  vector elsewhere; the non-zero vectors with all `l ≥ 0` over an open set `O`, and every vector elsewhere.

## SCOPE (disclosed)

* The cone of `C` may be empty at `y`. The vectors on which all the `l` are `≥ 0` are in `Ω` then too; it is not claimed that there is none.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M]

/-! ### Coordinates of a tangent vector -/

/-- The coordinate of a tangent vector in the chart at `y`. -/
def chartCoord (y : M) (p : TangentBundle 𝓘(ℝ, E) M) : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) p.1 p.2

theorem chartCoord_smul (y x : M) (k : ℝ) (v : TangentSpace 𝓘(ℝ, E) x) :
    chartCoord y ⟨x, k • v⟩ = k • chartCoord y ⟨x, v⟩ := map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) x) k v

theorem chartCoord_add (y x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    chartCoord y ⟨x, v + w⟩ = chartCoord y ⟨x, v⟩ + chartCoord y ⟨x, w⟩ :=
  map_add (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) x) v w

section Manifold

variable [IsManifold 𝓘(ℝ, E) 1 M]

theorem isC1Chart_chartAt (y : M) : IsC1Chart E E (chartAt E y) :=
  ⟨fun _ hx ↦ contMDiffAt_chart hx, fun _ hq ↦ contMDiffAt_chart_symm hq⟩

theorem continuousOn_chartCoord (y : M) :
    ContinuousOn (chartCoord (E := E) y) {p | p.1 ∈ (chartAt E y).source} :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).comp_continuousOn
    (isC1Chart_chartAt y).continuousOn_tangentMap

theorem chartVec_chartCoord {y : M} {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ (chartAt E y).source) :
    chartVec y (chartAt E y p.1, chartCoord y p) = p := (isC1Chart_chartAt y).tangentMap_symm hp

theorem chartCoord_eq_zero {y : M} {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ (chartAt E y).source) :
    chartCoord y p = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    exact (isC1Chart_chartAt y).injective_mfderiv hp (h.trans (map_zero _).symm)
  · intro h
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) p.1 p.2 = 0
    rw [h, map_zero]

theorem isOpen_chartCoord_preimage (y : M) {T : Set E} (hT : IsOpen T) :
    IsOpen {p : TangentBundle 𝓘(ℝ, E) M | p.1 ∈ (chartAt E y).source ∧ chartCoord y p ∈ T} :=
  (continuousOn_chartCoord y).isOpen_inter_preimage
    ((chartAt E y).open_source.preimage (FiberBundle.continuous_proj _ _)) hT

/-! ### Cones cut out by forms over a set of the chart -/

/-- The vectors on which the forms of `L` are positive, over the closed set `B`; every vector elsewhere. -/
def OpenConeField.piece (y : M) {L : Set (E →L[ℝ] ℝ)} (hL : L.Finite) {B : Set M} (hB : IsClosed B)
    (hBs : B ⊆ (chartAt E y).source) : OpenConeField E M where
  carrier := {p | p.1 ∈ B → ∀ l ∈ L, 0 < l (chartCoord y p)}
  isCone x := by
    refine ⟨fun k v hk hv hx l hl ↦ ?_, fun v w hv hw hx l hl ↦ ?_⟩
    · rw [chartCoord_smul, map_smul, smul_eq_mul]; exact mul_pos hk (hv hx l hl)
    · rw [chartCoord_add, map_add]; exact add_pos (hv hx l hl) (hw hx l hl)
  isOpen := by
    have : {p : TangentBundle 𝓘(ℝ, E) M | p.1 ∈ B → ∀ l ∈ L, 0 < l (chartCoord y p)} =
        (TotalSpace.proj ⁻¹' Bᶜ) ∪ {p | p.1 ∈ (chartAt E y).source ∧ chartCoord y p ∈ ⋂ l ∈ L, {w | 0 < l w}} := by
      ext p
      by_cases hp : p.1 ∈ B
      · simp [hp, hBs hp]
      · simp [hp]
    rw [this]
    exact (hB.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).union
      (isOpen_chartCoord_preimage y (hL.isOpen_biInter fun l _ ↦ isOpen_lt continuous_const l.continuous))

/-- The non-zero vectors on which the forms of `L` are `≥ 0`, over the open set `O`; every vector elsewhere. A form `p₀` is
positive on them. -/
def ClosedConeField.piece (y : M) {L : Set (E →L[ℝ] ℝ)} {p₀ : E →L[ℝ] ℝ}
    (hL : ∀ w : E, w ≠ 0 → (∀ l ∈ L, 0 ≤ l w) → 0 < p₀ w) {O : Set M} (hO : IsOpen O)
    (hOs : O ⊆ (chartAt E y).source) : ClosedConeField E M where
  carrier := {p | p.1 ∈ O → p.2 ≠ 0 ∧ ∀ l ∈ L, 0 ≤ l (chartCoord y p)}
  isCone x := by
    have hpos : ∀ v : TangentSpace 𝓘(ℝ, E) x, x ∈ O → v ≠ 0 → (∀ l ∈ L, 0 ≤ l (chartCoord y ⟨x, v⟩)) →
        0 < p₀ (chartCoord y ⟨x, v⟩) := fun v hx hv h ↦
      hL _ (fun h0 ↦ hv ((chartCoord_eq_zero (p := ⟨x, v⟩) (hOs hx)).1 h0)) h
    refine ⟨fun k v hk hv hx ↦ ⟨smul_ne_zero hk.ne' (hv hx).1, fun l hl ↦ ?_⟩, fun v w hv hw hx ↦ ⟨fun h0 ↦ ?_, fun l hl ↦ ?_⟩⟩
    · rw [chartCoord_smul, map_smul, smul_eq_mul]; exact mul_nonneg hk.le ((hv hx).2 l hl)
    · have h1 := add_pos (hpos v hx (hv hx).1 (hv hx).2) (hpos w hx (hw hx).1 (hw hx).2)
      rw [← map_add, ← chartCoord_add] at h1
      rw [(chartCoord_eq_zero (p := ⟨x, v + w⟩) (hOs hx)).2 h0, map_zero] at h1
      exact lt_irrefl _ h1
    · rw [chartCoord_add, map_add]; exact add_nonneg ((hv hx).2 l hl) ((hw hx).2 l hl)
  full_or_regular x := by
    by_cases hx : x ∈ O
    · refine Or.inr ⟨p₀.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) x), fun v hv ↦ ?_⟩
      exact hL _ (fun h0 ↦ (hv hx).1 ((chartCoord_eq_zero (p := ⟨x, v⟩) (hOs hx)).1 h0)) (hv hx).2
    · exact Or.inl (eq_univ_of_forall fun v h ↦ absurd h hx)
  isClosed := by
    have : ({p : TangentBundle 𝓘(ℝ, E) M | p.1 ∈ O → p.2 ≠ 0 ∧ ∀ l ∈ L, 0 ≤ l (chartCoord y p)} ∪ zeroVec E M)ᶜ =
        (TotalSpace.proj ⁻¹' O) ∩ {p | p.1 ∈ (chartAt E y).source ∧ chartCoord y p ∈ ⋃ l ∈ L, {w | l w < 0}} := by
      ext p
      simp only [mem_compl_iff, mem_union, mem_setOf_eq, zeroVec, mem_inter_iff, mem_preimage, mem_iUnion, exists_prop]
      constructor
      · intro h
        have h1 : p.1 ∈ O := by_contra fun hc ↦ h (Or.inl fun h ↦ absurd h hc)
        refine ⟨h1, hOs h1, ?_⟩
        by_contra hc
        push Not at hc
        exact h (Or.inl fun _ ↦ ⟨fun h0 ↦ h (Or.inr h0), hc⟩)
      · rintro ⟨h1, h2, l, hl, h3⟩ (h | h)
        · exact absurd ((h h1).2 l hl) (not_le.2 h3)
        · rw [(chartCoord_eq_zero h2).2 h, map_zero] at h3
          exact lt_irrefl _ h3
    rw [← isOpen_compl_iff, this]
    exact (hO.preimage (FiberBundle.continuous_proj _ _)).inter (isOpen_chartCoord_preimage y
      (isOpen_biUnion fun l _ ↦ isOpen_lt l.continuous continuous_const))

theorem ClosedConeField.piece_isRegular {y : M} {L : Set (E →L[ℝ] ℝ)} {p₀ : E →L[ℝ] ℝ}
    (hL : ∀ w : E, w ≠ 0 → (∀ l ∈ L, 0 ≤ l w) → 0 < p₀ w) {O : Set M} (hO : IsOpen O)
    (hOs : O ⊆ (chartAt E y).source) {x : M} (hx : x ∈ O) :
    IsRegularCone (coneAt (ClosedConeField.piece y hL hO hOs).carrier x) :=
  ⟨p₀.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y) x), fun v hv ↦
    hL _ (fun h0 ↦ (hv hx).1 ((chartCoord_eq_zero (p := ⟨x, v⟩) (hOs hx)).1 h0)) (hv hx).2⟩

/-! ### Forms near a point -/

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The cone in the chart at `y`, at `y`, is regular when the cone at `y` is. -/
theorem ClosedConeField.inChart_isRegular {C : ClosedConeField E M} {y : M} (h : IsRegularCone (coneAt C.carrier y)) :
    IsRegularCone (C.inChart y (chartAt E y y)) := by
  obtain ⟨p', hp'⟩ : IsRegularCone (coneAt C.carrier ((chartAt E y).symm (chartAt E y y))) := by
    rwa [(chartAt E y).left_inv (mem_chart_source E y)]
  exact ⟨p'.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E y).symm (chartAt E y y)), fun v hv ↦ hp' _ hv⟩

/-- **A form positive on the cone at `y` is positive on the cones near `y`.** -/
theorem ClosedConeField.exists_nhds_form_pos (C : ClosedConeField E M) {y : M} {l : E →L[ℝ] ℝ}
    (hl : ∀ w ∈ C.inChart y (chartAt E y y), 0 < l w) :
    ∃ N ∈ 𝓝 y, N ⊆ (chartAt E y).source ∧ ∀ p ∈ C.carrier, p.1 ∈ N → 0 < l (chartCoord y p) := by
  set e := chartAt E y with he
  have hy : y ∈ e.source := mem_chart_source E y
  obtain ⟨δ, hδ, hev⟩ := C.exists_norm_le_form (e.map_source hy) hl
  refine ⟨e.source ∩ {x | ∀ w, chartVec y (e x, w) ∈ C.withZero → δ * ‖w‖ ≤ l w},
    inter_mem (e.open_source.mem_nhds hy) ((e.continuousAt hy).eventually hev), inter_subset_left, fun p hp hpN ↦ ?_⟩
  have hw : chartVec y (e p.1, chartCoord y p) ∈ C.carrier := by rw [chartVec_chartCoord hpN.1]; exact hp
  have h1 := hpN.2 _ (Or.inl hw)
  rcases eq_or_ne (chartCoord y p) 0 with h0 | h0
  · -- the cone at `p.1` contains `0`, so it is full
    exfalso
    rw [h0] at hw
    have hfull : C.inChart y (e p.1) = univ :=
      (C.inChart_full_or_regular y (e p.1)).resolve_right fun hr ↦ hr.zero_notMem hw
    have hall : ∀ w : E, δ * ‖w‖ ≤ l w := fun w ↦ hpN.2 w (Or.inl (hfull.symm ▸ mem_univ w : w ∈ C.inChart y (e p.1)))
    rcases subsingleton_or_nontrivial E with hE | hE
    · have h2 : (0 : E) ∈ C.inChart y (e y) := by rwa [Subsingleton.elim (e y) (e p.1)]
      simpa using hl 0 h2
    · obtain ⟨w, hw'⟩ := exists_ne (0 : E)
      have h3 := hall w
      have h4 := hall (-w)
      rw [norm_neg, map_neg] at h4
      have h5 : 0 < δ * ‖w‖ := mul_pos hδ (norm_pos_iff.2 hw')
      linarith
  · exact (mul_pos hδ (norm_pos_iff.2 h0)).trans_le h1

/-- **Finitely many forms separate a regular closed cone from an open one, near a point.** -/
theorem ClosedConeField.exists_forms (C : ClosedConeField E M) (Ω : OpenConeField E M) (hCΩ : C.carrier ⊆ Ω.carrier)
    {y : M} (hreg : IsRegularCone (coneAt C.carrier y)) :
    ∃ (L : Set (E →L[ℝ] ℝ)) (p₀ : E →L[ℝ] ℝ), L.Finite ∧ p₀ ∈ L ∧ (∀ w : E, w ≠ 0 → (∀ l ∈ L, 0 ≤ l w) → 0 < p₀ w) ∧
      ∃ N ∈ 𝓝 y, N ⊆ (chartAt E y).source ∧ ∀ p : TangentBundle 𝓘(ℝ, E) M, p.1 ∈ N →
        (p ∈ C.carrier → ∀ l ∈ L, 0 < l (chartCoord y p)) ∧
        (p.2 ≠ 0 → (∀ l ∈ L, 0 ≤ l (chartCoord y p)) → p ∈ Ω.carrier) := by
  set e := chartAt E y with he
  have hy : y ∈ e.source := mem_chart_source E y
  have hq₀ : e y ∈ e.target := e.map_source hy
  obtain ⟨p₀, hp₀⟩ := C.inChart_isRegular hreg
  -- the open cones in the chart
  have hΩsmul : ∀ (q : E) (k : ℝ) (w : E), 0 < k → chartVec y (q, w) ∈ Ω.carrier → chartVec y (q, k • w) ∈ Ω.carrier := by
    intro q k w hk hw
    have := (Ω.isCone _).smul hk hw
    rw [← map_smul] at this
    exact this
  have hvec : Continuous fun w : E ↦ chartVec y (e y, w) :=
    (continuousOn_chartVec y).comp_continuous (by fun_prop) fun w ↦ ⟨hq₀, trivial⟩
  set A : Set E := {w | chartVec y (e y, w) ∈ Ω.carrier ∧ 0 < p₀ w} with hA
  have hAo : IsOpen A := (Ω.isOpen.preimage hvec).inter (isOpen_lt continuous_const p₀.continuous)
  have hKA : ∀ w ∈ C.inChart y (e y), w ∈ A := fun w hw ↦ ⟨hCΩ hw, hp₀ w hw⟩
  have hT : IsCompact (Metric.sphere (0 : E) 1 \ A) := (isCompact_sphere _ _).diff hAo
  -- a form negative at each unit vector off `A`
  have hform : ∀ w : E, ∃ l : E →L[ℝ] ℝ, w ∈ Metric.sphere (0 : E) 1 \ A →
      (∀ z ∈ C.inChart y (e y), 0 < l z) ∧ l w < 0 := by
    intro w
    by_cases hw : w ∈ Metric.sphere (0 : E) 1 \ A
    · obtain ⟨l, h1, h2⟩ := exists_form_neg (C.inChart_isCone y (e y)) (C.isClosed_inChart hq₀)
        (C.inChart_full_or_regular y (e y)) (v := w) (by
          rintro (h | h)
          · exact hw.2 (hKA w h)
          · have h3 := hw.1
            rw [show w = 0 from h] at h3
            simp at h3)
      exact ⟨l, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hw⟩
  choose l hl using hform
  obtain ⟨t, ht, htc⟩ := hT.elim_nhds_subcover (fun w ↦ {z | l w z < 0}) fun w hw ↦
    (isOpen_lt (l w).continuous continuous_const).mem_nhds (hl w hw).2
  set L : Set (E →L[ℝ] ℝ) := insert p₀ (l '' (t : Set E)) with hL
  have hLf : L.Finite := (t.finite_toSet.image l).insert p₀
  have hLpos : ∀ m ∈ L, ∀ z ∈ C.inChart y (e y), 0 < m z := by
    rintro m (rfl | ⟨w, hw, rfl⟩)
    exacts [hp₀, (hl w (ht w hw)).1]
  have hLA : ∀ w : E, w ≠ 0 → (∀ m ∈ L, 0 ≤ m w) → ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 ∩ A := by
    intro w hw h
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hs : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 := by simp [norm_smul, hn.ne']
    refine ⟨hs, by_contra fun hc ↦ ?_⟩
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (htc ⟨hs, hc⟩)
    have h1 : l z (‖w‖⁻¹ • w) < 0 := hz'
    rw [map_smul, smul_eq_mul] at h1
    exact absurd (mul_nonneg (inv_pos.2 hn).le (h (l z) (Or.inr ⟨z, hz, rfl⟩))) (not_le.2 h1)
  have hLp : ∀ w : E, w ≠ 0 → (∀ m ∈ L, 0 ≤ m w) → 0 < p₀ w := by
    intro w hw h
    have h1 := (hLA w hw h).2.2
    rw [map_smul, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 (inv_nonneg.2 (norm_nonneg w))
  -- the neighbourhood where the forms are positive on `C`
  have hN1 : ∀ m ∈ L, ∃ N ∈ 𝓝 y, N ⊆ e.source ∧ ∀ p ∈ C.carrier, p.1 ∈ N → 0 < m (chartCoord y p) :=
    fun m hm ↦ C.exists_nhds_form_pos (hLpos m hm)
  choose! N₁ hN₁ hN₁s hN₁p using hN1
  -- the neighbourhood where the closed cone of the forms is in `Ω`
  set Q : Set E := Metric.sphere (0 : E) 1 ∩ ⋂ m ∈ L, {w | 0 ≤ m w} with hQ
  have hQc : IsCompact Q := (isCompact_sphere _ _).inter_right
    (isClosed_biInter fun m _ ↦ isClosed_le continuous_const m.continuous)
  have hQΩ : ∀ᶠ q in 𝓝 (e y), ∀ w ∈ Q, chartVec y (q, w) ∈ Ω.carrier := by
    refine hQc.eventually_forall_of_forall_eventually fun w hw ↦ ?_
    have hw0 : w ≠ 0 := fun h ↦ by have := hw.1; simp [h] at this
    have h1 := (hLA w hw0 fun m hm ↦ mem_iInter₂.1 hw.2 m hm).2.1
    have h2 : ‖w‖ = 1 := by simpa using hw.1
    rw [h2, inv_one, one_smul] at h1
    exact ((continuousOn_chartVec y).continuousAt ((e.open_target.prod isOpen_univ).mem_nhds ⟨hq₀, trivial⟩ :
      e.target ×ˢ (univ : Set E) ∈ 𝓝 (e y, w))).eventually (Ω.isOpen.mem_nhds h1)
  refine ⟨L, p₀, hLf, Or.inl rfl, hLp, e.source ∩ ((⋂ m ∈ L, N₁ m) ∩ {x | ∀ w ∈ Q, chartVec y (e x, w) ∈ Ω.carrier}),
    inter_mem (e.open_source.mem_nhds hy) (inter_mem ((biInter_mem hLf).2 hN₁) ((e.continuousAt hy).eventually hQΩ)),
    inter_subset_left, fun p hp ↦ ⟨fun hpC m hm ↦ hN₁p m hm p hpC (mem_iInter₂.1 hp.2.1 m hm), fun hp0 h ↦ ?_⟩⟩
  have hc0 : chartCoord y p ≠ 0 := fun h ↦ hp0 ((chartCoord_eq_zero hp.1).1 h)
  have hn : 0 < ‖chartCoord y p‖ := norm_pos_iff.2 hc0
  have h1 : ‖chartCoord y p‖⁻¹ • chartCoord y p ∈ Q := by
    refine ⟨(hLA _ hc0 h).1, mem_iInter₂.2 fun m hm ↦ ?_⟩
    change 0 ≤ m (‖chartCoord y p‖⁻¹ • chartCoord y p)
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (inv_pos.2 hn).le (h m hm)
  have h2 := hΩsmul _ _ _ hn (hp.2.2 _ h1)
  rwa [smul_inv_smul₀ hn.ne', chartVec_chartCoord hp.1] at h2

end Manifold

end Causal
