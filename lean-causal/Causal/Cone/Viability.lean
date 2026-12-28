import Causal.Cone.Enlarge.Sequence
import Causal.Cone.Local
import Causal.Cone.Timelike

/-!
# A closed cone field without empty nor full cone has causal curves from every point

Target `T-cone-smooth-cauchy-time`, a tool. No label of ETT is certified.

`Causal.Cone.Timelike` has it when the open cones are nowhere empty. Here `C` is a closed cone field, and no open cone is asked inside it: an example is a
continuous field of half lines, whose causal curves are the integral curves up to the parameter (Peano's theorem).

* **`ClosedConeField.exists_ne_coneLe`**: no cone of `C` empty, none full: for every `p` some `y ≠ p` has `p ≤ y`.
* `ClosedConeField.exists_ne_coneLe_left`: some `y ≠ p` has `y ≤ p`.

The proof. Open cone fields `Ω_n` decrease to `C` (`exists_isEnlarging`). In a small ball of a chart, a linear form `l` increases along the causal curves of the
hulls. For each `n` a causal curve of the hull of `Ω_n` goes from `p` to a given sphere: otherwise the points reached stay in a compact ball, and from a
point of the closure where `l` is largest one can still go on along `Ω_n`. A limit of these curves is causal for `C`, and goes to the sphere.

## SCOPE (disclosed)

* One curve, from `p` to a sphere of a chart; no maximal curve. Bernard–Suhr (Proposition 2.14, Corollary 2.15) have more: a complete causal curve through each point, full cones allowed there, by a limit of longer and
  longer curves for a complete metric. What is here is what the library's lemmas on inextensible curves ask, `J^±(p) ≠ {p}`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff NNReal

noncomputable section

namespace Causal

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [FiniteDimensional ℝ E] [T2Space M]

/-- In a ball of a chart where `δ ‖w‖ ≤ l w` on the causal vectors of the hull of an open field `Ω` with a vector at each point, a causal curve of the hull
goes from the centre to the sphere of radius `r`. -/
private theorem exists_curve_to_sphere {Ω : OpenConeField E M} (hne : ∀ x, (coneAt Ω.carrier x).Nonempty)
    (hreg : ∀ x, IsRegularCone (coneAt (ClosedConeField.hull Ω.carrier).carrier x)) {p : M} {l : E →L[ℝ] ℝ} {δ r r' : ℝ} (hδ : 0 < δ)
    (hr : 0 < r) (hrr : r < r') (hball : Metric.closedBall (chartAt E p p) r' ⊆ (chartAt E p).target)
    (hl : ∀ q ∈ Metric.closedBall (chartAt E p p) r', ∀ w,
      chartVec p (q, w) ∈ (ClosedConeField.hull Ω.carrier).withZero → δ * ‖w‖ ≤ l w) :
    ∃ γ : ℝ → M, IsLipCurve (ClosedConeField.hull Ω.carrier).withZero
        ((chartAt E p).source ∩ chartAt E p ⁻¹' Metric.closedBall (chartAt E p p) r') γ 0 1 ∧
      γ 0 = p ∧ dist (chartAt E p (γ 1)) (chartAt E p p) = r := by
  set e := chartAt E p with he
  set D := ClosedConeField.hull Ω.carrier with hD
  set Q := ConePair.ofOpen Ω with hQ
  have hps : p ∈ e.source := mem_chart_source E p
  set U : Opens M := ⟨e.source ∩ e ⁻¹' Metric.ball (e p) r', e.isOpen_inter_preimage Metric.isOpen_ball⟩ with hU
  have hUU : (U : Set M) ⊆ e.source ∩ e ⁻¹' Metric.closedBall (e p) r' :=
    inter_subset_inter_right _ (preimage_mono Metric.ball_subset_closedBall)
  have hpU : p ∈ U := ⟨hps, Metric.mem_ball_self (hr.trans hrr)⟩
  by_contra hcon
  -- the points reached in `U` stay in the ball of radius `r`
  have hin : ∀ y, ConeLe D.withZero (U : Set M) p y → dist (e y) (e p) < r := by
    intro y hy
    by_contra hy'
    rw [not_lt] at hy'
    obtain ⟨γ, hγ, h0, h1⟩ := ConeLe.exists_unit hy
    have hcont : ContinuousOn (fun t ↦ dist (e (γ t)) (e p)) (Icc 0 1) := by
      exact continuous_dist.comp_continuousOn ((e.continuousOn.comp hγ.continuousOn fun t ht ↦ (hγ.mem t ht).1).prodMk
        continuousOn_const)
    obtain ⟨t, ht, h2⟩ := intermediate_value_Icc zero_le_one hcont (show r ∈ Icc _ _ from
      ⟨by simp only [h0, dist_self]; exact hr.le, by simp only [h1]; exact hy'⟩)
    obtain ⟨γ', hγ', h0', h1'⟩ := ConeLe.exists_unit (C := D) (U := (U : Set M)) (x := p) (y := γ t)
      ⟨γ, 0, t, hγ.subarc le_rfl ht.1 ht.2 fun s hs ↦ hγ.mem s ⟨hs.1, hs.2.trans ht.2⟩, h0, rfl⟩
    exact hcon ⟨γ', hγ'.mono Subset.rfl hUU, h0', by rw [h1']; exact h2⟩
  -- the closure of the set reached
  set S : Set M := {y | ConeLe D.withZero (U : Set M) p y} with hS
  have hKc : IsCompact (e.symm '' Metric.closedBall (e p) r) := (isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono ((Metric.closedBall_subset_closedBall hrr.le).trans hball))
  have hSK : S ⊆ e.symm '' Metric.closedBall (e p) r := fun y hy ↦
    ⟨e y, (hin y hy).le, e.left_inv hy.mem_right.1⟩
  have hclK : closure S ⊆ e.symm '' Metric.closedBall (e p) r := closure_minimal hSK hKc.isClosed
  have hclU : closure S ⊆ U := fun y hy ↦ by
    obtain ⟨q, hq, rfl⟩ := hclK hy
    have hqt := hball (Metric.closedBall_subset_closedBall hrr.le hq)
    exact ⟨e.map_target hqt, by rw [mem_preimage, e.right_inv hqt]; exact lt_of_le_of_lt hq hrr⟩
  obtain ⟨y, hy, hmax⟩ := (hKc.of_isClosed_subset isClosed_closure hclK).exists_isMaxOn
    ⟨p, subset_closure (ConeLe.refl hpU)⟩
    (l.continuous.comp_continuousOn (e.continuousOn.mono fun y hy ↦ (hclU hy).1))
  -- everything after `y` is `y`
  have hafter : ∀ b, Q.causality.lt U y b → b = y := by
    intro b hb
    obtain ⟨s, hs1, hs2⟩ := mem_closure_iff.1 hy _ (Q.causality.isOpen_lt_left U b) hb
    have hbS : b ∈ S := ConeLe.trans hs2 (Q.causality.le_of_lt hs1)
    have h1 : l (e b) ≤ l (e y) := hmax (subset_closure hbS)
    obtain ⟨γ, s', t', hγ, rfl, rfl⟩ := Q.causality.le_of_lt hb
    have h2 := hγ.norm_sub_le_form hδ.le (y := p) (p := l) (fun t ht ↦ (hγ.mem t ht).1)
      (fun t ht w hw ↦ hl _ (hUU (hγ.mem t ht)).2 w hw) (left_mem_Icc.2 hγ.le) (right_mem_Icc.2 hγ.le) hγ.le
    rw [map_sub] at h2
    have h3 : δ * ‖e (γ t') - e (γ s')‖ ≤ 0 := h2.trans (by linarith)
    have h4 : ‖e (γ t') - e (γ s')‖ ≤ 0 := nonpos_of_mul_nonpos_right h3 hδ
    exact e.injOn (hγ.mem t' (right_mem_Icc.2 hγ.le)).1 (hγ.mem s' (left_mem_Icc.2 hγ.le)).1
      (sub_eq_zero.1 (norm_le_zero_iff.1 h4))
  obtain ⟨-, -, b, -, -, hyb⟩ := ConePair.exists_lt_lt (P := Q) (hne y) (U := U) (hclU hy) univ_mem
  have ho : IsOpen ({y} : Set M) := by
    rw [show ({y} : Set M) = {b | Q.causality.lt U y b} from Subset.antisymm
      (singleton_subset_iff.2 (show Q.causality.lt U y y by rwa [hafter b hyb] at hyb)) hafter]
    exact Q.causality.isOpen_lt_right U y
  obtain ⟨v, hv⟩ := hne y
  haveI : Nontrivial E := ⟨⟨(v : E), 0, fun h0 ↦
    (hreg y).zero_notMem ((show v = 0 from h0) ▸ ClosedConeField.subset_hull _ hv)⟩⟩
  have h1 := (chartAt E y).isOpen_image_of_subset_source ho (singleton_subset_iff.2 (mem_chart_source E y))
  rw [image_singleton] at h1
  haveI := Module.punctured_nhds_neBot ℝ E (chartAt E y y)
  exact not_isOpen_singleton _ h1

variable [SigmaCompactSpace M]

/-- **From every point goes a causal curve which is not constant**, when no cone is empty and none is full. -/
theorem ClosedConeField.exists_ne_coneLe (C : ClosedConeField E M) (hreg : ∀ x, IsRegularCone (coneAt C.carrier x))
    (hne : ∀ x, (coneAt C.carrier x).Nonempty) (p : M) : ∃ y, ConeLe C.withZero univ p y ∧ y ≠ p := by
  obtain ⟨Ω, hΩ, -, hΩr⟩ := C.exists_isEnlarging (OpenConeField.full (E := E) (M := M)) (subset_univ _)
  set D : ℕ → ClosedConeField E M := fun n ↦ .hull (Ω n).carrier with hD
  have hDr : ∀ n x, IsRegularCone (coneAt (D n).carrier x) := hΩr hreg
  set e := chartAt E p with he
  have hps : p ∈ e.source := mem_chart_source E p
  have hq₀ : e p ∈ e.target := e.map_source hps
  obtain ⟨l, hl⟩ := ClosedConeField.inChart_isRegular (hDr 0 p)
  obtain ⟨δ, hδ, hev⟩ := (D 0).exists_norm_le_form hq₀ hl
  obtain ⟨r', hr', hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hev (e.open_target.mem_nhds hq₀))
  have hanti : ∀ m n, m ≤ n → (D n).carrier ⊆ (D m).carrier := fun m n h ↦ hΩ.hull_antitone h
  have hln : ∀ n, ∀ q ∈ Metric.closedBall (e p) r', ∀ w, chartVec p (q, w) ∈ (D n).withZero → δ * ‖w‖ ≤ l w :=
    fun n q hq w hw ↦ (hball hq).1 w (union_subset_union_left _ (hanti 0 n (Nat.zero_le n)) hw)
  -- the curves, with a common Lipschitz constant
  have hcurve : ∀ n, ∃ γ : ℝ → M, IsLipCurve (D n).withZero (e.source ∩ e ⁻¹' Metric.closedBall (e p) r') γ 0 1 ∧
      γ 0 = p ∧ dist (e (γ 1)) (e p) = r' / 2 ∧
        LipschitzOnWith (Real.toNNReal ((‖l‖ * (r' / 2) + 1) / δ)) (fun t ↦ e (γ t)) (Icc 0 1) := fun n ↦ by
    obtain ⟨γ, h1, h2, h3⟩ := exists_curve_to_sphere (Ω := Ω n) (fun x ↦ (hne x).mono fun v hv ↦ hΩ.subset n hv) (hDr n) (p := p) hδ
      (half_pos hr') (half_lt_self hr') (fun q hq ↦ (hball hq).2) (hln n)
    obtain ⟨γ', k1, k2, k3, k4⟩ := h1.exists_reparam (y := p) (p := l) hδ (fun t ht ↦ (h1.mem t ht).1)
      (fun t ht w hw ↦ hln n _ (h1.mem t ht).2 w hw) (Λ := ‖l‖ * (r' / 2) + 1) (by
        rw [h2]
        have h4 := (le_abs_self _).trans (l.le_opNorm (e (γ 1) - e p))
        rw [← dist_eq_norm, h3] at h4
        linarith)
    exact ⟨γ', k1, k2.trans h2, by rw [k3]; exact h3, k4⟩
  choose c h1 h2 h3 h4 using hcurve
  obtain ⟨φ, d, hφ, hd1, hd2, hd3⟩ := exists_subseq_of_lipschitzOnWith (isCompact_closedBall (e p) r')
    h4 fun n t ht ↦ ((h1 n).mem t ht).2
  have hdt : ∀ t ∈ Icc (0 : ℝ) 1, d t ∈ e.target := fun t ht ↦ (hball (hd2 t ht)).2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun n ↦ e (c (φ n) t)) atTop (𝓝 (d t)) := fun t ht ↦
    (hd3 t ht).comp (tendsto_id.prodMk (tendsto_const_nhdsWithin ht))
  have hd0 : d 0 = e p := tendsto_nhds_unique (hpt 0 h01) (by simp only [h2]; exact tendsto_const_nhds)
  have hd1' : dist (d 1) (e p) = r' / 2 := by
    refine tendsto_nhds_unique ((hpt 1 h11).dist tendsto_const_nhds) ?_
    simp only [h3]; exact tendsto_const_nhds
  have hγ : IsLipCurve C.withZero univ (fun t ↦ e.symm (d t)) 0 1 := by
    refine IsLipCurve.of_tendsto (D := fun n ↦ D (φ n)) (c := fun n ↦ c (φ n)) (fun m n h ↦ hanti _ _ (hφ.monotone h)) ?_ zero_le_one
      (fun n ↦ h1 (φ n)) (fun t ht ↦ ?_) (fun t ht ↦ ?_) fun _ _ ↦ trivial
    · intro v hv
      refine hΩ.iInter_hull.subset (mem_iInter.2 fun n ↦ ?_)
      exact hanti n (φ n) (hφ.id_le n) (mem_iInter.1 hv n)
    · refine (((e.continuousAt_symm (hdt t ht)).tendsto).comp (hd3 t ht)).congr' ?_
      filter_upwards [prod_mem_prod univ_mem self_mem_nhdsWithin] with z hz
      exact e.left_inv ((h1 (φ z.1)).mem z.2 hz.2).1
    · have h5 : LipAt E d (Icc 0 1) t := ⟨(hd1.continuousOn t ht), _, Icc 0 1, self_mem_nhdsWithin, hd1⟩
      exact h5.comp (f := e.symm) (contMDiffAt_chart_symm (hdt t ht))
  refine ⟨e.symm (d 1), ⟨_, 0, 1, hγ, by simp only [hd0]; exact e.left_inv hps, rfl⟩, fun h ↦ ?_⟩
  have h6 : d 1 = e p := by rw [← h, e.right_inv (hdt 1 h11)]
  rw [h6, dist_self] at hd1'
  linarith

/-- **To every point comes a causal curve which is not constant.** -/
theorem ClosedConeField.exists_ne_coneLe_left (C : ClosedConeField E M) (hreg : ∀ x, IsRegularCone (coneAt C.carrier x))
    (hne : ∀ x, (coneAt C.carrier x).Nonempty) (p : M) : ∃ y, ConeLe C.withZero univ y p ∧ y ≠ p := by
  obtain ⟨y, h1, h2⟩ := C.reverse.exists_ne_coneLe (fun x ↦ by
    obtain ⟨l, hl⟩ := hreg x
    exact ⟨-l, fun v hv ↦ by simpa using hl (-v) hv⟩) (fun x ↦ by
    obtain ⟨v, hv⟩ := hne x
    refine ⟨-v, ?_⟩
    change - -v ∈ coneAt C.carrier x
    rwa [neg_neg]) p
  refine ⟨y, ?_, h2⟩
  have hZ : C.reverse.withZero = negVec ⁻¹' C.withZero := by
    ext q
    refine or_congr Iff.rfl ?_
    change q.2 = 0 ↔ -q.2 = 0
    exact neg_eq_zero.symm
  rw [hZ] at h1
  exact coneLe_reverse_iff.1 h1

end Causal
