import Causal.Remarks.SingularFlow
import Causal.GXSingularGlue

/-!
# A model of `E_{≥0}` modulo a translation along its line

Programme target T-loc-singular-cauchy-causal (`programme/roadmap.toml`), the non-causal instance.
**No label is marked.** The example of DEC-18: for `α ≥ 0`, `α ≠ 2π`, the quotient of `E_α` by the
translation `(t, z) ↦ (t + 1, z)` along its singular line is an `E_{≥0}`-manifold which is not causal: its
singular line is a closed causal curve. For `α = 0` it is a closed BTZ line.

The space is `ℝ/ℤ × ℂ` (`ClosedModel`), by the coordinates `(t, z)` of the models (`modelCoord`); the
charts `lineChart o a`, `a ∈ ℝ`, take back the representative of `t` in `]a, a + 1[`.

* **`exists_structure`**: for every model `o ≠ E_{2π}` a singular `(Isom(E^{1,2}), E^{1,2})`-structure for
  which each `lineChart o a` is an a.e. isomorphism chart into the model.
* **`exists_closedModel`**: with that structure `ℝ/ℤ × ℂ` is an `E_{≥0}`-manifold, Hausdorff, second
  countable, connected; `Sing = {z = 0}`, a circle, all its points of the angle of `o`; it has its natural
  causality, for which the line is a causal loop; so it is not causal.

## SCOPE (disclosed)

* The translation has length 1. `α = 2π` is excluded: `E_{2π}` has no singular point, and its quotient is the
  flat cylinder `Causal.Flat.timeCylinder`.
* By hand, not in Lean: the quotient is totally vicious for `α > 0`, and carries no measure admissible in
  the past.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

namespace SingularCauchyCausal

open SingularSmooth MassAModelsInstance

/-- `ℝ/ℤ × ℂ`, the space of the coordinates `(t mod 1, z)`. -/
abbrev ClosedModel : Type := UnitAddCircle × ℂ

variable {o : Option {κ : ℝ // 0 < κ}}

variable (o) in
/-- The chart of `ℝ/ℤ × ℂ` into the model `o` which takes the representative of `t` in `]a, a + 1[`. -/
noncomputable def lineChart (a : ℝ) : OpenPartialHomeomorph ClosedModel (MassAModel o) :=
  ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm.prod
    (OpenPartialHomeomorph.refl ℂ)).transHomeomorph (modelCoord o).symm

theorem mem_lineChart_source {a : ℝ} {q : ClosedModel} :
    q ∈ (lineChart o a).source ↔ q.1 ≠ (a : UnitAddCircle) := by
  show q ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).target ×ˢ (univ : Set ℂ) ↔ _
  simp

/-- The coordinates of `lineChart`: a representative of `t`, and `z`. -/
theorem modelCoord_lineChart (a : ℝ) (q : ClosedModel) : modelCoord o (lineChart o a q) =
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).symm q.1, q.2) :=
  (modelCoord o).apply_symm_apply _

theorem coe_modelCoord_lineChart (a : ℝ) {q : ClosedModel} (hq : q ∈ (lineChart o a).source) :
    ((modelCoord o (lineChart o a q)).1 : UnitAddCircle) = q.1 := by
  rw [modelCoord_lineChart]
  exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).right_inv (mem_lineChart_source.1 hq)

/-- On the line, `lineChart` gives back the parameter. -/
theorem lineChart_line {a t : ℝ} (ht : t ∈ Ioo a (a + 1)) (z : ℂ) :
    ((t : UnitAddCircle), z) ∈ (lineChart o a).source ∧
      lineChart o a ((t : UnitAddCircle), z) = (modelCoord o).symm (t, z) := by
  have ht' : t ∈ (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).source := ht
  refine ⟨mem_lineChart_source.2 ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).map_source ht'), ?_⟩
  apply (modelCoord o).injective
  rw [Homeomorph.apply_symm_apply, modelCoord_lineChart]
  exact Prod.ext ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).left_inv ht') rfl

/-- **The translations along the line of a model are a.e. isomorphism charts.** -/
theorem exists_shift : ∀ o : Option {κ : ℝ // 0 < κ}, o ≠ some twoPi → ∀ s : ℝ,
    ∃ χ : OpenPartialHomeomorph (MassAModel o) (MassAModel o),
      IsAEChart (Flat.isom 2) (Minkowski 2) χ ∧ χ.source = univ ∧
        ∀ x, modelCoord o (χ x) = ((modelCoord o x).1 + s, (modelCoord o x).2)
  | none, _, s => ⟨_, BPrimeE0.isAEChart_tauShift s, rfl, fun _ => rfl⟩
  | some κ, h, s => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    refine ⟨_, BPrimeEAlpha.isAEChart_rotShift (α := κ.1)
      (fun h' => h (congrArg some (Subtype.ext h'))) s 0, rfl, fun x => ?_⟩
    show massiveCoord κ.1 (BPrimeEAlpha.rotShift s 0 x) = _
    rw [BPrimeEAlpha.rotShift_apply, massiveCoord_apply, coneCoord_rot]
    simp only [AddCircle.toCircle_zero, Circle.coe_one, one_mul]
    rfl

/-- Two of the charts differ, near each point, by a translation along the line. -/
theorem isAEChart_lineChart_trans (ho : o ≠ some twoPi) (a b : ℝ) :
    IsAEChart (Flat.isom 2) (Minkowski 2) ((lineChart o a).symm.trans (lineChart o b)) := by
  refine isAEChart_of_locally fun m hm => ?_
  rw [OpenPartialHomeomorph.trans_source] at hm
  have hma : m ∈ (lineChart o a).target := hm.1
  have hmb : (lineChart o a).symm m ∈ (lineChart o b).source := hm.2
  set ψ := (lineChart o a).symm.trans (lineChart o b) with hψ
  have hψv : ∀ x, ψ x = lineChart o b ((lineChart o a).symm x) := fun _ => rfl
  -- the difference of the times is an integer
  have hint : ∀ x ∈ ψ.source, ∃ n : ℤ, (modelCoord o (ψ x)).1 - (modelCoord o x).1 = n ∧
      (modelCoord o (ψ x)).2 = (modelCoord o x).2 := by
    intro x hx
    rw [hψ, OpenPartialHomeomorph.trans_source] at hx
    have hxa : x ∈ (lineChart o a).target := hx.1
    have hxb : (lineChart o a).symm x ∈ (lineChart o b).source := hx.2
    have h1 := coe_modelCoord_lineChart b hxb
    have h2 := coe_modelCoord_lineChart (o := o) a ((lineChart o a).map_target hxa)
    have h3 := modelCoord_lineChart (o := o) a ((lineChart o a).symm x)
    rw [(lineChart o a).right_inv hxa] at h2 h3
    have h4 : (((modelCoord o (ψ x)).1 - (modelCoord o x).1 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hψv, h1, h2, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h4
    refine ⟨n, by simpa using hn.symm, ?_⟩
    rw [hψv, modelCoord_lineChart, h3]
  have hms : m ∈ ψ.source := by rw [hψ, OpenPartialHomeomorph.trans_source]; exact hm
  obtain ⟨n, hn, -⟩ := hint m hms
  obtain ⟨χ, hχ, hχs, hχv⟩ := exists_shift o ho n
  refine ⟨χ, hχ, hχs ▸ mem_univ m, ?_⟩
  have hcont : ContinuousAt (fun x => (modelCoord o (ψ x)).1 - (modelCoord o x).1) m :=
    (continuous_fst.continuousAt.comp ((modelCoord o).continuous.continuousAt.comp
      (ψ.continuousAt hms))).sub (continuous_fst.comp (modelCoord o).continuous).continuousAt
  filter_upwards [ψ.open_source.mem_nhds hms,
    hcont.eventually (Metric.ball_mem_nhds _ one_pos)] with x hx hxn
  obtain ⟨k, hk, hk2⟩ := hint x hx
  have hkn : k = n := by
    have h1 : dist (k : ℝ) (n : ℝ) < 1 := by rw [← hk, ← hn]; exact hxn
    rw [Int.dist_cast_real, Int.dist_eq'] at h1
    have h2 : |k - n| < 1 := by exact_mod_cast h1
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h2)
  apply (modelCoord o).injective
  rw [hχv]
  exact Prod.ext (by rw [← hkn]; linarith) hk2

/-- The points sent to regular points of the model form a portly set: `{z ≠ 0}`. -/
theorem isPortly_regular (o : Option {κ : ℝ // 0 < κ}) :
    IsPortly {q : ClosedModel | ∃ a, q ∈ (lineChart o a).source ∧
      lineChart o a q ∈ Reg (Flat.isom 2) (Minkowski 2) (MassAModel o)} := by
  haveI : LocallyConnectedSpace (MassAModel o) := (modelCoord o).isOpenEmbedding.locallyConnectedSpace
  let π : MassAModel o → ClosedModel := fun x => ((modelCoord o x).1, (modelCoord o x).2)
  have hπ : π = (Prod.map (fun t : ℝ => (t : UnitAddCircle)) id) ∘ modelCoord o := rfl
  have hsurj : Function.Surjective π := by
    rintro ⟨t, z⟩
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact ⟨(modelCoord o).symm (t, z), by simp [π]⟩
  have hc : Continuous π := by
    rw [hπ]
    exact ((AddCircle.continuous_mk' (1 : ℝ)).prodMap continuous_id).comp (modelCoord o).continuous
  have ho : IsOpenMap π := by
    rw [hπ]
    exact (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id).comp (modelCoord o).isOpenMap
  refine (IsPortly.image_of_isOpenMap hc ho hsurj
    (isPortly_reg (Flat.isom 2) (Minkowski 2) (MassAModel o))).mono ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    have ht : (modelCoord o x).1 ∈ Ioo ((modelCoord o x).1 - 1 / 2) ((modelCoord o x).1 - 1 / 2 + 1) :=
      ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := lineChart_line (o := o) ht (modelCoord o x).2
    refine ⟨_, h1, ?_⟩
    rw [show π x = (((modelCoord o x).1 : UnitAddCircle), (modelCoord o x).2) from rfl, h2,
      Prod.mk.eta, Homeomorph.symm_apply_apply]
    exact hx
  · have : {q : ClosedModel | ∃ a, q ∈ (lineChart o a).source ∧
        lineChart o a q ∈ Reg (Flat.isom 2) (Minkowski 2) (MassAModel o)} =
        ⋃ a, (lineChart o a).source ∩
          lineChart o a ⁻¹' Reg (Flat.isom 2) (Minkowski 2) (MassAModel o) := by
      ext q; simp
    rw [this]
    exact isOpen_iUnion fun a => (lineChart o a).isOpen_inter_preimage (isOpen_reg _ _ _)

theorem exists_mem_lineChart_source (o : Option {κ : ℝ // 0 < κ}) (q : ClosedModel) :
    ∃ a : ℝ, q ∈ (lineChart o a).source := by
  obtain ⟨t, z⟩ := q
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact ⟨t - 1 / 2, (lineChart_line ⟨by linarith, by linarith⟩ z).1⟩

/-- **The structure of the quotient.** -/
theorem exists_structure (ho : o ≠ some twoPi) :
    ∃ S : SingularGXStructure (Flat.isom 2) (Minkowski 2) ClosedModel, letI := S;
      ∀ a, IsAEChart (Flat.isom 2) (Minkowski 2) (lineChart o a) :=
  exists_singularGXStructure_of_charts (lineChart o)
    (isAEChart_lineChart_trans ho) (isPortly_regular o)

/-- **A model modulo a translation along its line** (DEC-18's example), for every `E_α`, `α ≥ 0`,
`α ≠ 2π`: an `E_{≥0}`-manifold, Hausdorff, second countable, connected, with its natural causality,
whose singular locus is the circle `{z = 0}`, a causal loop. It is not causal. -/
theorem exists_closedModel (ho : o ≠ some twoPi) :
    T2Space ClosedModel ∧ SecondCountableTopology ClosedModel ∧ ConnectedSpace ClosedModel ∧
    ∃ S : SingularGXStructure (Flat.isom 2) (Minkowski 2) ClosedModel, letI := S;
      ∃ C : Causality ClosedModel,
        IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality ∧
        (∀ a, IsAEChart (Flat.isom 2) (Minkowski 2) (lineChart o a) ∧
          ChartIso C (massAModelCausality o) (lineChart o a)) ∧
        (∀ q : ClosedModel, q ∈ Sing (Flat.isom 2) (Minkowski 2) ClosedModel ↔ q.2 = 0) ∧
        (∀ q : ClosedModel, q.2 = 0 → q ∈ SFALocal.sing ClosedModel (SFALocal.angle o)) ∧
        (∀ s t : ℝ, C.le ⊤ ((s : UnitAddCircle), 0) ((t : UnitAddCircle), 0)) ∧ ¬ C.IsCausal := by
  haveI : SecondCountableTopology UnitAddCircle := inferInstance
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  obtain ⟨S, hS⟩ := exists_structure ho
  refine ⟨S, ?_⟩
  letI := S
  have hsing : ∀ q : ClosedModel, q ∈ Sing (Flat.isom 2) (Minkowski 2) ClosedModel ↔ q.2 = 0 := by
    intro q
    obtain ⟨a, ha⟩ := exists_mem_lineChart_source o q
    have h1 := ((hS a).mem_reg_iff ha).not
    have h2 := mem_sing_model_iff o (lineChart o a q)
    rw [modelCoord_lineChart] at h2
    exact h1.trans (h2.trans ⟨fun h => h.2, fun h => ⟨ho, h⟩⟩)
  have hcov : SFALocal.MassACovered ClosedModel := fun q _ => by
    obtain ⟨a, ha⟩ := exists_mem_lineChart_source o q
    exact ⟨o, lineChart o a, hS a, ha⟩
  obtain ⟨C, hC, -⟩ := EModelsBPrime.massA_causalite_models hcov
  have hiso : ∀ a, ChartIso C (massAModelCausality o) (lineChart o a) := fun a => hC.2.1 o _ (hS a)
  -- the line is a causal curve
  have hcurve : ∀ s t : ℝ, C.CausalCurveOn ⊤ (fun t : ℝ => ((t : UnitAddCircle), (0 : ℂ))) s t := by
    intro s t
    have hc : Continuous fun t : ℝ => (((t : ℝ) : UnitAddCircle), (0 : ℂ)) :=
      (AddCircle.continuous_mk' (1 : ℝ)).prodMk continuous_const
    refine ⟨fun _ _ => trivial, fun r _ N _ hrN => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds hrN))
    set ε := min δ (1 / 2) with hε
    have hε0 : 0 < ε := lt_min hδ (by norm_num)
    have hε1 : ε ≤ 1 / 2 := min_le_right _ _
    refine ⟨r - ε, r + ε, by linarith, by linarith, fun u _ v _ hu huv hv => ?_⟩
    have hI : ∀ x ∈ Icc u v, (((x : ℝ) : UnitAddCircle), (0 : ℂ)) ∈ N ∧
        x ∈ Ioo (r - 1 / 2) (r - 1 / 2 + 1) := fun x hx =>
      ⟨hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have := min_le_left δ (1 / 2)
        constructor <;> linarith [hx.1, hx.2]), by linarith [hx.1], by linarith [hx.2]⟩
    set f := lineChart o (r - 1 / 2) with hf
    have hmem : ∀ x ∈ Icc u v, (((x : ℝ) : UnitAddCircle), (0 : ℂ)) ∈ N ⊓ chartSource f := fun x hx =>
      ⟨(hI x hx).1, (lineChart_line (o := o) (hI x hx).2 0).1⟩
    have hval : ∀ x ∈ Icc u v, f (((x : ℝ) : UnitAddCircle), (0 : ℂ)) = (modelCoord o).symm (x, 0) :=
      fun x hx => (lineChart_line (o := o) (hI x hx).2 0).2
    have hu' : u ∈ Icc u v := ⟨le_rfl, huv.le⟩
    have hv' : v ∈ Icc u v := ⟨huv.le, le_rfl⟩
    refine C.le_mono inf_le_left
      ((hiso _ (N ⊓ chartSource f) inf_le_right _ (hmem u hu') _ (hmem v hv')).1.2 ?_)
    rw [← hf, hval u hu', hval v hv']
    refine model_axis_le o _ huv.le fun x hx => ?_
    rw [← hval x hx]
    exact mem_chartImage_of_mem (hmem x hx).2 (hmem x hx)
  have hle : ∀ s t : ℝ, C.le ⊤ ((s : UnitAddCircle), 0) ((t : UnitAddCircle), 0) := by
    intro s t
    obtain ⟨n, hn⟩ := exists_int_gt (s - t)
    have h1 := (hcurve s (t + n)).le_of_le le_rfl (by linarith) le_rfl
    have h2 : ((t + n : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp⟩
    simpa only [h2] using h1
  refine ⟨C, hC.isoChartsCover hcov, fun a => ⟨hS a, hiso a⟩, hsing, fun q hq => ?_, hle,
    fun hcaus => ?_⟩
  · obtain ⟨a, ha⟩ := exists_mem_lineChart_source o q
    exact ⟨o, rfl, SFALocal.mem_singAt_of_mem_source (hS a) ha ((hsing q).2 hq)⟩
  · have h1 : (((0 : ℝ) : UnitAddCircle), (0 : ℂ)) = (((1 / 2 : ℝ) : UnitAddCircle), 0) :=
      hcaus (hle 0 (1 / 2)) (hle (1 / 2) 0)
    have h2 : ((1 / 2 : ℝ) : UnitAddCircle) = 0 := (congrArg Prod.fst h1).symm.trans (AddCircle.coe_zero _)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h2
    have h3 : (n : ℝ) = 1 / 2 := by simpa using hn
    have h4 : (0 : ℝ) < n := by rw [h3]; norm_num
    have h5 : (n : ℝ) < 1 := by rw [h3]; norm_num
    have h6 : (0 : ℤ) < n := by exact_mod_cast h4
    have h7 : n < (1 : ℤ) := by exact_mod_cast h5
    omega

end SingularCauchyCausal

end Causal
