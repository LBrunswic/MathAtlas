import Causal.Model.BPrimeEAlpha

/-!
# The branched covering `E_{nβ} → E_β`, `(t, r, θ) ↦ (t, r, θ mod β)`

No ETT label is certified here. Vocabulary of `T-loc-branched-morphisms`
(`rem:hypotheses_proposition_prop_gx`, `ETT.tex:635`): the simplest a.e. `(G,X)`-morphisms that are
branched along the singular line.

* `cover` : for `α = nβ`, the map `E_α → E_β` of polar coordinates `(t, r, θ) ↦ (t, r, θ mod β)`
  (`cover_pt`). It is continuous, open, surjective, maps the line to the line, and only it
  (`cover_mem_singLine_iff`).
* **`isAEMorphism_cover`**: it is an a.e. `(Isom(E^{1,2}), E^{1,2})`-morphism for the structures
  `EAlphaGX.singularGX`.
* `not_isLocalHomeomorph_cover`: for `α = 2π`, `β ≠ 2π` it is not a local homeomorphism: the line is
  a branching locus.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Real Metric Topology TopologicalSpace Filter

namespace BranchedMorphisms

open EAlphaSector EAlphaContinuation EAlphaGX BPrimeEAlpha

attribute [local instance] EAlphaGX.singularGX

variable {α β : ℝ} {n : ℕ}

/-- The reduction of angles `ℝ/αℤ → ℝ/βℤ`, `α = nβ`. -/
def angMap (h : α = n * β) : AddCircle α →+ AddCircle β :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id ℝ) (by
    refine AddSubgroup.zmultiples_le_of_mem (AddSubgroup.mem_comap.2 ?_)
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [h]⟩)

theorem angMap_coe (h : α = n * β) (θ : ℝ) : angMap h (θ : AddCircle α) = (θ : AddCircle β) := rfl

theorem norm_angMap_le (h : α = n * β) (θ : AddCircle α) : ‖angMap h θ‖ ≤ ‖θ‖ := by
  obtain ⟨σ, rfl, hσ⟩ := exists_addCircle_rep θ
  rw [angMap_coe, ← hσ]
  exact QuotientAddGroup.norm_mk_le_norm

/-- The covering in polar coordinates. -/
def coverPt (h : α = n * β) (p : ConePoint α) : ConePoint β := ⟨p.r, angMap h p.θ, p.r_nonneg⟩

theorem dist_coverPt_le (h : α = n * β) (p q : ConePoint α) :
    dist (coverPt h p) (coverPt h q) ≤ dist p q := by
  rw [ConePoint.dist_def, ConePoint.dist_def]
  refine coneE_mono p.r_nonneg q.r_nonneg (angDist_nonneg _ _) ?_ (angDist_le_pi _ _)
  show min ‖angMap h p.θ - angMap h q.θ‖ π ≤ min ‖p.θ - q.θ‖ π
  rw [← map_sub]
  exact min_le_min_right _ (norm_angMap_le h _)

/-- The covering of cones `C_{nβ} → C_β`. -/
noncomputable def coverCone (h : α = n * β) : Cone α → Cone β :=
  SeparationQuotient.lift (fun p => Cone.mk (coverPt h p)) fun p q hpq => by
    rw [Cone.mk_eq_mk_iff]
    exact le_antisymm ((dist_coverPt_le h p q).trans_eq (Metric.inseparable_iff.1 hpq)) dist_nonneg

theorem coverCone_mk (h : α = n * β) (p : ConePoint α) :
    coverCone h (Cone.mk p) = Cone.mk (coverPt h p) := rfl

theorem dist_coverCone_le (h : α = n * β) (x y : Cone α) :
    dist (coverCone h x) (coverCone h y) ≤ dist x y := by
  obtain ⟨p, rfl⟩ := Cone.mk_surjective x
  obtain ⟨q, rfl⟩ := Cone.mk_surjective y
  exact dist_coverPt_le h p q

theorem continuous_coverCone (h : α = n * β) : Continuous (coverCone h) :=
  (LipschitzWith.mk_one (dist_coverCone_le h)).continuous

theorem rad_coverCone (h : α = n * β) (x : Cone α) : Cone.rad (coverCone h x) = Cone.rad x := by
  obtain ⟨p, rfl⟩ := Cone.mk_surjective x
  rw [coverCone_mk, Cone.rad_mk, Cone.rad_mk]
  rfl

theorem coverCone_polar (h : α = n * β) (r θ : ℝ) :
    coverCone h (Cone.polar (r, (θ : AddCircle α))) = Cone.polar (r, (θ : AddCircle β)) := rfl

theorem coverCone_surjective (h : α = n * β) : Function.Surjective (coverCone h) := fun y => by
  obtain ⟨r, θ, -, rfl⟩ := exists_polar y
  exact ⟨_, coverCone_polar h r θ⟩

/-- **The covering `E_{nβ} → E_β`, `(t, r, θ) ↦ (t, r, θ mod β)`.** -/
noncomputable def cover (h : α = n * β) (x : Massive α) : Massive β := (x.1, coverCone h x.2)

theorem cover_pt (h : α = n * β) (b : ℝ × ℝ × ℝ) : cover h (pt α b) = pt β b := rfl

theorem continuous_cover (h : α = n * β) : Continuous (cover h) :=
  continuous_fst.prodMk ((continuous_coverCone h).comp continuous_snd)

theorem cover_surjective (h : α = n * β) : Function.Surjective (cover h) := fun y => by
  obtain ⟨x, hx⟩ := coverCone_surjective h y.2
  exact ⟨(y.1, x), Prod.ext rfl hx⟩

/-- The covering maps the line to the line, and only the line. -/
theorem cover_mem_singLine_iff (h : α = n * β) {x : Massive α} :
    cover h x ∈ singLine β ↔ x ∈ singLine α := by
  show coverCone h x.2 = Cone.apex ↔ x.2 = Cone.apex
  rw [← Cone.rad_eq_zero, ← Cone.rad_eq_zero, rad_coverCone]

theorem cover_axis (h : α = n * β) (t : ℝ) :
    cover h ((t, Cone.apex) : Massive α) = (t, Cone.apex) := by
  have : cover h ((t, Cone.apex) : Massive α) ∈ singLine β := (cover_mem_singLine_iff h).2 rfl
  exact Prod.ext rfl this

variable [Fact (0 < α)] [Fact (0 < β)]

/-- **The covering is a `(G,X)`-morphism on the regular part**: in normalized sector charts it is the
identity of the developments. -/
theorem isRegularOn_cover (h : α = n * β) :
    IsRegularOn (Flat.isom 2) (aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α))
      (aeAtlas (Flat.isom 2) (Minkowski 2) (Massive β)) (cover h) (regPart α) := by
  have hA := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (Massive α)).1.1
  have hB := (isMaximalAEAtlas_aeAtlas (Flat.isom 2) (Minkowski 2) (Massive β)).1.1
  refine IsRegularOn.of_exists hA hB isClosed_singLine.isOpen_compl regPart_subset_reg
    (fun x hx => regPart_subset_reg fun h' => hx ((cover_mem_singLine_iff h).1 h'))
    (continuous_cover h).continuousOn fun x hx => ?_
  obtain ⟨k, hk⟩ := exists_mem_chart_source hx
  obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective k.1.θ
  -- the real polar parameters of `y`, continuous near `x`
  let b : Massive α → ℝ × ℝ × ℝ := fun y => (y.1, Cone.rad y.2, chartAngle k φ y)
  have hbc : ContinuousAt b x := by
    refine continuous_fst.continuousAt.prodMk (ContinuousAt.prodMk ?_ ?_)
    · exact (continuous_const.dist continuous_snd).continuousAt
    · exact (continuousOn_chartAngle k φ).continuousAt ((chart k).open_source.mem_nhds hk)
  have hr : 0 < (b x).2.1 := rad_pos_of_mem_chart_source hk
  have hpt : ∀ y ∈ (chart k).source, y = pt α (b y) := fun y hy =>
    Prod.ext rfl (chart_dev k φ hφ hy).1
  have hev := hbc.eventually (eventually_chart_ringIndex_pt (α := β) hr)
  have hx' : cover h x = pt β (b x) := by
    conv_lhs => rw [hpt x hk]
    rfl
  refine ⟨chart k, sectorAtlas_subset_aeAtlas (chart_mem_sectorAtlas k),
    chart (ringIndex hr (b x).2.2), sectorAtlas_subset_aeAtlas (chart_mem_sectorAtlas _), hk, ?_,
    (rotIsom (b x).2.2)⁻¹ * rotIsom φ, ?_⟩
  · rw [hx']; exact hev.self_of_nhds.1
  · filter_upwards [hev, (chart k).open_source.mem_nhds hk] with y hy hys
    have hy' : cover h y = pt β (b y) := by
      conv_lhs => rw [hpt y hys]
      rfl
    rw [mul_smul, (chart_dev k φ hφ hys).2, eq_inv_smul_iff, hy']
    exact hy.2

/-- **The covering is an a.e. `(G,X)`-morphism.** -/
theorem isAEMorphism_cover (h : α = n * β) :
    IsAEMorphism (Flat.isom 2) (Minkowski 2) (cover h) :=
  (isAEMorphismOf_iff (isMaximalAEAtlas_aeAtlas _ _ _).1).2
    ⟨continuous_cover h, regPart α, isPortly_regPart, isRegularOn_cover h⟩

/-- The covering is open. -/
theorem isOpenMap_cover (h : α = n * β) : IsOpenMap (cover h) := by
  refine isOpenMap_iff_nhds_le.2 fun x => ?_
  by_cases hx : x ∈ singLine α
  · intro s hs
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_map.1 hs)
    refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun y hy => ?_⟩
    obtain ⟨z, rfl⟩ := cover_surjective h y
    refine hb ?_
    have hx2 : x.2 = Cone.apex := hx
    have hx2' : (cover h x).2 = Cone.apex := (cover_mem_singLine_iff h).2 hx
    rw [mem_ball, Prod.dist_eq, hx2', dist_comm (cover h z).2] at hy
    rw [mem_ball, Prod.dist_eq, hx2, dist_comm z.2]
    have e : dist Cone.apex (cover h z).2 = dist Cone.apex z.2 := rad_coverCone h z.2
    rw [e] at hy
    exact hy
  · exact ((isRegularOn_cover h).isLocalHomeomorphOn.map_nhds_eq hx).ge

/-- **The line is a branching locus**: `E_{2π} → E_β`, `β ≠ 2π`, is not a local homeomorphism. -/
theorem not_isLocalHomeomorph_cover (hβ : β ≠ 2 * π) (h : 2 * π = n * β) :
    ¬ IsLocalHomeomorph (cover h) := by
  intro hl
  have hpre := ((isAEMorphism_cover h).preimage_reg_sing hl).1
  rw [reg_eq_univ_two_pi, reg_eq hβ] at hpre
  have h0 : ((0, Cone.apex) : Massive (2 * π)) ∈ cover h ⁻¹' regPart β := by
    rw [hpre]; exact mem_univ _
  exact h0 ((cover_mem_singLine_iff h).2 rfl)

end BranchedMorphisms

end Causal
