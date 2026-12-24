import Causal.Remarks.MisnerCone.Extension
import Causal.Remarks.EModelsBPrime

/-!
# Singular flat manifolds with massive, extreme and Misner singularities

**No label is certified here**; assembled and scoped in
`Causal.Remarks.MisnerCone`.
Cited, unmarked: `cexemple:misner_tarentin` — `ETT.tex:1368`; `rem:tarentin_exemples` —
`ETT.tex:688`.

* `chartIso_of_isAEChart`: every a.e. `(G,X)`-isomorphism between open subsets of Misner cones is
  an isomorphism of topological spacetimes, singular points included (condition (b′) of DEC-173).
* `notMem_axis_of_isAEChart_massive`, `notMem_axis_of_isAEChart_e0`: no a.e. `(G,X)`-isomorphism
  joins a point of the line of a Misner cone to a point of an `E_κ`, `κ ≥ 0`. Proved by causality,
  not by the holonomy.
* `Model`, `modelCausality`: the family of the `E_κ`, `κ ≥ 0`, and of the Misner cones;
  `hiso_model` is (b′) for all of it.
* `IsMisnerPoint`, a Misner singularity of a singular `𝔼`-manifold; it is singular
  (`IsMisnerPoint.mem_sing`) and not a point of an `E_{≥0}`-manifold
  (`IsMisnerPoint.not_isAEChart`).
* `misner_tarentin`: the counter-example for every Hausdorff singular `𝔼`-manifold whose singular
  points are of these types.

Target `T-loc-misner-cone`. Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via
`lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace Function
open scoped Real

namespace Misner

open E0 (rad rad_nonneg rad_eq_zero rad_pos continuous_rad axis relOn)

variable {β β' : ℝ} [Fact (0 < β)] [Fact (0 < β')]

section Push

attribute [local instance] singularGX

variable {Y : Type*} [TopologicalSpace Y] [SingularGXStructure (Flat.isom 2) (Minkowski 2) Y]
  {DY : Causality Y}

/-- An a.e. isomorphism chart into a Misner cone carries the relations of a regular open set. -/
theorem push_of_isAEChart (hreg : ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) Y,
      ChartIso DY (minkowski 2) r)
    {φ : OpenPartialHomeomorph Y (MisnerCone β)}
    (hφ : IsAEChart (Flat.isom 2) (Minkowski 2) φ) {V : Opens Y} (hV : V ≤ chartSource φ)
    (hVR : (V : Set Y) ⊆ Reg (Flat.isom 2) (Minkowski 2) Y) {a b : Y} (ha : a ∈ V) (hb : b ∈ V) :
    (DY.le V a b ↔ (causality β).le (chartImage φ V) (φ a) (φ b)) ∧
      (DY.lt V a b ↔ (causality β).lt (chartImage φ V) (φ a) (φ b)) := by
  have hiso : ChartIso DY (causality β) (φ.restrOpen V V.isOpen) :=
    chartIso_of_isAEChart_of_subset_reg Flat.isom_strongMorphism (causallyArcConnected β)
      chartIso_of_mem_aeAtlas hreg (MassAModelsInstance.isAEChart_restrOpen hφ V.isOpen)
      (DY.absolutelyMinimalOn _) fun x hx => hVR hx.2
  have himg : chartImage (φ.restrOpen V V.isOpen) V = chartImage φ V := by
    apply SetLike.coe_injective
    ext w
    constructor
    · rintro ⟨v, ⟨⟨hv, -⟩, hvV⟩, rfl⟩
      exact ⟨v, ⟨hv, hvV⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hvV⟩, rfl⟩
      exact ⟨v, ⟨⟨hv, hvV⟩, hvV⟩, rfl⟩
  have h := hiso V (fun v hv => ⟨hV hv, hv⟩) a ha b hb
  rw [himg] at h
  exact h

/-- The regular part of a Misner cone is `{T > 0}`, read through an a.e. isomorphism chart. -/
theorem mem_reg_iff_notMem_axis {φ : OpenPartialHomeomorph Y (MisnerCone β)}
    (hφ : IsAEChart (Flat.isom 2) (Minkowski 2) φ) {q : Y} (hq : q ∈ φ.source) :
    q ∈ Reg (Flat.isom 2) (Minkowski 2) Y ↔ φ q ∉ axis := by
  rw [hφ.mem_reg_iff hq, reg_eq]; rfl

theorem regularPush_of_isAEChart {ψ : OpenPartialHomeomorph (MisnerCone β) (MisnerCone β')}
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) : RegularPush β β' ψ where
  axis_iff x hx := by
    have h := mem_reg_iff_notMem_axis hψ hx
    rw [reg_eq] at h
    exact not_iff_not.1 h
  push_le V hV hVR x y h := ((push_of_isAEChart (DY := causality β) chartIso_of_mem_aeAtlas hψ hV
    (by rw [reg_eq]; exact hVR) ((causality β).le_mem_left h) ((causality β).le_mem_right h)).1).1
        h
  push_lt V hV hVR x y h := ((push_of_isAEChart (DY := causality β) chartIso_of_mem_aeAtlas hψ hV
    (by rw [reg_eq]; exact hVR) ((causality β).lt_mem_left h) ((causality β).lt_mem_right h)).2).1
        h

/-- **(b′) between Misner cones**: every a.e. `(G,X)`-isomorphism between open subsets of two
Misner cones, their lines included, is an isomorphism of topological spacetimes. -/
theorem chartIso_of_isAEChart {ψ : OpenPartialHomeomorph (MisnerCone β) (MisnerCone β')}
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) : ChartIso (causality β) (causality β') ψ :=
  chartIso_of_regularPush (regularPush_of_isAEChart hψ) (regularPush_of_isAEChart hψ.symm)

end Push

/-! ### No chart joins the line of a Misner cone to an `E_κ`, `κ ≥ 0` -/

section Massive

attribute [local instance] EAlphaGX.singularGXFamily singularGX

/-- **No a.e. isomorphism chart `E_κ ⇀ M_β`, `κ > 0`, reaches the line of the Misner cone**: a
point of the line of `E_κ` is a limit of regular points in the causal future of one regular point,
which the function `T` forbids at the line of the Misner cone. -/
theorem notMem_axis_of_isAEChart_massive {κ : {κ : ℝ // 0 < κ}}
    {φ : OpenPartialHomeomorph (Massive κ.1) (MisnerCone β)}
    (hφ : IsAEChart (Flat.isom 2) (Minkowski 2) φ) {q : Massive κ.1} (hq : q ∈ φ.source) :
    φ q ∉ axis := by
  intro hpa
  have hRκ : regPart κ.1 ⊆ Reg (Flat.isom 2) (Minkowski 2) (Massive κ.1) :=
    @EAlphaGX.regPart_subset_reg κ.1 ⟨κ.2⟩
  have hqs : q.2 = Causal.Cone.apex := by
    by_contra hne
    exact (mem_reg_iff_notMem_axis hφ hq).1 (hRκ hne) hpa
  have hRo : IsOpen (regPart κ.1) := EAlphaGX.isClosed_singLine.isOpen_compl
  let g : ℝ → Massive κ.1 := fun u => (q.1 - u, Causal.Cone.polar (u / 2, 0))
  have hg : Continuous g := by
    refine continuous_const.sub continuous_id |>.prodMk (Causal.Cone.continuous_polar.comp ?_)
    exact (continuous_id.div_const 2).prodMk continuous_const
  have hrad : ∀ u, 0 ≤ u → Causal.Cone.rad (Causal.Cone.polar ((u / 2, 0) : ℝ × AddCircle κ.1)) =
      u / 2 := fun u hu => by
    rw [Causal.Cone.polar, Causal.Cone.rad_mk, ConePoint.of_r (by linarith)]
  have hg0 : g 0 = q := by
    refine Prod.ext (by simp [g]) ?_
    show Causal.Cone.polar ((0 / 2, 0) : ℝ × AddCircle κ.1) = q.2
    rw [hqs, ← Causal.Cone.rad_eq_zero, hrad 0 le_rfl, zero_div]
  have hgreg : ∀ u, 0 < u → g u ∈ regPart κ.1 := fun u hu h => by
    have h' : Causal.Cone.polar ((u / 2, 0) : ℝ × AddCircle κ.1) = Causal.Cone.apex := h
    rw [← Causal.Cone.rad_eq_zero, hrad u hu.le] at h'
    linarith
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ u, |u| < ε → g u ∈ φ.source := by
    have hn : g ⁻¹' φ.source ∈ 𝓝 (0 : ℝ) :=
      hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact φ.open_source.mem_nhds hq)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨ε, hε, fun u hu => hb (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hu)⟩
  have hε2 : 0 < ε / 2 := by linarith
  let V : Opens (Massive κ.1) := ⟨φ.source ∩ regPart κ.1, φ.open_source.inter hRo⟩
  have hmemW : ∀ u, 0 < u → u ≤ ε / 2 → g u ∈ V :=
    fun u hu hu' => ⟨hball u (by rw [abs_of_pos hu]; linarith), hgreg u hu⟩
  have hle : ∀ s ∈ Ioo (0 : ℝ) (ε / 2), (massiveOf κ).le V (g (ε / 2)) (g s) := by
    intro s hs
    refine ⟨show q.1 - ε / 2 ≤ q.1 - s by linarith [hs.2],
      fun τ => Causal.Cone.polar (((q.1 - τ) / 2, 0) : ℝ × AddCircle κ.1), ?_, ?_, ?_, ?_⟩
    · show Causal.Cone.polar (((q.1 - (q.1 - ε / 2)) / 2, 0) : ℝ × AddCircle κ.1) =
        Causal.Cone.polar ((ε / 2 / 2, 0) : ℝ × AddCircle κ.1)
      congr 2; ring
    · show Causal.Cone.polar (((q.1 - (q.1 - s)) / 2, 0) : ℝ × AddCircle κ.1) =
        Causal.Cone.polar ((s / 2, 0) : ℝ × AddCircle κ.1)
      congr 2; ring
    · intro τ hτ τ' hτ'
      have h2 : τ ≤ q.1 - s := hτ.2
      have h2' : τ' ≤ q.1 - s := hτ'.2
      have hτ0 : 0 ≤ (q.1 - τ) / 2 := by linarith [hs.1]
      have hτ0' : 0 ≤ (q.1 - τ') / 2 := by linarith [hs.1]
      show dist (Causal.Cone.mk (ConePoint.of ((q.1 - τ) / 2) 0))
        (Causal.Cone.mk (ConePoint.of ((q.1 - τ') / 2) 0)) ≤ 1 * |τ - τ'|
      rw [Causal.Cone.dist_mk, Causal.Cone.dist_of_same_dir hτ0 hτ0', one_mul,
        show (q.1 - τ) / 2 - (q.1 - τ') / 2 = (τ' - τ) / 2 by ring, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      linarith [abs_nonneg (τ - τ')]
    · intro τ hτ
      have h1 : q.1 - ε / 2 ≤ τ := hτ.1
      have h2 : τ ≤ q.1 - s := hτ.2
      have he : ((τ, Causal.Cone.polar (((q.1 - τ) / 2, 0) : ℝ × AddCircle κ.1)) : Massive κ.1) =
          g (q.1 - τ) := Prod.ext (by simp [g]) rfl
      rw [he]
      exact hmemW _ (by linarith [hs.1]) (by linarith)
  -- the function `T` along the images
  have hJ : ∀ s ∈ Ioo (0 : ℝ) (ε / 2), rad (φ (g (ε / 2))) ≤ rad (φ (g s)) := fun s hs =>
    (CLe.le (((push_of_isAEChart (EAlphaGX.hreg_family κ) hφ (V := V) (fun _ h => h.1)
      (fun _ h => hRκ h.2) (hmemW _ hε2 le_rfl) (hmemW _ hs.1 hs.2.le)).1).1 (hle s hs))).closed.1
  have htend : Tendsto (fun s => rad (φ (g s))) (𝓝[>] (0 : ℝ)) (𝓝 (rad (φ q))) := by
    have h1 : Tendsto g (𝓝 0) (𝓝 q) := by rw [← hg0]; exact hg.tendsto 0
    exact (continuous_rad.continuousAt.tendsto.comp
      ((φ.continuousAt hq).tendsto.comp h1)).mono_left nhdsWithin_le_nhds
  have hlim := ge_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT hε2) hJ)
  rw [rad_eq_zero.2 hpa] at hlim
  exact (mem_reg_iff_notMem_axis hφ (hmemW _ hε2 le_rfl).1).1 (hRκ (hgreg _ hε2))
    (rad_eq_zero.1 (le_antisymm hlim (rad_nonneg _)))

end Massive

section Extreme

/-- **No a.e. isomorphism chart `E₀ ⇀ M_β` reaches the line of the Misner cone**: two points of the
BTZ line are limits of causally related regular points, and two points of the line of the Misner
cone are not. -/
theorem notMem_axis_of_isAEChart_e0 {φ : OpenPartialHomeomorph E0 (MisnerCone β)}
    (hφ : @IsAEChart (Flat.isom 2) (Minkowski 2) _ _ _ E0 _ E0GX.singularGX (MisnerCone β) _
      (singularGX β) φ) {q : E0} (hq : q ∈ φ.source) : φ q ∉ axis := by
  intro hpa
  have hregq : ∀ w ∈ φ.source, w ∉ E0.axis ↔ φ w ∉ axis := fun w hw => by
    have h := @mem_reg_iff_notMem_axis β _ E0 _ E0GX.singularGX φ hφ w hw
    rw [@E0GX.reg_eq] at h
    exact h
  have hqa : q ∈ E0.axis := by
    by_contra h; exact (hregq q hq).1 h hpa
  have hq0 : q.2 = 0 := hqa
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 φ.open_source q hq
  have hbox : ∀ (τ : ℝ) (r : ℝ), |τ - q.1| < δ → |r| < δ → ((τ, (r : ℂ)) : E0) ∈ φ.source :=
    fun τ r h1 h2 => hball (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, hq0, dist_zero_right,
        Complex.norm_real, Real.norm_eq_abs]
      exact ⟨h1, h2⟩)
  let V : Opens E0 := ⟨φ.source ∩ E0.axisᶜ, φ.open_source.inter E0.isClosed_axis.isOpen_compl⟩
  have hV : ∀ (τ : ℝ) (r : ℝ), |τ - q.1| < δ → 0 < r → r < δ → ((τ, (r : ℂ)) : E0) ∈ V :=
    fun τ r h1 h2 h3 => ⟨hbox τ r h1 (by rwa [abs_of_pos h2]), fun h => by
      have h' : (r : ℂ) = 0 := h
      exact h2.ne' (Complex.ofReal_eq_zero.1 h')⟩
  have hle : ∀ η ∈ Ioo (0 : ℝ) (δ / 2), E0.causality.le V (q.1 - δ / 2, ((η : ℝ) : ℂ))
      (q.1, ((2 * η : ℝ) : ℂ)) := by
    intro η hη
    refine ⟨0, 1, zero_le_one, fun t => (q.1 - δ / 2 + t * (δ / 2), ((η * (1 + t) : ℝ) : ℂ)),
      E0.curveOn_of_continuousOn (by fun_prop) (fun t ht => ?_) fun s hs t ht hst => ?_, ?_, ?_⟩
    · refine hV _ _ ?_ (by nlinarith [hη.1, ht.1]) (by nlinarith [hη.1, hη.2, ht.2])
      rw [abs_lt]; constructor <;> nlinarith [ht.1, ht.2]
    · have h0 : ∀ r : ℝ, 0 ≤ r → ∀ τ : ℝ, E0.Polar ((τ, (r : ℂ)) : E0) 0 := fun r hr τ => by
        unfold E0.Polar E0.rad
        simp [abs_of_nonneg hr]
      have hr : ∀ r : ℝ, 0 ≤ r → ∀ τ : ℝ, E0.rad ((τ, (r : ℂ)) : E0) = r := fun r hr τ => by
        unfold E0.rad
        simp [abs_of_nonneg hr]
      have hs0 : 0 ≤ η * (1 + s) := by nlinarith [hη.1, hs.1]
      have ht0 : 0 ≤ η * (1 + t) := by nlinarith [hη.1, ht.1]
      refine E0.le_iff_closed.2 ⟨0, 0, h0 _ hs0 _, h0 _ ht0 _, ?_⟩
      rw [hr _ hs0, hr _ ht0]
      refine ⟨by simp only; nlinarith, by nlinarith [hη.1], ?_⟩
      simp only
      have h1 : η * (1 + t) - η * (1 + s) = η * (t - s) := by ring
      have h2 : 2 * (q.1 - δ / 2 + t * (δ / 2) - (q.1 - δ / 2 + s * (δ / 2))) - η * (t - s) =
          (δ - η) * (t - s) := by ring
      rw [h1, h2]
      have h3 : 0 ≤ η * (t - s) := mul_nonneg hη.1.le (by linarith)
      have h4 : 0 ≤ (δ - η) * (t - s) := mul_nonneg (by linarith [hη.2]) (by linarith)
      simpa using mul_nonneg h3 h4
    · simp
    · simp only [one_mul]
      refine Prod.ext (by simp) ?_
      simp only; congr 1; ring
  have hq' : ((q.1 - δ / 2, ((0 : ℝ) : ℂ)) : E0) ∈ φ.source :=
    hbox _ _ (by rw [abs_lt]; constructor <;> linarith) (by simpa using hδ)
  have hp' : φ (q.1 - δ / 2, ((0 : ℝ) : ℂ)) ∈ axis := by
    by_contra h
    exact (hregq _ hq').2 h (by simp [E0.axis])
  have hrel : ∀ η ∈ Ioo (0 : ℝ) (δ / 2),
      |(φ (q.1, ((2 * η : ℝ) : ℂ))).1 - (φ (q.1 - δ / 2, ((η : ℝ) : ℂ))).1| -
        rad (φ (q.1, ((2 * η : ℝ) : ℂ))) ≤ 0 := fun η hη => by
    have h := (CLe.le (((@push_of_isAEChart β _ E0 _ E0GX.singularGX E0.causality
      E0GX.chartIso_of_mem_aeAtlas φ hφ V (fun _ h => h.1)
      (fun w h => by rw [@E0GX.reg_eq]; exact h.2) _ _
      (E0.causality.le_mem_left (hle η hη)) (E0.causality.le_mem_right (hle η hη))).1).1
      (hle η hη))).closed.2
    have := rad_nonneg (φ (q.1 - δ / 2, ((η : ℝ) : ℂ)))
    linarith
  have hq2 : ((q.1, ((2 * 0 : ℝ) : ℂ)) : E0) = q := Prod.ext rfl (by simp [hq0])
  have t1 : Tendsto (fun η : ℝ => φ (q.1, ((2 * η : ℝ) : ℂ))) (𝓝 0) (𝓝 (φ q)) := by
    have hc : ContinuousAt (fun η : ℝ => ((q.1, ((2 * η : ℝ) : ℂ)) : E0)) 0 := by fun_prop
    have hφc : ContinuousAt φ ((q.1, ((2 * 0 : ℝ) : ℂ)) : E0) := by
      rw [hq2]; exact φ.continuousAt hq
    have := ContinuousAt.comp (f := fun η : ℝ => ((q.1, ((2 * η : ℝ) : ℂ)) : E0)) hφc hc
    have h' := this.tendsto
    simp only [comp_def] at h'
    rwa [hq2] at h'
  have t2 : Tendsto (fun η : ℝ => φ (q.1 - δ / 2, ((η : ℝ) : ℂ))) (𝓝 0)
      (𝓝 (φ (q.1 - δ / 2, ((0 : ℝ) : ℂ)))) := by
    have hc : ContinuousAt (fun η : ℝ => ((q.1 - δ / 2, ((η : ℝ) : ℂ)) : E0)) 0 := by fun_prop
    exact (ContinuousAt.comp (f := fun η : ℝ => ((q.1 - δ / 2, ((η : ℝ) : ℂ)) : E0))
      (φ.continuousAt hq') hc).tendsto
  have hlim := le_of_tendsto (((((continuous_fst.tendsto _).comp t1).sub
      ((continuous_fst.tendsto _).comp t2)).abs.sub
      ((continuous_rad.tendsto _).comp t1)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    (mem_of_superset (Ioo_mem_nhdsGT (by linarith : 0 < δ / 2)) hrel)
  rw [rad_eq_zero.2 hpa, sub_zero, abs_nonpos_iff, sub_eq_zero] at hlim
  have heq : φ q = φ (q.1 - δ / 2, ((0 : ℝ) : ℂ)) := Prod.ext hlim (hpa.trans hp'.symm)
  have := congrArg Prod.fst (φ.injOn hq hq' heq)
  simp only at this
  linarith

end Extreme

/-! ### The family of all the models, and the manifolds modelled on it -/

section Family

/-- The model spaces: `E_κ`, `κ ≥ 0` (`E₀` the extreme BTZ model), and the Misner cones. -/
def Model : Option {κ : ℝ // 0 < κ} ⊕ {β : ℝ // 0 < β} → Type
  | .inl o => MassAModel o
  | .inr β => MisnerCone β.1

noncomputable instance instTopologicalSpaceModel : ∀ a, TopologicalSpace (Model a)
  | .inl o => instTopologicalSpaceMassAModel o
  | .inr _ => inferInstanceAs (TopologicalSpace (ℝ × ℂ))

noncomputable instance instSingularGXModel :
    ∀ a, SingularGXStructure (Flat.isom 2) (Minkowski 2) (Model a)
  | .inl o => MassAModelsInstance.massAModelSingularGX o
  | .inr β => @singularGX β.1 ⟨β.2⟩

/-- The causalities of the models. -/
noncomputable def modelCausality : ∀ a, Causality (Model a)
  | .inl o => massAModelCausality o
  | .inr β => @causality β.1 ⟨β.2⟩

theorem modelCausality_causallyArcConnected :
    ∀ a, (modelCausality a).CausallyArcConnected
  | .inl o => (massAModel_facts o).1
  | .inr β => @causallyArcConnected β.1 ⟨β.2⟩

theorem hreg_model : ∀ a, ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (Model a),
    ChartIso (modelCausality a) (minkowski 2) r
  | .inl o => MassAModelsInstance.hreg_massAModel o
  | .inr β => @chartIso_of_mem_aeAtlas β.1 ⟨β.2⟩

/-- An a.e. isomorphism chart from an `E_κ`, `κ ≥ 0`, into a Misner cone has a regular source. -/
theorem source_subset_reg (o : Option {κ : ℝ // 0 < κ}) (β : {β : ℝ // 0 < β})
    (ψ : OpenPartialHomeomorph (Model (.inl o)) (Model (.inr β)))
    (hψ : IsAEChart (Flat.isom 2) (Minkowski 2) ψ) :
    ψ.source ⊆ Reg (Flat.isom 2) (Minkowski 2) (Model (.inl o)) := by
  haveI : Fact (0 < β.1) := ⟨β.2⟩
  intro q hq
  refine (@mem_reg_iff_notMem_axis β.1 _ (Model (.inl o)) _ (instSingularGXModel (.inl o)) ψ hψ q
    hq).2 ?_
  rcases o with _ | κ
  · exact notMem_axis_of_isAEChart_e0 (β := β.1) (φ := ψ) hψ hq
  · exact notMem_axis_of_isAEChart_massive (β := β.1) (φ := ψ) hψ hq

/-- **(b′) between any two models.** -/
theorem hiso_model : ∀ a b (ψ : OpenPartialHomeomorph (Model a) (Model b)),
    IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ChartIso (modelCausality a) (modelCausality b) ψ
  | .inl o, .inl o', ψ, hψ => EModelsBPrime.hiso_massAModel o o' ψ hψ
  | .inr β, .inr β', ψ, hψ => @chartIso_of_isAEChart β.1 β'.1 ⟨β.2⟩ ⟨β'.2⟩ ψ hψ
  | .inl o, .inr β, _, hψ => chartIso_model_of_subset_reg (minkowski 2) modelCausality
      Flat.isom_strongMorphism modelCausality_causallyArcConnected hreg_model hψ
      (source_subset_reg o β _ hψ)
  | .inr β, .inl o, ψ, hψ => chartIso_model_of_subset_reg (minkowski 2) modelCausality
      Flat.isom_strongMorphism modelCausality_causallyArcConnected hreg_model hψ fun q hq => by
        have h := source_subset_reg o β ψ.symm hψ.symm (ψ.map_source hq)
        exact (hψ.mem_reg_iff hq).2 h

variable {M : Type*} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **`x` is a Misner singularity of the singular `𝔼`-manifold `M`**: a neighbourhood of `x` is
isomorphic, as a singular `(Isom(𝔼), 𝔼)`-manifold, to a neighbourhood of a point of the line of a
Misner cone. -/
def IsMisnerPoint (x : M) : Prop :=
  ∃ (β : {β : ℝ // 0 < β}) (e : OpenPartialHomeomorph M (Model (.inr β))),
    IsAEChart (Flat.isom 2) (Minkowski 2) e ∧ x ∈ e.source ∧ e x ∈ axis

/-- **A Misner singularity is not a point of an `E_{≥0}`-manifold** (these.tex:4576: « qui n'est
pas une `𝔼_{≥0}`-variété »): no a.e. `(G,X)`-isomorphism from a neighbourhood of it into an `E_κ`,
`κ ≥ 0`, exists. -/
theorem IsMisnerPoint.not_isAEChart {x : M} (hx : IsMisnerPoint x) (o : Option {κ : ℝ // 0 < κ})
    (f : OpenPartialHomeomorph M (Model (.inl o))) (hf : IsAEChart (Flat.isom 2) (Minkowski 2) f) :
    x ∉ f.source := by
  intro hxf
  obtain ⟨β, e, he, hxe, hxa⟩ := hx
  haveI : Fact (0 < β.1) := ⟨β.2⟩
  have hχ := hf.symm.trans he
  have hfx : f x ∈ (f.symm.trans e).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨f.map_source hxf, ?_⟩
    show f.symm (f x) ∈ e.source
    rw [f.left_inv hxf]; exact hxe
  have h1 := (hf.mem_reg_iff hxf).2 (source_subset_reg o β _ hχ hfx)
  exact (@mem_reg_iff_notMem_axis β.1 _ M _ _ e he x hxe).1 h1 hxa

/-- A Misner singularity is a singular point. -/
theorem IsMisnerPoint.mem_sing {x : M} (hx : IsMisnerPoint x) :
    x ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
  obtain ⟨β, e, he, hxe, hxa⟩ := hx
  haveI : Fact (0 < β.1) := ⟨β.2⟩
  exact fun h => (@mem_reg_iff_notMem_axis β.1 _ M _ _ e he x hxe).1 h hxa

/-- **`cexemple:misner_tarentin`** (`ETT.tex:1368`). Let `M` be a singular `𝔼`-manifold, Hausdorff,
whose singular points are Misner singularities or points of `E_κ`, `κ ≥ 0`. Then:
* the causality extends to all of `M`: there is a causality for which every chart of the maximal
  a.e. `(G,X)`-atlas is an isomorphism onto an open set of Minkowski space and every chart into a
  model space is an isomorphism; it is the only causality with an isomorphic chart at every point;
* for it, at every Misner singularity `x`: `J⁻(x) = {x}`; every future causal curve through `x` is
  constant before `x`, every past causal curve issued from `x` is constant; `J⁺(x)` is not a
  neighbourhood of `x`;
* if `M` has a Misner singularity, `M` is not tarentin. -/
theorem misner_tarentin [T2Space M]
    (hcov : ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) M, IsMisnerPoint x ∨
      ∃ o, ∃ e : OpenPartialHomeomorph M (MassAModel o),
        IsAEChart (Flat.isom 2) (Minkowski 2) e ∧ x ∈ e.source) :
    ∃ C : Causality M,
      IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) modelCausality ∧
      (∀ C' : Causality M, IsoChartsCoverDEC25 (Flat.isom 2) C' (minkowski 2) modelCausality →
        C' = C) ∧
      (∀ x : M, IsMisnerPoint x → C.Jminus ⊤ {x} = {x} ∧ C.Jplus ⊤ {x} ∉ 𝓝 x ∧
        (∀ (c : ℝ → M) (a b : ℝ), C.CausalCurveOn ⊤ c a b → ∀ t ∈ Icc a b, c t = x →
          ∀ s ∈ Icc a t, c s = x) ∧
        (∀ (c : ℝ → M) (a b : ℝ), C.dual.CausalCurveOn ⊤ c a b → c a = x →
          ∀ s ∈ Icc a b, c s = x)) ∧
      ((∃ x : M, IsMisnerPoint x) → ¬ C.Tarentin) := by
  obtain ⟨C, hCX, hCY, hmin, huniq⟩ := existsUnique_causality_singularGX_dec25 (M := M)
    (minkowski 2) modelCausality minkowski_causallyArcConnected Flat.isom_strongMorphism
    modelCausality_causallyArcConnected hreg_model hiso_model fun x hx => by
      rcases hcov x hx with ⟨β, e, he, hxe, -⟩ | ⟨o, e, he, hxe⟩
      · exact ⟨.inr β, e, he, hxe⟩
      · exact ⟨.inl o, e, he, hxe⟩
  have hpast : ∀ x : M, IsMisnerPoint x → C.Jminus ⊤ {x} = {x} := by
    rintro x ⟨β, e, he, hxe, hxa⟩
    haveI : Fact (0 < β.1) := ⟨β.2⟩
    exact Jminus_of_chartIso (β := β.1) (hCY (.inr β) e he) hxe hxa
  have hle : ∀ x y : M, IsMisnerPoint x → C.le ⊤ y x → y = x := fun x y hx hyx => by
    have h : y ∈ C.Jminus ⊤ {x} := Precausality.mem_Jminus_singleton.2 hyx
    rw [hpast x hx] at h; exact h
  refine ⟨C, ⟨hCX, hCY, hmin⟩, fun C' hC' => huniq C' C'.absolutelyMinimal hC', ?_, ?_⟩
  · intro x hx
    refine ⟨hpast x hx, ?_, fun c a b hc t ht hct s hs => ?_, fun c a b hc hca s hs => ?_⟩
    · obtain ⟨β, e, he, hxe, hxa⟩ := hx
      haveI : Fact (0 < β.1) := ⟨β.2⟩
      exact Jplus_of_chartIso (β := β.1) (hCY (.inr β) e he) hxe hxa
    · have h := hc.le_of_le hs.1 hs.2 ht.2
      rw [hct] at h; exact hle x _ hx h
    · have h := hc.le_of_le le_rfl hs.1 hs.2
      rw [hca] at h; exact hle x _ hx h
  · rintro ⟨x, β, e, he, hxe, hxa⟩
    haveI : Fact (0 < β.1) := ⟨β.2⟩
    exact not_tarentin_of_chartIso (β := β.1) (hCY (.inr β) e he) hxe hxa

end Family

section Witness

variable (β)

/-- **The Misner cone contains a Misner singularity**: every point of its line is one, and it
satisfies the hypotheses of `misner_tarentin`. -/
theorem isMisnerPoint_cone {x : MisnerCone β} (hx : x ∈ axis) :
    @IsMisnerPoint (MisnerCone β) _ (singularGX β) x := by
  letI := singularGX β
  exact ⟨⟨β, Fact.out⟩, OpenPartialHomeomorph.refl (MisnerCone β), isAEChart_refl, mem_univ x, hx⟩

theorem cone_covered : letI := singularGX β
    ∀ x ∈ Sing (Flat.isom 2) (Minkowski 2) (MisnerCone β), IsMisnerPoint x := by
  letI := singularGX β
  intro x hx
  rw [sing_eq] at hx
  exact isMisnerPoint_cone β hx

/-- The natural causality of `misner_tarentin`, on the Misner cone, is `causality β`. -/
theorem isoChartsCover_cone : letI := singularGX β
    IsoChartsCoverDEC25 (Flat.isom 2) (causality β) (minkowski 2) modelCausality := by
  letI := singularGX β
  intro x
  exact Or.inr ⟨.inr ⟨β, Fact.out⟩, OpenPartialHomeomorph.refl (MisnerCone β), isAEChart_refl,
    mem_univ x, chartIso_refl _⟩

end Witness

end Misner

end Causal
