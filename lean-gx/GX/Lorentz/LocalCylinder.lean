import GX.Lorentz.Cylindrical
import GX.Lorentz.SphConeBall
import GX.Lorentz.ParticleGHLocal
import GX.Lorentz.VertexStaticChart
import GX.Lorentz.LineStaticCausalLine
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# BBS § 7, research: local cylinders at every point of a particle structure at κ = −1 — a fundamental family of open 3-balls inside a static chart, whose future and past caps relative to the chart source are discs; the static futures in an open window agree with the global ones near the centre; balls about every point of the hemisphere `AdSHemi 2` are discs

Target `T-bbs-s7-local-cylinder` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N48 § 2, local half; DEC-213, DEC-214, DEC-284, DEC-288, DEC-289,
DEC-290). No ledger label is marked: this is the local half of the general form of
`bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3031–3036) for the cylindrical
neighbourhoods of `bbsdef:singular_spacetime_homeomorphic_neighborhood` (l.3019–3029), with the
futures taken relative to a chart source; the global half (the slices `S±`) is
`GX.CylindricalBasis.nhds_hasBasis_isCylindrical_of_countable_components`. **0 `sorry`**, standard axioms only.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A
> neighborhood $U$ of $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball;
> $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; […] (`colI_v1.tex` l.3020–3025)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family
> of neighborhoods. (`colI_v1.tex` l.3035–3036)

## Main declarations

* **(1) The window lemma** (model-free: `X` any metric geodesic space, `W` any open set of
  `ℝ × X`): if `ball p ρ ⊆ W`, then `p ≪_W q ↔ d(p.2, q.2) < q.1 − p.1` for `q.1 − p.1 < ρ`
  (`GX.staticCausality_lt_iff_of_ball_subset`) and `q ≪_W p ↔ d(q.2, p.2) < p.1 − q.1` for
  `p.1 − q.1 < ρ` (`GX.staticCausality_lt_iff_of_ball_subset_past`); so the caps of a static
  cylinder computed in `W` are the global ones (`GX.frontier_staticCyl_inter_Iplus_of_ball_subset`,
  `…_Iminus_…`: `{s₀ ± δ} × B(x, δ)` when `ball p (2δ) ⊆ W`).
* **(2) Local cylinders**: the definition `GX.IsLocalCylinder C V x U` (`U` open, `x ∈ U ⊆ V`,
  `U ≃ₜ ℝ³`, `frontier U ∩ C.Iplus V {x} ≃ₜ ℂ`, the same for `C.Iminus V {x}`); its relation to the
  definition of record `GX.SingularChartStructure.IsCylindrical`
  (`GX.SingularChartStructure.IsCylindrical.isLocalCylinder_top`: a cylindrical neighbourhood is a
  local cylinder for `V = ⊤`); in the model, `GX.isLocalCylinder_staticCyl`.
* **(3) Through a static chart**: `GX.isLocalCylinder_chart` (for `e` a `Causal.ChartIso` onto
  `staticCausality X`, `ball (e x) (2δ) ⊆ e.target` and `ball (e x).2 δ ≃ₜ ℂ`, the preimage of the
  static cylinder is a local cylinder relative to the source, its caps the preimages of
  `{s₀ ± δ} × B(x, δ)`); `GX.nhds_hasBasis_isLocalCylinder_chart` (a fundamental family);
  helpers `GX.sourcePreimageHomeo` (`e.source ∩ e⁻¹' B ≃ₜ B` for `B ⊆ e.target`),
  `GX.exists_chart_radius`, `GX.nhds_hasBasis_isLocalCylinder_of_forall`. Nothing in (2)–(3) uses
  a Hausdorff hypothesis on `M`: the frontier is read inside the open source.
* **(4) Discs in the hemisphere**: `GX.AdSHemi.exists_ball_homeomorph_complex`: about every point
  `y` of `AdSHemi 2`, every ball of radius `R ∈ (0, R₀]` is `≃ₜ ℂ` (its gnomonic image is a bounded
  open convex set: `GX.AdSHemi.coordHomeo`, `GX.AdSHemi.coordHomeo_image_ball_eq`,
  `GX.AdSHemi.adsRad_convex_comb`, `GX.AdSHemi.convex_coord_ball`, `GX.AdSHemi.isBounded_coord_ball`,
  then mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall` and
  `GX.AdSHemi.unitBallHomeoComplex`).
* **(5) The line point goes to the apex**: `GX.exists_vertexStaticChartIso_apex` (the vertex chart
  of `VertexStaticChartIso`, with `e y = (0, apex)` on `Susp.O`);
  `GX.SingularChartStructure.exists_staticChartIso_apex_of_mem_sing` (at a line point of a
  particle structure, a static chart with `(e x).2 = apex`).
* **(6) Every point of a particle structure**:
  `GX.SingularChartStructure.exists_staticChartIso_disc` (a static chart with small discs about
  `(e x).2`), **`GX.SingularChartStructure.exists_localCylinders`** (the target: for every `x`, a
  chart source `V ∋ x` and `δ₀ > 0` such that for every Causality of record `C` and `δ ∈ (0, δ₀]`
  the preimage of the static cylinder is a local cylinder relative to `V`, with its caps, and local
  cylinders relative to `V` form a fundamental family at `x`),
  `GX.SingularChartStructure.nhds_hasBasis_isLocalCylinder`.
* **Instances**: `GX.AdSHemi.isLocalCylinder_staticCyl_pole` (the definition inhabited in
  `ℝ × AdSHemi 2`), `GX.AdSHemi.exists_ball_homeomorph_complex_instance` (the disc hypothesis at the
  point of gnomonic coordinate `(1, 0)`), `GX.exists_localCylinder_instance` (the vertex of the
  elliptic model of cone angle `π`, a singular point of a particle structure).

## Hypothesis checklist

| N48 § 2 / the target | here |
|---|---|
| a particle structure at κ = −1, every point `x` | ✓ `A.IsParticleStructure`, every `x : M`; no Hausdorff hypothesis |
| every Causality `C` of record | ✓ `C.toPrecausality = A.precausality` |
| « a fundamental family of open `U ∋ x`, `U ≃ₜ ℝ³` » | ✓ `(𝓝 x).HasBasis (IsLocalCylinder C V x) id` |
| inside the source `V` of a static chart | ✓ `V = chartSource e`, one `V` for every `C` |
| caps `frontier U ∩ C.Iplus V {x}`, `…Iminus…` `≃ₜ ℂ` | ✓ futures relative to `V` |
| the line point to `ℝ × {apex}` (to be checked) | ✓ `exists_staticChartIso_apex_of_mem_sing`, from `lineStaticHomeo_of_mem_O` |
| the regular point recentred by an isometry of `ũAdS₃` | ⚠ route changed: not needed; balls about every point of `AdSHemi 2` are discs (`AdSHemi.exists_ball_homeomorph_complex`) |
| the window lemma for static futures | ✓ model-free, any metric geodesic `X` |

## SCOPE (disclosed)

* The caps are discs for the futures relative to the chart source `V`, not for `C.Iplus ⊤ {x}`;
  the global caps and the slices `S±` are the global half (`GX/Lorentz/CylindricalBasis.lean`).
* « spacelike » of the caps is not treated here (the caps lie in the chart preimages of the levels
  `{t = s₀ ± δ}`, as the cap equalities show).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

/-! ## 1. The window lemma -/

section Window

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **Static futures in a window** (model-free): if `ball p ρ ⊆ W`, then for `q.1 − p.1 < ρ`,
`p ≪_W q ↔ d(p.2, q.2) < q.1 − p.1`, the global relation. -/
theorem staticCausality_lt_iff_of_ball_subset {W : TopologicalSpace.Opens (ℝ × X)}
    {p q : ℝ × X} {ρ : ℝ} (hW : ball p ρ ⊆ W) (hq : q.1 - p.1 < ρ) :
    (Causal.staticCausality X).lt W p q ↔ dist p.2 q.2 < q.1 - p.1 := by
  rw [Causal.staticCausality.lt_iff]
  exact ⟨Causal.staticLt.dist_lt, fun h => Causal.staticLt_of_ball (fun z hz => hW hz) h hq⟩

/-- **Static pasts in a window** (model-free): if `ball p ρ ⊆ W`, then for `p.1 − q.1 < ρ`,
`q ≪_W p ↔ d(q.2, p.2) < p.1 − q.1`. -/
theorem staticCausality_lt_iff_of_ball_subset_past {W : TopologicalSpace.Opens (ℝ × X)}
    {p q : ℝ × X} {ρ : ℝ} (hW : ball p ρ ⊆ W) (hq : p.1 - q.1 < ρ) :
    (Causal.staticCausality X).lt W q p ↔ dist q.2 p.2 < p.1 - q.1 := by
  rw [Causal.staticCausality.lt_iff]
  refine ⟨Causal.staticLt.dist_lt, fun hd => ?_⟩
  have hlt : q.1 < p.1 := by linarith [dist_nonneg (x := q.2) (y := p.2)]
  obtain ⟨γ, h0, h1, hγ⟩ := Causal.exists_lipOn_segment hlt
  have hK : dist q.2 p.2 / (p.1 - q.1) < 1 := (div_lt_one (sub_pos.2 hlt)).2 hd
  refine ⟨hlt, _, hK, γ, h0, h1, ⟨hγ, fun τ hτ => hW ?_⟩⟩
  have := hγ.dist_graph_le hK.le hτ ⟨hlt.le, le_rfl⟩
  rw [h1, abs_of_nonpos (by linarith [hτ.2])] at this
  rw [mem_ball]
  exact this.trans_lt (by linarith [hτ.1])

omit [Causal.GeodesicSpace X] in
/-- A frontier point of the static cylinder of radius `δ` is within time `δ` of its centre. -/
theorem abs_fst_sub_le_of_mem_frontier_staticCyl (p : ℝ × X) {δ : ℝ} {q : ℝ × X}
    (hq : q ∈ frontier (staticCyl p δ)) : |q.1 - p.1| ≤ δ := by
  have h := closure_ball_subset_closedBall (frontier_subset_closure (staticCyl_eq_ball p δ ▸ hq))
  rw [mem_closedBall, Prod.dist_eq, Real.dist_eq] at h
  exact (le_max_left _ _).trans h

/-- **The future cap in a window**: if `ball p ρ ⊆ W` and `0 < δ < ρ`,
`∂U ∩ I⁺_W(p) = {s₀ + δ} × B(x, δ)`, `U` the static cylinder. -/
theorem frontier_staticCyl_inter_Iplus_of_ball_subset {W : TopologicalSpace.Opens (ℝ × X)}
    {p : ℝ × X} {ρ δ : ℝ} (hW : ball p ρ ⊆ W) (hδ : 0 < δ) (hδρ : δ < ρ) :
    frontier (staticCyl p δ) ∩ (Causal.staticCausality X).Iplus W {p} =
      {p.1 + δ} ×ˢ ball p.2 δ := by
  rw [← (frontier_staticCyl_inter_Iplus p hδ).1]
  ext q
  simp only [mem_inter_iff, Causal.Precausality.mem_Iplus_singleton]
  constructor
  · rintro ⟨hf, h⟩
    have hb := (abs_le.1 (abs_fst_sub_le_of_mem_frontier_staticCyl p hf)).2
    exact ⟨hf, (Causal.staticCausality.lt_top_iff).2
      ((staticCausality_lt_iff_of_ball_subset hW (by linarith)).1 h)⟩
  · rintro ⟨hf, h⟩
    have hb := (abs_le.1 (abs_fst_sub_le_of_mem_frontier_staticCyl p hf)).2
    exact ⟨hf, (staticCausality_lt_iff_of_ball_subset hW (by linarith)).2
      (Causal.staticCausality.lt_top_iff.1 h)⟩

/-- **The past cap in a window**. -/
theorem frontier_staticCyl_inter_Iminus_of_ball_subset {W : TopologicalSpace.Opens (ℝ × X)}
    {p : ℝ × X} {ρ δ : ℝ} (hW : ball p ρ ⊆ W) (hδ : 0 < δ) (hδρ : δ < ρ) :
    frontier (staticCyl p δ) ∩ (Causal.staticCausality X).Iminus W {p} =
      {p.1 - δ} ×ˢ ball p.2 δ := by
  rw [← (frontier_staticCyl_inter_Iminus p hδ).1]
  ext q
  simp only [mem_inter_iff, Causal.Precausality.mem_Iminus_singleton]
  constructor
  · rintro ⟨hf, h⟩
    have hb := (abs_le.1 (abs_fst_sub_le_of_mem_frontier_staticCyl p hf)).1
    exact ⟨hf, (Causal.staticCausality.lt_top_iff).2
      ((staticCausality_lt_iff_of_ball_subset_past hW (by linarith)).1 h)⟩
  · rintro ⟨hf, h⟩
    have hb := (abs_le.1 (abs_fst_sub_le_of_mem_frontier_staticCyl p hf)).1
    exact ⟨hf, (staticCausality_lt_iff_of_ball_subset_past hW (by linarith)).2
      (Causal.staticCausality.lt_top_iff.1 h)⟩

end Window

/-! ## 2. Local cylinders -/

section Def

variable {M : Type*} [TopologicalSpace M]

/-- **A local cylinder** about `x` relative to an open `V`: `U` open, `x ∈ U ⊆ V`, `U ≃ₜ ℝ³`, and
its caps `frontier U ∩ C.Iplus V {x}`, `frontier U ∩ C.Iminus V {x}` (futures relative to `V`)
are discs. -/
def IsLocalCylinder (C : Causal.Causality M) (V : TopologicalSpace.Opens M) (x : M)
    (U : Set M) : Prop :=
  IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
    Nonempty (↥(frontier U ∩ C.Iplus V {x}) ≃ₜ ℂ) ∧
    Nonempty (↥(frontier U ∩ C.Iminus V {x}) ≃ₜ ℂ)

/-- **A cylindrical neighbourhood of record is a local cylinder relative to `⊤`.** -/
theorem SingularChartStructure.IsCylindrical.isLocalCylinder_top {κ : ℝ}
    {A : SingularKStructure κ M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T]
    {p : M} {U : Set M} (h : A.IsCylindrical C T p U) : IsLocalCylinder C ⊤ p U := by
  obtain ⟨hU, hp, hR3, hIp, hIm, -⟩ := h
  exact ⟨hU, hp, fun _ _ => Set.mem_univ _, hR3, hIp, hIm⟩

end Def

section Model

variable {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- **In the model**: if `ball p (2δ) ⊆ W` and `ball p.2 δ ≃ₜ ℂ`, the static cylinder of radius `δ`
is a local cylinder of `staticCausality X` relative to `W`. -/
theorem isLocalCylinder_staticCyl {W : TopologicalSpace.Opens (ℝ × X)} {p : ℝ × X} {δ : ℝ}
    (hδ : 0 < δ) (hW : ball p (2 * δ) ⊆ W) (hB : Nonempty (ball p.2 δ ≃ₜ ℂ)) :
    IsLocalCylinder (Causal.staticCausality X) W p (staticCyl p δ) := by
  obtain ⟨b⟩ := hB
  have hδρ : δ < 2 * δ := by linarith
  refine ⟨isOpen_staticCyl p δ, mem_staticCyl_self p hδ, ?_, ⟨staticCylHomeoR3 p hδ b⟩,
    ⟨(Homeomorph.setCongr (frontier_staticCyl_inter_Iplus_of_ball_subset hW hδ hδρ)).trans
      ((levelSetHomeo _ _).trans b)⟩,
    ⟨(Homeomorph.setCongr (frontier_staticCyl_inter_Iminus_of_ball_subset hW hδ hδρ)).trans
      ((levelSetHomeo _ _).trans b)⟩⟩
  rw [staticCyl_eq_ball]
  exact (ball_subset_ball hδρ.le).trans hW

end Model

/-! ## 3. Local cylinders through a static chart -/

section Chart

variable {M : Type*} [TopologicalSpace M] {X : Type*} [MetricSpace X] [Causal.GeodesicSpace X]

/-- The part of the source over a subset `B` of the target is homeomorphic to `B`. -/
def sourcePreimageHomeo {Y : Type*} [TopologicalSpace Y] (e : OpenPartialHomeomorph M Y)
    {B : Set Y} (hB : B ⊆ e.target) : ↥(e.source ∩ e ⁻¹' B) ≃ₜ B :=
  e.homeomorphOfImageSubsetSource inter_subset_left (by
    ext q
    constructor
    · rintro ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · intro hq
      exact ⟨e.symm q, ⟨e.map_target (hB hq), by rw [mem_preimage, e.right_inv (hB hq)]; exact hq⟩,
        e.right_inv (hB hq)⟩)

/-- **The preimage of a static cylinder is a local cylinder** (`e` a `Causal.ChartIso` onto
`staticCausality X`, `ball (e x) (2δ)` in the target, `ball (e x).2 δ` a disc), relative to the
source; its caps are the preimages of `{s₀ ± δ} × B(x, δ)`. -/
theorem isLocalCylinder_chart {C : Causal.Causality M} {e : OpenPartialHomeomorph M (ℝ × X)}
    (he : Causal.ChartIso C (Causal.staticCausality X) e) {x : M} (hx : x ∈ e.source) {δ : ℝ}
    (hδ : 0 < δ) (hsub : ball (e x) (2 * δ) ⊆ e.target) (hB : Nonempty (ball (e x).2 δ ≃ₜ ℂ)) :
    IsLocalCylinder C (Causal.chartSource e) x (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∧
      frontier (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∩ C.Iplus (Causal.chartSource e) {x} =
        e.source ∩ e ⁻¹' ({(e x).1 + δ} ×ˢ ball (e x).2 δ) ∧
      frontier (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∩ C.Iminus (Causal.chartSource e) {x} =
        e.source ∩ e ⁻¹' ({(e x).1 - δ} ×ˢ ball (e x).2 δ) := by
  obtain ⟨b⟩ := hB
  set p := e x with hp
  have hδρ : δ < 2 * δ := by linarith
  have hKt : closure (staticCyl p δ) ⊆ e.target := by
    rw [staticCyl_eq_ball]
    exact closure_ball_subset_closedBall.trans ((closedBall_subset_ball hδρ).trans hsub)
  have hK : staticCyl p δ ⊆ e.target := subset_closure.trans hKt
  have hW : ball p (2 * δ) ⊆ (Causal.chartImage e (Causal.chartSource e) : Set (ℝ × X)) := by
    rw [Causal.coe_chartImage_of_le le_rfl, Causal.coe_chartSource, e.image_source_eq_target]
    exact hsub
  have hfr : frontier (e.source ∩ e ⁻¹' staticCyl p δ) ∩ e.source =
      e.source ∩ e ⁻¹' frontier (staticCyl p δ) := by
    rw [inter_comm e.source (e ⁻¹' _), frontier_inter_open_inter e.open_source, inter_comm,
      e.preimage_frontier]
  have hIp : C.Iplus (Causal.chartSource e) {x} = e.source ∩
      e ⁻¹' ((Causal.staticCausality X).Iplus (Causal.chartImage e (Causal.chartSource e)) {p}) := by
    ext y
    simp only [Causal.Precausality.mem_Iplus_singleton, mem_inter_iff, mem_preimage]
    constructor
    · intro h
      have hy : y ∈ Causal.chartSource e := C.lt_mem_right h
      exact ⟨hy, (he _ le_rfl x hx y hy).2.1 h⟩
    · rintro ⟨hy, h⟩
      exact (he _ le_rfl x hx y hy).2.2 h
  have hIm : C.Iminus (Causal.chartSource e) {x} = e.source ∩
      e ⁻¹' ((Causal.staticCausality X).Iminus (Causal.chartImage e (Causal.chartSource e)) {p}) := by
    ext y
    simp only [Causal.Precausality.mem_Iminus_singleton, mem_inter_iff, mem_preimage]
    constructor
    · intro h
      have hy : y ∈ Causal.chartSource e := C.lt_mem_left h
      exact ⟨hy, (he _ le_rfl y hy x hx).2.1 h⟩
    · rintro ⟨hy, h⟩
      exact (he _ le_rfl y hy x hx).2.2 h
  have hcp : frontier (e.source ∩ e ⁻¹' staticCyl p δ) ∩ C.Iplus (Causal.chartSource e) {x} =
      e.source ∩ e ⁻¹' ({p.1 + δ} ×ˢ ball p.2 δ) := by
    rw [hIp, ← inter_assoc, hfr, inter_assoc, ← preimage_inter,
      frontier_staticCyl_inter_Iplus_of_ball_subset hW hδ hδρ]
  have hcm : frontier (e.source ∩ e ⁻¹' staticCyl p δ) ∩ C.Iminus (Causal.chartSource e) {x} =
      e.source ∩ e ⁻¹' ({p.1 - δ} ×ˢ ball p.2 δ) := by
    rw [hIm, ← inter_assoc, hfr, inter_assoc, ← preimage_inter,
      frontier_staticCyl_inter_Iminus_of_ball_subset hW hδ hδρ]
  have hsp : {p.1 + δ} ×ˢ ball p.2 δ ⊆ e.target := by
    rw [← (frontier_staticCyl_inter_Iplus p hδ).1]
    exact inter_subset_left.trans (frontier_subset_closure.trans hKt)
  have hsm : {p.1 - δ} ×ˢ ball p.2 δ ⊆ e.target := by
    rw [← (frontier_staticCyl_inter_Iminus p hδ).1]
    exact inter_subset_left.trans (frontier_subset_closure.trans hKt)
  refine ⟨⟨e.isOpen_inter_preimage (isOpen_staticCyl p δ), ⟨hx, mem_staticCyl_self p hδ⟩,
    inter_subset_left, ⟨(sourcePreimageHomeo e hK).trans (staticCylHomeoR3 p hδ b)⟩,
    ⟨(Homeomorph.setCongr hcp).trans
      ((sourcePreimageHomeo e hsp).trans ((levelSetHomeo _ _).trans b))⟩,
    ⟨(Homeomorph.setCongr hcm).trans
      ((sourcePreimageHomeo e hsm).trans ((levelSetHomeo _ _).trans b))⟩⟩, hcp, hcm⟩

omit [Causal.GeodesicSpace X] in
/-- **A radius for the chart**: given small discs about `(e x).2`, some `δ₀ > 0` has, for every
`δ ∈ (0, δ₀]`, `ball (e x) (2δ) ⊆ e.target` and `ball (e x).2 δ ≃ₜ ℂ`. -/
theorem exists_chart_radius {e : OpenPartialHomeomorph M (ℝ × X)} {x : M} (hx : x ∈ e.source)
    (hball : ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      ball (e x) (2 * δ) ⊆ e.target ∧ Nonempty (ball (e x).2 δ ≃ₜ ℂ) := by
  obtain ⟨R₀, hR₀, hB⟩ := hball
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  refine ⟨min (ρ / 2) R₀, lt_min (by linarith) hR₀, fun δ hδ hδ₀ =>
    ⟨(ball_subset_ball ?_).trans hρt, hB δ hδ (hδ₀.trans (min_le_right _ _))⟩⟩
  have := hδ₀.trans (min_le_left _ _)
  linarith

omit [Causal.GeodesicSpace X] in
/-- **Small preimages of static cylinders are a basis**: if every `δ ∈ (0, δ₀]` gives a local
cylinder, local cylinders relative to `V` form a fundamental family at `x`. -/
theorem nhds_hasBasis_isLocalCylinder_of_forall {C : Causal.Causality M}
    {V : TopologicalSpace.Opens M} {e : OpenPartialHomeomorph M (ℝ × X)} {x : M}
    (hx : x ∈ e.source) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h : ∀ δ, 0 < δ → δ ≤ δ₀ → IsLocalCylinder C V x (e.source ∩ e ⁻¹' staticCyl (e x) δ)) :
    (𝓝 x).HasBasis (IsLocalCylinder C V x) id := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨U, hU, hUt⟩ => mem_of_superset (hU.1.mem_nhds hU.2.1) hUt⟩⟩
  have h1 : e.symm ⁻¹' t ∈ 𝓝 (e x) := by
    have hc := e.continuousAt_symm (e.map_source hx)
    rw [ContinuousAt, e.left_inv hx] at hc
    exact hc ht
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 h1
  refine ⟨e.source ∩ e ⁻¹' staticCyl (e x) (min δ' δ₀), h _ (lt_min hδ' hδ₀) (min_le_right _ _),
    ?_⟩
  rintro y ⟨hys, hyK⟩
  rw [mem_preimage, staticCyl_eq_ball] at hyK
  have hy := hsub (ball_subset_ball (min_le_left _ _) hyK)
  rwa [mem_preimage, e.left_inv hys] at hy

/-- **A fundamental family of local cylinders through a static chart.** -/
theorem nhds_hasBasis_isLocalCylinder_chart {C : Causal.Causality M}
    {e : OpenPartialHomeomorph M (ℝ × X)} (he : Causal.ChartIso C (Causal.staticCausality X) e)
    {x : M} (hx : x ∈ e.source)
    (hball : ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ)) :
    (𝓝 x).HasBasis (IsLocalCylinder C (Causal.chartSource e) x) id := by
  obtain ⟨δ₀, hδ₀, hr⟩ := exists_chart_radius hx hball
  exact nhds_hasBasis_isLocalCylinder_of_forall hx hδ₀ fun δ hδ hδ₀' =>
    (isLocalCylinder_chart he hx hδ (hr δ hδ hδ₀').1 (hr δ hδ hδ₀').2).1

end Chart

/-! ## 4. Balls about every point of the hemisphere are discs -/

namespace AdSHemi

open AdSCover

variable {d : ℕ}

/-- `AdSHemi d ≃ₜ ℝᵈ` by the gnomonic coordinate. -/
def coordHomeo : AdSHemi d ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := coord
  invFun := of
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_coord
  continuous_invFun := continuous_of

/-- The gnomonic image of a ball. -/
theorem coordHomeo_image_ball (y : AdSHemi d) (R : ℝ) :
    coordHomeo '' ball y R = {v | adsSphDist (mk 0 (coord y) : AdSCover d) (mk 0 v) < R} := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball, dist_comm, dist_eq] at hz
    exact hz
  · intro hv
    refine ⟨of v, ?_, rfl⟩
    rw [mem_ball, dist_comm, dist_eq]
    exact hv

/-- `√(1 + |·|²)` is convex. -/
theorem adsRad_convex_comb (v w : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : adsRad (a • v + b • w) ≤ a * adsRad v + b * adsRad w := by
  have hu : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  unfold adsRad
  set s := ‖v‖
  set t := ‖w‖
  have hs : 0 ≤ s := norm_nonneg _
  have ht : 0 ≤ t := norm_nonneg _
  have hS := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + s ^ 2)
  have hT := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
  have hS0 := Real.sqrt_nonneg (1 + s ^ 2)
  have hT0 := Real.sqrt_nonneg (1 + t ^ 2)
  have hST : 1 + s * t ≤ √(1 + s ^ 2) * √(1 + t ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (s - t)]
  have hu0 := norm_nonneg (a • v + b • w)
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ‖a • v + b • w‖ ^ 2 ≤ (a * s + b * t) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have h2 : 2 * (a * b) * (1 + s * t) ≤ 2 * (a * b) * (√(1 + s ^ 2) * √(1 + t ^ 2)) :=
    mul_le_mul_of_nonneg_left hST (by positivity)
  have e : (a * √(1 + s ^ 2) + b * √(1 + t ^ 2)) ^ 2 = a ^ 2 * √(1 + s ^ 2) ^ 2 +
      b ^ 2 * √(1 + t ^ 2) ^ 2 + 2 * (a * b) * (√(1 + s ^ 2) * √(1 + t ^ 2)) := by ring
  rw [e, hS, hT]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [h1, h2]

/-- **The gnomonic image of a ball as a sublevel set** (`0 < R ≤ π`):
`cos R · r_y · r_v < 1 + ⟨y, v⟩`, `r_v = √(1 + |v|²)`. -/
theorem coordHomeo_image_ball_eq (y : AdSHemi d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi) :
    coordHomeo '' ball y R =
      {v | Real.cos R * (adsRad (coord y) * adsRad v) < 1 + inner ℝ (coord y) v} := by
  rw [coordHomeo_image_ball]
  ext v
  simp only [mem_setOf_eq]
  have hD : adsSphDist (mk 0 (coord y) : AdSCover d) (mk 0 v) ∈ Icc 0 Real.pi :=
    ⟨adsSphDist_nonneg _ _, adsSphDist_le_pi _ _⟩
  rw [← Real.strictAntiOn_cos.lt_iff_gt ⟨hR0.le, hR⟩ hD, cos_adsSphDist, space_mk, space_mk,
    lt_div_iff₀ (mul_pos (adsRad_pos _) (adsRad_pos _))]

/-- **The gnomonic image of a ball of radius `R ∈ (0, π/2]` is convex** (the round cap is the
sublevel `cos R · r_y · √(1 + |v|²) < 1 + ⟨y, v⟩` of a convex function). -/
theorem convex_coord_ball (y : AdSHemi d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi / 2) :
    Convex ℝ (coordHomeo '' ball y R) := by
  rw [coordHomeo_image_ball_eq y hR0 (by linarith [Real.pi_pos])]
  have hc : 0 ≤ Real.cos R := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hR
  have hr := adsRad_pos (coord y)
  refine convex_iff_forall_pos.2 fun v hv w hw a b ha hb hab => ?_
  simp only [mem_setOf_eq] at hv hw ⊢
  have h1 := adsRad_convex_comb v w ha.le hb.le hab
  have h2 : Real.cos R * (adsRad (coord y) * adsRad (a • v + b • w)) ≤
      Real.cos R * (adsRad (coord y) * (a * adsRad v + b * adsRad w)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hr.le) hc
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_lt_mul_of_pos_left hv ha, mul_lt_mul_of_pos_left hw hb]

/-- **The gnomonic image of a small ball is bounded**: when `|y| < cos R · √(1 + |y|²)`. -/
theorem isBounded_coord_ball (y : AdSHemi d) {R : ℝ} (hR0 : 0 < R) (hR : R ≤ Real.pi / 2)
    (hy : ‖coord y‖ < Real.cos R * adsRad (coord y)) :
    Bornology.IsBounded (coordHomeo '' ball y R) := by
  rw [coordHomeo_image_ball_eq y hR0 (by linarith [Real.pi_pos])]
  have hc : 0 ≤ Real.cos R := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hR
  have hr := adsRad_pos (coord y)
  set k := Real.cos R * adsRad (coord y) - ‖coord y‖ with hk
  have hk0 : 0 < k := by linarith
  refine isBounded_iff_forall_norm_le.2 ⟨1 / k, fun v hv => ?_⟩
  simp only [mem_setOf_eq] at hv
  have h1 : ‖v‖ ≤ adsRad v := by
    unfold adsRad
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h2 := real_inner_le_norm (coord y) v
  have h3 : Real.cos R * adsRad (coord y) * ‖v‖ ≤ Real.cos R * (adsRad (coord y) * adsRad v) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hr.le) hc
  rw [le_div_iff₀ hk0]
  nlinarith

/-- `ℝ² ≃ₜ ℂ`. -/
def euclideanTwoHomeoComplex : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ :=
  (ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex] :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ)).toHomeomorph

/-- The unit ball of `ℝ²` is homeomorphic to `ℂ`. -/
def unitBallHomeoComplex : ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ ℂ :=
  (((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target
      (E := EuclideanSpace ℝ (Fin 2)) 0 one_pos).symm).trans
    (OpenPartialHomeomorph.univBall (E := EuclideanSpace ℝ (Fin 2)) 0 1).toHomeomorphSourceTarget.symm).trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source
      (E := EuclideanSpace ℝ (Fin 2)) 0 1)).trans (Homeomorph.Set.univ _))).trans
    euclideanTwoHomeoComplex

/-- **Small balls about every point of the hemisphere `AdSHemi 2` are discs**: for
`R ≤ arccos(|y|/√(1 + |y|²))/2`, the gnomonic image of `ball y R` is a bounded open convex set of
`ℝ²` (mathlib's `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`). -/
theorem exists_ball_homeomorph_complex (y : AdSHemi 2) :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball y R ≃ₜ ℂ) := by
  set c := coord y
  have hr := adsRad_pos c
  have hcr : ‖c‖ < adsRad c := by
    unfold adsRad
    exact Real.lt_sqrt_of_sq_lt (by linarith)
  set q := ‖c‖ / adsRad c with hq
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) hr.le
  have hq1 : q < 1 := (div_lt_one hr).2 hcr
  have hR₁ : 0 < Real.arccos q := Real.arccos_pos.2 hq1
  have hR₁π : Real.arccos q ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 hq0
  refine ⟨Real.arccos q / 2, by linarith, fun R hR hRR => ?_⟩
  have hRπ : R ≤ Real.pi / 2 := by linarith
  have hcos : q < Real.cos R := by
    have := Real.strictAntiOn_cos ⟨hR.le, by linarith [Real.pi_pos]⟩
      ⟨hR₁.le, Real.arccos_le_pi q⟩ (by linarith : R < Real.arccos q)
    rwa [Real.cos_arccos (by linarith) hq1.le] at this
  have hy : ‖coord y‖ < Real.cos R * adsRad (coord y) := by
    have := (div_lt_iff₀ hr).1 hcos
    linarith
  set B := coordHomeo '' ball y R
  have hopen : IsOpen B := coordHomeo.isOpenMap _ isOpen_ball
  have hne : (interior B).Nonempty := by
    rw [hopen.interior_eq]
    exact ⟨coordHomeo y, mem_image_of_mem _ (mem_ball_self hR)⟩
  obtain ⟨h, hh, -, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (convex_coord_ball y hR hRπ) hne (isBounded_coord_ball y hR hRπ hy)
  rw [hopen.interior_eq] at hh
  exact ⟨((coordHomeo.image (ball y R)).trans ((h.image B).trans (Homeomorph.setCongr hh))).trans
    unitBallHomeoComplex⟩

end AdSHemi

/-! ## 5. The line point goes to the apex -/

/-- **The vertex static chart sends the vertex to `(0, apex)`**: the chart of
`VertexStaticChartIso`, built again from `lineStaticChart` at the radius of
`exists_lineStatic_radius'`, with `e y = (0, apex)` for every `y ∈ Susp.O`. -/
theorem exists_vertexStaticChartIso_apex {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L)
    (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0) :
    haveI : Fact (0 < C.coneAngle) := ⟨C.coneAngle_pos_of_timelike hp⟩
    ∃ e : OpenPartialHomeomorph (Susp (BiSusp L)) (ℝ × SphHemiCone C.coneAngle),
      (Susp.O : Set (Susp (BiSusp L))) ⊆ e.source ∧
      (∀ y ∈ (Susp.O : Set (Susp (BiSusp L))), e y = (0, SphHemiCone.apex)) ∧
      ∀ C' : Causal.Causality (Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle)) e := by
  haveI : Fact (0 < C.coneAngle) := ⟨C.coneAngle_pos_of_timelike hp⟩
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, -⟩ := hgood ε₀ le_rfl
  refine ⟨A.lineStaticChart h hT, Susp.O_subset_ball hε₀, fun y hy => ?_,
    fun C' hC' => A.chartIso_lineStaticChart h hT hC'⟩
  rw [A.lineStaticChart_apply h hT (Susp.O_subset_ball hε₀ hy)]
  exact A.lineStaticHomeo_of_mem_O h hT ⟨y, Susp.O_subset_ball hε₀ hy⟩ hy

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **At a line point the static chart lands on the apex**: a static chart `e` at `x ∈ A.sing`
into `ℝ × SphHemiCone α` with `(e x).2 = apex`, a `Causal.ChartIso` from every Causality of
record. -/
theorem exists_staticChartIso_apex_of_mem_sing (hA : A.IsParticleStructure) {x : M}
    (hx : x ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)),
      x ∈ e.source ∧ (e x).2 = SphHemiCone.apex ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality (SphHemiCone α)) e := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hxφ, hφO, hφ⟩, hp⟩ := hA x hx
  have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
  haveI : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  obtain ⟨e, hOe, hapex, he⟩ := exists_vertexStaticChartIso_apex C₀ Δ hp'
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  refine ⟨C₀.coneAngle, inferInstance, φ.trans e, ⟨hxφ, hOe hφO⟩, ?_, fun C hC => ?_⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hapex _ hφO]
  · exact E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (he _ rfl)

/-! ## 6. Every point of a particle structure -/

/-- **A static chart with small discs about the image** (κ = −1, every point): as
`exists_separableStaticChartIso`, and every ball of radius `R ∈ (0, R₀]` about `(e x).2` is a
disc (the apex at a line point, any point of `AdSHemi 2` at a regular point). -/
theorem exists_staticChartIso_disc (hA : A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (_ : TopologicalSpace.SeparableSpace X) (e : OpenPartialHomeomorph M (ℝ × X)),
      x ∈ e.source ∧ (∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ)) ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, e, hxe, hap, he⟩ := exists_staticChartIso_apex_of_mem_sing hA hx
    exact ⟨SphHemiCone α, inferInstance, inferInstance, SphHemiCone.locallyCompactSpace,
      inferInstance, e, hxe, ⟨1, one_pos, fun R hR _ => by
        rw [hap]; exact ⟨SphHemiCone.ballApexHomeoComplex hR⟩⟩, he⟩
  · obtain ⟨ψ, hxψ, -, hψ⟩ := exists_isIso_adsCover hx
    exact ⟨AdSHemi 2, inferInstance, inferInstance, inferInstance, AdSHemi.separableSpace 2,
      ψ.trans adsStaticHomeo.toOpenPartialHomeomorph, by simp [hxψ],
      AdSHemi.exists_ball_homeomorph_complex _, fun C hC =>
        ChartIso.trans_isCausalIso (hψ.chartIso hC rfl) isCausalIso_adsStaticHomeo⟩

/-- **Local cylinders at every point of a particle structure** (κ = −1; N48 § 2, local half): a
static chart `e` at `x` and `δ₀ > 0` such that, for every Causality of record `C` and every
`δ ∈ (0, δ₀]`, the preimage `U_δ` of the static cylinder of radius `δ` about `e x` is open,
`x ∈ U_δ ⊆ V = e.source`, `U_δ ≃ₜ ℝ³`, its caps `frontier U_δ ∩ C.Iplus V {x}` and
`frontier U_δ ∩ C.Iminus V {x}` are discs, the preimages of `{s₀ ± δ} × B(e x, δ)`; and local
cylinders relative to `V` form a fundamental family of neighbourhoods of `x`. -/
theorem exists_localCylinders (hA : A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧ ∃ δ₀ > 0,
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        (∀ δ, 0 < δ → δ ≤ δ₀ →
          IsLocalCylinder C (Causal.chartSource e) x (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∧
          frontier (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∩ C.Iplus (Causal.chartSource e) {x} =
            e.source ∩ e ⁻¹' ({(e x).1 + δ} ×ˢ ball (e x).2 δ) ∧
          frontier (e.source ∩ e ⁻¹' staticCyl (e x) δ) ∩ C.Iminus (Causal.chartSource e) {x} =
            e.source ∩ e ⁻¹' ({(e x).1 - δ} ×ˢ ball (e x).2 δ)) ∧
        (𝓝 x).HasBasis (IsLocalCylinder C (Causal.chartSource e) x) id := by
  obtain ⟨X, i₁, i₂, -, -, e, hx, hball, he⟩ := exists_staticChartIso_disc hA x
  obtain ⟨δ₀, hδ₀, hr⟩ := exists_chart_radius hx hball
  refine ⟨X, i₁, i₂, e, hx, δ₀, hδ₀, fun C hC => ⟨fun δ hδ hδ' =>
    isLocalCylinder_chart (he C hC) hx hδ (hr δ hδ hδ').1 (hr δ hδ hδ').2,
    nhds_hasBasis_isLocalCylinder_of_forall hx hδ₀ fun δ hδ hδ' =>
      (isLocalCylinder_chart (he C hC) hx hδ (hr δ hδ hδ').1 (hr δ hδ hδ').2).1⟩⟩

/-- **Local cylinders form a fundamental family** at every point of a particle structure: one
open `V ∋ x` serves every Causality of record. -/
theorem nhds_hasBasis_isLocalCylinder (hA : A.IsParticleStructure) (x : M) :
    ∃ V : TopologicalSpace.Opens M, x ∈ V ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        (𝓝 x).HasBasis (IsLocalCylinder C V x) id := by
  obtain ⟨X, _, _, e, hx, δ₀, -, h⟩ := exists_localCylinders hA x
  exact ⟨Causal.chartSource e, hx, fun C hC => (h C hC).2⟩

end SingularChartStructure

/-! ## 7. Instances -/

/-- **Instance of the definition**: in `ℝ × AdSHemi 2`, the static cylinder of radius `1` about
`(0, pole)` is a local cylinder of `staticCausality` relative to `⊤`. -/
theorem AdSHemi.isLocalCylinder_staticCyl_pole :
    IsLocalCylinder (Causal.staticCausality (AdSHemi 2)) ⊤ ((0 : ℝ), AdSHemi.of 0)
      (staticCyl ((0 : ℝ), AdSHemi.of 0) 1) :=
  isLocalCylinder_staticCyl one_pos (fun _ _ => Set.mem_univ _)
    ⟨AdSHemi.ballPoleHomeoComplex one_pos⟩

/-- **Instance of the disc hypothesis off the pole**: at the point of gnomonic coordinate
`(1, 0)` of `AdSHemi 2`. -/
theorem AdSHemi.exists_ball_homeomorph_complex_instance :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ →
      Nonempty (ball (AdSHemi.of (EuclideanSpace.single 0 1) : AdSHemi 2) R ≃ₜ ℂ) :=
  AdSHemi.exists_ball_homeomorph_complex _

/-- **Instance of the main theorem**: the vertex of the elliptic model of cone angle `π`, a
singular point of a particle structure, has a fundamental family of local cylinders for the
Causality of record. -/
theorem exists_localCylinder_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (C' : Causal.Causality (Susp (BiSusp L))) (y : Susp (BiSusp L)),
      C.coneAngle = Real.pi ∧
      C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
      y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      ∃ V : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ V ∧
        (𝓝 y).HasBasis (IsLocalCylinder C' V y) id := by
  obtain ⟨L, iL, C, Δ, hπ, hA, C', y, hC', hy, -, -⟩ := exists_vertexStaticChart_instance
  obtain ⟨V, hV, h⟩ := SingularChartStructure.nhds_hasBasis_isLocalCylinder hA y
  exact ⟨L, iL, C, Δ, C', y, hπ, hC', hy, V, hV, h C' hC'⟩

end GX
