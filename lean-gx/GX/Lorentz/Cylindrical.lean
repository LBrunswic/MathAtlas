import GX.Lorentz.StaticCylinder
import GX.Lorentz.HypConeBall

/-!
# BBS § 7, cylindrical neighbourhoods: the definition of record, the static cylinders of `M(S)` over a disc are cylindrical, a fundamental family at every point of a cone line, and the slab `M'` in its form of record (DEC-291)

Target `T-bbs-s7-cylindrical` (`roadmap/roadmap.toml`, paper `bbs`; route `papers/bbs/NOTES-3+1.md`
N47 §§ 2–4, 6; DEC-213, DEC-284, DEC-288, DEC-289, DEC-290, DEC-291).

**`bbsdef:singular_spacetime_homeomorphic_neighborhood`** — `colI_v1.tex:3019`, the definition of
record `GX.SingularChartStructure.IsCylindrical` (a definitional choice, DEC-213), with its instance
`GX.HypPlaneCone.isCylindrical_self`.

`bbsrem:itemize_spacelike_slice_through` — `colI_v1.tex:3031` (marked in `GX.Lorentz.SmoothSlices`, DEC-389; here the first bullet is
proved at every point of a cone line, and at a regular point under the disc hypothesis that
T-bbs-s7-regular-ball discharges; the second bullet is proved in its form of record, DEC-291, at
every point).

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A
> neighborhood $U$ of $p$ is said to be {\bf cylindrical} if $U$ is topologically a ball;
> $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; there are two disjoint closed
> spacelike slices $S_-, S_+$ homeomorphic to $S$ such that $S_-\subset I^-(S_+)$ and
> $I^\pm(p)\cap S_\pm= \partial_\pm C$. (`colI_v1.tex` l.3020–3027)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family
> of neighborhoods. […] There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$.
> (`colI_v1.tex` l.3035–3038)

## Main declarations

* **The definition of record** `GX.SingularChartStructure.IsCylindrical A C T p U` (any κ, any
  singular κ-structure `A` on `M`, any Causality `C`, a base type `T`): `U` open, `p ∈ U`,
  `U ≃ₜ ℝ³` (`EuclideanSpace ℝ (Fin 3)`, the reading of `GX.suspHomeoR3`); `∂±C := frontier U ∩
  C.Iplus/Iminus ⊤ {p}` each `≃ₜ ℂ`; disjoint space-like surfaces of record (closed)
  `S₋, S₊ ≃ₜ T` with `S₋ ⊆ C.Iminus ⊤ S₊` and `I^±(p) ∩ S± = ∂±C`. Relation to the printed one:
  `GX.SingularChartStructure.IsCylindrical.caps_spacelike_disc` (each cap is a disc contained in a
  closed space-like surface of record: the printed « spacelike disk ») and `.mem_nhds`.
* **Weak deformation retracts** (Hatcher, Ch. 0): `GX.IsWeakDeformationRetract`;
  strong ⇒ weak (`GX.IsStrongDeformationRetract.isWeakDeformationRetract`); the open slab
  `(a, b) × X` is one (`GX.isWeakDeformationRetract_openSlab`).
* **Topology**: `GX.realProdComplexHomeoR3 : ℝ × ℂ ≃ₜ ℝ³`; `GX.staticCylHomeoR3`: a static
  cylinder over a disc `ball x δ ≃ₜ ℂ` is `≃ₜ ℝ³`; `GX.levelSetHomeo : {c} × B ≃ₜ B`.
* **In `M(S)`** (`GX.HypConeStructure`, every Causality of record `C`):
  `isCylindrical_staticCyl` (a static cylinder over a disc is cylindrical, `S±` the levels
  `{s₀ ± δ} × S`); `nhds_hasBasis_isCylindrical` (small discs about `p.2` ⇒ fundamental family);
  `nhds_hasBasis_isCylindrical_of_mem_sing` (every point of a cone line, discs by
  `GX.UnorientedHypConeStructure.exists_ball_homeomorph_complex`); `corrected_slab` (DEC-291 at
  every point and every `δ > 0`); the remark assembled: `itemize_spacelike_slice_through_of_ball`,
  `…_of_mem_sing` (cone lines), `…_of_forall_ball` (every point, given discs about every point of
  `S`: the one-line assembly once T-bbs-s7-regular-ball graduates).
* **Instances**: `GX.HypPlaneCone.ball_apex_disc` (the disc hypothesis at the apex, `R₀ = 1`),
  `GX.HypPlaneCone.isCylindrical_self` (`M(HypPlaneCone θ)` at `(0, apex)`: `staticCyl _ 1` is
  cylindrical and the family is fundamental), `GX.HypPlaneCone.isWeakDeformationRetract_openSlab_self`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular spacetime homeomorphic to `S × ℝ` | ⚠ weakened in the definition: any singular κ-structure, any Causality, a base type `T` (no homeomorphism `M ≃ₜ T × ℝ` required); in the theorems `M = M(S) = ℝ × S`, `C` any Causality of record |
| « neighborhood `U` » | read: `U` open, `p ∈ U` (`∂U` is `frontier U`) |
| « topologically a ball » | read `U ≃ₜ ℝ³` |
| « `∂±C` a spacelike disk » | read: `∂±C ≃ₜ ℂ`, contained in a space-like surface of record (`caps_spacelike_disc`) |
| « closed spacelike slices » | read: space-like surfaces of record (`IsSpacelikeSurface`, closed by definition); in `M(S)` the levels, Cauchy surfaces of record too when `S` is complete (`GX.HypConeStructure.cylinder_slices_of_record`) |
| « a spacelike slice through `p` exists » | ✓ in `M(S)` the level `{s = p.1}` (`fuchsK_isSpacelikeSurface_level`) |
| « fundamental family » | ✓ `(𝓝 p).HasBasis (IsCylindrical …) id` |
| « open retract `M'` with boundary `S₋ ∪ S₊` » | refuted (`GX.not_isRetract_open_frontier_levels`, strict); form of record DEC-291: open slab, `≃ₜ S × ℝ`, frontier `S₋ ∪ S₊ ⊇ ∂±C`, closure a strong deformation retract, the slab a weak deformation retract |
| `S` complete | ⚠ weakened: not used (`[MetricSpace S] [Causal.GeodesicSpace S]`, `A.IsConeMetric`) |

## SCOPE (disclosed)

* The remark is proved in `M(S)` only, with its static cylinders and level slices; a general
  singular spacetime is not treated. The Cauchy-slice reading (complete `S`) is the composition of
  `cylinder_slices_of_record` with `nhds_hasBasis_isCylindrical`, not built here.
* The first bullet at a regular point `p` (`p.2 ∉ A.sing`) rests on the hypothesis « `ball p.2 R
  ≃ₜ ℂ` for every small `R > 0` », which is T-bbs-s7-regular-ball (not imported, by the factorisation
  of this wave); with it, `itemize_spacelike_slice_through_of_forall_ball` is the every-point form.
* The cylinders of record are the static cylinders `staticCyl p δ` of
  `GX.Lorentz.StaticCylinder`; nothing is claimed of other cylindrical neighbourhoods.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric

namespace GX

/-! ## 1. The definition of record -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **Cylindrical neighbourhood** (definition of record). -/
def IsCylindrical (A : SingularKStructure κ M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (p : M) (U : Set M) : Prop :=
  IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
    Nonempty (↥(frontier U ∩ C.Iplus ⊤ {p}) ≃ₜ ℂ) ∧
    Nonempty (↥(frontier U ∩ C.Iminus ⊤ {p}) ≃ₜ ℂ) ∧
    ∃ Sm Sp : Set M, A.IsSpacelikeSurface Sm ∧ A.IsSpacelikeSurface Sp ∧ Disjoint Sm Sp ∧
      Nonempty (Sm ≃ₜ T) ∧ Nonempty (Sp ≃ₜ T) ∧ Sm ⊆ C.Iminus ⊤ Sp ∧
      C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p} ∧
      C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}

variable {A : SingularKStructure κ M} {C : Causal.Causality M} {T : Type*} [TopologicalSpace T]
  {p : M} {U : Set M}

/-- A cylindrical neighbourhood is a neighbourhood. -/
theorem IsCylindrical.mem_nhds (h : A.IsCylindrical C T p U) : U ∈ 𝓝 p :=
  h.1.mem_nhds h.2.1

/-- **The caps are space-like discs**: `∂±C ≃ₜ ℂ`, each contained in a closed space-like surface
of record (the printed « spacelike disk »). -/
theorem IsCylindrical.caps_spacelike_disc (h : A.IsCylindrical C T p U) :
    (Nonempty (↥(frontier U ∩ C.Iplus ⊤ {p}) ≃ₜ ℂ) ∧
        ∃ Sp, A.IsSpacelikeSurface Sp ∧ frontier U ∩ C.Iplus ⊤ {p} ⊆ Sp) ∧
      (Nonempty (↥(frontier U ∩ C.Iminus ⊤ {p}) ≃ₜ ℂ) ∧
        ∃ Sm, A.IsSpacelikeSurface Sm ∧ frontier U ∩ C.Iminus ⊤ {p} ⊆ Sm) := by
  obtain ⟨-, -, -, hp, hm, Sm, Sp, hSm, hSp, -, -, -, -, hIp, hIm⟩ := h
  exact ⟨⟨hp, Sp, hSp, hIp ▸ inter_subset_right⟩, ⟨hm, Sm, hSm, hIm ▸ inter_subset_right⟩⟩

end SingularChartStructure

/-! ## 2. Weak deformation retracts -/

section Retract

variable {M : Type*} [TopologicalSpace M]

/-- **A deformation retract in the weak sense** (Hatcher, Ch. 0). -/
def IsWeakDeformationRetract (A : Set M) : Prop :=
  ∃ H : unitInterval × M → M, Continuous H ∧ (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) ∈ A) ∧
    ∀ t, ∀ a ∈ A, H (t, a) ∈ A

theorem IsStrongDeformationRetract.isWeakDeformationRetract {A : Set M}
    (h : IsStrongDeformationRetract A) : IsWeakDeformationRetract A := by
  obtain ⟨H, hH, h0, h1, hA⟩ := h
  exact ⟨H, hH, h0, h1, fun t a ha => (hA t a ha).symm ▸ ha⟩

/-- **The open slab is a weak deformation retract of `ℝ × X`.** -/
theorem isWeakDeformationRetract_openSlab {X : Type*} [TopologicalSpace X] {a b : ℝ}
    (hab : a < b) : IsWeakDeformationRetract (openSlab X a b) := by
  refine ⟨fun tq => (tq.2.1 + (tq.1 : ℝ) * ((a + b) / 2 - tq.2.1), tq.2.2), by fun_prop,
    fun q => by simp, fun q => ⟨?_, mem_univ _⟩, ?_⟩
  · simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
    constructor <;> linarith
  · rintro ⟨t, ht0, ht1⟩ ⟨s, y⟩ ⟨⟨h1, h2⟩, -⟩
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · change a < s + t * ((a + b) / 2 - s)
      nlinarith
    · change s + t * ((a + b) / 2 - s) < b
      nlinarith

end Retract

/-! ## 3. The topology of a static cylinder -/

/-- `ℝ × ℂ ≃ₜ ℝ³`. -/
def realProdComplexHomeoR3 : ℝ × ℂ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  have hr : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  (ContinuousLinearEquiv.ofFinrankEq hr).toHomeomorph

section Cylinder

variable {X : Type*} [MetricSpace X]

/-- **A static cylinder over a disc is a 3-ball**. -/
def staticCylHomeoR3 (p : ℝ × X) {δ : ℝ} (hδ : 0 < δ) (e : ball p.2 δ ≃ₜ ℂ) :
    staticCyl p δ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
  ((Homeomorph.Set.prod (Ioo (p.1 - δ) (p.1 + δ)) (ball p.2 δ)).trans
    ((iooHomeomorphReal (by linarith : p.1 - δ < p.1 + δ)).prodCongr e)).trans
    realProdComplexHomeoR3

/-- A horizontal piece `{c} × B` of `ℝ × X` is homeomorphic to `B`. -/
def levelSetHomeo (c : ℝ) (B : Set X) : ↥(({c} : Set ℝ) ×ˢ B) ≃ₜ B :=
  (Homeomorph.Set.prod {c} B).trans (Homeomorph.uniqueProd _ _)

end Cylinder

/-! ## 4. In `M(S)` -/

namespace HypConeStructure

variable {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] (A : HypConeStructure S)

/-- **A static cylinder over a disc is cylindrical** in `M(S)`. -/
theorem isCylindrical_staticCyl (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S) {δ : ℝ} (hδ : 0 < δ)
    (hB : Nonempty (ball p.2 δ ≃ₜ ℂ)) :
    A.fuchsK.IsCylindrical C S p (staticCyl p δ) := by
  obtain ⟨e⟩ := hB
  obtain ⟨hU, hp, -, -, -, hIp, hIp', hIm, hIm', hS⟩ := A.staticCyl_of_record hM hC p hδ
  refine ⟨hU, hp, ⟨staticCylHomeoR3 p hδ e⟩,
    ⟨(Homeomorph.setCongr hIp).trans ((levelSetHomeo _ _).trans e)⟩,
    ⟨(Homeomorph.setCongr hIm).trans ((levelSetHomeo _ _).trans e)⟩,
    {q | q.1 = p.1 - δ}, {q | q.1 = p.1 + δ}, A.fuchsK_isSpacelikeSurface_level hM _,
    A.fuchsK_isSpacelikeSurface_level hM _, ?_, ⟨levelHomeomorph _⟩, ⟨levelHomeomorph _⟩, hS,
    by rw [hIp, hIp'], by rw [hIm, hIm']⟩
  rw [Set.disjoint_left]
  intro q h1 h2
  change q.1 = p.1 - δ at h1
  change q.1 = p.1 + δ at h2
  linarith

/-- **Cylindrical neighbourhoods form a fundamental family** at `p`, given small discs about `p.2`. -/
theorem nhds_hasBasis_isCylindrical (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S)
    (hx : ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball p.2 R ≃ₜ ℂ)) :
    ∃ R₀ > 0, (∀ δ, 0 < δ → δ ≤ R₀ → A.fuchsK.IsCylindrical C S p (staticCyl p δ)) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id := by
  obtain ⟨R₀, hR₀, hB⟩ := hx
  have hcyl : ∀ δ, 0 < δ → δ ≤ R₀ → A.fuchsK.IsCylindrical C S p (staticCyl p δ) :=
    fun δ hδ hδR => A.isCylindrical_staticCyl hM hC p hδ (hB δ hδ hδR)
  refine ⟨R₀, hR₀, hcyl, ⟨fun t => ⟨fun ht => ?_, fun ⟨U, hU, hUt⟩ => mem_of_superset hU.mem_nhds hUt⟩⟩⟩
  obtain ⟨δ, hδ, hδt⟩ := (nhds_hasBasis_staticCyl p).mem_iff.1 ht
  refine ⟨staticCyl p (min δ R₀), hcyl _ (lt_min hδ hR₀) (min_le_right _ _), ?_⟩
  refine subset_trans ?_ hδt
  rw [staticCyl_eq_ball, staticCyl_eq_ball]
  exact ball_subset_ball (min_le_left _ _)

/-- **At a point of a cone line**, cylindrical neighbourhoods form a fundamental family. -/
theorem nhds_hasBasis_isCylindrical_of_mem_sing (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) {p : ℝ × S}
    (hp : p ∈ A.fuchsK.sing) :
    ∃ R₀ > 0, (∀ δ, 0 < δ → δ ≤ R₀ → A.fuchsK.IsCylindrical C S p (staticCyl p δ)) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id := by
  have hp' : p ∈ (univ : Set ℝ) ×ˢ A.sing := hp
  exact A.nhds_hasBasis_isCylindrical hM hC p
    (A.toUnorientedHypConeStructure.exists_ball_homeomorph_complex hM hp'.2)

/-- **The second bullet in its form of record** (DEC-291). -/
theorem corrected_slab (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S) {δ : ℝ} (hδ : 0 < δ) :
    A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
      IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
      frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
        {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
      frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      closure (openSlab S (p.1 - δ) (p.1 + δ)) = Icc (p.1 - δ) (p.1 + δ) ×ˢ (univ : Set S) ∧
      IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
      IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  have hlt : p.1 - δ < p.1 + δ := by linarith
  obtain ⟨-, -, -, -, -, hIp, -, hIm, -⟩ := A.staticCyl_of_record hM hC p hδ
  refine ⟨A.fuchsK_isSpacelikeSurface_level hM _, A.fuchsK_isSpacelikeSurface_level hM _,
    isOpen_openSlab _ _, ⟨openSlabHomeomorph hlt⟩, frontier_openSlab hlt, ?_, ?_,
    closure_openSlab hlt, ?_, isWeakDeformationRetract_openSlab hlt⟩
  · rw [hIp, frontier_openSlab hlt]
    rintro q ⟨hq, -⟩
    exact Or.inr hq
  · rw [hIm, frontier_openSlab hlt]
    rintro q ⟨hq, -⟩
    exact Or.inl hq
  · rw [closure_openSlab hlt]
    exact isStrongDeformationRetract_closedSlab hlt.le

/-- **`bbsrem:itemize_spacelike_slice_through` in its ruled form at `p`**, given small discs. -/
theorem itemize_spacelike_slice_through_of_ball (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) (p : ℝ × S)
    (hx : ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball p.2 R ≃ₜ ℂ)) :
    (A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1} ∧ p ∈ {q : ℝ × S | q.1 = p.1}) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id ∧
      ∃ R₀ > 0, ∀ δ, 0 < δ → δ ≤ R₀ →
        A.fuchsK.IsCylindrical C S p (staticCyl p δ) ∧
        C.Iplus ⊤ {p} ∩ {q | q.1 = p.1 + δ} = frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ∧
        C.Iminus ⊤ {p} ∩ {q | q.1 = p.1 - δ} = frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
        IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
        frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
          {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
        frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
        IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  obtain ⟨R₀, hR₀, hcyl, hbasis⟩ := A.nhds_hasBasis_isCylindrical hM hC p hx
  refine ⟨⟨A.fuchsK_isSpacelikeSurface_level hM _, rfl⟩, hbasis, R₀, hR₀, fun δ hδ hδR => ?_⟩
  obtain ⟨-, -, -, -, -, hIp, hIp', hIm, hIm', -⟩ := A.staticCyl_of_record hM hC p hδ
  obtain ⟨hSm, hSp, hO, hH, hF, hFp, hFm, -, hSDR, hWDR⟩ := A.corrected_slab hM hC p hδ
  exact ⟨hcyl δ hδ hδR, by rw [hIp, hIp'], by rw [hIm, hIm'], hSm, hSp, hO, hH, hF, hFp, hFm,
    hSDR, hWDR⟩

/-- **At a point of a cone line**: `bbsrem:itemize_spacelike_slice_through` in its ruled form. -/
theorem itemize_spacelike_slice_through_of_mem_sing (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality) {p : ℝ × S}
    (hp : p ∈ A.fuchsK.sing) :
    (A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1} ∧ p ∈ {q : ℝ × S | q.1 = p.1}) ∧
      (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id ∧
      ∃ R₀ > 0, ∀ δ, 0 < δ → δ ≤ R₀ →
        A.fuchsK.IsCylindrical C S p (staticCyl p δ) ∧
        C.Iplus ⊤ {p} ∩ {q | q.1 = p.1 + δ} = frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ∧
        C.Iminus ⊤ {p} ∩ {q | q.1 = p.1 - δ} = frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
        A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
        IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
        frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
          {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
        frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
        IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
        IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  have hp' : p ∈ (univ : Set ℝ) ×ˢ A.sing := hp
  exact A.itemize_spacelike_slice_through_of_ball hM hC p
    (A.toUnorientedHypConeStructure.exists_ball_homeomorph_complex hM hp'.2)

/-- **At every point of `M(S)`**, given small discs about every point of `S` (at the cone points
they are `GX.UnorientedHypConeStructure.exists_ball_homeomorph_complex`; at the regular points they
are the input of target T-bbs-s7-regular-ball): every point lies on a space-like slice of record,
cylindrical neighbourhoods form a fundamental family at every point, and every static cylinder
`staticCyl p δ` comes with its slab of record (DEC-291). -/
theorem itemize_spacelike_slice_through_of_forall_ball (hM : A.IsConeMetric)
    {C : Causal.Causality (ℝ × S)} (hC : C.toPrecausality = A.fuchsK.precausality)
    (hball : ∀ x : S, ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ)) :
    (∀ p : ℝ × S, (A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1} ∧
      p ∈ {q : ℝ × S | q.1 = p.1}) ∧ (𝓝 p).HasBasis (A.fuchsK.IsCylindrical C S p) id) ∧
    ∀ p : ℝ × S, ∀ δ, 0 < δ →
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 - δ} ∧
      A.fuchsK.IsSpacelikeSurface {q : ℝ × S | q.1 = p.1 + δ} ∧
      IsOpen (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      Nonempty (openSlab S (p.1 - δ) (p.1 + δ) ≃ₜ S × ℝ) ∧
      frontier (openSlab S (p.1 - δ) (p.1 + δ)) =
        {q : ℝ × S | q.1 = p.1 - δ} ∪ {q | q.1 = p.1 + δ} ∧
      frontier (staticCyl p δ) ∩ C.Iplus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      frontier (staticCyl p δ) ∩ C.Iminus ⊤ {p} ⊆ frontier (openSlab S (p.1 - δ) (p.1 + δ)) ∧
      closure (openSlab S (p.1 - δ) (p.1 + δ)) = Icc (p.1 - δ) (p.1 + δ) ×ˢ (univ : Set S) ∧
      IsStrongDeformationRetract (closure (openSlab S (p.1 - δ) (p.1 + δ))) ∧
      IsWeakDeformationRetract (openSlab S (p.1 - δ) (p.1 + δ)) := by
  refine ⟨fun p => ⟨⟨A.fuchsK_isSpacelikeSurface_level hM _, rfl⟩, ?_⟩,
    fun p _ hδ => A.corrected_slab hM hC p hδ⟩
  obtain ⟨-, -, -, hb⟩ := A.nhds_hasBasis_isCylindrical hM hC p (hball p.2)
  exact hb

end HypConeStructure

/-! ## 5. Instances -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance of the disc hypothesis**: at the apex of `HypPlaneCone θ`, every ball of radius
`R ∈ (0, 1]` is a disc. -/
theorem ball_apex_disc :
    ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (apex : HypPlaneCone θ) R ≃ₜ ℂ) :=
  ⟨1, one_pos, fun _ hR _ => ⟨ballApexHomeoComplex hR⟩⟩

/-- **Instance of the definition**: in `M(HypPlaneCone θ)` at `(0, apex)`, the static cylinder of
radius `1` is cylindrical, and cylindrical neighbourhoods form a fundamental family there. -/
theorem isCylindrical_self :
    let A := selfConeStructure θ
    let C := A.fuchsK.adsParticleCausality A.fuchsK_isParticleStructure
    A.fuchsK.IsCylindrical C (HypPlaneCone θ) ((0 : ℝ), apex) (staticCyl ((0 : ℝ), apex) 1) ∧
      (𝓝 ((0 : ℝ), (apex : HypPlaneCone θ))).HasBasis
        (A.fuchsK.IsCylindrical C (HypPlaneCone θ) ((0 : ℝ), apex)) id := by
  intro A C
  have hC : C.toPrecausality = A.fuchsK.precausality :=
    A.fuchsK.adsParticleCausality_toPrecausality _
  have hM := isConeMetric_self θ
  obtain ⟨-, -, -, hb⟩ := A.nhds_hasBasis_isCylindrical hM hC ((0 : ℝ), apex) (ball_apex_disc θ)
  exact ⟨A.isCylindrical_staticCyl hM hC ((0 : ℝ), apex) one_pos ⟨ballApexHomeoComplex one_pos⟩,
    hb⟩

omit [Fact (0 < θ)] in
/-- **Instance of the corrected slab**: `(−1, 1) × HypPlaneCone θ` is a weak deformation retract
of `ℝ × HypPlaneCone θ` (and not a retract, `GX.HypPlaneCone.not_isRetract_open_slab_self`). -/
theorem isWeakDeformationRetract_openSlab_self :
    IsWeakDeformationRetract (openSlab (HypPlaneCone θ) (-1) 1) :=
  isWeakDeformationRetract_openSlab (by norm_num)

end HypPlaneCone

end GX
