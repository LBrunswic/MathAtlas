import Causal.Model.EAlphaCauchy
import Causal.Remarks.SingularRowsSecondCountable
import Causal.OrbitChart
import Causal.Remarks.SingularCauchySurfaces.Homeo
import Causal.Remarks.SingularCauchySurfaces.TauLevel

/-!
# The Cauchy surfaces of a causal singular flat spacetime are topological surfaces

Programme target T-loc-singular-cauchy-surfaces (`programme/roadmap.toml`; layer 3, model `E_{≥0}`).
**No label is marked.** Source: the paragraph after the proof of `theo:geroch`,
`papers/ett/legacy/labeled/ETT.tex:1310–1312`; it serves `theo:geroch_sing` (`ETT.tex:1771`).

> This ``Geroch theorem'' does not fully imply the usual Geroch theorem for Lorentzian manifolds.
> Two elements are missing: on the one hand the fact that the topology of a globally hyperbolic
> spacetime $M$ splits, $M\simeq \Sigma\times \RR$; on the other hand that every Cauchy surface is a
> $\CC^0$-surface.

The sentence is about Lorentzian manifolds; the text adds that its second point « only makes sense if `M`
is a manifold of class at least `𝒞⁰` » (`ETT.tex:1316`). A singular flat spacetime is not a Lorentzian
manifold at its singular points, but it is a topological 3-manifold, so the second point makes sense for
it. This file proves it for the **singular flat spacetimes**: every Cauchy surface of a causal, Hausdorff, second countable `E_{≥0}`-manifold is a
closed, locally flat topological surface, at the singular points too.

## The argument

`M` has a complete causal flow (`Causal.Remarks.SingularFlow`), for which the hitting time of a Cauchy
surface is continuous (`lem:Sigma_separe`). At each point there is a chart in `ℝ × ℝ²` whose first
coordinate increases strictly along `≤`: the time of `E^{1,2}` at a regular point, the time `t` of
`E_κ` or the coordinate `τ` of `E₀` at a singular one (`exists_isTimeChart`). The orbits cross each level
of it once, so near `p` the Cauchy surface is carried by the flow onto an open set of the level, a
plane (`Causal.OrbitChart`). No straightening of the field is used.

## What is proved (no `sorry` in this file)

* `exists_isTimeChart`: the time charts.
* **`isClosed_and_exists_chart_isCauchySurface`**: `S` is closed, and near every point of `M` there is a
  homeomorphism `E` from an open set of `M` to an open set of `ℝ × ℝ²` with `S = {E₁ = 0}` in its
  domain.
* **`exists_flow_adapted_charts`**: one causal flow `φ` and such charts at every point, with
  `E (φ t x) = E x + (t, 0)`, whose domains contain no singular point or only those of the line
  `{E₂ = 0}`. So near a singular point `(M, S, Sing(M))` is, up to a
  homeomorphism onto an open set, `(ℝ × ℝ², {0} × ℝ², ℝ × {0})`.
* **`nonempty_chartedSpace_isCauchySurface`**: `S` is a topological manifold modelled on `ℝ²`; it is
  Hausdorff and second countable as a subspace of `M`.
* Instances with a singular line: **`instance_e0`**, the plane `{τ = a}` of `E₀`, with the BTZ point
  `(a, 0)` on it; **`instance_epi`**, the cone `{t = a}` of `E_π`, with its apex. Every Cauchy surface of
  `E₀`, or of `E_π`, is homeomorphic to a plane (`e0_homeomorph`, `epi_homeomorph`).

## Hypothesis checklist

| paper | here |
|---|---|
| `M` a Lorentzian manifold | ⚠ another class: an `E_{≥0}`-manifold as ruled (DEC-25, DEC-150, DEC-151, DEC-152, DEC-167): `[SingularGXStructure (Flat.isom 2) (Minkowski 2) M]`, `C` with `IsoChartsCoverDEC25`; dimension 3, connected not used |
| Hausdorff, second countable | ✓ carried |
| globally hyperbolic | ⚠ weakened: causal |
| « Cauchy surface » | ✓ carried: ETT's, a subset (`def:cauchy_surface`, DEC-14) |
| « a `𝒞⁰`-surface » | ✓ read: closed, and near each point the zero set of the first coordinate of a chart of the topological manifold `M` in `ℝ × ℝ²` |

## SCOPE (disclosed)

* **Not the printed sentence**, which is on Lorentzian manifolds: that is
  `Lorentz.TimeOrientation.exists_chart_isCauchySurface` (lean-lorentz), for a continuous metric.
* The charts `E` are homeomorphisms; nothing is said of the smooth structures of
  `Causal.Remarks.SingularSmooth`. No Lipschitz regularity of `S` is stated.
* No Geroch engine: `theo:geroch` is not used, and no `M`-level theorem asks for global hyperbolicity or
  a measure. That the levels of the two instances are Cauchy surfaces goes through its easy step, a
  level of a Cauchy time function is a Cauchy surface.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

namespace SingularCauchySurfaces

open SingularSmooth

/-- The plane `ℝ²`. -/
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-! ### Time charts -/

/-- The first coordinate of each model of `E_{≥0}` (`τ` on `E₀`, `t` on `E_κ`) increases strictly along
`≤`. -/
theorem modelCoord_fst_lt : ∀ (o : Option {κ : ℝ // 0 < κ}) {x y : MassAModel o},
    (massAModelCausality o).le ⊤ x y → x ≠ y → (modelCoord o x).1 < (modelCoord o y).1
  | none, _, _, h, hne => fst_lt_of_le (E0.le_top_iff.1 h) hne
  | some κ, x, y, h, hne => by
    haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    have h' : (massive κ.1).le ⊤ x y := h
    have h2 : (show Massive κ.1 from x).1 < (show Massive κ.1 from y).1 :=
      staticCausality.fst_lt_of_le h' hne
    exact h2

section Manifold

variable {M : Type u} [TopologicalSpace M]

/-- A chart which is an isomorphism onto a causality with a coordinate system `k` whose first coordinate
increases strictly along `≤` gives a time chart. -/
theorem isTimeChart_trans {C : Causality M} {X F : Type*} [TopologicalSpace X] [TopologicalSpace F]
    {D : Causality X} {f : OpenPartialHomeomorph M X} (hf : ChartIso C D f) (k : X ≃ₜ ℝ × F)
    (hk : ∀ x y, D.le ⊤ x y → x ≠ y → (k x).1 < (k y).1) :
    C.IsTimeChart (f.transHomeomorph k) := by
  intro x y hxy hne
  have hx : x ∈ f.source := C.le_mem_left hxy
  have hy : y ∈ f.source := C.le_mem_right hxy
  have hxy' : C.le (chartSource f) x y := hxy
  exact hk _ _ (D.le_mono le_top ((hf (chartSource f) le_rfl x hx y hy).1.1 hxy'))
    fun h => hne (f.injOn hx hy h)

variable [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] {C : Causality M}

/-- **Time charts of an `E_{≥0}`-manifold**: around every point, a chart in `ℝ × ℝ²` whose first
coordinate increases strictly along the causal relation of its domain. -/
theorem exists_isTimeChart
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (p : M) :
    ∃ e : OpenPartialHomeomorph M (ℝ × E²), p ∈ e.source ∧ C.IsTimeChart e := by
  rcases hC p with ⟨f, -, hp, hf⟩ | ⟨o, f, -, hp, hf⟩
  · exact ⟨f.transHomeomorph (Homeomorph.refl (ℝ × E²)), hp, isTimeChart_trans hf _
      fun x y h hne => staticCausality.fst_lt_of_le h hne⟩
  · exact ⟨f.transHomeomorph ((modelCoord o).trans planeCoord.symm.toHomeomorph), hp,
      isTimeChart_trans hf _ fun x y h hne => modelCoord_fst_lt o h hne⟩

/-! ### Cauchy surfaces are surfaces -/

variable [T2Space M] [SecondCountableTopology M] {S : Set M}

/-- A chart of `S` in the plane around each of its points, whose domain contains no singular point, or
one, sent to `0`. -/
theorem exists_chart_section
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) (hc : C.IsCausal)
    (hS : C.IsCauchySurface S) (x₀ : S) : ∃ κ : OpenPartialHomeomorph S E², x₀ ∈ κ.source ∧
      ((∀ x ∈ κ.source, (x : M) ∉ Sing (Flat.isom 2) (Minkowski 2) M) ∨
        ∀ x ∈ κ.source, (x : M) ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ κ x = 0) := by
  obtain ⟨φ, hφ⟩ := exists_isCausalFlow hC
  have h := hS.isFlowSection hc hφ.inextensible hφ.nonstationary
  obtain ⟨e, hxe, he⟩ := exists_isTimeChart hC (x₀ : M)
  obtain ⟨κ, hκ⟩ := h.exists_chart_section (continuous_hitTime hC hc hφ hS h)
    (he.increasesAlong hc hφ.inextensible hφ.nonstationary) x₀ hxe
  by_cases hx₀ : (x₀ : M) ∈ Sing (Flat.isom 2) (Minkowski 2) M
  · obtain ⟨α, -, hα⟩ := (SFALocal.mem_sing_iff (SFALocal.massACovered_of_isoChartsCover hC) _).1 hx₀
    obtain ⟨W, hW, hxW, hsub⟩ := SingularRowsSecondCountable.exists_isOpen_inter_sing_subset hC hα
    have hW' : IsOpen (Subtype.val ⁻¹' W : Set S) := hW.preimage continuous_subtype_val
    have huniq : ∀ x : S, (x : M) ∈ W → (x : M) ∈ Sing (Flat.isom 2) (Minkowski 2) M → x = x₀ :=
      fun x hx hxs => Subtype.ext
        ((SingularRowsSecondCountable.existsUnique_mem_component_inter hC hS hα).unique
          ⟨hsub ⟨hx, hxs⟩, x.2⟩ ⟨mem_connectedComponentIn hα, x₀.2⟩)
    refine ⟨(κ.restrOpen _ hW').transHomeomorph (Homeomorph.addRight (-κ x₀)), ⟨hκ, hxW⟩,
      Or.inr fun x hx => ?_⟩
    have hx' : x ∈ κ.source ∧ (x : M) ∈ W := hx
    have hval : ((κ.restrOpen _ hW').transHomeomorph (Homeomorph.addRight (-κ x₀))) x =
      κ x + -κ x₀ := rfl
    rw [hval, add_neg_eq_zero]
    refine ⟨fun hxs => by rw [huniq x hx'.2 hxs], fun heq => ?_⟩
    rw [κ.injOn hx'.1 hκ heq]
    exact hx₀
  · have hR : IsOpen (Subtype.val ⁻¹' Reg (Flat.isom 2) (Minkowski 2) M : Set S) :=
      (isOpen_reg (Flat.isom 2) (Minkowski 2) M).preimage continuous_subtype_val
    exact ⟨κ.restrOpen _ hR, ⟨hκ, not_not.1 hx₀⟩, Or.inl fun x hx hxs => hxs hx.2⟩

/-- **Charts adapted to the Cauchy surface, to a flow and to the singular lines.** On a causal,
Hausdorff, second countable `E_{≥0}`-manifold there is a causal flow `φ` such that, for every Cauchy
surface `S` and every `p ∈ M`, there is a homeomorphism `E` from an open set containing `p` to an open
set of `ℝ × ℝ²` with: `S = {E₁ = 0}` in its domain; the domain is a union of orbits, and
`E (φ t x) = E x + (t, 0)`; and the domain contains no singular point, or its singular points are those
of the line `{E₂ = 0}`. -/
theorem exists_flow_adapted_charts
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hc : C.IsCausal) : ∃ φ : Flow ℝ M, C.IsCausalFlow φ ∧
      ∀ S : Set M, C.IsCauchySurface S → ∀ p : M, ∃ E : OpenPartialHomeomorph M (ℝ × E²),
        p ∈ E.source ∧ (∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0) ∧
        (∀ x ∈ E.source, ∀ t, φ t x ∈ E.source ∧ E (φ t x) = ((E x).1 + t, (E x).2)) ∧
        ((∀ x ∈ E.source, x ∉ Sing (Flat.isom 2) (Minkowski 2) M) ∨
          ∀ x ∈ E.source, x ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔ (E x).2 = 0) := by
  obtain ⟨-, -, φ, -, -, -, hφ, hφS⟩ := exists_vecteur_isCausalFlow hC AxisChange.refl
  refine ⟨φ, hφ, fun S hS p => ?_⟩
  have h := hS.isFlowSection hc hφ.inextensible hφ.nonstationary
  obtain ⟨κ, hκ, hκS⟩ := exists_chart_section hC hc hS ⟨_, h.apply_hitTime_mem p⟩
  obtain ⟨E, h1, h2, h3, h4, h5⟩ :=
    h.exists_adapted_chart_of_section (continuous_hitTime hC hc hφ hS h) p hκ
  refine ⟨E, h1, h4, h5, ?_⟩
  -- each point is on the orbit of a point of `S`, singular when it is
  have hred : ∀ x ∈ E.source, ∃ y : S, y ∈ κ.source ∧ κ y = (E x).2 ∧
      ((y : M) ∈ Sing (Flat.isom 2) (Minkowski 2) M ↔
        x ∈ Sing (Flat.isom 2) (Minkowski 2) M) := by
    intro x hx
    obtain ⟨h6, h7⟩ := h5 x hx (h.hitTime x)
    refine ⟨⟨_, h.apply_hitTime_mem x⟩, (h2 _).1 h6, ?_, fun hs => ?_, fun hs => hφS x hs _⟩
    · have h8 := h3 ⟨_, h.apply_hitTime_mem x⟩
      rw [h7] at h8
      exact (congrArg Prod.snd h8).symm
    · have := hφS _ hs (-h.hitTime x)
      rwa [flow_neg_apply_apply] at this
  rcases hκS with hκS | hκS
  · left
    intro x hx hxs
    obtain ⟨y, hy, -, hys⟩ := hred x hx
    exact hκS y hy (hys.2 hxs)
  · right
    intro x hx
    obtain ⟨y, hy, hyE, hys⟩ := hred x hx
    rw [← hys, hκS y hy, hyE]

/-- **Every Cauchy surface of a causal, Hausdorff, second countable `E_{≥0}`-manifold is a closed,
locally flat topological surface**, at the singular points too: near every point there is a
homeomorphism `E` from an open set of `M` to an open set of `ℝ × ℝ²` with `S = {E₁ = 0}` in its
domain. -/
theorem isClosed_and_exists_chart_isCauchySurface
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hc : C.IsCausal) (hS : C.IsCauchySurface S) : IsClosed S ∧
      ∀ p : M, ∃ E : OpenPartialHomeomorph M (ℝ × E²), p ∈ E.source ∧
        ∀ x ∈ E.source, x ∈ S ↔ (E x).1 = 0 := by
  refine ⟨(SingularRowsCauchy.sigma_separe_of_isCausal C.absolutelyMinimal hC hc
    hS).2.2.2.2.2.2.2.2, fun p => ?_⟩
  obtain ⟨φ, -, hE⟩ := exists_flow_adapted_charts hC hc
  obtain ⟨E, h1, h2, -⟩ := hE S hS p
  exact ⟨E, h1, h2⟩

/-- **A Cauchy surface is a topological manifold modelled on `ℝ²`** (Hausdorff and second countable as
a subspace of `M`). -/
theorem nonempty_chartedSpace_isCauchySurface
    (hC : IsoChartsCoverDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality)
    (hc : C.IsCausal) (hS : C.IsCauchySurface S) :
    Nonempty (ChartedSpace E² S) ∧ T2Space S ∧ SecondCountableTopology S := by
  refine ⟨?_, inferInstance, inferInstance⟩
  choose κ hκ _ using exists_chart_section hC hc hS
  exact ⟨{
    atlas := range κ
    chartAt := κ
    mem_chart_source := hκ
    chart_mem_atlas := mem_range_self }⟩

end Manifold

/-! ### Instances with a singular line -/

section WitnessE0

attribute [local instance] E0GX.singularGX

/-- The plane `{τ = a}` of `E₀`. -/
def tauLevelHomeomorph (a : ℝ) : {x : E0 | x.1 = a} ≃ₜ ℂ where
  toFun x := x.1.2
  invFun z := ⟨(a, z), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (Continuous.prodMk_right a).subtype_mk _

/-- **Every Cauchy surface of `E₀` is homeomorphic to a plane**, by a homeomorphism onto `{τ = 0}`
followed by `z`, which sends its BTZ point, and no other point, to `0`. -/
theorem e0_homeomorph {S : Set E0} (hS : E0.causality.IsCauchySurface S) :
    ∃ h : S ≃ₜ ℂ, ∀ x : S, h x = 0 ↔ (x : E0) ∈ E0.axis := by
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_e0
  obtain ⟨h, -, hh⟩ := exists_homeomorph_isCauchySurface hC E0.isCausal hS (isCauchySurface_tau 0)
  refine ⟨h.trans (tauLevelHomeomorph 0), fun x => ?_⟩
  have h1 := hh 0 x
  rw [hsing] at h1
  exact h1

/-- **Instance: the plane `{τ = a}` of `E₀`**, through the BTZ point `(a, 0)`. It is a Cauchy surface,
and around that point there is a chart of `E₀` in `ℝ × ℝ²` in whose domain it is `{E₁ = 0}` and the
singular line is `{E₂ = 0}`. -/
theorem instance_e0 (a : ℝ) : E0.causality.IsCauchySurface {x : E0 | x.1 = a} ∧
    ((a, 0) : E0) ∈ SFALocal.sing E0 0 ∧
    ∃ E : OpenPartialHomeomorph E0 (ℝ × E²), ((a, 0) : E0) ∈ E.source ∧
      (∀ x ∈ E.source, x.1 = a ↔ (E x).1 = 0) ∧ ∀ x ∈ E.source, x ∈ E0.axis ↔ (E x).2 = 0 := by
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_e0
  have hp : ((a, 0) : E0) ∈ SFALocal.sing E0 0 := by rw [hsing]; rfl
  obtain ⟨φ, -, hE⟩ := exists_flow_adapted_charts hC E0.isCausal
  obtain ⟨E, h1, h2, -, h3⟩ := hE _ (isCauchySurface_tau a) ((a, 0) : E0)
  refine ⟨isCauchySurface_tau a, hp, E, h1, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact absurd (SFALocal.sing_subset 0 hp) (h3 _ h1)
  · exact fun x hx => (SFALocal.mem_sing_e0_iff x).symm.trans (h3 x hx)

end WitnessE0

section WitnessEPi

attribute [local instance] EAlphaGX.singularGX EAlphaGX.fact_pi_pos

/-- The slice `{t = a}` of `E_π` is the cone of angle `π`. -/
def sliceHomeomorph (a : ℝ) : {x : Massive Real.pi | x.1 = a} ≃ₜ Cone Real.pi where
  toFun x := x.1.2
  invFun z := ⟨(a, z), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.2.symm rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (Continuous.prodMk_right a).subtype_mk _

/-- **Every Cauchy surface of `E_π` is homeomorphic to a plane**, its singular point, and no other
point, being sent to `0`. -/
theorem epi_homeomorph {S : Set (Massive Real.pi)} (hS : (massive Real.pi).IsCauchySurface S) :
    ∃ h : S ≃ₜ ℂ, ∀ x : S, h x = 0 ↔ (x : Massive Real.pi) ∈ singLine Real.pi := by
  haveI : SecondCountableTopology (Massive Real.pi) := vecteur_nonvacuous_epi.2.1
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_epi
  obtain ⟨h, -, hh⟩ := exists_homeomorph_isCauchySurface hC massive_isCausal hS
    (massive_isCauchySurface_slice 0)
  refine ⟨(h.trans (sliceHomeomorph 0)).trans (coneHomeo Real.pi), fun x => ?_⟩
  have h1 := hh Real.pi x
  rw [hsing] at h1
  exact coneCoord_eq_zero.trans h1

/-- **Instance: the cone `{t = a}` of `E_π`**, through the point `(a, apex)` of its massive line. It is a
Cauchy surface, and around that point there is a chart of `E_π` in `ℝ × ℝ²` in whose domain it is
`{E₁ = 0}` and the singular line is `{E₂ = 0}`. -/
theorem instance_epi (a : ℝ) :
    (massive Real.pi).IsCauchySurface {x : Massive Real.pi | x.1 = a} ∧
    ((a, Cone.apex) : Massive Real.pi) ∈ SFALocal.sing (Massive Real.pi) Real.pi ∧
    ∃ E : OpenPartialHomeomorph (Massive Real.pi) (ℝ × E²),
      ((a, Cone.apex) : Massive Real.pi) ∈ E.source ∧
      (∀ x ∈ E.source, x.1 = a ↔ (E x).1 = 0) ∧
      ∀ x ∈ E.source, x ∈ singLine Real.pi ↔ (E x).2 = 0 := by
  haveI : SecondCountableTopology (Massive Real.pi) := vecteur_nonvacuous_epi.2.1
  obtain ⟨-, hC, hsing, -⟩ := SFALocal.nonvacuous_epi
  have hp : ((a, Cone.apex) : Massive Real.pi) ∈ SFALocal.sing (Massive Real.pi) Real.pi := by
    rw [hsing]; rfl
  have hπ : Real.pi ≠ 2 * Real.pi := by linarith [Real.pi_pos]
  obtain ⟨φ, -, hE⟩ := exists_flow_adapted_charts hC massive_isCausal
  obtain ⟨E, h1, h2, -, h3⟩ := hE _ (massive_isCauchySurface_slice a) (a, Cone.apex)
  refine ⟨massive_isCauchySurface_slice a, hp, E, h1, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact absurd (SFALocal.sing_subset _ hp) (h3 _ h1)
  · intro x hx
    rw [← h3 x hx, EAlphaGX.sing_eq hπ]

end WitnessEPi

end SingularCauchySurfaces

end Causal
