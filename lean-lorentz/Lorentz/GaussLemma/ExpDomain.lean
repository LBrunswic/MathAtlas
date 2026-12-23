import Lorentz.GaussLemma.Chart

/-!
# The domain of the exponential map is open, and the first variation along a chain of charts

`Lorentz.Exp` has `exp` of class C^m near the zero section only. Here the geodesic flow is followed from
a chart to another along a whole geodesic, with its energy and its first variation.

* `Metric.IsGeodesicOn.exists_union`: two geodesics on open intervals that meet with the same velocity
  are the restrictions of one.
* `Metric.IsFlowRead g m e₀ e t W Ψ`: on the open set `W` of initial data read in the chart `e₀`, `Ψ` is the
  geodesic flow at the time `t` read in the chart `e`; it is C^m, preserves the energy and satisfies the
  first variation formula `B_y(u, dy(δ)) = B_x(v, dx(δ)) + (t/2) dE(δ)`, `E(x, v) = B_x(v, v)`.
  `IsFlowRead.change`, `IsFlowRead.flow`: another chart at the end, another time.
* `Metric.IsGeodesicOn.exists_isFlowRead`: near every geodesic over `[0, 1]` there is one, at the
  time `1`.
* `Metric.isOpen_expDomain`: **the domain of `exp` is open in `TM`**; `Metric.contMDiffOn_exp`: **`exp` is
  C^m on the whole of it**, for a C^n metric on a C^{n+1} manifold, `m + 1 ≤ n`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a C² metric on a C³ manifold | ✓ carried, for `isOpen_expDomain` |
| `g` of class C^n on a C^{n+1} manifold, `m + 1 ≤ n`, `m ≠ 0` | ✓ carried, for the class C^m |
| `M` Hausdorff | ✓ carried: the end point of a geodesic is unique |
| `E` finite-dimensional | ⚠ weakened: `g.IsStrong` |

## SCOPE (disclosed)

* Not asked by the target, but by the Gauss lemma at every vector of the domain. It closes what
  `Lorentz.Exp` left open.
* The maximal geodesic is not constructed: `exp` is defined by the geodesics over `[0, 1]`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology Filter ContinuousLinearMap
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

namespace Metric

variable {g : Metric E M} {e e₀ e' : OpenPartialHomeomorph M E}

/-! ### Two geodesics that meet with the same velocity make one -/

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- The velocity at a time of an open set of times does not depend on this set. -/
theorem velocityOn_of_isOpen_subset {γ : ℝ → M} {J J' : Set ℝ} (hJ : IsOpen J) (hJJ' : J ⊆ J') {t : ℝ}
    (ht : t ∈ J) : velocityOn (E := E) γ J t = velocityOn (E := E) γ J' t := by
  have h := velocityOn_inter (E := E) (γ := γ) (J := J') (hJ.mem_nhds ht)
  rwa [inter_eq_right.2 hJJ'] at h

theorem IsGeodesicOn.of_isOpen_subset {γ : ℝ → M} {J J' : Set ℝ} (hJ : IsOpen J)
    (h : g.IsGeodesicOn γ J) {t : ℝ} (ht : t ∈ J) :
    ∃ U ∈ 𝓝 t, g.IsGeodesicIn (chartAt E (γ t)) γ (J' ∩ U) := by
  obtain ⟨U, hU, hU'⟩ := h t ht
  exact ⟨J ∩ U, inter_mem (hJ.mem_nhds ht) hU, hU'.mono fun s hs ↦ hs.2⟩

/-- **Concatenation**: two geodesics on open intervals with the same position and velocity at a common
time are the restrictions of one geodesic on the union. -/
theorem IsGeodesicOn.exists_union [g.IsStrong] [IsManifold 𝓘(ℝ, E) 3 M] [T2Space M]
    (hg : g.IsCkMetric 2) {c₁ c₂ : ℝ → M} {J₁ J₂ : Set ℝ} (hJ₁ : IsOpen J₁) (hJ₂ : IsOpen J₂)
    (hJ₁' : J₁.OrdConnected) (hJ₂' : J₂.OrdConnected) (h₁ : g.IsGeodesicOn c₁ J₁)
    (h₂ : g.IsGeodesicOn c₂ J₂) {t : ℝ} (ht₁ : t ∈ J₁) (ht₂ : t ∈ J₂)
    (h : (⟨c₁ t, velocityOn c₁ J₁ t⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨c₂ t, velocityOn c₂ J₂ t⟩) :
    ∃ c : ℝ → M, (J₁ ∪ J₂).OrdConnected ∧ g.IsGeodesicOn c (J₁ ∪ J₂) ∧
      (∀ r ∈ J₁, (⟨c r, velocityOn c (J₁ ∪ J₂) r⟩ : TangentBundle 𝓘(ℝ, E) M) =
        ⟨c₁ r, velocityOn c₁ J₁ r⟩) ∧
      ∀ r ∈ J₂, (⟨c r, velocityOn c (J₁ ∪ J₂) r⟩ : TangentBundle 𝓘(ℝ, E) M) =
        ⟨c₂ r, velocityOn c₂ J₂ r⟩ := by
  classical
  have hI : IsOpen (J₁ ∩ J₂) := hJ₁.inter hJ₂
  have heq : EqOn c₁ c₂ (J₁ ∩ J₂) := by
    refine (h₁.mono inter_subset_left).eqOn hg (h₂.mono inter_subset_right) (hJ₁'.inter hJ₂')
      ⟨ht₁, ht₂⟩ ?_
    rw [velocityOn_of_isOpen_subset hI inter_subset_left ⟨ht₁, ht₂⟩,
      velocityOn_of_isOpen_subset hI inter_subset_right ⟨ht₁, ht₂⟩]
    exact h
  set c := J₁.piecewise c₁ c₂ with hc
  have hc₁ : EqOn c c₁ J₁ := fun r hr ↦ piecewise_eq_of_mem _ _ _ hr
  have hc₂ : EqOn c c₂ J₂ := fun r hr ↦ by
    by_cases hr' : r ∈ J₁
    · exact (hc₁ hr').trans (heq ⟨hr', hr⟩)
    · exact piecewise_eq_of_notMem _ _ _ hr'
  refine ⟨c, ?_, ?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact (hJ₁'.isPreconnected.union t ht₁ ht₂ hJ₂'.isPreconnected).ordConnected
  · rintro r (hr | hr)
    · exact (h₁.congr hc₁).of_isOpen_subset hJ₁ hr
    · exact (h₂.congr hc₂).of_isOpen_subset hJ₂ hr
  · rw [← velocityOn_of_isOpen_subset hJ₁ subset_union_left hr]
    exact tangent_congr hc₁ hr
  · rw [← velocityOn_of_isOpen_subset hJ₂ subset_union_right hr]
    exact tangent_congr hc₂ hr

/-! ### Vectors and their coordinates -/

/-- The tangent vector of coordinates `q` in the chart `e`. -/
def vecOf (e : OpenPartialHomeomorph M E) (q : E × E) : TangentBundle 𝓘(ℝ, E) M :=
  ⟨e.symm q.1, dsymm e q.1 q.2⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem coordVec_vecOf (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {q : E × E}
    (hq : q.1 ∈ e.target) : coordVec e (vecOf e q) = q :=
  Prod.ext (e.right_inv hq) (congrArg (fun L : E →L[ℝ] E ↦ L q.2) (dchart_comp_dsymm he hq))

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem vecOf_coordVec (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    {p : TangentBundle 𝓘(ℝ, E) M} (hp : p.1 ∈ e.source) : vecOf e (coordVec e p) = p := by
  have h1 : (vecOf e (coordVec e p)).1 = p.1 := e.left_inv hp
  refine tangentBundle_ext he (by rwa [h1]) h1 ?_
  exact congrArg Prod.snd (coordVec_vecOf he (q := coordVec e p) (e.map_source hp))

/-- The energy `B_x(v, v)` in a chart. -/
def energyIn (g : Metric E M) (e : OpenPartialHomeomorph M E) (q : E × E) : ℝ :=
  g.coordIn e q.1 q.2 q.2

/-- The change of the coordinates of a tangent vector. -/
def changeVec (e e' : OpenPartialHomeomorph M E) (q : E × E) : E × E :=
  (e' (e.symm q.1), fderiv ℝ (fun z ↦ e' (e.symm z)) q.1 q.2)

omit [IsManifold 𝓘(ℝ, E) 1 M] in
theorem coordVec_vecOf_change (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) {q : E × E} (hq : q.1 ∈ e.target)
    (hq' : e.symm q.1 ∈ e'.source) : coordVec e' (vecOf e q) = changeVec e e' q := by
  refine Prod.ext rfl ?_
  simp only [changeVec]
  rw [fderiv_change he he' hq hq']
  rfl

/-! ### The flow, from a chart to another -/

/-- `Ψ`, on the open set `W` of initial data read in `e₀`, is the geodesic flow at the time `t` read in
`e`; with its energy and its first variation. -/
structure IsFlowRead (g : Metric E M) (m : ℕ∞) (e₀ e : OpenPartialHomeomorph M E) (t : ℝ)
    (W : Set (E × E)) (Ψ : E × E → E × E) : Prop where
  isOpen : IsOpen W
  subset : W ⊆ e₀.target ×ˢ univ
  contDiffOn : ContDiffOn ℝ m Ψ W
  mapsTo : MapsTo Ψ W (e.target ×ˢ univ)
  geodesic : ∀ q ∈ W, ∃ (J : Set ℝ) (c : ℝ → M), IsOpen J ∧ J.OrdConnected ∧ 0 ∈ J ∧ t ∈ J ∧
    g.IsGeodesicOn c J ∧ (⟨c 0, velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = vecOf e₀ q ∧
    (⟨c t, velocityOn c J t⟩ : TangentBundle 𝓘(ℝ, E) M) = vecOf e (Ψ q)
  energy : ∀ q ∈ W, g.energyIn e (Ψ q) = g.energyIn e₀ q
  variation : ∀ q ∈ W, ∀ δ : E × E, g.coordIn e (Ψ q).1 (Ψ q).2 (fderiv ℝ Ψ q δ).1 =
    g.coordIn e₀ q.1 q.2 δ.1 + t * (1 / 2 * fderiv ℝ (g.energyIn e₀) q δ)

section Compose

variable [g.IsStrong] {m : ℕ∞} (hm : m ≠ 0) {n k : ℕ∞ω} (hmn : (m : ℕ∞ω) + 1 ≤ n) (hk : n + 1 ≤ k)
  [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E) 3 M] (h : g.IsCkMetric n)

omit [g.IsStrong] in
theorem fderiv_energyIn (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    {q : E × E} (hq : q.1 ∈ e.target) :
    HasFDerivAt (g.energyIn e) (fderiv ℝ (g.energyIn e) q) q ∧
      ∀ δ, fderiv ℝ (g.energyIn e) q δ =
        fderiv ℝ (g.coordIn e) q.1 δ.1 q.2 q.2 + 2 * g.coordIn e q.1 q.2 δ.2 := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_energy hg he hq
  have hL2 : HasFDerivAt (g.energyIn e) L q := hL
  rw [hL2.fderiv]
  exact ⟨hL2, hL'⟩

/-- The geodesic of the flow of the chart `e` that has the coordinates `z` at the time `t`. -/
theorem exists_flowCurve (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    (z : E × E) (t : ℝ) :
    ∃ (J : Set ℝ) (c : ℝ → M), IsOpen J ∧ J.OrdConnected ∧ g.IsGeodesicOn c J ∧
      (∀ s, (s, z) ∈ g.geodesicFlowDomainIn e → t + s ∈ J ∧
        (⟨c (t + s), velocityOn c J (t + s)⟩ : TangentBundle 𝓘(ℝ, E) M) =
          vecOf e (g.geodesicFlowIn e (s, z))) := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  have he1 := mem_atlas_one_of_two he2
  set D := {s : ℝ | (s, z) ∈ g.geodesicFlowDomainIn e} with hD
  have hDo : IsOpen D := (isOpen_geodesicFlowDomainIn hg he).preimage (by fun_prop)
  set c : ℝ → M := fun s ↦ e.symm (g.geodesicFlowIn e (s, z)).1 with hc
  have h1 : g.IsGeodesicOn c D :=
    (isGeodesicIn_geodesicFlowIn hg he z).isGeodesicOn (hg.of_le (by norm_num)) he2
  have hcont : Continuous fun r : ℝ ↦ 1 * r + -t := by fun_prop
  have hJo : IsOpen ((fun r : ℝ ↦ 1 * r + -t) ⁻¹' D) := hDo.preimage hcont
  refine ⟨_, fun r ↦ c (1 * r + -t), hJo, ?_, h1.comp_affine 1 (-t), fun s hs ↦ ?_⟩
  · exact (ODE.ordConnected_flowDomain z).preimage_mono fun a b hab ↦ by
      simp only [one_mul]; gcongr
  have hr : 1 * (t + s) + -t = s := by ring
  have hmem : t + s ∈ (fun r : ℝ ↦ 1 * r + -t) ⁻¹' D := by
    change 1 * (t + s) + -t ∈ D; rwa [hr]
  refine ⟨hmem, ?_⟩
  have h2 := velocityOn_comp_affine h1 hDo.uniqueDiffOn 1 (-t) (s := t + s) hmem
    (hJo.uniqueDiffOn _ hmem)
  rw [h2, one_smul]
  have h3 : ∀ r, r = s → (⟨c r, velocityOn c D r⟩ : TangentBundle 𝓘(ℝ, E) M) =
      ⟨c s, velocityOn c D s⟩ := by rintro r rfl; rfl
  refine (h3 _ hr).trans ?_
  have hy := geodesicFlowIn_mem_target hg he hs
  refine tangentBundle_ext he1 (e.map_target hy) rfl ?_
  refine (velocityIn_geodesicFlowIn hg he hs (hDo.mem_nhds hs)).trans ?_
  exact (congrArg Prod.snd (coordVec_vecOf he1 hy)).symm

/-- At the time `0` the flow is the identity. -/
theorem isFlowRead_zero (hg : g.IsCkMetric 2) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) :
    IsFlowRead g m e e 0 (e.target ×ˢ univ) id where
  isOpen := e.open_target.prod isOpen_univ
  subset := subset_rfl
  contDiffOn := contDiff_id.contDiffOn
  mapsTo := mapsTo_id _
  geodesic q hq := by
    obtain ⟨J, c, h1, h2, h3, h4⟩ := exists_flowCurve hg he q 0
    obtain ⟨h5, h6⟩ := h4 0 (ODE.zero_mem_flowDomain.2 hq)
    have h7 : g.geodesicFlowIn e (0, q) = q := ODE.flow_zero q
    have h8 : ∀ r : ℝ, r = 0 → r ∈ J → (⟨c r, velocityOn c J r⟩ : TangentBundle 𝓘(ℝ, E) M) =
        vecOf e (g.geodesicFlowIn e (0, q)) → 0 ∈ J ∧
        (⟨c 0, velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = vecOf e q := by
      rintro r rfl hr hr'
      exact ⟨hr, by rwa [h7] at hr'⟩
    obtain ⟨h9, h10⟩ := h8 _ (add_zero 0) h5 h6
    exact ⟨J, c, h1, h2, h9, h9, h3, h10, h10⟩
  energy _ _ := rfl
  variation q _ δ := by simp

omit [g.IsStrong] [IsManifold 𝓘(ℝ, E) k M] [IsManifold 𝓘(ℝ, E) 3 M] in
/-- The change of the chart at the end. -/
theorem IsFlowRead.change (hm : m ≠ 0) (hmk : (m : ℕ∞ω) + 1 ≤ k)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {t : ℝ} {W : Set (E × E)} {Ψ : E × E → E × E}
    (h : IsFlowRead g m e₀ e t W Ψ) :
    IsFlowRead g m e₀ e' t (W ∩ Ψ ⁻¹' ((e.target ∩ e.symm ⁻¹' e'.source) ×ˢ univ))
      (fun q ↦ changeVec e e' (Ψ q)) := by
  have h1k : (1 : ℕ∞ω) ≤ k := le_add_self.trans hmk
  have he1 := IsManifold.maximalAtlas_subset_of_le h1k he
  have he1' := IsManifold.maximalAtlas_subset_of_le h1k he'
  set O : Set (E × E) := (e.target ∩ e.symm ⁻¹' e'.source) ×ˢ univ with hO
  have hOo : IsOpen O := (e.symm.isOpen_inter_preimage e'.open_source).prod isOpen_univ
  have hWo : IsOpen (W ∩ Ψ ⁻¹' O) := h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hOo
  have hφ : ∀ q ∈ O, ContDiffAt ℝ k (fun z ↦ e' (e.symm z)) q.1 := fun q hq ↦
    contDiffAt_change he he' hq.1.1 hq.1.2
  have hχ : ContDiffOn ℝ m (changeVec e e') O := fun q hq ↦ by
    have h1 : ContDiffAt ℝ m (fun q : E × E ↦ e' (e.symm q.1)) q :=
      ((hφ q hq).of_le (le_self_add.trans hmk)).comp q (f := Prod.fst) contDiffAt_fst
    have h2 : ContDiffAt ℝ m (fun q : E × E ↦ fderiv ℝ (fun z ↦ e' (e.symm z)) q.1) q :=
      ((hφ q hq).fderiv_right hmk).comp q (f := Prod.fst) contDiffAt_fst
    exact (h1.prodMk (h2.clm_apply contDiffAt_snd)).contDiffWithinAt
  have hB : ∀ q ∈ O, ∀ v w, g.coordIn e' (changeVec e e' q).1
      (fderiv ℝ (fun z ↦ e' (e.symm z)) q.1 v) (fderiv ℝ (fun z ↦ e' (e.symm z)) q.1 w) =
        g.coordIn e q.1 v w := fun q hq v w ↦ by
    rw [g.coordIn_eq_pullback he1 he1' hq.1.1 hq.1.2]
    rfl
  refine ⟨hWo, inter_subset_left.trans h.subset,
    hχ.comp (h.contDiffOn.mono inter_subset_left) fun q hq ↦ hq.2,
    fun q hq ↦ ⟨e'.map_source hq.2.1.2, mem_univ _⟩, fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq δ ↦ ?_⟩
  · obtain ⟨J, c, h1, h2, h3, h4, h5, h6, h7⟩ := h.geodesic q hq.1
    refine ⟨J, c, h1, h2, h3, h4, h5, h6, h7.trans ?_⟩
    rw [← coordVec_vecOf_change he1 he1' hq.2.1.1 hq.2.1.2]
    exact (vecOf_coordVec he1' (p := vecOf e (Ψ q)) hq.2.1.2).symm
  · rw [← h.energy q hq.1]
    exact hB _ hq.2 _ _
  · rw [← h.variation q hq.1 δ]
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ q) q :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq.1)).differentiableAt
        (by exact_mod_cast hm)).hasFDerivAt
    have h2 : HasFDerivAt (changeVec e e') (fderiv ℝ (changeVec e e') (Ψ q)) (Ψ q) :=
      ((hχ.contDiffAt (hOo.mem_nhds hq.2)).differentiableAt (by exact_mod_cast hm)).hasFDerivAt
    have h3 := (h2.comp q h1).fst.unique
      (HasFDerivAt.comp q (f := fun q ↦ (Ψ q).1) ((hφ _ hq.2).differentiableAt
        (one_pos.trans_le h1k).ne').hasFDerivAt h1.fst)
    have h4 : (fderiv ℝ (fun q ↦ changeVec e e' (Ψ q)) q δ).1 =
        fderiv ℝ (fun z ↦ e' (e.symm z)) (Ψ q).1 (fderiv ℝ Ψ q δ).1 := by
      have h5 : fderiv ℝ (fun q ↦ changeVec e e' (Ψ q)) q = _ := (h2.comp q h1).fderiv
      rw [h5]
      exact congrArg (fun L : E × E →L[ℝ] E ↦ L δ) h3
    rw [h4]
    exact hB _ hq.2 _ _

include hm hmn hk h in
/-- The flow of the chart at the end, during the time `s`. -/
theorem IsFlowRead.flow [T2Space M] (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) {t : ℝ} {W : Set (E × E)} {Ψ : E × E → E × E}
    (hΨ : IsFlowRead g m e₀ e t W Ψ) (s : ℝ) :
    IsFlowRead g m e₀ e (t + s) (W ∩ Ψ ⁻¹' {q | (s, q) ∈ g.geodesicFlowDomainIn e})
      (fun q ↦ g.geodesicFlowIn e (s, Ψ q)) := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  have hg2 := h.of_le h2
  have hOo : IsOpen {q | (s, q) ∈ g.geodesicFlowDomainIn e} :=
    (isOpen_geodesicFlowDomainIn hg2 he3).preimage (by fun_prop)
  have hflow : ContDiffOn ℝ m (fun q ↦ g.geodesicFlowIn e (s, q))
      {q | (s, q) ∈ g.geodesicFlowDomainIn e} :=
    (contDiffOn_geodesicFlowIn hm hmn hk h he).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hp ↦ hp
  refine ⟨hΨ.contDiffOn.continuousOn.isOpen_inter_preimage hΨ.isOpen hOo,
    inter_subset_left.trans hΨ.subset, hflow.comp (hΨ.contDiffOn.mono inter_subset_left)
      fun q hq ↦ hq.2, fun q hq ↦ ⟨geodesicFlowIn_mem_target hg2 he3 hq.2, mem_univ _⟩,
      fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq δ ↦ ?_⟩
  · obtain ⟨J₁, c₁, h1, h2, h3, h4, h5, h6, h7⟩ := hΨ.geodesic q hq.1
    obtain ⟨J₂, c₂, k1, k2, k3, k4⟩ := exists_flowCurve hg2 he3 (Ψ q) t
    obtain ⟨k5, k6⟩ := k4 0 (ODE.zero_mem_flowDomain.2 (hΨ.mapsTo hq.1))
    obtain ⟨k7, k8⟩ := k4 s hq.2
    have h8 : g.geodesicFlowIn e (0, Ψ q) = Ψ q := ODE.flow_zero _
    have h9 : ∀ r : ℝ, r = t → r ∈ J₂ → (⟨c₂ r, velocityOn c₂ J₂ r⟩ : TangentBundle 𝓘(ℝ, E) M) =
        vecOf e (Ψ q) → t ∈ J₂ ∧
        (⟨c₂ t, velocityOn c₂ J₂ t⟩ : TangentBundle 𝓘(ℝ, E) M) = vecOf e (Ψ q) := by
      rintro r rfl hr hr'
      exact ⟨hr, hr'⟩
    rw [h8] at k6
    obtain ⟨k9, k10⟩ := h9 _ (add_zero t) k5 k6
    obtain ⟨c, l1, l2, l3, l4⟩ := h5.exists_union hg2 h1 k1 h2 k2 k3 h4 k9 (h7.trans k10.symm)
    exact ⟨J₁ ∪ J₂, c, h1.union k1, l1, .inl h3, .inr k7, l2, (l3 0 h3).trans h6, (l4 _ k7).trans k8⟩
  · rw [← hΨ.energy q hq.1]
    exact coordIn_geodesicFlowIn_self hg2 he3 hq.2
  · have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ q) q :=
      ((hΨ.contDiffOn.contDiffAt (hΨ.isOpen.mem_nhds hq.1)).differentiableAt
        (by exact_mod_cast hm)).hasFDerivAt
    have h4 : fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, Ψ q)) q δ =
        fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, q)) (Ψ q) (fderiv ℝ Ψ q δ) := by
      have h5 : fderiv ℝ (fun q ↦ g.geodesicFlowIn e (s, Ψ q)) q = _ :=
        ((hasFDerivAt_geodesicFlowIn_right hg2 he3 hq.2).comp q h1).fderiv
      rw [h5]
      rfl
    -- the energy is preserved by `Ψ`, so its derivative is
    obtain ⟨k1, k2⟩ := fderiv_energyIn hg2 he3 (hΨ.mapsTo hq.1).1
    obtain ⟨l1, -⟩ := fderiv_energyIn hg2 he₀ (hΨ.subset hq.1).1
    have h5 := (k1.comp q h1).congr_of_eventuallyEq (f₁ := g.energyIn e₀)
      (eventually_of_mem (hΨ.isOpen.mem_nhds hq.1) fun r hr ↦ (hΨ.energy r hr).symm)
    have h6 := congrArg (fun L : E × E →L[ℝ] ℝ ↦ L δ) (h5.unique l1)
    simp only [ContinuousLinearMap.comp_apply, k2] at h6
    rw [h4, first_variation_geodesicFlowIn hg2 he3 hq.2, hΨ.variation q hq.1 δ, ← h6]
    ring

include hm hmn hk h in
/-- **The geodesic flow near a geodesic over `[0, 1]`**, read in a chart at each end. -/
theorem IsGeodesicOn.exists_isFlowRead [T2Space M] {γ : ℝ → M} (hγ : g.IsGeodesicOn γ (Icc 0 1))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) (h0 : γ 0 ∈ e₀.source) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M, ∃ W Ψ, IsFlowRead g m e₀ e 1 W Ψ ∧
      coordVec e₀ ⟨γ 0, velocityOn γ (Icc 0 1) 0⟩ ∈ W := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  have he₀3 := IsManifold.maximalAtlas_subset_of_le h3 he₀
  have he₀1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he₀3
  have hg2 := h.of_le h2
  have hJu := uniqueDiffOn_Icc_zero_one
  set T : ℝ → TangentBundle 𝓘(ℝ, E) M := fun t ↦ ⟨γ t, velocityOn γ (Icc 0 1) t⟩ with hT
  set q₀ := coordVec e₀ (T 0)
  let R : ℝ → Prop := fun t ↦ ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M, ∃ W Ψ,
    IsFlowRead g m e₀ e t W Ψ ∧ q₀ ∈ W ∧ vecOf e (Ψ q₀) = T t
  have hR0 : R 0 := ⟨e₀, he₀, _, _, isFlowRead_zero hg2 he₀3, ⟨e₀.map_source h0, mem_univ _⟩,
    vecOf_coordVec he₀1 (p := T 0) h0⟩
  suffices hR : R 1 by
    obtain ⟨e, he, W, Ψ, h4, h5, -⟩ := hR
    exact ⟨e, he, W, Ψ, h4, h5⟩
  refine isPreconnected_Icc.induction₂' (fun s t ↦ R s → R t) (fun t ht ↦ ?_)
    (fun _ _ _ _ _ _ h1 h2 h3 ↦ h2 (h1 h3)) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) hR0
  obtain ⟨U, hU, htU, k0, k1⟩ := hγ.exists_nhds hJu ht
  set e := chartAt E (γ t)
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas (γ t)
  have he3 := IsManifold.maximalAtlas_subset_of_le h3 he
  obtain ⟨ε, hε, hball⟩ := _root_.Metric.isOpen_iff.1 hU t htU
  rw [Real.ball_eq_Ioo] at hball
  have key : ∀ a ∈ Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε), ∀ b ∈ Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε),
      R a → R b := by
    rintro a ha b hb ⟨e₁, he₁, W, Ψ, h4, h5, h6⟩
    have he₁1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
      (IsManifold.maximalAtlas_subset_of_le h3 he₁)
    have he1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3) he3
    set z : ℝ → E × E := fun s ↦ (e (γ s), velocityIn e γ (Icc 0 1) s)
    have hzT : ∀ s, z s = coordVec e (T s) := fun s ↦ rfl
    -- the coordinates of the geodesic follow the flow of the chart `e`
    set I := (fun r ↦ a + r) ⁻¹' (Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε)) with hI
    have hIo : I.OrdConnected := (ordConnected_Icc.inter ordConnected_Ioo).preimage_mono
      fun _ _ h ↦ by gcongr
    have hint : IsIntegralCurveOn z (fun _ ↦ g.sprayIn e) (Icc (0 : ℝ) 1 ∩ Ioo (t - ε) (t + ε)) :=
      isIntegralCurveOn_sprayIn_iff.2 fun s hs ↦
        ⟨(k1 s ⟨hs.1, hball hs.2⟩).1.mono inter_subset_left,
          (k1 s ⟨hs.1, hball hs.2⟩).2.mono inter_subset_left⟩
    have hint' : IsIntegralCurveOn (fun r ↦ z (a + r)) (fun _ ↦ g.sprayIn e) I := fun r hr ↦ by
      have h7 := HasDerivWithinAt.scomp r (hint _ hr)
        ((hasDerivAt_id r).const_add a).hasDerivWithinAt (mapsTo_preimage _ _)
      rw [one_smul] at h7
      exact h7
    have h7 := ODE.flow_eq_of_isIntegralCurveOn (isOpen_sprayDomain e)
      (contDiffOn_one_sprayIn hg2 he3) hIo (by simpa [hI] using ha) hint'
      (fun r hr ↦ ⟨e.map_source (k0 ⟨hr.1, hball hr.2⟩), mem_univ _⟩) (t := b - a)
      (by simpa [hI] using hb)
    simp only [add_zero, add_sub_cancel] at h7
    -- change the chart at `γ a`, then follow the flow
    have hmem := h4.mapsTo h5
    have h8 : e₁.symm (Ψ q₀).1 = γ a :=
      congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) h6
    have h9 : e₁.symm (Ψ q₀).1 ∈ e.source := by rw [h8]; exact k0 ⟨ha.1, hball ha.2⟩
    have h10 : changeVec e₁ e (Ψ q₀) = z a := by
      rw [← coordVec_vecOf_change he₁1 he1 hmem.1 h9, h6, hzT]
    have h11 := (h4.change hm (hmn.trans (le_self_add.trans hk)) he₁ he).flow hm hmn hk h he₀3 he
      (b - a)
    rw [add_sub_cancel] at h11
    refine ⟨e, he, _, _, h11, ⟨⟨h5, ⟨hmem.1, h9⟩, mem_univ _⟩, ?_⟩, ?_⟩
    · change (b - a, changeVec e₁ e (Ψ q₀)) ∈ g.geodesicFlowDomainIn e
      rw [h10]; exact h7.1
    · rw [h10]
      refine (congrArg (vecOf e) h7.2).trans ?_
      exact vecOf_coordVec he1 (p := T b) (k0 ⟨hb.1, hball hb.2⟩)
  have htI : t ∈ Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds htI.1 htI.2))] with s hs
  exact ⟨key t ⟨ht, htI⟩ s hs, key s hs t ⟨ht, htI⟩⟩

/-- The initial data of `W` are in the domain of `exp`, which is the position given by `Ψ`. -/
theorem IsFlowRead.exp_eq [T2Space M] (hg : g.IsCkMetric 2) {W : Set (E × E)} {Ψ : E × E → E × E}
    (hΨ : IsFlowRead g m e₀ e 1 W Ψ) {q : E × E} (hq : q ∈ W) :
    vecOf e₀ q ∈ g.expDomain ∧ g.exp (vecOf e₀ q) = e.symm (Ψ q).1 := by
  obtain ⟨J, c, h1, h2, h3, h4, h5, h6, h7⟩ := hΨ.geodesic q hq
  have h8 := h5.exp_smul hg h2 h1.uniqueDiffOn h3 h4
  rw [one_smul, h6] at h8
  exact ⟨h8.1, h8.2.trans (congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) h7)⟩

/-- **The derivative of `exp_x` along the ray is the velocity at the end of the geodesic**, read in the
chart. -/
theorem IsFlowRead.fderiv_ray [T2Space M] (hm : m ≠ 0) (hg : g.IsCkMetric 2)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 3 M) {W : Set (E × E)} {Ψ : E × E → E × E}
    (hΨ : IsFlowRead g m e₀ e 1 W Ψ) {q : E × E} (hq : q ∈ W) :
    (fderiv ℝ Ψ q (0, q.2)).1 = (Ψ q).2 := by
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := 3) (by norm_num)
  have he2 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (2 : ℕ∞ω) ≤ 3) he
  have he1 := mem_atlas_one_of_two he2
  obtain ⟨J, c, h1, h2, h3, h4, h5, h6, h7⟩ := hΨ.geodesic q hq
  have h8 : c 1 = e.symm (Ψ q).1 := congrArg (fun p : TangentBundle 𝓘(ℝ, E) M ↦ p.1) h7
  have h9 : c 1 ∈ e.source := by rw [h8]; exact e.map_target (hΨ.mapsTo hq).1
  set J' := J ∩ c ⁻¹' e.source with hJ'
  have hJo : IsOpen J' := h5.continuousOn.isOpen_inter_preimage h1 e.open_source
  have hJ1 : (1 : ℝ) ∈ J' := ⟨h4, h9⟩
  -- the coordinates of the geodesic at the time `1`
  have h10 : HasDerivAt (fun t ↦ e (c t)) (Ψ q).2 1 := by
    have k1 := ((isGeodesicOn_iff_forall_chart (hg.of_le (by norm_num)) h1.uniqueDiffOn).1 h5).2 e he2
    have k2 := (((isGeodesicIn_iff he1 hJo.uniqueDiffOn).1 k1).2 1 hJ1).1.hasDerivAt (hJo.mem_nhds hJ1)
    have k3 : velocityIn e c J' 1 = (Ψ q).2 := by
      have k4 := congrArg Prod.snd (congrArg (coordVec e) h7)
      rw [coordVec_vecOf he1 (hΨ.mapsTo hq).1] at k4
      rw [← k4]
      exact congrArg (dchart e (c 1)) (velocityOn_of_isOpen_subset hJo inter_subset_left hJ1)
    rwa [k3] at k2
  -- the coordinates of `exp` along the ray
  have h11 : HasFDerivAt Ψ (fderiv ℝ Ψ q) (q.1, (1 : ℝ) • q.2) := by
    rw [one_smul]
    exact ((hΨ.contDiffOn.contDiffAt (hΨ.isOpen.mem_nhds hq)).differentiableAt
      (by exact_mod_cast hm)).hasFDerivAt
  have h12 : HasDerivAt (fun t : ℝ ↦ (q.1, t • q.2)) (0, q.2) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) q.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const q.2)
  have h13 : HasDerivAt (fun t : ℝ ↦ (Ψ (q.1, t • q.2)).1) (fderiv ℝ Ψ q (0, q.2)).1 1 :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E)).comp_hasDerivAt (1 : ℝ)
      (HasFDerivAt.comp_hasDerivAt (1 : ℝ) (f := fun t : ℝ ↦ (q.1, t • q.2)) h11 h12)
  refine h13.unique (h10.congr_of_eventuallyEq ?_)
  have hc : Continuous fun t : ℝ ↦ (q.1, t • q.2) := by fun_prop
  filter_upwards [hJo.mem_nhds hJ1, (hΨ.isOpen.preimage hc).mem_nhds
    (show (q.1, (1 : ℝ) • q.2) ∈ W by rwa [one_smul])] with t ht ht'
  have h14 := (h5.exp_smul hg h2 h1.uniqueDiffOn h3 ht.1).2
  have h15 : (⟨c 0, t • velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) = vecOf e₀ (q.1, t • q.2) := by
    have k1 : (⟨c 0, t • velocityOn c J 0⟩ : TangentBundle 𝓘(ℝ, E) M) =
        (fun p : TangentBundle 𝓘(ℝ, E) M ↦ ⟨p.1, t • p.2⟩) ⟨c 0, velocityOn c J 0⟩ := rfl
    rw [k1, h6]
    exact congrArg (TotalSpace.mk (e₀.symm q.1)) ((dsymm e₀ q.1).map_smul t q.2).symm
  rw [h15, (hΨ.exp_eq hg ht').2] at h14
  change (Ψ (q.1, t • q.2)).1 = e (c t)
  rw [← h14, e.right_inv (hΨ.mapsTo ht').1]

/-! ### The domain of the exponential map -/

section Domain

variable [T2Space M]

include hm hmn hk h in
/-- Every vector of the domain of `exp` has a neighbourhood where the geodesic flow at the time `1` is
read in two charts. -/
theorem exists_isFlowRead_of_mem {p : TangentBundle 𝓘(ℝ, E) M} (hp : p ∈ g.expDomain)
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M) (h0 : p.1 ∈ e₀.source) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M, ∃ W Ψ, IsFlowRead g m e₀ e 1 W Ψ ∧
      coordVec e₀ p ∈ W := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  exact hγ.exists_isFlowRead hm hmn hk h he₀ h0

omit [IsManifold 𝓘(ℝ, E) 3 M] in
include hm hmn hk h in
/-- `exp` is defined and C^m near every vector of its domain. -/
theorem eventually_contMDiffAt_exp_of_mem {p₀ : TangentBundle 𝓘(ℝ, E) M} (hp₀ : p₀ ∈ g.expDomain) :
    ∀ᶠ p in 𝓝 p₀, p ∈ g.expDomain ∧ ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) m g.exp p := by
  obtain ⟨h2, h3⟩ := two_le_three_le hm hmn hk
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le h3
  obtain ⟨hM, hTM⟩ := isManifold_tangent (E := E) (M := M) hmn hk
  have hg2 := h.of_le h2
  have he₀ : chartAt E p₀.1 ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) k M := IsManifold.chart_mem_maximalAtlas _
  have he₀1 := IsManifold.maximalAtlas_subset_of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)
    (IsManifold.maximalAtlas_subset_of_le h3 he₀)
  obtain ⟨e, he, W, Ψ, hΨ, hW⟩ := exists_isFlowRead_of_mem hm hmn hk h hp₀ he₀ (mem_chart_source E _)
  have h4 : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E × E) m (extChartAt 𝓘(ℝ, E).tangent p₀)
      (chartAt (ModelProd E E) p₀).source := contMDiffOn_extChartAt (n := m) (x := p₀)
  set S := (chartAt (ModelProd E E) p₀).source ∩ extChartAt 𝓘(ℝ, E).tangent p₀ ⁻¹' W with hS
  have hSo : IsOpen S := h4.continuousOn.isOpen_inter_preimage (chartAt _ p₀).open_source hΨ.isOpen
  have hSs : ∀ q ∈ S, q.1 ∈ (chartAt E p₀.1).source := fun q hq ↦
    (TangentBundle.mem_chart_source_iff q p₀).1 hq.1
  have hSc : ∀ q ∈ S, vecOf (chartAt E p₀.1) (extChartAt 𝓘(ℝ, E).tangent p₀ q) = q := fun q hq ↦ by
    rw [extChartAt_tangent p₀ (hSs q hq)]
    exact vecOf_coordVec he₀1 (hSs q hq)
  have hpS : p₀ ∈ S := ⟨mem_chart_source _ p₀, by
    change extChartAt 𝓘(ℝ, E).tangent p₀ p₀ ∈ W
    rwa [extChartAt_tangent p₀ (mem_chart_source E _)]⟩
  have hexp : ∀ q ∈ S, q ∈ g.expDomain ∧
      g.exp q = e.symm (Ψ (extChartAt 𝓘(ℝ, E).tangent p₀ q)).1 := fun q hq ↦ by
    have h5 := hΨ.exp_eq hg2 hq.2
    rwa [hSc q hq] at h5
  filter_upwards [hSo.mem_nhds hpS] with p hp
  refine ⟨(hexp p hp).1, ?_⟩
  have h5 := (contDiff_fst.comp_contDiffOn hΨ.contDiffOn).contMDiffOn.comp
    (h4.mono inter_subset_left) fun q (hq : q ∈ S) ↦ hq.2
  have h6 := (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (n := k) (m := m) (le_self_add.trans
      (hmn.trans (le_self_add.trans hk))) he)).comp h5 fun q hq ↦ (hΨ.mapsTo hq.2).1
  exact (h6.congr fun q hq ↦ (hexp q hq).2).contMDiffAt (hSo.mem_nhds hp)

omit [IsManifold 𝓘(ℝ, E) 3 M] in
include hm hmn hk h in
/-- **`exp` is C^m on the whole of its domain**, for a C^n metric on a C^{n+1} manifold,
`m + 1 ≤ n`. -/
theorem contMDiffOn_exp : ContMDiffOn 𝓘(ℝ, E).tangent 𝓘(ℝ, E) m g.exp g.expDomain := fun _ hp ↦
  (eventually_contMDiffAt_exp_of_mem hm hmn hk h hp).self_of_nhds.2.contMDiffWithinAt

/-- **The domain of `exp` is open** in the tangent bundle. -/
theorem isOpen_expDomain (hg : g.IsCkMetric 2) : IsOpen g.expDomain :=
  isOpen_iff_mem_nhds.2 fun _ hp ↦ (eventually_contMDiffAt_exp_of_mem (m := 1) one_ne_zero
    (n := 2) (k := 3) (by norm_num) (by norm_num) hg hp).mono fun _ h ↦ h.1

end Domain

end Compose

end Metric

end Lorentz
