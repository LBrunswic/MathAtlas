import GX.BTZ.IsomFamily
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# `GX.BTZ.SingSubmanifold` — btz § 1.3.1: the singular loci of an `𝔼_{≥0}`-manifold are submanifolds

Target T-btz-sing-submanifold (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms.

* **`btzcor:manifold_smooth_manifold_singular`** — l.395–398, both sentences, for every
  `𝔼_{≥0}`-manifold: `btzcor_manifold_smooth_manifold_singular`.

> A $\mass{\geq 0}$-manifold $M$ is smooth $3$-manifold and its singular locus is a closed
> 1-submanifold. Furthermore, for any $\alpha\in \RR_+$, $\sing_\alpha(M)$ is a closed
> 1-submanifold. (l.395–396)

**« 1-submanifold »** is `IsOneSubmanifold`: with the induced topology `S` is a `C^n` manifold
modelled on `ℝ`, and the inclusion is an embedding of class `C^n` in the sense of mathlib
(`Manifold.IsSmoothEmbedding`: an immersion and a topological embedding). The other usual definition,
every point has a chart of `M` in which `S` is `ℝ × {0}`, is equivalent
(`isOneSubmanifold_iff_slices`). « Closed » is closed as a subset of `M`.

**The proof.** In a chart into `𝔼_α`, `α ≠ 2π`, `sing(M)` is the axis `{r = 0}`
(`GX.IsomFamily.IsEChart.mem_sing_iff`), so these charts are slices. All the points of the source of
such a chart have type `α`, and a singular point has one type (`btzcor:manifold_exists_exactly_one`):
near a singular point the type of the singular points is constant (`exists_slice`). So `sing_α(M)`
and `sing(M)` agree near the points of `sing_α(M)`, and `sing_α(M)` is closed. Two slices differ by
a translation `t ↦ t + t₀` (`slice_transition`).

Instances: `singType_EMod`, `𝔼_α` for `α ≠ 2π`; `exists_instance_two_types`, `𝔼_α ⊔ 𝔼_β`, with two
types (`sumStructure`, the disjoint union of two singular `𝕄`-manifolds).

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold (l.271–273) | ✓ `IsEGeZeroManifold`: every singular point has a type `α ≥ 0`; no other hypothesis, and any number of types |
| Hausdorff, second countable (l.261) | ⚠ weakened: not used; when `M` is so, the loci are so (`t2_secondCountable_sing`) |
| « smooth `3`-manifold » | ✓ `IsManifold`, modelled on `ℝ × ℂ`, of dimension 3, for every `n`, `∞` and `ω` included |
| « closed 1-submanifold », of `sing(M)` | ✓ |
| `sing_α(M)`, `α ∈ ℝ₊` | ✓ `singType M α`, the singular points of type `α` |

## SCOPE (disclosed)

* (a) The smooth structure is that of the charts into the models in the coordinates printed at
  l.267–268 (`GX.IsomFamily.eChartedSpace`, DEC-351). The flat structure of `Reg M` alone does not
  determine one at the singular lines.
* (b) « Type » is with « embeds » read as « embeds as an open subset » (DEC-350).
* (c) `sing_α(M)` is not defined in the text. It is taken as the set of the *singular* points of type
  `α`, as l.539 uses `sing₀`. A regular point has every type
  (`GX.EGeZeroExtensions.embedsIn_of_mem_reg`), so without « singular » the
  second sentence would fail wherever `M` has a regular point.
* (d) The empty set is a submanifold here, as usual: `sing(M)` may be empty, and `sing_{2π}(M)`
  always is (`singType_twoPi`).
* (e) That the components, the « singular lines » of l.273, are lines or circles is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

namespace SingSubmanifold

open Set Filter Topology Function TopologicalSpace Manifold
open scoped Real ContDiff NNReal
open IsomFamily

attribute [local instance] btzE0Structure

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

/-! ## 1. Submanifolds of dimension 1 of a 3-manifold modelled on `ℝ × ℂ` -/

section Submanifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℂ) M]

/-- **An (embedded) `1`-submanifold of class `C^n`** of a manifold `M` modelled on `ℝ × ℂ`: a subset
`S` which, with the induced topology, has a `C^n` structure of manifold modelled on `ℝ` for which
the inclusion `S → M` is a `C^n` embedding: a topological embedding and an immersion
(`Manifold.IsSmoothEmbedding`). -/
def IsOneSubmanifold (n : ℕ∞ω) (S : Set M) : Prop :=
  ∃ _ : ChartedSpace ℝ S, IsManifold 𝓘(ℝ, ℝ) n S ∧
    IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) n (Subtype.val : S → M)

/-- **A slice chart** of `S`: in the chart `e` of `M`, `S` is the axis `{r = 0}`. -/
def IsSlice (S : Set M) (e : OpenPartialHomeomorph M (ℝ × ℂ)) : Prop :=
  ∀ y ∈ e.source, y ∈ S ↔ (e y).2 = 0

omit [ChartedSpace (ℝ × ℂ) M] in
theorem IsSlice.symm_mem {S : Set M} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (h : IsSlice S e) {t : ℝ}
    (ht : (t, (0 : ℂ)) ∈ e.target) : e.symm (t, 0) ∈ S :=
  (h _ (e.map_target ht)).2 (by rw [e.right_inv ht])

omit [ChartedSpace (ℝ × ℂ) M] in
theorem IsSlice.eq_mk {S : Set M} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (h : IsSlice S e) {y : M}
    (hy : y ∈ e.source) (hS : y ∈ S) : e y = ((e y).1, 0) :=
  Prod.ext rfl ((h y hy).1 hS)

open Classical in
/-- The chart of `S` cut out by a slice chart: the first coordinate. (`s₀` is a junk value.) -/
noncomputable def sliceChart {S : Set M} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (h : IsSlice S e)
    (s₀ : S) : OpenPartialHomeomorph S ℝ where
  toFun s := (e s).1
  invFun t := if ht : (t, (0 : ℂ)) ∈ e.target then ⟨e.symm (t, 0), h.symm_mem ht⟩ else s₀
  source := Subtype.val ⁻¹' e.source
  target := {t | (t, (0 : ℂ)) ∈ e.target}
  map_source' s hs := by
    show ((e s).1, (0 : ℂ)) ∈ e.target
    rw [← h.eq_mk hs s.2]; exact e.map_source hs
  map_target' t ht := by
    have ht' : (t, (0 : ℂ)) ∈ e.target := ht
    simp only [dif_pos ht']; exact e.map_target ht'
  left_inv' s hs := by
    have ht : ((e s).1, (0 : ℂ)) ∈ e.target := by
      rw [← h.eq_mk hs s.2]; exact e.map_source hs
    refine Subtype.ext ?_
    simp only [dif_pos ht]
    rw [← h.eq_mk hs s.2]; exact e.left_inv hs
  right_inv' t ht := by
    have ht' : (t, (0 : ℂ)) ∈ e.target := ht
    simp only [dif_pos ht']
    rw [e.right_inv ht']
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun := continuous_fst.comp_continuousOn
    (e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hs => hs)
  continuousOn_invFun := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (e.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun t ht => ht) fun t ht => ?_
    have ht' : (t, (0 : ℂ)) ∈ e.target := ht
    simp only [comp_apply, dif_pos ht']
    rfl

omit [ChartedSpace (ℝ × ℂ) M] in
theorem sliceChart_apply {S : Set M} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (h : IsSlice S e)
    (s₀ s : S) : sliceChart h s₀ s = (e s).1 := rfl

omit [ChartedSpace (ℝ × ℂ) M] in
theorem sliceChart_symm {S : Set M} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (h : IsSlice S e)
    (s₀ : S) {t : ℝ} (ht : (t, (0 : ℂ)) ∈ e.target) :
    ((sliceChart h s₀).symm t : M) = e.symm (t, 0) := by
  exact congrArg Subtype.val (dif_pos ht)

/-- The charts of `S` cut out by the slice charts `e x` at the points `x` of `S`. -/
@[reducible] noncomputable def sliceChartedSpace {S : Set M}
    (e : S → OpenPartialHomeomorph M (ℝ × ℂ)) (hx : ∀ x : S, (x : M) ∈ (e x).source)
    (h : ∀ x, IsSlice S (e x)) : ChartedSpace ℝ S where
  atlas := range fun x => sliceChart (h x) x
  chartAt x := sliceChart (h x) x
  mem_chart_source x := hx x
  chart_mem_atlas x := ⟨x, rfl⟩

/-- **Slices give a submanifold**: if every point of `S` is in a slice chart of the `C^n` structure
of `M`, then `S` is a `C^n` `1`-submanifold; its charts are the first coordinates of the slices. -/
theorem isOneSubmanifold_of_slices {n : ℕ∞ω} {S : Set M}
    (h : ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) n M, x ∈ e.source ∧ IsSlice S e) :
    IsOneSubmanifold n S := by
  choose e he hx hs using fun x : S => h x x.2
  letI := sliceChartedSpace e hx hs
  haveI hm : IsManifold 𝓘(ℝ, ℝ) n S := by
    refine isManifold_of_contDiffOn _ _ _ ?_
    rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
    have h1 := IsManifold.compatible_of_mem_maximalAtlas (he x) (he x')
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h1
    have h2 : ContDiffOn ℝ n ((e x).symm ≫ₕ e x') ((e x).symm ≫ₕ e x').source := by
      simpa [contDiffPregroupoid] using h1.1
    have h3 : ContDiffOn ℝ n (fun t : ℝ => (((e x).symm ≫ₕ e x') (t, 0)).1)
        {t | (t, (0 : ℂ)) ∈ ((e x).symm ≫ₕ e x').source} :=
      contDiff_fst.comp_contDiffOn
        (h2.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun t ht => ht)
    have key : ∀ t ∈ ((sliceChart (hs x) x).symm ≫ₕ sliceChart (hs x') x').source,
        (t, (0 : ℂ)) ∈ (e x).target ∧ (e x).symm (t, 0) ∈ (e x').source := by
      intro t ht
      rw [OpenPartialHomeomorph.trans_source] at ht
      have ht1 : (t, (0 : ℂ)) ∈ (e x).target := ht.1
      refine ⟨ht1, ?_⟩
      have := ht.2
      rw [← sliceChart_symm (hs x) x ht1]; exact this
    have h4 : ContDiffOn ℝ n ((sliceChart (hs x) x).symm ≫ₕ sliceChart (hs x') x')
        ((sliceChart (hs x) x).symm ≫ₕ sliceChart (hs x') x').source := by
      refine (h3.mono fun t ht => ?_).congr fun t ht => ?_
      · show _ ∈ ((e x).symm ≫ₕ e x').source
        rw [OpenPartialHomeomorph.trans_source]; exact key t ht
      · show (e x' ((sliceChart (hs x) x).symm t : M)).1 = _
        rw [sliceChart_symm (hs x) x (key t ht).1]; rfl
    simpa using h4
  refine ⟨inferInstance, hm, ⟨?_, IsEmbedding.subtypeVal⟩⟩
  refine IsImmersionOfComplement.isImmersion (F := ℂ) fun x => ?_
  refine IsImmersionAtOfComplement.mk_of_charts (ContinuousLinearEquiv.refl ℝ (ℝ × ℂ))
    (sliceChart (hs x) x) (e x) (hx x) (hx x)
    (IsManifold.subset_maximalAtlas ⟨x, rfl⟩) (he x) (fun s hs => hs) fun t ht => ?_
  have ht' : (t, (0 : ℂ)) ∈ (e x).target := by
    rw [OpenPartialHomeomorph.extend_target] at ht; exact ht.1
  show e x ((sliceChart (hs x) x).symm t : M) = (t, 0)
  rw [sliceChart_symm (hs x) x ht', (e x).right_inv ht']

/-- A chart of the `C^n` structure of `M` followed by a linear isomorphism is one. -/
theorem trans_linear_mem_maximalAtlas {n : ℕ∞ω} {ψ : OpenPartialHomeomorph M (ℝ × ℂ)}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) n M) (L : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ)) :
    ψ ≫ₕ L.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) n M := by
  have hL : L.toHomeomorph.toOpenPartialHomeomorph ∈ contDiffGroupoid n 𝓘(ℝ, ℝ × ℂ) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · simpa [contDiffPregroupoid] using L.contDiff.contDiffOn
    · simpa [contDiffPregroupoid] using L.symm.contDiff.contDiffOn
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff] at hψ ⊢
  intro e' he'
  obtain ⟨h1, h2⟩ := hψ e' he'
  constructor
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℝ, ℝ × ℂ)).trans
      ((contDiffGroupoid n 𝓘(ℝ, ℝ × ℂ)).symm hL) h1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact (contDiffGroupoid n 𝓘(ℝ, ℝ × ℂ)).trans h2 hL

/-- **The two usual definitions agree**: `S` is a `C^n` `1`-submanifold (an embedded curve) iff every
point of `S` is in a chart of the `C^n` structure of `M` in which `S` is `ℝ × {0}`. -/
theorem isOneSubmanifold_iff_slices {n : ℕ∞ω} {S : Set M} : IsOneSubmanifold n S ↔
    ∀ x ∈ S, ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℂ) n M, x ∈ e.source ∧ IsSlice S e := by
  refine ⟨?_, isOneSubmanifold_of_slices⟩
  rintro ⟨_, _, hi, -⟩ x hxS
  have hat := hi.isImmersionAt ⟨x, hxS⟩
  set φ := hat.domChart
  set ψ := hat.codChart
  have hφx : (⟨x, hxS⟩ : S) ∈ φ.source := hat.mem_domChart_source
  have hsub : ∀ s : S, s ∈ φ.source → (s : M) ∈ ψ.source := fun s hs =>
    hat.source_subset_preimage_source hs
  set L := hat.equiv
  have hw : ∀ t ∈ φ.target, ψ (φ.symm t : M) = L (t, 0) := fun t ht => by
    have := hat.writtenInCharts (show t ∈ (φ.extend 𝓘(ℝ, ℝ)).target by
      rw [OpenPartialHomeomorph.extend_target]; exact ⟨ht, mem_range_self t⟩)
    simpa using this
  -- the complement is a plane
  haveI : FiniteDimensional ℝ (ℝ × hat.complement) := L.symm.toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional ℝ hat.complement :=
    Module.Finite.of_surjective (LinearMap.snd ℝ ℝ hat.complement) LinearMap.snd_surjective
  have hd : Module.finrank ℝ hat.complement = Module.finrank ℝ ℂ := by
    have := L.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod] at this
    exact Nat.add_left_cancel this
  set A : hat.complement ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq hd
  set L' : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
    L.symm.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A)
  have hL' : ∀ t : ℝ, L' (L (t, 0)) = (t, 0) := fun t => by simp [L']
  set e₀ := ψ ≫ₕ L'.toHomeomorph.toOpenPartialHomeomorph with he₀
  have he₀m := trans_linear_mem_maximalAtlas hat.codChart_mem_maximalAtlas L'
  have hes : e₀.source = ψ.source := by simp [he₀]
  have hea : ∀ y, e₀ y = L' (ψ y) := fun y => rfl
  obtain ⟨V, hV, hVφ⟩ := isOpen_induced_iff.1 φ.open_source
  set W : Set M := V ∩ (e₀.source ∩ e₀ ⁻¹' (φ.target ×ˢ univ)) with hW
  have hWo : IsOpen W := hV.inter (e₀.isOpen_inter_preimage (φ.open_target.prod isOpen_univ))
  have hmem : ∀ s : S, s ∈ φ.source → e₀ s = (φ s, 0) := fun s hs => by
    rw [hea, ← hL', ← hw _ (φ.map_source hs), φ.left_inv hs]
  refine ⟨e₀.restr W, restr_mem_maximalAtlas _ he₀m hWo, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hWo.interior_eq]
    have hx0 : x ∈ e₀.source := hes ▸ hsub _ hφx
    refine ⟨hx0, ?_, hx0, ?_⟩
    · have : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' V := hVφ ▸ hφx
      exact this
    · show e₀ x ∈ φ.target ×ˢ univ
      rw [hmem ⟨x, hxS⟩ hφx]; exact ⟨φ.map_source hφx, trivial⟩
  · intro y hy
    rw [OpenPartialHomeomorph.restr_source, hWo.interior_eq] at hy
    obtain ⟨hy0, hyV, -, hyt, -⟩ := hy
    show y ∈ S ↔ (e₀ y).2 = 0
    constructor
    · intro hyS
      have hyφ : (⟨y, hyS⟩ : S) ∈ φ.source := by rw [← hVφ]; exact hyV
      rw [hmem ⟨y, hyS⟩ hyφ]
    · intro h0
      have hz := φ.map_target hyt
      have h1 : e₀ (φ.symm (e₀ y).1 : M) = e₀ y := by
        rw [hmem _ hz, φ.right_inv hyt]; exact Prod.ext rfl h0.symm
      rw [← e₀.injOn (by rw [hes]; exact hsub _ hz) hy0 h1]
      exact Subtype.coe_prop _

/-- A `C^n` `1`-submanifold is a `C^m` one for `m ≤ n`: analytic ones are smooth. -/
theorem IsOneSubmanifold.of_le {m n : ℕ∞ω} {S : Set M} (h : IsOneSubmanifold n S) (hmn : m ≤ n) :
    IsOneSubmanifold m S :=
  isOneSubmanifold_of_slices fun x hx =>
    let ⟨e, he, h1⟩ := isOneSubmanifold_iff_slices.1 h x hx
    ⟨e, IsManifold.maximalAtlas_subset_of_le hmn he, h1⟩

end Submanifold

/-! ## 2. `sing_α(M)` -/

section Sing

variable {M : Type*} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

variable (M) in
/-- **`sing_α(M)`**: the singular points of type `α`. -/
def singType (α : ℝ) : Set M := {x | x ∈ Sing 𝐆 𝐗 M ∧ BTZType.HasType α x}

/-- The real `α` of an index. -/
def alpha : AIdx → ℝ
  | none => 0
  | some θ => θ.1

theorem hasType_of_embedsIn : ∀ {a : AIdx} {x : M}, BTZType.EmbedsIn 𝐆 𝐗 (EAll a) x →
    BTZType.HasType (alpha a) x
  | none, _, h => Or.inl ⟨rfl, h⟩
  | some θ, _, h => Or.inr ⟨θ.2, h⟩

/-- All the points of the source of a chart into `𝔼_α` have type `α`. -/
theorem hasType_of_isEChart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e)
    {y : M} (hy : y ∈ e.source) : BTZType.HasType (alpha a) y := by
  refine hasType_of_embedsIn ⟨⟨e.source, e.open_source⟩, hy, _, ?_, he⟩
  refine (eCoord a).symm.isOpenEmbedding.comp ?_
  exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding

/-- At a singular point there is a chart of the atlas in which `sing(M)` is the axis, and near which
all the singular points have one type. -/
theorem exists_slice (hM : IsEGeZeroManifold M) {x : M} (hx : x ∈ Sing 𝐆 𝐗 M) :
    ∃ e ∈ eAtlas M, x ∈ e.source ∧ IsSlice (Sing 𝐆 𝐗 M) e ∧
      ∀ α, ∀ y ∈ e.source, y ∈ Sing 𝐆 𝐗 M →
        (BTZType.HasType α y ↔ BTZType.HasType α x) := by
  haveI := hM.locallyConnectedSpace
  obtain ⟨e, ⟨a, he⟩, hxe⟩ := hM.exists_chart x
  have ha : a ≠ twoPi := by
    rintro rfl
    exact hx ((he.mem_reg_iff hxe).2 (by rw [reg_twoPi]; trivial))
  refine ⟨e, ⟨a, he⟩, hxe, fun y hy => he.mem_sing_iff ha hy, fun α y hy hyS => ?_⟩
  have h1 := hasType_of_isEChart he hy
  have h2 := hasType_of_isEChart he hxe
  exact ⟨fun h => h.unique hyS h1 ▸ h2, fun h => h.unique hx h2 ▸ h1⟩

/-- `sing_α(M)` is closed in `M`: the type is locally constant on the closed set `sing(M)`. -/
theorem isClosed_singType (hM : IsEGeZeroManifold M) (α : ℝ) : IsClosed (singType M α) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  by_cases hxS : x ∈ Sing 𝐆 𝐗 M
  · obtain ⟨e, -, hxe, -, ht⟩ := exists_slice hM hxS
    filter_upwards [e.open_source.mem_nhds hxe] with y hy hyα
    exact hx ⟨hxS, (ht α y hy hyα.1).1 hyα.2⟩
  · filter_upwards [(isClosed_sing 𝐆 𝐗 M).isOpen_compl.mem_nhds hxS] with y hy hyα
    exact hy hyα.1

/-- `sing_α(M)` is open in `sing(M)`: near a point of `sing_α(M)` the two agree. -/
theorem eventually_mem_singType_iff (hM : IsEGeZeroManifold M) {α : ℝ} {x : M}
    (hx : x ∈ singType M α) : ∀ᶠ y in 𝓝 x, y ∈ singType M α ↔ y ∈ Sing 𝐆 𝐗 M := by
  obtain ⟨e, -, hxe, -, ht⟩ := exists_slice hM hx.1
  filter_upwards [e.open_source.mem_nhds hxe] with y hy
  exact ⟨fun h => h.1, fun h => ⟨h, (ht α y hy h).2 hx.2⟩⟩

theorem singType_twoPi (hM : IsEGeZeroManifold M) : singType M (2 * π) = ∅ := by
  haveI := hM.locallyConnectedSpace
  exact eq_empty_of_forall_notMem fun x hx => hx.2.ne_two_pi hx.1 rfl

/-- `sing(M)` is the union of the `sing_α(M)`, `α ≥ 0`. -/
theorem iUnion_singType (hM : IsEGeZeroManifold M) :
    ⋃ α : ℝ≥0, singType M α = Sing 𝐆 𝐗 M := by
  ext x
  refine ⟨fun h => (mem_iUnion.1 h).choose_spec.1, fun hx => ?_⟩
  obtain ⟨α, h0, h⟩ := hM x hx
  exact mem_iUnion.2 ⟨⟨α, h0⟩, hx, h⟩

/-- `sing_α(M)` and `sing_β(M)` are disjoint for `α ≠ β`. -/
theorem disjoint_singType (hM : IsEGeZeroManifold M) {α β : ℝ} (h : α ≠ β) :
    Disjoint (singType M α) (singType M β) := by
  haveI := hM.locallyConnectedSpace
  exact Set.disjoint_left.2 fun x hx hx' => h (hx.2.unique hx.1 hx'.2)

/-- `btzcor:manifold_smooth_manifold_singular` (`BTZ_1.tex:395–398`), both sentences: an
`𝔼_{≥0}`-manifold `M`, with the charts into the models `𝔼_α` (DEC-351), is a manifold of class `C^n`
and of dimension 3; `sing(M)` is closed and is a `C^n` `1`-submanifold; so is `sing_α(M)`, for every
`α ∈ ℝ₊`. For every `n`: `n = ∞` is « smooth », `n = ω` is analytic. -/
theorem btzcor_manifold_smooth_manifold_singular (hM : IsEGeZeroManifold M) (n : ℕ∞ω) :
    letI := eChartedSpace hM
    (IsManifold 𝓘(ℝ, ℝ × ℂ) n M ∧ Module.finrank ℝ (ℝ × ℂ) = 3) ∧
    (IsClosed (Sing 𝐆 𝐗 M) ∧ IsOneSubmanifold n (Sing 𝐆 𝐗 M)) ∧
    ∀ α : ℝ≥0, IsClosed (singType M α) ∧ IsOneSubmanifold n (singType M α) := by
  letI := eChartedSpace hM
  haveI := isManifold_eChartedSpace hM
  haveI : IsManifold 𝓘(ℝ, ℝ × ℂ) n M := IsManifold.of_le (n := ω) le_top
  refine ⟨⟨this, by simp⟩, ⟨isClosed_sing 𝐆 𝐗 M, isOneSubmanifold_of_slices fun x hx => ?_⟩,
    fun α => ⟨isClosed_singType hM α, isOneSubmanifold_of_slices fun x hx => ?_⟩⟩
  · obtain ⟨e, he, hxe, hs, -⟩ := exists_slice hM hx
    exact ⟨e, IsManifold.subset_maximalAtlas he, hxe, hs⟩
  · obtain ⟨e, he, hxe, hs, ht⟩ := exists_slice hM hx.1
    refine ⟨e, IsManifold.subset_maximalAtlas he, hxe, fun y hy => ?_⟩
    rw [← hs y hy]
    exact ⟨fun h => h.1, fun h => ⟨h, (ht α y hy h).2 hx.2⟩⟩

/-- With the two clauses of l.261 that the corollary does not use, `M` Hausdorff and second
countable, the two loci are so too, with the induced topology of `IsOneSubmanifold`. -/
theorem t2_secondCountable_sing [T2Space M] [SecondCountableTopology M] (α : ℝ) :
    (T2Space (Sing 𝐆 𝐗 M) ∧ SecondCountableTopology (Sing 𝐆 𝐗 M)) ∧
      T2Space (singType M α) ∧ SecondCountableTopology (singType M α) :=
  ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩

/-- **The slices differ by translations**: at a singular point two charts into models go to the
same model, and along `sing(M)` their first coordinates differ by a constant. -/
theorem slice_transition {a b : AIdx} {e e' : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e)
    (he' : IsEChart b e') {x : M} (hx : x ∈ Sing 𝐆 𝐗 M) (h : x ∈ e.source) (h' : x ∈ e'.source) :
    a = b ∧ ∃ t₀ : ℝ, ∀ᶠ y in 𝓝 x, (e' y).1 = (e y).1 + t₀ := by
  obtain ⟨hab, t₀, θ₀, hE⟩ := (btzcor_morphism_two_manifolds_charts (φ := (id : M → M))
    isAEMorphism_id (Homeomorph.refl M).isLocalHomeomorph).2.2 a b e e' he he' x hx h h'
  exact ⟨hab, t₀, hE.mono fun y hy => congrArg Prod.fst hy⟩

end Sing

/-! ## 3. Instances -/

section Instances

/-- A point of the image of a model `𝔼_a` by an a.e. morphism `ι` which is an open embedding has
type `α(a)`. -/
theorem hasType_range {a : AIdx} {P : Type*} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P]
    {ι : EAll a → P} (hι : IsOpenEmbedding ι) (hm : IsAEMorphism 𝐆 𝐗 ι) (x : EAll a) :
    BTZType.HasType (alpha a) (ι x) := by
  set R : Opens P := ⟨range ι, hι.isOpen_range⟩
  set κ : EAll a ≃ₜ R := hι.isEmbedding.toHomeomorph
  have hκ : IsAEMorphism 𝐆 𝐗 κ := isAEMorphism_of_val_comp R hm
  exact hasType_of_embedsIn ⟨R, ⟨x, rfl⟩, κ.symm, κ.symm.isOpenEmbedding,
    IsAEMorphism.symm_of_homeomorph (φ := κ) hκ⟩

theorem alpha_idx (α : ℝ≥0) : alpha (idx α) = α := by
  rcases eq_or_ne α 0 with rfl | h0
  · rw [idx_zero]; rfl
  · rw [idx_of_pos (pos_iff_ne_zero.2 h0)]; rfl

/-- The singular points of `𝔼_α`, `α ≠ 2π`, are of type `α`, and there are some. -/
theorem singType_EMod (α : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) :
    singType (EMod α) α = Sing 𝐆 𝐗 (EMod α) ∧ (singType (EMod α) α).Nonempty := by
  have h : ∀ x : EMod α, BTZType.HasType (α : ℝ) x := fun x => by
    rw [← alpha_idx α]
    exact hasType_range (ι := id) IsOpenEmbedding.id isAEMorphism_id x
  obtain ⟨x, hx⟩ := exists_mem_sing (idx_ne_twoPi hα)
  exact ⟨Set.ext fun y => ⟨fun h => h.1, fun hy => ⟨hy, h y⟩⟩, x, hx, h x⟩

/-! ### Two manifolds side by side -/

section Sum

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N]

omit [SingularGXStructure 𝐆 𝐗 M] [SingularGXStructure 𝐆 𝐗 N] in
theorem isPortly_sum {U : Set M} {V : Set N} (hU : IsPortly U) (hV : IsPortly V) :
    IsPortly (Sum.inl '' U ∪ Sum.inr '' V : Set (M ⊕ N)) := by
  refine ⟨(isOpenMap_inl _ hU.isOpen).union (isOpenMap_inr _ hV.isOpen), ?_, ?_⟩
  · rintro (x | x)
    · exact closure_mono subset_union_left (image_closure_subset_closure_image continuous_inl
        ⟨x, hU.dense x, rfl⟩)
    · exact closure_mono subset_union_right (image_closure_subset_closure_image continuous_inr
        ⟨x, hV.dense x, rfl⟩)
  · intro W hW hWc
    rcases Sum.isPreconnected_iff.1 hWc with ⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩
    · have hTo : IsOpen T := by
        rw [← preimage_image_eq T Sum.inl_injective]; exact hW.preimage continuous_inl
      have h := (hU.isPreconnected_inter hTo hT).image (Sum.inl : M → M ⊕ N)
        continuous_inl.continuousOn
      convert h using 1
      ext (y | y) <;> simp
    · have hTo : IsOpen T := by
        rw [← preimage_image_eq T Sum.inr_injective]; exact hW.preimage continuous_inr
      have h := (hV.isPreconnected_inter hTo hT).image (Sum.inr : N → M ⊕ N)
        continuous_inr.continuousOn
      convert h using 1
      ext (y | y) <;> simp

variable (M N) in
/-- The charts of `M` and those of `N`, on the disjoint union. -/
def sumAtlas : Set (OpenPartialHomeomorph (M ⊕ N) 𝐗) :=
  (fun e => e.lift_openEmbedding IsOpenEmbedding.inl) '' aeAtlas 𝐆 𝐗 M ∪
    (fun e => e.lift_openEmbedding IsOpenEmbedding.inr) '' aeAtlas 𝐆 𝐗 N

/-- Two extensions by one open embedding of charts of an atlas differ by an element of `𝐆`. -/
theorem lift_eventually {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [SingularGXStructure 𝐆 𝐗 P] {ι : P → Q} (hι : IsOpenEmbedding ι)
    {e e' : OpenPartialHomeomorph P 𝐗} (he : e ∈ aeAtlas 𝐆 𝐗 P) (he' : e' ∈ aeAtlas 𝐆 𝐗 P) {x : Q}
    (hx : x ∈ (e.lift_openEmbedding hι).source ∩ (e'.lift_openEmbedding hι).source) :
    ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, e'.lift_openEmbedding hι y = g • e.lift_openEmbedding hι y := by
  obtain ⟨⟨x, h1, rfl⟩, ⟨x', h2, h3⟩⟩ := hx
  obtain rfl := hι.injective h3
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 P).1.1.eventually_smul_eq he he' h1 h2
  refine ⟨g, ?_⟩
  rw [← hι.map_nhds_eq, eventually_map]
  filter_upwards [hg] with y hy
  rw [e.lift_openEmbedding_apply, e'.lift_openEmbedding_apply, hy]

theorem isAEAtlas_sumAtlas : IsAEAtlas 𝐆 (sumAtlas M N) := by
  constructor
  · refine isGXAtlas_of_eventually ?_
    rintro _ (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) _ (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩) x hx
    · exact lift_eventually _ he he' hx
    · obtain ⟨⟨y, -, rfl⟩, ⟨z, -, hz⟩⟩ := hx
      exact absurd hz (by simp)
    · obtain ⟨⟨y, -, rfl⟩, ⟨z, -, hz⟩⟩ := hx
      exact absurd hz (by simp)
    · exact lift_eventually _ he he' hx
  · refine (isPortly_sum (isPortly_reg 𝐆 𝐗 M) (isPortly_reg 𝐆 𝐗 N)).mono ?_ (isOpen_support _)
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    · exact mem_support.2 ⟨_, Or.inl ⟨e, he, rfl⟩, x, hxe, rfl⟩
    · exact mem_support.2 ⟨_, Or.inr ⟨e, he, rfl⟩, x, hxe, rfl⟩

/-- **The disjoint union of two singular `𝕄`-manifolds.** -/
@[reducible] noncomputable def sumStructure : SingularGXStructure 𝐆 𝐗 (M ⊕ N) :=
  ⟨_, isAEAtlas_sumAtlas.isMaximalAEAtlas_maximalAEAtlas⟩

attribute [local instance] sumStructure

theorem isAEMorphism_of_lift {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [SingularGXStructure 𝐆 𝐗 P] [SingularGXStructure 𝐆 𝐗 Q] {ι : P → Q} (hι : IsOpenEmbedding ι)
    (h : ∀ e ∈ aeAtlas 𝐆 𝐗 P, e.lift_openEmbedding hι ∈ aeAtlas 𝐆 𝐗 Q) : IsAEMorphism 𝐆 𝐗 ι := by
  have hP := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 P
  have hQ := isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Q
  refine (isAEMorphismOf_iff hQ.1).2 ⟨hι.continuous, _, isPortly_reg 𝐆 𝐗 P, ?_⟩
  refine IsRegularOn.of_exists hP.1.1 hQ.1.1 (isOpen_reg 𝐆 𝐗 P) subset_rfl (fun x hx => ?_)
    hι.continuous.continuousOn fun x hx => ?_
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    exact mem_support.2 ⟨_, h e he, x, hxe, rfl⟩
  · obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    refine ⟨e, he, _, h e he, hxe, ⟨x, hxe, rfl⟩, 1, Eventually.of_forall fun y => ?_⟩
    rw [e.lift_openEmbedding_apply, one_smul]

theorem isAEMorphism_inl : IsAEMorphism 𝐆 𝐗 (Sum.inl : M → M ⊕ N) :=
  isAEMorphism_of_lift IsOpenEmbedding.inl fun e he =>
    isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inl ⟨e, he, rfl⟩)

theorem isAEMorphism_inr : IsAEMorphism 𝐆 𝐗 (Sum.inr : N → M ⊕ N) :=
  isAEMorphism_of_lift IsOpenEmbedding.inr fun e he =>
    isAEAtlas_sumAtlas.subset_maximalAEAtlas (Or.inr ⟨e, he, rfl⟩)

/-- **An instance with two types**, every hypothesis at once: for `α, β ≥ 0`, `α ≠ β`, neither of
them `2π`, the disjoint union `𝔼_α ⊔ 𝔼_β` is an `𝔼_{≥0}`-manifold, Hausdorff and second countable,
and `sing_α`, `sing_β` are not empty and disjoint. -/
theorem exists_instance_two_types (α β : ℝ≥0) (hα : (α : ℝ) ≠ 2 * π) (hβ : (β : ℝ) ≠ 2 * π)
    (hαβ : α ≠ β) :
    T2Space (EMod α ⊕ EMod β) ∧ SecondCountableTopology (EMod α ⊕ EMod β) ∧
      IsEGeZeroManifold (EMod α ⊕ EMod β) ∧
      (singType (EMod α ⊕ EMod β) α).Nonempty ∧ (singType (EMod α ⊕ EMod β) β).Nonempty ∧
      Disjoint (singType (EMod α ⊕ EMod β) α) (singType (EMod α ⊕ EMod β) β) := by
  have h1 : ∀ x : EMod α, BTZType.HasType (α : ℝ) (Sum.inl x : EMod α ⊕ EMod β) := fun x => by
    have := hasType_range IsOpenEmbedding.inl (isAEMorphism_inl (M := EMod α) (N := EMod β)) x
    rwa [alpha_idx] at this
  have h2 : ∀ x : EMod β, BTZType.HasType (β : ℝ) (Sum.inr x : EMod α ⊕ EMod β) := fun x => by
    have := hasType_range IsOpenEmbedding.inr (isAEMorphism_inr (M := EMod α) (N := EMod β)) x
    rwa [alpha_idx] at this
  have hM : IsEGeZeroManifold (EMod α ⊕ EMod β) := by
    rintro (x | x) -
    exacts [⟨α, α.2, h1 x⟩, ⟨β, β.2, h2 x⟩]
  haveI : SecondCountableTopology (EMod α) := (eCoord _).secondCountableTopology
  haveI : SecondCountableTopology (EMod β) := (eCoord _).secondCountableTopology
  obtain ⟨x, hx⟩ := exists_mem_sing (idx_ne_twoPi hα)
  obtain ⟨y, hy⟩ := exists_mem_sing (idx_ne_twoPi hβ)
  refine ⟨inferInstance, inferInstance, hM, ⟨Sum.inl x, ?_, h1 x⟩, ⟨Sum.inr y, ?_, h2 y⟩,
    disjoint_singType hM fun h => hαβ (NNReal.coe_injective h)⟩
  · have := (isAEMorphism_inl (M := EMod α) (N := EMod β)).preimage_reg_sing
      IsOpenEmbedding.inl.isLocalHomeomorph
    exact (Set.ext_iff.1 this.2 x).2 hx
  · have := (isAEMorphism_inr (M := EMod α) (N := EMod β)).preimage_reg_sing
      IsOpenEmbedding.inr.isLocalHomeomorph
    exact (Set.ext_iff.1 this.2 y).2 hy

end Sum

end Instances

end SingSubmanifold

end GX
