import Lorentz.IsometricEmbedding

/-!
# The morphisms of the smooth Lorentzian geometry: isometric on an open set, time orientation preserved

Target T-loc-vacuum-rigid (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.
This is the `IsMor` of the instance `Lorentz.classGeometry` of `Causal.CBG.Geometry`
(`Lorentz/VacuumGeometry/Geometry.lean`), defined here once.

`Metric.IsIsometricOn gN gM n W f`: `f : N → M` is C^n on the open `W` and `f^* gM = gN` at the points of
`W`. `TimeOrientation.IsMorOn τN τM n W f`: moreover `df` sends the orienting field of `N` to a
future-directed vector, at the points of `W`. Nothing is asked of `f` outside `W`.

The bridge to the maps of `Lorentz.IsometricEmbedding`: `f` is isometric on `W` if and only if `f|_W` is an
isometric map of the manifold `W` with the metric `gN.restrict W` (`Metric.isIsometricOn_iff`,
`TimeOrientation.isMorOn_iff`).

## The fields of `Causal.CBG.Geometry` about `IsMor`

| field | here (`TimeOrientation.IsMorOn.…`) | hypotheses |
|---|---|---|
| `isMor_mono` | `mono` | |
| `isMor_of_locally` | `of_locally` | |
| `isMor_id` | `id` | |
| `isMor_comp` | `comp` | `n ≠ 0` |
| `isMor_congr` | `congr` | |
| `isEMorphismOn_of_isMor` | `isEMorphismOn` | `n ≠ 0`, equal finite dimensions |
| `isMor_inv` | `inv` | `n ≠ 0`, equal finite dimensions, C^n manifolds |
| `restrict`, `isMor_corestrict_iff` | `Metric.restrict`, `TimeOrientation.restrict`, `corestrict_iff` | `n ≠ 0` |
| `isMor_val`, `IsMor.restrict` (theorems there) | `val`, `restrict_iff` | `n ≠ 0` |
| `rigid` | `TimeOrientation.isRigidFor` (`IsometryRigid/Rigid.lean`) | `n ≥ 2` |
| `absolutelyMinimalOn` (not about `IsMor`) | `TimeOrientation.causality_absolutelyMinimalOn`, strict library | |
| `isMor_sing` | nothing to prove: `sing = ∅` in this model | |
| `transport`, `isMor_transport`, `glue` | `LorentzStructure.transport`, `isMor_transport`, `glue` (`Lorentz/StructureGlue/`) | metric C^m, `m + 1 ≤ n`; for `glue`, `m ≥ 2` and finite dimension |

`contMDiffAt_of_leftInvOn` is the regularity used by `inv`: a left inverse of a C^n map with invertible
derivative is C^n (`n = ∞`, `ω` included).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the metrics smooth | ⚠ weakened: continuous |
| the maps smooth | ⚠ weakened: C^n, `n` any of `1, …, ∞, ω` |
| Hausdorff, connected, second countable manifolds | ⚠ weakened: not used |
| the same dimension | ✓ carried where the table says so; `E` and `E'` may differ |

## SCOPE (disclosed)

* `transport` and `glue` build a charted space, a metric and a time orientation on a space that has none. They
  are in `Lorentz/StructureGlue/`, not here.
* **`glue` is false for structures that carry a `TimeOrientation` if the glued space is not Hausdorff.** The
  pinned `Causal.CBG.Geometry` asks it of Hausdorff preconnected spaces only. A `TimeOrientation` is one global
  continuous field, and morphisms preserve only the cones. Two Minkowski planes glued along small discs
  whose centres tend to 0, by boosts of rapidity `k`, carry no continuous future field (argued by hand, the
  last step checked in Lean by the audit).
* The type of structures of `Causal.CBG.PreGeometry.Str` is not defined here: the statements take the charted
  space, the metric and the time orientation as variables. It is `LorentzStructure`
  (`Lorentz/StructureGlue/Structure.lean`), without a field equation (OQ-186).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u u' u'' v v' v''

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {E'' : Type u''} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {P : Type v''} [TopologicalSpace P] [ChartedSpace E'' P] [IsManifold 𝓘(ℝ, E'') 1 P]

/-! ### The predicate -/

/-- `f` is **isometric on the open set `W`**, of class C^n: C^n on `W`, with `f^* gM = gN` at the
points of `W`. Nothing is said of `f` outside `W`. -/
structure Metric.IsIsometricOn (gN : Metric E N) (gM : Metric E' M) (n : ℕ∞ω) (W : Opens N)
    (f : N → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n f W
  val_mfderiv : ∀ x ∈ W, ∀ v w : TangentSpace 𝓘(ℝ, E) x,
    gM.val (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) = gN.val x v w

/-- **The morphisms of the smooth Lorentzian geometry**, `Causal.CBG.PreGeometry.IsMor` for it: `f` is
of class C^n on the open set `W`, isometric there, and preserves the time orientation there. In equal
finite dimension it is a local diffeomorphism on `W`; it need not be injective. -/
structure TimeOrientation.IsMorOn {gN : Metric E N} {gM : Metric E' M} (τN : TimeOrientation gN)
    (τM : TimeOrientation gM) (n : ℕ∞ω) (W : Opens N) (f : N → M) : Prop
    extends gN.IsIsometricOn gM n W f where
  val_field_neg : ∀ x ∈ W,
    gM.val (f x) (τM.field (f x)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (τN.field x)) < 0

variable {gN : Metric E N} {gM : Metric E' M} {gP : Metric E'' P}
  {τN : TimeOrientation gN} {τM : TimeOrientation gM} {τP : TimeOrientation gP}
  {n : ℕ∞ω} {W : Opens N} {f : N → M}

/-! ### Reading a map on `W` as a map of the manifold `W` -/

omit [IsManifold 𝓘(ℝ, E) 1 N] in
theorem mdifferentiableAt_opens_val (W : Opens N) (x : W) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : W → N) x :=
  (isLocalDiffeomorph_subtype_val W x).mdifferentiableAt one_ne_zero

omit [IsManifold 𝓘(ℝ, E') 1 M] in
/-- The derivative of `f|_W` is that of `f`. -/
theorem mfderiv_comp_opens_val {x : W} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ f y) x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 v := by
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E)) x hf (mdifferentiableAt_opens_val W x)
  refine (congrArg (fun L : E →L[ℝ] E' ↦ L v) h1).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 : E →L[ℝ] E') (mfderiv_opens_val W x v)

omit [IsManifold 𝓘(ℝ, E) 1 N] in
/-- The derivative of a map into an open subset is that of the map into the manifold. -/
theorem mfderiv_opens_val_comp {V : Opens M} {g : N → V} {x : N}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') g x) (v : E) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y ↦ (g y).1) x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x v := by
  have h1 := mfderiv_comp (I' := 𝓘(ℝ, E')) x (mdifferentiableAt_opens_val V (g x)) hg
  refine (congrArg (fun L : E →L[ℝ] E' ↦ L v) h1).trans ?_
  exact mfderiv_opens_val V (g x) _

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
theorem contMDiffOn_iff_comp_opens_val :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n f W ↔ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n (fun y : W ↦ f y) :=
  ⟨fun h x ↦ contMDiffAt_subtype_iff.2 ((h x.1 x.2).contMDiffAt (W.isOpen.mem_nhds x.2)),
    fun h x hx ↦ (contMDiffAt_subtype_iff.1 (h ⟨x, hx⟩)).contMDiffWithinAt⟩

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- A map into an open subset `V` of `M` is C^n exactly when it is C^n into `M`. -/
theorem contMDiffAt_opens_val_comp_iff {V : Opens M} {g : N → V} {x : N} :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') n (fun y ↦ (g y).1) x ↔ ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') n g x := by
  rw [contMDiffAt_iff_target, contMDiffAt_iff_target (f := g)]
  exact and_congr IsEmbedding.subtypeVal.continuousAt_iff.symm Iff.rfl

namespace Metric.IsIsometricOn

theorem contMDiffAt (h : gN.IsIsometricOn gM n W f) {x : N} (hx : x ∈ W) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') n f x :=
  (h.contMDiffOn x hx).contMDiffAt (W.isOpen.mem_nhds hx)

theorem mdifferentiableAt (h : gN.IsIsometricOn gM n W f) (hn : n ≠ 0) {x : N} (hx : x ∈ W) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x :=
  (h.contMDiffAt hx).mdifferentiableAt hn

/-- **`f` is isometric on `W` exactly when `f|_W` is an isometric map of the manifold `W`**, with the
restricted metric. -/
theorem _root_.Lorentz.Metric.isIsometricOn_iff (hn : n ≠ 0) : gN.IsIsometricOn gM n W f ↔
    (gN.restrict W).IsIsometricMap gM (fun y : W ↦ f y) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n (fun y : W ↦ f y) := by
  have key : ∀ x : W, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 → ∀ v w : E,
      (gM.form (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ f y) x v : E')
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ f y) x w : E') = gN.form x.1 v w ↔
      gM.form (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 v : E')
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 w : E') = gN.form x.1 v w) := fun x hx v w ↦ by
    rw [mfderiv_comp_opens_val hx, mfderiv_comp_opens_val hx]
  constructor
  · intro h
    have hc := contMDiffOn_iff_comp_opens_val.1 h.contMDiffOn
    exact ⟨⟨hc.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn), fun x v w ↦
      (key x (h.mdifferentiableAt hn x.2) v w).2 (h.val_mfderiv x.1 x.2 v w)⟩, hc⟩
  · rintro ⟨h, hc⟩
    have hc' := contMDiffOn_iff_comp_opens_val.2 hc
    exact ⟨hc', fun x hx v w ↦ (key ⟨x, hx⟩ (((hc' x hx).contMDiffAt
      (W.isOpen.mem_nhds hx)).mdifferentiableAt hn) v w).1 (h.val_mfderiv ⟨x, hx⟩ v w)⟩

theorem isIsometricMap (h : gN.IsIsometricOn gM n W f) (hn : n ≠ 0) :
    (gN.restrict W).IsIsometricMap gM (fun y : W ↦ f y) :=
  ((isIsometricOn_iff hn).1 h).1

/-- A globally isometric map of class C^n is isometric on every open set. -/
theorem of_isIsometricMap (h : gN.IsIsometricMap gM f) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n f)
    (W : Opens N) : gN.IsIsometricOn gM n W f :=
  ⟨hf.contMDiffOn, fun x _ ↦ h.val_mfderiv x⟩

theorem of_le {m : ℕ∞ω} (h : gN.IsIsometricOn gM n W f) (hmn : m ≤ n) :
    gN.IsIsometricOn gM m W f :=
  ⟨h.contMDiffOn.of_le hmn, h.val_mfderiv⟩

/-- An isometric map on `W` is an immersion there. -/
theorem mfderiv_injective (h : gN.IsIsometricOn gM n W f) {x : N} (hx : x ∈ W) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ gN.eq_zero_of_forall_val_eq_zero fun w ↦ ?_
  rw [← h.val_mfderiv x hx, hv]
  simp

end Metric.IsIsometricOn

omit [IsManifold 𝓘(ℝ, E) 1 N] [IsManifold 𝓘(ℝ, E') 1 M] in
/-- **A left inverse on `W` of a map of class C^n, `n ≥ 1`, with invertible derivative is of class
C^n** at the image point. -/
theorem contMDiffAt_of_leftInvOn [CompleteSpace E] [IsManifold 𝓘(ℝ, E) n N]
    [IsManifold 𝓘(ℝ, E') n M] (hn : n ≠ 0) {x : N} (hx : x ∈ W)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') n f x) (L : E ≃L[ℝ] E')
    (hL : (L : E →L[ℝ] E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) {s : M → N} (hs : LeftInvOn s f W) :
    ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) n s (f x) := by
  set e := chartAt E x with he
  set e' := chartAt E' (f x) with he'
  have hxs : x ∈ e.source := mem_chart_source E x
  have hys : f x ∈ e'.source := mem_chart_source E' (f x)
  obtain ⟨hc, hF⟩ := contMDiffAt_iff.1 hf
  have hD : HasFDerivAt (e' ∘ f ∘ e.symm) (L : E →L[ℝ] E') (e x) := by
    have h1 := (hf.mdifferentiableAt hn).hasMFDerivAt.2
    rw [← hL] at h1
    simp only [writtenInExtChartAt, mfld_simps, hasFDerivWithinAt_univ] at h1
    exact h1
  replace hF : ContDiffAt ℝ n (e' ∘ f ∘ e.symm) (e x) := by
    simpa [contDiffWithinAt_univ] using hF
  have hl : e.symm (e x) = x := e.left_inv hxs
  have hFx : (e' ∘ f ∘ e.symm) (e x) = e' (f x) := by simp [hl]
  set l := hF.localInverse hD hn with hldef
  have hlx : l (e' (f x)) = e x := by rw [← hFx]; exact hF.localInverse_apply_image hD hn
  have h1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E') n e' (f x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hys
  have h2 : ContDiffAt ℝ n l (e' (f x)) := by
    have := hF.to_localInverse hD hn
    rwa [hFx] at this
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n e.symm (l (e' (f x))) := by
    rw [hlx]
    exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)
      (e.map_source hxs)
  have h4 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) n (fun y ↦ e.symm (l (e' y))) (f x) :=
    ContMDiffAt.comp (g := e.symm) (f := fun y ↦ l (e' y)) (f x) h3
      (ContMDiffAt.comp (f x) h2.contMDiffAt h1)
  have h5 : Tendsto (fun y ↦ e.symm (l (e' y))) (𝓝 (f x)) (𝓝 x) := by
    have := h4.continuousAt.tendsto
    rwa [hlx, hl] at this
  refine h4.congr_of_eventuallyEq ?_
  have h6 : ∀ᶠ z in 𝓝 (e' (f x)), (e' ∘ f ∘ e.symm) (l z) = z := by
    have := (hF.hasStrictFDerivAt' hD hn).eventually_right_inverse
    rwa [hFx] at this
  filter_upwards [e'.open_source.mem_nhds hys, h5.eventually (W.isOpen.mem_nhds hx),
    h5.eventually (hc.eventually (e'.open_source.mem_nhds hys)),
    (e'.continuousAt hys).eventually h6] with y hy hyW hy' hy6
  have h7 : f (e.symm (l (e' y))) = y := e'.injOn hy' hy hy6
  exact (congrArg s h7).symm.trans (hs hyW)

namespace TimeOrientation

theorem isMorOn_iff (hn : n ≠ 0) : τN.IsMorOn τM n W f ↔ gN.IsIsometricOn gM n W f ∧
    (τN.restrict W).PreservesTimeOrientation τM (fun y : W ↦ f y) := by
  have key : ∀ x : W, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 →
      (gM.form (f x) (τM.field (f x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : W ↦ f y) x (τN.field x.1) : E') < 0 ↔
      gM.form (f x) (τM.field (f x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x.1 (τN.field x.1) : E') < 0) := fun x hx ↦ by
    rw [mfderiv_comp_opens_val hx]
  exact ⟨fun h ↦ ⟨h.1, fun x ↦ (key x (h.1.mdifferentiableAt hn x.2)).2 (h.2 x.1 x.2)⟩,
    fun h ↦ ⟨h.1, fun x hx ↦ (key ⟨x, hx⟩ (h.1.mdifferentiableAt hn hx)).1 (h.2 ⟨x, hx⟩)⟩⟩

namespace IsMorOn

theorem preservesTimeOrientation (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) :
    (τN.restrict W).PreservesTimeOrientation τM (fun y : W ↦ f y) :=
  ((isMorOn_iff hn).1 h).2

/-- `df` preserves and reflects the future timelike vectors, at the points of `W`. -/
theorem isFutureTimelike_iff (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) {x : N} (hx : x ∈ W)
    {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureTimelike (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ τN.IsFutureTimelike v := by
  have h1 := (h.isIsometricMap hn).isFutureTimelike_iff (h.preservesTimeOrientation hn)
    (x := ⟨x, hx⟩) (v := v)
  have h2 := mfderiv_comp_opens_val (W := W) (x := ⟨x, hx⟩) (h.mdifferentiableAt hn hx) v
  refine Iff.trans ?_ h1
  exact iff_of_eq (congrArg (fun a : E' ↦ τM.IsFutureTimelike (x := f x) a) h2.symm)

/-- `df` preserves and reflects the future causal vectors, at the points of `W`. -/
theorem isFutureCausal_iff (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) {x : N} (hx : x ∈ W)
    {v : TangentSpace 𝓘(ℝ, E) x} :
    τM.IsFutureCausal (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) ↔ τN.IsFutureCausal v := by
  have h1 := (h.isIsometricMap hn).isFutureCausal_iff (h.preservesTimeOrientation hn)
    (x := ⟨x, hx⟩) (v := v)
  have h2 := mfderiv_comp_opens_val (W := W) (x := ⟨x, hx⟩) (h.mdifferentiableAt hn hx) v
  refine Iff.trans ?_ h1
  exact iff_of_eq (congrArg (fun a : E' ↦ τM.IsFutureCausal (x := f x) a) h2.symm)

/-! ### The laws of `Causal.CBG.Geometry.IsMor` -/

/-- `Geometry.isMor_mono`. -/
theorem mono (h : τN.IsMorOn τM n W f) {W' : Opens N} (hW : W' ≤ W) : τN.IsMorOn τM n W' f :=
  ⟨⟨h.contMDiffOn.mono hW, fun x hx ↦ h.val_mfderiv x (hW hx)⟩, fun x hx ↦ h.val_field_neg x (hW hx)⟩

theorem of_le {m : ℕ∞ω} (h : τN.IsMorOn τM n W f) (hmn : m ≤ n) : τN.IsMorOn τM m W f :=
  ⟨h.1.of_le hmn, h.2⟩

/-- `Geometry.isMor_of_locally`. -/
theorem of_locally (h : ∀ x ∈ W, ∃ V : Opens N, V ≤ W ∧ x ∈ V ∧ τN.IsMorOn τM n V f) :
    τN.IsMorOn τM n W f := by
  refine ⟨⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩ <;>
    obtain ⟨V, -, hxV, hV⟩ := h x hx
  exacts [(hV.contMDiffAt hxV).contMDiffWithinAt, hV.val_mfderiv x hxV, hV.val_field_neg x hxV]

variable (τN n W) in
/-- `Geometry.isMor_id`. -/
theorem id : τN.IsMorOn τN n W id := by
  refine ⟨⟨contMDiffOn_id, fun x _ v w ↦ ?_⟩, fun x _ ↦ ?_⟩
  · rw [mfderiv_id]; rfl
  · rw [mfderiv_id]; exact τN.timelike x

/-- `Geometry.isMor_comp`. -/
theorem comp (hn : n ≠ 0) {V : Opens M} {g : M → P} (hg : τM.IsMorOn τP n V g)
    (hf : τN.IsMorOn τM n W f) (hWV : MapsTo f W V) : τN.IsMorOn τP n W (g ∘ f) := by
  have hd : ∀ x ∈ W, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x =
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x)).comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) := fun x hx ↦
    mfderiv_comp x (hg.mdifferentiableAt hn (hWV hx)) (hf.mdifferentiableAt hn hx)
  refine ⟨⟨hg.contMDiffOn.comp hf.contMDiffOn hWV, fun x hx v w ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [hd x hx]
    exact (hg.val_mfderiv (f x) (hWV hx) _ _).trans (hf.val_mfderiv x hx v w)
  · rw [hd x hx]
    exact ((hg.isFutureTimelike_iff hn (hWV hx)).2
      ((hf.isFutureTimelike_iff hn hx).2 (τN.isFutureTimelike_field x))).2

/-- `Geometry.isMor_congr`. -/
theorem congr {g : N → M} (h : τN.IsMorOn τM n W f) (hfg : EqOn f g W) : τN.IsMorOn τM n W g := by
  have key : ∀ x ∈ W, (g x = f x ∧ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x : E →L[ℝ] E') =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x) := fun x hx ↦
    ⟨(hfg hx).symm, Filter.EventuallyEq.mfderiv_eq (f₁ := g) (f := f)
      (eventually_of_mem (W.isOpen.mem_nhds hx) fun y hy ↦ (hfg hy).symm)⟩
  have hval : ∀ (y z : M) (a b : E'), y = z → gM.form y a b = gM.form z a b := by
    rintro y _ a b rfl; rfl
  have hfield : ∀ (y z : M) (a : E'), y = z →
      gM.form y (τM.field y) a = gM.form z (τM.field z) a := by rintro y _ a rfl; rfl
  refine ⟨⟨h.contMDiffOn.congr fun x hx ↦ (hfg hx).symm, fun x hx v w ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := key x hx
    change gM.form (g x) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x : E →L[ℝ] E') v)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x : E →L[ℝ] E') w) = _
    rw [h2, hval _ _ _ _ h1]
    exact h.val_mfderiv x hx v w
  · obtain ⟨h1, h2⟩ := key x hx
    change gM.form (g x) (τM.field (g x))
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x : E →L[ℝ] E') (τN.field x)) < 0
    rw [h2, hfield _ _ _ h1]
    exact h.val_field_neg x hx

/-- `Geometry.isMor_corestrict_iff`, for the restricted metric `gM.restrict V`: a map into the open
subset `V` of `M` is a morphism into `V` exactly when it is one into `M`. -/
theorem corestrict_iff (hn : n ≠ 0) {V : Opens M} {g : N → V} :
    τN.IsMorOn (τM.restrict V) n W g ↔ τN.IsMorOn τM n W (Subtype.val ∘ g) := by
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n g W ↔
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n (Subtype.val ∘ g) W :=
    forall₂_congr fun x hx ↦
      ⟨fun h ↦ (contMDiffAt_opens_val_comp_iff.2
          (h.contMDiffAt (W.isOpen.mem_nhds hx))).contMDiffWithinAt,
        fun h ↦ (contMDiffAt_opens_val_comp_iff.1
          (h.contMDiffAt (W.isOpen.mem_nhds hx))).contMDiffWithinAt⟩
  have key : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') n g W → ∀ x ∈ W, ∀ v : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Subtype.val ∘ g) x v : E') = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x v :=
    fun h x hx v ↦ mfderiv_opens_val_comp
      (((h x hx).contMDiffAt (W.isOpen.mem_nhds hx)).mdifferentiableAt hn) v
  constructor
  · intro h
    refine ⟨⟨hc.1 h.contMDiffOn, fun x hx v w ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change gM.form (g x).1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Subtype.val ∘ g) x v : E')
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Subtype.val ∘ g) x w : E') = _
      rw [key h.contMDiffOn x hx, key h.contMDiffOn x hx]
      exact h.val_mfderiv x hx v w
    · change gM.form (g x).1 (τM.field (g x).1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (Subtype.val ∘ g) x (τN.field x) : E') < 0
      rw [key h.contMDiffOn x hx]
      exact h.val_field_neg x hx
  · intro h
    have hg := hc.2 h.contMDiffOn
    refine ⟨⟨hg, fun x hx v w ↦ ?_⟩, fun x hx ↦ ?_⟩
    · change gM.form (g x).1 (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x v : E')
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x w : E') = _
      rw [← key hg x hx, ← key hg x hx]
      exact h.val_mfderiv x hx v w
    · change gM.form (g x).1 (τM.field (g x).1)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') g x (τN.field x) : E') < 0
      rw [← key hg x hx]
      exact h.val_field_neg x hx

variable (τM n) in
/-- `Geometry.isMor_val`: the inclusion of an open subset is a morphism. -/
theorem val (hn : n ≠ 0) (V : Opens M) (V' : Opens V) :
    (τM.restrict V).IsMorOn τM n V' (Subtype.val : V → M) :=
  (corestrict_iff hn (g := _root_.id)).1 (IsMorOn.id (τM.restrict V) n V')

/-- `Geometry.IsMor.restrict`, with its converse: a morphism on `W` is a morphism of the manifold
`W`. -/
theorem restrict_iff (hn : n ≠ 0) :
    τN.IsMorOn τM n W f ↔ (τN.restrict W).IsMorOn τM n ⊤ (fun y : W ↦ f y) := by
  refine ⟨fun h ↦ h.comp hn (val τN n hn W ⊤) fun x _ ↦ x.2, fun h ↦ ?_⟩
  have hc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') n (fun y : W ↦ f y) := contMDiffOn_univ.1 h.contMDiffOn
  exact (isMorOn_iff hn).2 ⟨(Metric.isIsometricOn_iff hn).2
    ⟨⟨hc.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn), fun x ↦ h.val_mfderiv x trivial⟩, hc⟩,
    fun x ↦ h.val_field_neg x trivial⟩

section EqualDimension

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (hdim : Module.finrank ℝ E = Module.finrank ℝ E')
include hdim

theorem isLocalHomeomorph (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) :
    IsLocalHomeomorph (fun y : W ↦ f y) :=
  (h.isIsometricMap hn).isLocalHomeomorph hdim

/-- `Geometry.isEMorphismOn_of_isMor`: **a morphism is an abstract morphism of the causalities** of
the two metrics, on `W`. -/
theorem isEMorphismOn (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) :
    Causal.IsEMorphismOn τN.causality τM.causality W f where
  continuousOn := h.contMDiffOn.continuousOn
  isOpen_image V hV := by
    have h1 := (h.isLocalHomeomorph hdim hn).isOpenMap _
      (V.isOpen.preimage (continuous_subtype_val (p := (· ∈ W))))
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hV hx⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x.1, hx, rfl⟩
  map_le V U hV hVU x y hxy := by
    have hx := hV (τN.causality.le_mem_left hxy)
    have hy := hV (τN.causality.le_mem_right hxy)
    exact (h.isIsometricMap hn).le_map (h.preservesTimeOrientation hn) (x := ⟨x, hx⟩)
      (y := ⟨y, hy⟩) (U := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) V)
      (fun z hz ↦ hVU hz)
      ((τN.precausality_le_iff_restrict W hV ⟨x, hx⟩ ⟨y, hy⟩).1 hxy)
  map_lt V U hV hVU x y hxy := by
    have hx := hV (τN.causality.lt_mem_left hxy)
    have hy := hV (τN.causality.lt_mem_right hxy)
    exact (h.isIsometricMap hn).lt_map (h.preservesTimeOrientation hn) (x := ⟨x, hx⟩)
      (y := ⟨y, hy⟩) (U := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ W))) V)
      (fun z hz ↦ hVU hz)
      ((τN.precausality_lt_iff_restrict W hV ⟨x, hx⟩ ⟨y, hy⟩).1 hxy)
  locally x hx := by
    obtain ⟨e, hxe, he⟩ := h.isLocalHomeomorph hdim hn ⟨x, hx⟩
    have hle : Causal.imageOpens (⟨e.source, e.open_source⟩ : Opens W) ≤ W := Causal.imageOpens_le _
    set V : Opens N := Causal.imageOpens (⟨e.source, e.open_source⟩ : Opens W) with hV
    have hinj : InjOn f V := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      refine congrArg Subtype.val (e.injOn ha hb ?_)
      rw [← he]
      exact hab
    have hm := h.mono hle
    refine ⟨V, hle, ⟨⟨x, hx⟩, hxe, rfl⟩, hinj, fun V' hV' U hU y hy z hz ↦ ?_⟩
    have h1 := (hm.isIsometricMap hn).rel_iff hdim (hm.preservesTimeOrientation hn)
      (fun a b hab ↦ Subtype.ext (hinj a.2 b.2 hab)) (x := ⟨y, hV' hy⟩) (y := ⟨z, hV' hz⟩)
      (U := Causal.preimageOpens (continuous_subtype_val (p := (· ∈ V))) V') (W := U) (by
        rw [hU]
        ext w
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, hV' ha⟩, ha, rfl⟩
        · rintro ⟨a, ha, rfl⟩; exact ⟨a.1, ha, rfl⟩)
    exact ⟨(τN.precausality_le_iff_restrict V hV' ⟨y, hV' hy⟩ ⟨z, hV' hz⟩).trans h1.1,
      (τN.precausality_lt_iff_restrict V hV' ⟨y, hV' hy⟩ ⟨z, hV' hz⟩).trans h1.2⟩

/-- `Geometry.isMor_inv`: **the inverse of an injective morphism is a morphism**, on the image. -/
theorem inv [Nonempty N] [IsManifold 𝓘(ℝ, E) n N] [IsManifold 𝓘(ℝ, E') n M]
    (h : τN.IsMorOn τM n W f) (hn : n ≠ 0) (hinj : InjOn f W) :
    τM.IsMorOn τN n ((h.isEMorphismOn hdim hn).imageOpens W le_rfl) (invFunOn f W) := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hs : LeftInvOn (invFunOn f W) f W := hinj.leftInvOn_invFunOn
  set s := invFunOn f W with hsdef
  have hform : ∀ (y z : N) (a b : E), y = z → gN.form y a b = gN.form z a b := by
    rintro y _ a b rfl; rfl
  have hfield : ∀ (y z : N) (a : E), y = z →
      gN.form y (τN.field y) a = gN.form z (τN.field z) a := by rintro y _ a rfl; rfl
  have key : ∀ x ∈ W, ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) n s (f x) ∧ ∀ a : E', ∃ v : E,
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v : E') = a ∧
        (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) s (f x) a : E) = v := by
    intro x hx
    let A : E →L[ℝ] E' := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
    have hA : Injective (A : E →ₗ[ℝ] E') := h.mfderiv_injective hx
    let L : E ≃L[ℝ] E' :=
      (LinearEquiv.ofInjectiveOfFinrankEq (A : E →ₗ[ℝ] E') hA hdim).toContinuousLinearEquiv
    have hL : ∀ v, L v = A v := fun v ↦ rfl
    have h1 : ContMDiffAt 𝓘(ℝ, E') 𝓘(ℝ, E) n s (f x) :=
      contMDiffAt_of_leftInvOn hn hx (h.contMDiffAt hx) L (by ext v; rfl) hs
    refine ⟨h1, fun a ↦ ⟨L.symm a, ?_, ?_⟩⟩
    · exact (hL _).symm.trans (L.apply_symm_apply a)
    · have h2 := mfderiv_comp x (h1.mdifferentiableAt hn) (h.mdifferentiableAt hn hx)
      have h3 : (s ∘ f) =ᶠ[𝓝 x] _root_.id := eventually_of_mem (W.isOpen.mem_nhds hx) hs
      have h4 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (s ∘ f) x : E →L[ℝ] E) = .id ℝ E :=
        h3.mfderiv_eq.trans mfderiv_id
      have h5 := congrArg (fun B : E →L[ℝ] E ↦ B (L.symm a)) (h2.symm.trans h4)
      have h6 : A (L.symm a) = a := (hL _).symm.trans (L.apply_symm_apply a)
      refine Eq.trans ?_ h5
      exact congrArg (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) s (f x) : E' →L[ℝ] E) h6.symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1.contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩ a b
    obtain ⟨v, hv, hv'⟩ := (key x hx).2 a
    obtain ⟨w, hw, hw'⟩ := (key x hx).2 b
    change gN.form (s (f x)) (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) s (f x) a : E)
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) s (f x) b : E) = gM.form (f x) a b
    rw [hv', hw', hform _ _ _ _ (hs hx), ← hv, ← hw]
    exact (h.val_mfderiv x hx v w).symm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hv'⟩ := (key x hx).2 (τM.field (f x))
    change gN.form (s (f x)) (τN.field (s (f x)))
      (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) s (f x) (τM.field (f x)) : E) < 0
    rw [hv', hfield _ _ _ (hs hx)]
    refine ((h.isFutureTimelike_iff hn hx (v := v)).1 ?_).2
    have h1 := τM.isFutureTimelike_field (f x)
    rwa [← hv] at h1

end EqualDimension

end IsMorOn

end TimeOrientation

end Lorentz
