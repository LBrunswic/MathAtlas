import Lorentz.C0Curves
import Lorentz.IsometricEmbedding
import Lorentz.SmoothCausal.TimelikeSlabs

/-!
# Sbierski's extensions of a Lorentzian manifold, and the timelike curve that leaves it

Target T-loc-c0-extension (`programme/roadmap.toml`; layer 3, model C0), part 1. Certified (Sbierski, arXiv 1507.00601, § 2.3,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`):

* **`schwdef:extension`** — Definition 2.15, `:403–411`: `Lorentz.TimeOrientation.IsCkExtension`, `IsCkExtendible`, `IsCkInextendible`.
* **`schwlem:ExtensionLemma`** — Lemma 2.17, `:425–428`: `Lorentz.TimeOrientation.IsCkExtension.exists_timelikeCurve_leaving`.

The standing assumptions are at `:228` (Hausdorff, second countable, dimension at least 2, smooth) and `:401`: « In the following we will tacitly
assume that all manifolds are connected. » Definition 2.15:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a smooth metric $g$. (1) Let $k \in \N$. A \emph{$C^k$-extension of
> $(M,g)$} is a smooth isometric embedding $\iota : M \hookrightarrow \tilde{M}$ of $M$ into a proper subset\footnote{Since
> we have tacitly assumed that all manifolds are connected, this implies $\overline{\iota(M)} \setminus \iota(M) \neq
> \emptyset$.} of a Lorentzian manifold $(\tilde{M}, \tilde{g})$, where $\tilde{M}$ is of the same dimension as $M$, and
> $\tilde{g}$ is a $C^k$-regular metric. By slight abuse of terminology, we sometimes also call $\tilde{M}$ the extension of
> $M$. (2) The Lorentzian manifold $(M,g)$ is called \emph{$C^k$-extendible} if, and only if, there exists a $C^k$-extension
> of $(M,g)$. Otherwise, $(M,g)$ is called \emph{$C^k$-inextendible}.

Lemma 2.17:

> Let $(M,g)$ be a time-oriented Lorentzian manifold with a smooth metric, let $k \in \N$, and let $\iota : M \hookrightarrow
> \tilde{M}$ be a $C^k$-extension of $(M,g)$. Then, there exists a timelike curve $\tilde{\gamma} : [0,1] \to \tilde{M}$ such
> that $\tilde{\gamma}\big([0,1)\big) \subseteq \iota(M)$ and $\tilde{\gamma}(1) \in \tilde{M}\setminus \iota(M)$.

The declarations:

* Def 2.15 (1): `TimeOrientation.IsCkExtension τ g̃ k ι`, clause by clause, for given `M̃`, `g̃`, `ι`; `CkExtension τ k`, the same with `M̃`, `g̃`,
  `ι` as data. **No time orientation of `M̃`** is asked. Def 2.15 (2): `IsCkExtendible`, `IsCkInextendible`.
  The footnote: `IsCkExtension.closure_range_diff_nonempty`.
* Lemma 2.17: `TimeOrientation.IsCkExtension.exists_timelikeCurve_leaving`, with a timelike curve of Definition 2.1; `CkExtension.exists_timelikeCurve_leaving`.
  It is the case `O = ι(M)` of `Metric.exists_timelikeCurve_leaving_of_isOpen`: a proper non-empty open `O` of a connected manifold with a
  continuous metric, time-orientable or not.
* The proof is Sbierski's. The neighbourhood `Ũ` with a time orientation is `Metric.exists_nhds_timeOrientation`.
* The ladder's `has_chronal_neighbour` (`Causal.Causality.HasChronalNeighbourEverywhere`): it is a property of a causality, so of a
  time-oriented metric. `Metric.exists_nhds_hasChronalNeighbourEverywhere`: every point of `M̃` has a neighbourhood with a time orientation
  that has it. If `M̃` has a time orientation, it has the property itself: `TimeOrientation.causality_hasChronalNeighbourEverywhere`.
* `IsCkExtension.isSpacetimeExtension_or_dual`: if `M̃` is time-oriented, an extension is one of lean-causal
  (`Causal.IsSpacetimeExtension`), for this orientation or the opposite one.

## Hypothesis checklist

| paper | here |
|---|---|
| `(M, g)` time-oriented, `g` smooth | ✓ carried: `τ`, `isCkMetric_source` |
| `M`, `M̃` smooth, Hausdorff, second countable, of dimension at least 2 (`:228`) | ✓ carried: `IsSettingManifold` |
| `M`, `M̃` connected (`:401`) | ✓ carried; connected spaces are non-empty |
| `ι` a smooth isometric embedding | ✓ carried: smooth, a topological embedding, `ι^* g̃ = g`; that `dι` is injective follows (`IsCkExtension.mfderiv_injective`) |
| `ι(M)` a proper subset | ✓ carried |
| the same dimension | ✓ carried; the model spaces may differ |
| `g̃` of class C^k, `k ∈ ℕ` | ✓ carried; `k = ∞` is allowed too |
| `M̃` not asked to be time-orientable (`:417`) | ✓ carried |

## SCOPE (disclosed)

* A connected space is non-empty, here and in mathlib. For `M = ∅` the lemma is false.
* The time orientation `τ` of `M` is an argument of the definitions, as printed, and enters none of the conditions.
* `CkExtension τ k` takes `M̃` in the universe of `M`, and its model space in the universe of the model space of `M`. This is no restriction:
  `IsCkExtension.isCkExtendible`, `IsCkInextendible.not_isCkExtension` (`C0Extension/Universe.lean`).
* The time orientations of `M` are continuous timelike fields, the metric of `M̃` is asked C^k on the smooth manifold `M̃`.
* Remark 2.16 (2), that one can ask a time orientation of `M̃` without loss, is not proved; nothing here uses it.
* `Metric.exists_timelikeCurve_leaving_of_isOpen` is for timelike curves piecewise of class C^n, `n ≠ 0`; the paper's are `n = ∞`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Lorentz

universe u v u' v'

/-! ## 1. Timelike curves of an open subset -/

section Opens

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  {U : Opens M} {c : ℝ → U} {J : Set ℝ} {t : ℝ} {n : ℕ∞ω}

theorem contMDiffOn_curve_opens_iff : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n (fun t ↦ (c t).1) J ↔ ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) n c J :=
  forall₂_congr fun _ _ ↦ ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

theorem mdifferentiableWithinAt_curve_opens_iff :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t ↦ (c t).1) J t ↔ MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t :=
  mdifferentiableWithinAt_iff.trans <| (and_congr IsEmbedding.subtypeVal.continuousWithinAt_iff.symm Iff.rfl).trans
    mdifferentiableWithinAt_iff.symm

/-- The velocity in `U` of a curve of `U` is its velocity in `M`. -/
theorem Metric.velocityOn_opens : (Metric.velocityOn (E := E) (fun t ↦ (c t).1) J t : E) = Metric.velocityOn (E := E) c J t := by
  unfold Metric.velocityOn mfderivWithin
  by_cases h : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c J t
  · rw [if_pos h, if_pos (mdifferentiableWithinAt_curve_opens_iff.2 h)]; rfl
  · rw [if_neg h, if_neg (mt mdifferentiableWithinAt_curve_opens_iff.1 h)]; rfl

variable [IsManifold 𝓘(ℝ, E) 1 M]

/-- **A timelike curve of the Lorentzian manifold `(U, g|_U)` is one of `(M, g)`** (Sbierski's Definition 2.1). No time orientation. -/
theorem Metric.IsPiecewiseTimelikeCurve.opens_val {g : Metric E M} {I : Set ℝ} (h : (g.restrict U).IsPiecewiseTimelikeCurve n I c) :
    g.IsPiecewiseTimelikeCurve n I fun t ↦ (c t).1 where
  ordConnected := h.ordConnected
  nontrivial := h.nontrivial
  piecewise := ⟨fun t ht r hr hrt ↦ (h.piecewise.left t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, contMDiffOn_curve_opens_iff.2 ha.2⟩,
    fun t ht r hr hrt ↦ (h.piecewise.right t ht r hr hrt).imp fun _ ha ↦ ⟨ha.1, contMDiffOn_curve_opens_iff.2 ha.2⟩⟩
  timelike s hs hd := by
    have h1 := h.timelike s hs (mdifferentiableWithinAt_curve_opens_iff.1 hd)
    exact (iff_of_eq (congrArg (fun q : E ↦ g.IsTimelike (x := (c s).1) q) Metric.velocityOn_opens)).2 h1
  corner s hs h1 h2 h3 := by
    have eL : (leftVelocity (E := E) (fun t ↦ (c t).1) I s : E) = leftVelocity (E := E) c I s := Metric.velocityOn_opens
    have eR : (rightVelocity (E := E) (fun t ↦ (c t).1) I s : E) = rightVelocity (E := E) c I s := Metric.velocityOn_opens
    have key : ∀ v w v' w' : E, v = v' → w = w' →
        (g.IsTimelike (x := (c s).1) v' ∧ g.IsTimelike (x := (c s).1) w' ∧
          w' ∈ connectedComponentIn {v : E | g.IsTimelike (x := (c s).1) v} v') →
        g.IsTimelike (x := (c s).1) v ∧ g.IsTimelike (x := (c s).1) w ∧
          w ∈ connectedComponentIn {v : E | g.IsTimelike (x := (c s).1) v} v := by
      rintro v w _ _ rfl rfl h; exact h
    exact key _ _ _ _ eL eR (h.corner s hs h1 h2 fun h4 ↦ h3 (eL.trans (Eq.trans h4 eR.symm)))

end Opens

/-! ## 2. A time orientation near a point -/

section Local

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Every point of a Lorentzian manifold with a continuous metric has a time-oriented neighbourhood**: extend a timelike vector. -/
theorem Metric.exists_nhds_timeOrientation (g : Metric E M) (p : M) :
    ∃ U : Opens M, p ∈ U ∧ Nonempty (TimeOrientation (g.restrict U)) := by
  obtain ⟨t, ht, -⟩ := g.signature p
  let e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : M → Type _) p
  let w : E := (e ⟨p, t⟩).2
  let X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x := fun x ↦ e.symm x w
  have hX : ContinuousOn (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) e.baseSet :=
    e.continuousOn_symm_prodMk_left.congr fun x hx ↦ e.mk_symm hx w
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hXp : X p = t := by
    change e.symm p (e ⟨p, t⟩).2 = t
    exact e.symm_apply_apply_mk hp t
  have hc : ContinuousOn (fun x ↦ g.val x (X x) (X x)) e.baseSet := by
    refine continuousOn_iff_continuous_restrict.2 ?_
    have h1 := continuousOn_iff_continuous_restrict.1 hX
    exact continuous_of_trivial_bundle (M := M) (b := fun x : e.baseSet ↦ x.1)
      (Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (E₁ := TangentSpace 𝓘(ℝ, E)) (E₂ := TangentSpace 𝓘(ℝ, E)) (E₃ := Bundle.Trivial M ℝ)
        (b := fun x : e.baseSet ↦ x.1) (ψ := fun x ↦ g.val x.1)
        ((contMDiff_zero_iff.1 g.contMDiff_zero).comp continuous_subtype_val) h1 h1)
  have hU : IsOpen (e.baseSet ∩ (fun x ↦ g.val x (X x) (X x)) ⁻¹' Iio 0) := hc.isOpen_inter_preimage e.open_baseSet isOpen_Iio
  refine ⟨⟨_, hU⟩, ⟨hp, ?_⟩, ⟨⟨fun x ↦ X x.1, ?_, fun x ↦ x.2.2⟩⟩⟩
  · change g.val p (X p) (X p) < 0
    rw [hXp]; exact ht
  · refine (contMDiff_zero_iff (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E).tangent)).1 fun x ↦ (contMDiffAt_field_opens X 0 x).2 ?_
    exact (contMDiffOn_zero_iff.2 hX).contMDiffAt (e.open_baseSet.mem_nhds x.2.1)

/-- **The ladder's `has_chronal_neighbour` near every point**, for a continuous metric that need not be time-orientable: some
neighbourhood `U` of `p` has a time orientation whose causality has a chronal neighbour at every point. -/
theorem Metric.exists_nhds_hasChronalNeighbourEverywhere (g : Metric E M) (p : M) :
    ∃ U : Opens M, p ∈ U ∧ ∃ σ : TimeOrientation (g.restrict U), σ.causality.HasChronalNeighbourEverywhere := by
  obtain ⟨U, hp, ⟨σ⟩⟩ := g.exists_nhds_timeOrientation p
  exact ⟨U, hp, σ, σ.causality_hasChronalNeighbourEverywhere⟩

/-! ## 3. A timelike curve leaves every proper open set -/

/-- A future-directed timelike curve over `[0, 1]` from a point of an open `O` to a point outside `O`, cut at its first time outside
`O` and reparametrised over `[0, 1]`. -/
theorem TimeOrientation.IsPiecewiseTimelike.exists_leaving {g : Metric E M} {σ : TimeOrientation g} {n : ℕ∞ω} (hn : n ≠ 0) {c : ℝ → M}
    (hc : σ.IsPiecewiseTimelike n (Icc 0 1) c) {O : Set M} (hO : IsOpen O) (h0 : c 0 ∈ O) (h1 : c 1 ∉ O) :
    ∃ γ : ℝ → M, σ.IsPiecewiseTimelike n (Icc 0 1) γ ∧ MapsTo γ (Ico 0 1) O ∧ γ 1 ∉ O := by
  have hcp : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' Oᶜ) := isCompact_Icc.of_isClosed_subset
    ((hc.continuousOn hn).preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl) inter_subset_left
  obtain ⟨s, ⟨hs, hsO⟩, hmin⟩ := hcp.exists_isLeast ⟨1, by simp, h1⟩
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 fun h ↦ hsO (h ▸ h0)
  have h2 := (hc.mono (Icc_subset_Icc le_rfl hs.2) ordConnected_Icc).comp_affine hn hs0 0
  have h3 : (fun r ↦ s * r + 0) ⁻¹' Icc 0 s = Icc (0 : ℝ) 1 := by
    ext r
    simp only [mem_preimage, mem_Icc, add_zero]
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h4, h5⟩; exact ⟨by positivity, by nlinarith⟩
  rw [h3] at h2
  refine ⟨_, h2, fun r hr ↦ ?_, by simpa using hsO⟩
  by_contra hn'
  have h4 := hmin ⟨⟨by nlinarith [hr.1], by nlinarith [hr.2, hs.2]⟩, hn'⟩
  nlinarith [hr.2]

/-- **A timelike curve leaves every proper non-empty open set `O`** of a connected manifold with a continuous Lorentzian metric, which
need not be time-orientable: `γ([0, 1)) ⊆ O` and `γ(1) ∉ O`. -/
theorem Metric.exists_timelikeCurve_leaving_of_isOpen [PreconnectedSpace M] (g : Metric E M) {n : ℕ∞ω} (hn : n ≠ 0)
    [IsManifold 𝓘(ℝ, E) n M] {O : Set M} (hO : IsOpen O) (hne : O.Nonempty) (hne' : O ≠ univ) :
    ∃ γ : ℝ → M, g.IsPiecewiseTimelikeCurve n (Icc 0 1) γ ∧ MapsTo γ (Ico 0 1) O ∧ γ 1 ∉ O := by
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨hne, hne'⟩
  have hpO : p ∉ O := (hO.frontier_eq ▸ hp).2
  obtain ⟨U, hpU, ⟨τ⟩⟩ := g.exists_nhds_timeOrientation p
  let O' : Set U := Subtype.val ⁻¹' O
  have hO' : IsOpen O' := hO.preimage continuous_subtype_val
  -- it is enough to find in `U` a timelike curve from a point of `O` to a point outside `O`
  have key : ∀ (σ : TimeOrientation (g.restrict U)) (x y : U), x ∈ O' → y ∉ O' → σ.causality.lt ⊤ x y →
      ∃ γ : ℝ → M, g.IsPiecewiseTimelikeCurve n (Icc 0 1) γ ∧ MapsTo γ (Ico 0 1) O ∧ γ 1 ∉ O := by
    intro σ x y hx hy hxy
    obtain ⟨c, hc, -, rfl, rfl⟩ := (TimeOrientation.causality_lt_iff_exists_curveOn_Icc hn zero_lt_one).1 hxy
    obtain ⟨γ, h1, h2, h3⟩ := hc.exists_leaving hn hO' hx hy
    exact ⟨fun t ↦ (γ t).1, ((Metric.isPiecewiseTimelikeCurve_iff σ hn).2
      ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, .inl h1⟩).opens_val, h2, h3⟩
  obtain ⟨q, -, hq⟩ := τ.causality_chronalPastNeighbours ⊤ ⟨p, hpU⟩ trivial
  by_cases hqO : q ∈ O'
  · exact key τ q _ hqO hpO hq
  · have hcl : (⟨p, hpU⟩ : U) ∈ closure O' := by
      have h1 := U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val O
      exact h1 ▸ (frontier_subset_closure hp : p ∈ closure O)
    obtain ⟨r, hr, hrO⟩ := mem_closure_iff.1 hcl _ (τ.causality.isOpen_lt_right ⊤ q) hq
    exact key τ.reverse r q hrO hqO (by rw [TimeOrientation.reverse_causality]; exact hr)

end Local

/-! ## 4. Definition 2.15 -/

/-- The standing assumptions of the paper on a manifold `M` modelled on `E` (`InexSchwarzschild2.tex:228`): smooth, Hausdorff, second countable, of
dimension at least two. -/
structure IsSettingManifold (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type v) [TopologicalSpace M]
    [ChartedSpace E M] : Prop where
  smooth : IsManifold 𝓘(ℝ, E) ∞ M
  t2 : T2Space M
  secondCountable : SecondCountableTopology M
  two_le_finrank : 2 ≤ finrank ℝ E

theorem IsSettingManifold.finiteDimensional {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type v} [TopologicalSpace M]
    [ChartedSpace E M] (h : IsSettingManifold E M) : FiniteDimensional ℝ E :=
  Module.finite_of_finrank_pos (by have := h.two_le_finrank; omega)

section Def

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {E' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {M : Type v'} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') 1 M]
  {gN : Metric E N} {gM : Metric E' M} {ι : N → M} {k : ℕ∞}

/-- **Sbierski 1507.00601, Definition 2.15 (1)**: `ι : N → M` is a **C^k-extension** of the time-oriented Lorentzian manifold
`(N, gN)` with a smooth metric: a smooth isometric embedding onto a proper subset of a Lorentzian manifold `(M, gM)` of the same dimension, with
`gM` of class C^k. Both manifolds are connected. No time orientation of `(M, gM)` is asked. -/
structure TimeOrientation.IsCkExtension (_τ : TimeOrientation gN) (gM : Metric E' M) (k : ℕ∞) (ι : N → M) : Prop where
  setting_source : IsSettingManifold E N
  connected_source : ConnectedSpace N
  /-- The metric of `N` is smooth. -/
  isCkMetric_source : gN.IsCkMetric ∞
  setting : IsSettingManifold E' M
  connected : ConnectedSpace M
  /-- `ι` is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ ι
  /-- `ι` is an embedding. -/
  isEmbedding : IsEmbedding ι
  /-- `ι` is isometric: `ι^* gM = gN`. -/
  val_mfderiv : ∀ (x : N) (v w : TangentSpace 𝓘(ℝ, E) x),
    gM.val (ι x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x w) = gN.val x v w
  /-- `ι(N)` is a proper subset of `M`. -/
  range_ne_univ : range ι ≠ univ
  /-- `M` has the dimension of `N`. -/
  finrank_eq : finrank ℝ E = finrank ℝ E'
  /-- `gM` is of class C^k. -/
  isCkMetric : gM.IsCkMetric k

namespace TimeOrientation.IsCkExtension

variable {τ : TimeOrientation gN} (h : τ.IsCkExtension gM k ι)
include h

theorem isIsometricMap : gN.IsIsometricMap gM ι := ⟨h.contMDiff.of_le (by simp), h.val_mfderiv⟩

/-- `ι` is an immersion. -/
theorem mfderiv_injective (x : N) : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') ι x) := h.isIsometricMap.mfderiv_injective x

/-- `ι` is an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding ι :=
  haveI := h.setting_source.finiteDimensional
  haveI := h.setting.finiteDimensional
  h.isIsometricMap.isOpenEmbedding h.finrank_eq h.isEmbedding.injective

/-- **The footnote of Definition 2.15**: the closure of `ι(N)` is not `ι(N)`. -/
theorem closure_range_diff_nonempty : (closure (range ι) \ range ι).Nonempty := by
  haveI := h.connected_source
  haveI := h.connected
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.2 ⟨range_nonempty ι, h.range_ne_univ⟩
  exact ⟨p, h.isOpenEmbedding.isOpen_range.frontier_eq ▸ hp⟩

/-- A C^k-extension is a C^l-extension for `l ≤ k`. -/
theorem of_le {l : ℕ∞} (hl : l ≤ k) : τ.IsCkExtension gM l ι :=
  { h with isCkMetric := h.isCkMetric.of_le (by exact_mod_cast hl) }

/-- **Sbierski 1507.00601, Lemma 2.17**: there is a timelike curve `γ : [0, 1] → M` of the extension, in the sense of Definition 2.1, with
`γ([0, 1)) ⊆ ι(N)` and `γ(1) ∉ ι(N)`. The extension need not be time-orientable. -/
theorem exists_timelikeCurve_leaving :
    ∃ γ : ℝ → M, gM.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) γ ∧ γ '' Ico 0 1 ⊆ range ι ∧ γ 1 ∈ (range ι)ᶜ := by
  haveI := h.connected_source
  haveI := h.connected
  haveI := h.setting.smooth
  obtain ⟨γ, h1, h2, h3⟩ := gM.exists_timelikeCurve_leaving_of_isOpen (n := ∞) (by simp) h.isOpenEmbedding.isOpen_range
    (range_nonempty ι) h.range_ne_univ
  exact ⟨γ, h1, h2.image_subset, h3⟩

/-- **For a time orientation `σ` of `M`**, `ι` is an extension of spacetimes in lean-causal's sense, for `σ` or for the opposite
orientation. -/
theorem isSpacetimeExtension_or_dual [Nonempty N] (σ : TimeOrientation gM) :
    Causal.IsSpacetimeExtension τ.causality σ.causality ι ∨ Causal.IsSpacetimeExtension τ.causality σ.causality.dual ι :=
  haveI := h.connected_source
  haveI := h.setting_source.finiteDimensional
  haveI := h.setting.finiteDimensional
  h.isIsometricMap.isSpacetimeExtension_or_dual h.finrank_eq h.isEmbedding.injective h.range_ne_univ τ σ

end TimeOrientation.IsCkExtension

/-- **A C^k-extension of `(N, gN)`** (Definition 2.15 (1)), with the manifold `M̃`, its metric `g̃` and the embedding `ι` as data. -/
structure CkExtension (τ : TimeOrientation gN) (k : ℕ∞) where
  /-- The model space of `M̃`. -/
  model : Type u
  [normed : NormedAddCommGroup model]
  [normedSpace : NormedSpace ℝ model]
  /-- The manifold `M̃`. -/
  carrier : Type v
  [top : TopologicalSpace carrier]
  [charted : ChartedSpace model carrier]
  [man1 : IsManifold 𝓘(ℝ, model) 1 carrier]
  /-- The metric `g̃`. -/
  metric : Metric model carrier
  /-- The embedding `ι`. -/
  emb : N → carrier
  isCkExtension : τ.IsCkExtension metric k emb

attribute [instance] CkExtension.normed CkExtension.normedSpace CkExtension.top CkExtension.charted CkExtension.man1

/-- **Definition 2.15 (2)**: `(N, gN)` is **C^k-extendible**. -/
def TimeOrientation.IsCkExtendible (τ : TimeOrientation gN) (k : ℕ∞) : Prop := Nonempty (CkExtension τ k)

/-- **Definition 2.15 (2)**: `(N, gN)` is **C^k-inextendible**. -/
def TimeOrientation.IsCkInextendible (τ : TimeOrientation gN) (k : ℕ∞) : Prop := ¬ τ.IsCkExtendible k

/-- **Lemma 2.17**, for the bundled extensions. -/
theorem CkExtension.exists_timelikeCurve_leaving {τ : TimeOrientation gN} (X : CkExtension τ k) :
    ∃ γ : ℝ → X.carrier, X.metric.IsPiecewiseTimelikeCurve ∞ (Icc 0 1) γ ∧ γ '' Ico 0 1 ⊆ range X.emb ∧ γ 1 ∈ (range X.emb)ᶜ :=
  X.isCkExtension.exists_timelikeCurve_leaving

/-- C^l-inextendible implies C^k-inextendible for `l ≤ k`: C⁰-inextendible is the strongest. -/
theorem TimeOrientation.IsCkInextendible.of_le {τ : TimeOrientation gN} {l : ℕ∞} (h : τ.IsCkInextendible l) (hl : l ≤ k) :
    τ.IsCkInextendible k :=
  fun ⟨X⟩ ↦ h ⟨{ X with isCkExtension := X.isCkExtension.of_le hl }⟩

end Def

end Lorentz
