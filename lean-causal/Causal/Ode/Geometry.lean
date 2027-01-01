import Causal.Ode.GeometryStructure
import Causal.Ode.Solutions
import Causal.CBG.ShortGeometry

/-!
# The solutions of an ordinary differential equation are a rigid geometry with the restart property

Target `T-loc-ode-maximal`, second file. No label of `ETT.tex` is marked. It is Theorem `thm:ode-maximal` (1) of the lecture notes
(`lectures/ett/14-ode.tex`):

> The $f$-structures and their morphisms (Definition `def:ode-geometry`) are a geometry (Definition `def:geometry`). It is rigid
> (Definition `def:rigid`) and has the restart property (Definition `def:restart`).

* `Ode.geometry F : Causal.CBG.ShortGeometry`, with the structures `Ode.Structure F`, the causality pulled back from the time-like line, and the
  morphisms `Ode.Structure.IsMor`.
* `Ode.geometry_rigid`: rigid; `Ode.Structure.IsMor.eqOn` is stronger, two morphisms equal at one point are equal. Time is used, not the
  equation.
* `Ode.geometry_restartFuture`, `Ode.geometry_restartPast`: the restart property, from the uniqueness of Cauchy and Lipschitz
  (`Ode.Solution.eqOn`); both from `Ode.Structure.IsMor.exists_restart`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: not separable; complete only for the restart |
| the conditions (3) of a geometry, for `M` globally hyperbolic with a countable basis | ⚠ weakened: they hold for all connected Hausdorff `M` with a structure |
| the condition (4), size | ✓ by `Structure.secondCountable`, in which there is no Cauchy surface |
| restart: a common part, corresponding points, the first point of the boundary | ⚠ weakened: neither injectivity, nor the Cauchy surfaces, nor that `p` is the first point are used |

## SCOPE (disclosed)

* `E` and the spaces are in one universe, since `ShortGeometry` asks that the structures on `M : Type u` be a `Type u`.
* The restart is made at once on `τ⁻¹(τ(N))`, and not on a small interval as in the notes: two solutions which are equal at one time are
  equal on the whole common interval.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set Topology Filter Function TopologicalSpace

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The structure induced by an open embedding. -/
def Structure.comap {F : Field E} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : Structure F N) (f : M → N)
    (hf : IsOpenEmbedding f) : Structure F M :=
  Structure.of_isSolAt (s.time ∘ f) (s.val ∘ f) (s.isLocalHomeomorph.comp hf.isLocalHomeomorph) fun x =>
    (s.isSolAt (f x)).comap hf.continuous.continuousAt (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)

/-- **Gluing of structures** (`def:geometry` (2)). Neither connectedness nor separation is used. -/
theorem Structure.exists_glue {F : Field E} {Z : Type u} [TopologicalSpace Z] {ι : Type u} (O : ι → Opens Z)
    (s : ∀ i, Structure F (O i)) (hcov : ∀ z, ∃ i, z ∈ O i)
    (hs : ∀ i j, ∃ φ : O i → O j,
      (s i).IsMor (s j) ⟨Subtype.val ⁻¹' (O j : Set Z), (O j).isOpen.preimage continuous_subtype_val⟩ φ ∧
        ∀ x : O i, (x : Z) ∈ O j → (φ x : Z) = x) :
    ∃ t : Structure F Z, ∀ i, (s i).IsMor t ⊤ (Subtype.val : O i → Z) := by
  choose i hi using hcov
  have hφ : ∀ i j (x : O i) (hx : (x : Z) ∈ O j), (s j).time ⟨x, hx⟩ = (s i).time x ∧ (s j).val ⟨x, hx⟩ = (s i).val x := by
    intro i j x hx
    obtain ⟨φ, hφ, he⟩ := hs i j
    have : φ x = ⟨x, hx⟩ := Subtype.ext (he x hx)
    rw [← this]
    exact ⟨hφ.time_eq x hx, hφ.val_eq x hx⟩
  let τ : Z → ℝ := fun z => (s (i z)).time ⟨z, hi z⟩
  let u : Z → E := fun z => (s (i z)).val ⟨z, hi z⟩
  have hτ : ∀ j (x : O j), τ x = (s j).time x := fun j x => (hφ j (i x) x (hi x)).1
  have hu : ∀ j (x : O j), u x = (s j).val x := fun j x => (hφ j (i x) x (hi x)).2
  have hloc : IsLocalHomeomorph τ := by
    refine IsLocalHomeomorph.mk _ fun z => ?_
    obtain ⟨e, hz, he⟩ := (s (i z)).isLocalHomeomorph ⟨z, hi z⟩
    have hO : IsOpenEmbedding (Subtype.val : O (i z) → Z) := (O (i z)).isOpen.isOpenEmbedding_subtypeVal
    haveI : Nonempty (O (i z)) := ⟨⟨z, hi z⟩⟩
    refine ⟨(hO.toOpenPartialHomeomorph _).symm.trans e, ?_, ?_⟩
    · have h1 : (hO.toOpenPartialHomeomorph _).symm z = ⟨z, hi z⟩ :=
        (hO.toOpenPartialHomeomorph _).left_inv (x := ⟨z, hi z⟩) trivial
      rw [OpenPartialHomeomorph.trans_source]
      refine ⟨⟨⟨z, hi z⟩, trivial, rfl⟩, ?_⟩
      rw [mem_preimage, h1]; exact hz
    · intro y hy
      rw [OpenPartialHomeomorph.trans_source] at hy
      obtain ⟨⟨y, -, rfl⟩, -⟩ := hy
      have h1 : (hO.toOpenPartialHomeomorph _).symm y.1 = y := (hO.toOpenPartialHomeomorph _).left_inv (x := y) trivial
      show τ y = e ((hO.toOpenPartialHomeomorph _).symm y.1)
      rw [h1, hτ, he]
  refine ⟨Structure.of_isSolAt τ u hloc fun z => ?_, fun j => ⟨continuous_subtype_val.continuousOn, fun x _ => hτ j x, fun x _ => hu j x⟩⟩
  exact ((s (i z)).isSolAt ⟨z, hi z⟩).map (f := Subtype.val) ((O (i z)).isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq _)
    (Eventually.of_forall fun x => hτ _ x) (Eventually.of_forall fun x => hu _ x)

/-- Each point is a limit of points of its chronological future, and of its chronological past. -/
theorem Structure.mem_closure_Iplus_Iminus {F : Field E} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (s : Structure F M) (x : M) : x ∈ closure (s.causality.Iplus ⊤ {x}) ∧ x ∈ closure (s.causality.Iminus ⊤ {x}) := by
  refine ⟨mem_closure_iff_nhds.2 fun U hU => ?_, mem_closure_iff_nhds.2 fun U hU => ?_⟩
  · obtain ⟨-, -, q, hq, -, h⟩ := s.exists_time_lt_lt hU
    exact ⟨q, hq, Precausality.mem_Iplus_singleton.2 (s.lt_top_iff.2 h)⟩
  · obtain ⟨p, hp, -, -, h, -⟩ := s.exists_time_lt_lt hU
    exact ⟨p, hp, Precausality.mem_Iminus_singleton.2 (s.lt_top_iff.2 h)⟩

/-- The future of an open set is open: near `y ≥ x`, all points are after a point near `x` of a smaller time. -/
theorem Structure.futureOpen {F : Field E} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : Structure F M) :
    s.causality.FutureOpen := fun V => isOpen_iff_mem_nhds.2 <| by
  rintro y ⟨x, hx, hxy⟩
  obtain ⟨p, hp, -, -, h, -⟩ := s.exists_time_lt_lt (V.isOpen.mem_nhds hx)
  refine mem_of_superset ((isOpen_Ioi.preimage s.isLocalHomeomorph.continuous).mem_nhds (h.trans_le (s.le_top_iff.1 hxy)))
    fun z hz => ⟨p, hp, s.le_top_iff.2 (le_of_lt hz)⟩

/-- The past of an open set is open. -/
theorem Structure.pastOpen {F : Field E} {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] (s : Structure F M) :
    s.causality.PastOpen := fun V => isOpen_iff_mem_nhds.2 <| by
  rintro y ⟨x, hx, hyx⟩
  obtain ⟨-, -, q, hq, -, h⟩ := s.exists_time_lt_lt (V.isOpen.mem_nhds hx)
  refine mem_of_superset ((isOpen_Iio.preimage s.isLocalHomeomorph.continuous).mem_nhds ((s.le_top_iff.1 hyx).trans_lt h))
    fun z hz => ⟨q, hq, s.le_top_iff.2 (le_of_lt hz)⟩

/-- **The solutions of `x' = F(t, x)` are a geometry** (`thm:ode-maximal` (1)), in the sense of `Causal.CBG.ShortGeometry`. -/
noncomputable def geometry (F : Field E) : CBG.ShortGeometry.{u} where
  Str M _ := Structure F M
  causality s := s.causality
  IsMor s t W f := s.IsMor t W f
  isMor_mono h hW := ⟨h.continuousOn.mono hW, fun x hx => h.time_eq x (hW hx), fun x hx => h.val_eq x (hW hx)⟩
  isMor_of_locally h := by
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;> obtain ⟨V, -, hxV, hV⟩ := h x hx
    · exact (hV.continuousOn.continuousAt (V.isOpen.mem_nhds hxV)).continuousWithinAt
    · exact hV.time_eq x hxV
    · exact hV.val_eq x hxV
  isMor_id s W := ⟨continuousOn_id, fun _ _ => rfl, fun _ _ => rfl⟩
  isMor_comp hg hf hW := ⟨hg.continuousOn.comp hf.continuousOn hW, fun x hx => (hg.time_eq _ (hW hx)).trans (hf.time_eq x hx),
    fun x hx => (hg.val_eq _ (hW hx)).trans (hf.val_eq x hx)⟩
  isMor_congr h he := ⟨h.continuousOn.congr he.symm, fun x hx => he hx ▸ h.time_eq x hx, fun x hx => he hx ▸ h.val_eq x hx⟩
  isEMorphismOn_of_isMor h := h.isEMorphismOn
  isMor_inv {M N _ _ _ s t W f} h hinj := by
    have hg : LeftInvOn (invFunOn f W) f W := hinj.leftInvOn_invFunOn
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, hg hx, tendsto_def]
      intro U hU
      obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
      refine mem_of_superset ((h.isEMorphismOn.isOpen_image (W ⊓ ⟨V, hV⟩) inf_le_left).mem_nhds ⟨x, ⟨hx, hxV⟩, rfl⟩) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_preimage, hg hy.1]
      exact hVU hy.2
    · rintro _ ⟨x, hx, rfl⟩; rw [hg hx, h.time_eq x hx]
    · rintro _ ⟨x, hx, rfl⟩; rw [hg hx, h.val_eq x hx]
  restrict s W := s.comap Subtype.val W.isOpen.isOpenEmbedding_subtypeVal
  isMor_restrict s W := ⟨continuous_subtype_val.continuousOn, fun _ _ => rfl, fun _ _ => rfl⟩
  transport e s := s.comap e.symm e.symm.isOpenEmbedding
  isMor_transport e s := ⟨e.continuous.continuousOn, fun x _ => congrArg s.time (e.symm_apply_apply x),
    fun x _ => congrArg s.val (e.symm_apply_apply x)⟩
  glue O s hcov hs := Structure.exists_glue O s hcov hs
  tarentin s _ := s.tarentin
  causallyArcConnected s _ := s.causallyArcConnected
  futureOpen s _ := s.futureOpen
  pastOpen s _ := s.pastOpen
  secondCountable_of_cauchy s _ _ _ _ := s.secondCountable

variable (F : Field E)

/-- **The geometry of the solutions is rigid** (`thm:ode-maximal` (1)). -/
theorem geometry_rigid : (geometry F).Rigid := by
  intro M N _ _ _ s t V hV f g hf hg O hO ⟨x, hx⟩ he
  exact Structure.IsMor.eqOn hf hg hV.isPreconnected (hO hx) (he hx)

variable {F}

/-- **A morphism goes on, past a point of the boundary which has a corresponding point** (`thm:ode-maximal` (1), restart): `M` and `N` are two
solutions; if they are equal at one time, they are equal on their common interval, and the identity of this interval is a morphism. -/
theorem Structure.IsMor.exists_restart [CompleteSpace E] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [PreconnectedSpace M]
    [T2Space N] [PreconnectedSpace N] {s : Structure F M} {t : Structure F N} {U : Opens M} {f : M → N} (h : s.IsMor t U f) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M)) {v : ℕ → M} (hv : ∀ n, v n ∈ U) (hvp : Tendsto v atTop (𝓝 p))
    (hvq : Tendsto (f ∘ v) atTop (𝓝 q)) :
    ∃ (U' : Opens M) (f' : M → N), U < U' ∧ p ∈ U' ∧ s.causality.CausallyConvexIn (U' : Set M) ⊤ ∧ s.IsMor t U' f' ∧ EqOn f' f U := by
  haveI : Nonempty N := ⟨q⟩
  have hinj := t.injective_time
  -- corresponding points have the same time and the same value
  have hτ : t.time q = s.time p := by
    refine tendsto_nhds_unique ((t.isLocalHomeomorph.continuous.tendsto q).comp hvq)
      (((s.isLocalHomeomorph.continuous.tendsto p).comp hvp).congr fun n => ?_)
    exact (h.time_eq _ (hv n)).symm
  have hu : t.val q = s.val p := by
    refine tendsto_nhds_unique ((t.continuous_val.tendsto q).comp hvq) (((s.continuous_val.tendsto p).comp hvp).congr fun n => ?_)
    exact (h.val_eq _ (hv n)).symm
  -- the two solutions are equal on the common interval
  obtain ⟨ξ, hξ, hξs⟩ := s.exists_isSolution_range
  obtain ⟨ζ, hζ, hζt⟩ := t.exists_isSolution_range
  have heq : EqOn ξ ζ (range s.time ∩ range t.time) := by
    refine Solution.eqOn (F := F) (s.ordConnected_range.inter t.ordConnected_range) (fun x hx => ?_) (fun x hx => ?_)
      (t₀ := s.time p) ⟨⟨p, rfl⟩, ⟨q, hτ⟩⟩ (by rw [hξs, ← hu, ← hτ, hζt])
    · exact ⟨(hξ x hx.1).1, (hξ x hx.1).2.mono inter_subset_left⟩
    · exact ⟨(hζ x hx.2).1, (hζ x hx.2).2.mono inter_subset_right⟩
  let U' : Opens M := ⟨s.time ⁻¹' range t.time, t.isLocalHomeomorph.isOpenMap.isOpen_range.preimage s.isLocalHomeomorph.continuous⟩
  have hUU' : U ≤ U' := fun x hx => ⟨f x, h.time_eq x hx⟩
  have hpU' : p ∈ U' := ⟨q, hτ⟩
  have hpU : p ∉ U := by
    have := hp.2; rwa [U.isOpen.interior_eq] at this
  have hinv : ∀ x ∈ U', t.time (invFun t.time (s.time x)) = s.time x := fun x hx => invFun_eq hx
  have hcont : ContinuousOn (invFun t.time) (range t.time) := by
    rintro _ ⟨y, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Tendsto (invFun t.time ∘ t.time) (𝓝 y) (𝓝 y) := by
      rw [(leftInverse_invFun hinj).comp_eq_id]; exact tendsto_id
    rwa [ContinuousAt, leftInverse_invFun hinj y, ← t.isLocalHomeomorph.map_nhds_eq y, tendsto_map'_iff]
  refine ⟨U', fun x => invFun t.time (s.time x), lt_of_le_of_ne hUU' fun he => hpU (he ▸ hpU'), hpU', ⟨fun _ _ => trivial, ?_⟩,
    ⟨?_, hinv, fun x hx => ?_⟩, fun x hx => ?_⟩
  · intro x hx y hy z hz
    rw [Causality.mem_diamond, s.le_top_iff, s.le_top_iff] at hz
    exact t.ordConnected_range.out hx hy hz
  · exact hcont.comp s.isLocalHomeomorph.continuous.continuousOn fun x hx => hx
  · rw [← hζt, hinv x hx, ← hξs]
    exact (heq ⟨⟨x, rfl⟩, hx⟩).symm
  · refine hinj ?_
    show t.time (invFun t.time (s.time x)) = _
    rw [hinv x (hUU' hx), h.time_eq x hx]

variable (F) [CompleteSpace E]

/-- **The restart property at a future point** (`thm:ode-maximal` (1)), by the uniqueness of Cauchy and Lipschitz. -/
theorem geometry_restartFuture : (geometry F).RestartFuture := by
  intro M N _ _ _ _ _ _ _ _ s t U f S _ _ h p q hp ⟨v, hv, hvp, hvq⟩ _
  obtain ⟨U', f', h1, -, h2, h3, h4⟩ := Structure.IsMor.exists_restart h.isMor hp hv hvp hvq
  exact ⟨U', f', h1, h2, h3, h4⟩

/-- **The restart property at a past point** (`thm:ode-maximal` (1)). -/
theorem geometry_restartPast : (geometry F).RestartPast := by
  intro M N _ _ _ _ _ _ _ _ s t U f S _ _ h p q hp ⟨v, hv, hvp, hvq⟩ _
  obtain ⟨U', f', h1, -, h2, h3, h4⟩ := Structure.IsMor.exists_restart h.isMor hp hv hvp hvq
  exact ⟨U', f', h1, h2, h3, h4⟩

end Causal.Ode
