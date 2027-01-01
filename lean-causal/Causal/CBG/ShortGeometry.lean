import Causal.CBG.CausalConvex
import Causal.CBG.KGeometry
import Causal.CauchySliceCausal
import Causal.CurvesExtendSecondCountable
import Causal.LevinTimeFunction

/-!
# The geometry interface of CBG, from a short list of conditions

Target `T-abs-extend-one-end`, second part (layer 1: no model). There is no paper label behind it, so
**no label is marked**. It is Definition `def:geometry` of the lecture notes `lectures/ett`
(`09-maximal.tex`), with `def:common-part`, `def:rigid` and `def:restart`, against
`Causal.CBG.Geometry`. The author decided on 2027-01-01 that the condition (3) speaks of `≤` only. In this form:

> A geometry is a class of spaces with a structure, each of them having a causality, and of maps
> $f:W\to N$, called morphisms, where $W$ is an open set of a space of the class and $N$ a space of
> the class, such that:
> (1) (morphisms) a morphism is locally an isomorphism of the causalities. The identities, the
> restrictions and the composites of morphisms, and the inverses of the injective ones, are morphisms.
> A map which is a morphism near each point is a morphism.
> (2) (gluing) The structures on a given space form a set. They can be restricted to open sets, and
> transported by homeomorphisms. If a connected Hausdorff space is covered by open sets with
> structures, such that the identity of each intersection is a morphism from one structure to the
> other, then it has a structure which induces them.
> (3) (causality) Let $M$ be a connected, globally hyperbolic topological spacetime of the class. It is
> tarentin, causally arc-connected and causally open.
> (4) (size) A connected Hausdorff space of the class which is globally hyperbolic, and which has a
> Cauchy surface with a countable basis, has a countable basis.

## What is proved

* `CBG.ShortGeometry`: the conditions (1)–(4) of the notes, over `PreGeometry`.
  `ShortGeometry.Rigid`, `ShortGeometry.IsCommonPart`, `ShortGeometry.RestartFuture`,
  `ShortGeometry.RestartPast`: the next definitions.
* **`CBG.ShortGeometry.toGeometry`**: a rigid short geometry with the restart property is a
  `Geometry`, with the same structures, causalities and morphisms. So `Causal.CBG.cbg` and all that
  is proved over `Geometry` apply to it.
* The converse, `ShortGeometry.ofGeometry` with `rigid_ofGeometry`, `restartFuture_ofGeometry`,
  `restartPast_ofGeometry`, hence **`ShortGeometry.exists_geometry_iff`**: the two lists are
  equivalent. `ShortGeometry.ofGeometry_toGeometry`: the way back gives the same short geometry. The short
  list has the models of `Geometry`: flat spacetimes, and flat spacetimes with particles
  (`Causal.Model.ShortGeometry`). `ShortGeometry.ofKGeometry`: a `KGeometry` satisfies the short list.
* **`KGeometry.exists_kGeometry_iff`**: a `Geometry` comes from a `KGeometry` if and only if its globally hyperbolic spacetimes have
  the push-up property and, for each `x`, `x ∈ closure I⁺(x)`, and `x ∈ closure I⁻(x)` or (`I⁻(x) = ∅` and
  `K⁻(x) = J⁻(x) ∖ {x}`). These conditions were in the list (3) before 2027-01-01. They are not consequences of the new list:
  `Causal.CBG.EventsGeometry`.

## The fields of `Geometry` which the short list does not have

| field | whence |
|---|---|
| `absolutelyMinimalOn` | the gluing axiom of `Causality` (`Causality.absolutelyMinimalOn`) |
| `isMor_corestrict_iff` | the inclusion is a morphism, and so is its inverse |
| `glue`, along open embeddings | `glue` along open subsets, and transport |
| `isCompact_Jplus_inter_Jminus`, `isCompact_Jminus_inter_Jplus` | the conditions (3) (`Causality.GloballyHyperbolic.isCompact_Jplus_inter_Jminus`, `Causal.CorrespondingMargin`) |
| `restart_*`: `U`, `f(U)` globally hyperbolic with Cauchy surfaces `S`, `f(S)` | not used, except for the convexity of `U` (`causallyConvexIn_of_isCauchySurfaceOn`) |
| `restart_*`: `U'` globally hyperbolic with Cauchy surface `S` | `U'` causally convex and contains `S` |
| `restart_*`: `MapClusterPt` | a sequence, by the countable bases |

## Hypothesis checklist

| the notes | here |
|---|---|
| the structures on a given space form a set | ✓ `PreGeometry.Str M : Type u` |
| morphisms are maps `W → N` | ✓ maps `M → N` read on `W` (`isMor_congr`) |
| (2) a connected Hausdorff space covered by open sets | ✓ `[PreconnectedSpace Z]`: ⚠ strengthened by the empty space only, as in `Geometry.glue` |
| (2) the identity of an intersection is a morphism | ✓ a map `O i → O j`, equal to the identity on `O i ∩ O j`; there is none if `O j` is empty and `O i` is not: such a cover is not asked to glue, ⚠ weakened (leave the empty members out) |
| (2) restricted, transported | ✓ the inclusion, and the homeomorphism, are morphisms; that is all what « restricted » and « transported » say |
| (3) for connected, Hausdorff, second countable, globally hyperbolic spaces | ✓ |
| (3) causally open: `J^±_U(V)` open for all open sets `V ⊂ U` of `M` | ⚠ weakened: `U = M` only, `Causality.FutureOpen`, `Causality.PastOpen` (`CausallyOpen.futureOpen`, `CausallyOpen.pastOpen`) |
| (4) for connected, Hausdorff, globally hyperbolic spaces | ✓ no countable basis assumed |
| rigidity | ✓ `IsRigidFor`, `N` Hausdorff |
| a common part; corresponding points by a sequence | ✓ `IsCommonPart`; the sequence |
| restart, future and past | ✓ two properties, as no duality is asked |

## SCOPE (disclosed)

* `≪` is in the list by two definitions only: a morphism respects it (`IsEMorphismOn`), and causal arc-connectedness has a clause on it.
  Both are empty if `≪` is empty.
* The singular loci of `KGeometry.ofGeometry` are read on the causality (`PreGeometry.causalSing`). For a model with its own singular
  loci (`Causal.CBG.LocalModel`) they need not be the ones of the model; a statement which mentions them (corresponding points have the
  same type, `Causal.CBG.ETTSection4`) speaks there of `I⁻ = ∅` only.
* `IsCommonPart` is the `CGHDData` of `Causal.CBG.Corresponding` without global hyperbolicity (asked apart) and
  with « causally convex » in place of what `IsCommonPart.fields` derives from it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

/-! ## 1. Points whose chronological past is empty near them -/

namespace Causality

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The points `x` which have an open neighbourhood `V` with `I⁻_V(x) = ∅`. -/
def locPastEmpty (C : Causality M) : Set M := {x | ∃ V : Opens M, x ∈ V ∧ C.Iminus V {x} = ∅}

/-- On a T1 space, by gluing, an empty chronological past near `x` is an empty chronological past. -/
theorem mem_locPastEmpty_iff [T1Space M] {C : Causality M} {x : M} :
    x ∈ C.locPastEmpty ↔ C.Iminus ⊤ {x} = ∅ := by
  refine ⟨?_, fun h => ⟨⊤, trivial, h⟩⟩
  rintro ⟨V, hxV, hV⟩
  rw [eq_empty_iff_forall_notMem] at hV ⊢
  intro y hy
  rw [Precausality.mem_Iminus_singleton] at hy
  have h := (C.absolutelyMinimalOn ⊤ {V, ⟨{x}ᶜ, isOpen_compl_singleton⟩} (fun z _ => by
    by_cases hz : z = x
    · exact ⟨V, Or.inl rfl, hz ▸ hxV⟩
    · exact ⟨_, Or.inr rfl, hz⟩) ⊤ le_rfl y x).2 hy
  obtain ⟨w, -, O, hO, hwx⟩ := Relation.TransGen.tail'_iff.1 h
  rcases hO with rfl | rfl
  · exact hV w (by
      rw [Precausality.mem_Iminus_singleton]
      exact C.lt_mono inf_le_right hwx)
  · exact (C.lt_mem_right hwx).2 rfl

/-- A local isomorphism of causalities preserves these points. -/
theorem mem_locPastEmpty_iff_of_isEMorphismOn {C : Causality M} {D : Causality N} {W : Opens M}
    {f : M → N} (hf : IsEMorphismOn C D W f) {x : M} (hx : x ∈ W) :
    x ∈ C.locPastEmpty ↔ f x ∈ D.locPastEmpty := by
  obtain ⟨V₀, hV₀W, hxV₀, -, hloc⟩ := hf.locally x hx
  constructor
  · rintro ⟨V, hxV, hV⟩
    rw [eq_empty_iff_forall_notMem] at hV
    have hV' : V ⊓ V₀ ≤ V₀ := inf_le_right
    refine ⟨hf.imageOpens (V ⊓ V₀) (hV'.trans hV₀W), ⟨x, ⟨hxV, hxV₀⟩, rfl⟩, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro z hz
    rw [Precausality.mem_Iminus_singleton] at hz
    obtain ⟨y, hy, rfl⟩ := D.lt_mem_left hz
    refine hV y ?_
    rw [Precausality.mem_Iminus_singleton]
    exact C.lt_mono inf_le_left ((hloc _ hV' _ rfl y hy x ⟨hxV, hxV₀⟩).2.2 hz)
  · rintro ⟨U, hxU, hU⟩
    rw [eq_empty_iff_forall_notMem] at hU
    let V' : Opens M := ⟨V₀ ∩ f ⁻¹' U,
      (hf.continuousOn.mono hV₀W).isOpen_inter_preimage V₀.isOpen U.isOpen⟩
    have hV' : V' ≤ V₀ := fun y hy => hy.1
    refine ⟨V', ⟨hxV₀, hxU⟩, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    rw [Precausality.mem_Iminus_singleton] at hy
    refine hU (f y) ?_
    rw [Precausality.mem_Iminus_singleton]
    exact hf.map_lt V' U (hV'.trans hV₀W) (fun z hz => hz.2) hy

end Causality

namespace CBG

/-! ## 2. The short list -/

/-- **A geometry, by the short list** (Definition `def:geometry` of Chapter 5 of the lecture notes
`lectures/ett`). A class of spaces with a structure, each having a causality, and of morphisms
defined on open sets, with four groups of conditions. -/
structure ShortGeometry extends PreGeometry.{u} where
  /-- (1) Restrictions of morphisms are morphisms. -/
  isMor_mono : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W W' : Opens M} {f : M → N}, IsMor s t W f → W' ≤ W → IsMor s t W' f
  /-- (1) A map which is a morphism near each point is a morphism. -/
  isMor_of_locally : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f : M → N},
    (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ IsMor s t V f) → IsMor s t W f
  /-- (1) Identities are morphisms. -/
  isMor_id : ∀ {M : Type u} [TopologicalSpace M] (s : Str M) (W : Opens M), IsMor s s W id
  /-- (1) Composites of morphisms are morphisms. -/
  isMor_comp : ∀ {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {s : Str M} {t : Str N} {r : Str P} {W : Opens M} {V : Opens N} {f : M → N} {g : N → P},
    IsMor t r V g → IsMor s t W f → MapsTo f W V → IsMor s r W (g ∘ f)
  /-- A morphism on `W` is a map on `W`: only the values on `W` matter (encoding: in Lean the map is
  defined on `M`). -/
  isMor_congr : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : Str M}
    {t : Str N} {W : Opens M} {f g : M → N}, IsMor s t W f → EqOn f g W → IsMor s t W g
  /-- (1) A morphism is locally an isomorphism of the causalities. -/
  isEMorphismOn_of_isMor : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {s : Str M} {t : Str N} {W : Opens M} {f : M → N},
    IsMor s t W f → IsEMorphismOn (causality s) (causality t) W f
  /-- (1) The inverse of an injective morphism is a morphism. -/
  isMor_inv : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [Nonempty M]
    {s : Str M} {t : Str N} {W : Opens M} {f : M → N} (h : IsMor s t W f), InjOn f W →
    IsMor t s ((isEMorphismOn_of_isMor h).imageOpens W le_rfl) (invFunOn f W)
  /-- (2) A structure can be restricted to an open set, -/
  restrict : ∀ {M : Type u} [TopologicalSpace M], Str M → (W : Opens M) → Str W
  /-- (2) and the inclusion is then a morphism. -/
  isMor_restrict : ∀ {M : Type u} [TopologicalSpace M] (s : Str M) (W : Opens M),
    IsMor (restrict s W) s ⊤ (Subtype.val : W → M)
  /-- (2) A structure can be transported by a homeomorphism, -/
  transport : ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'],
    (M ≃ₜ M') → Str M → Str M'
  /-- (2) which is then a morphism. -/
  isMor_transport : ∀ {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M'] (e : M ≃ₜ M')
    (s : Str M), IsMor s (transport e s) ⊤ e
  /-- (2) Gluing: a connected Hausdorff space covered by open sets `O i` with structures, such that the
  identity of `O i ∩ O j` is a morphism, has a structure which induces them. -/
  glue : ∀ {Z : Type u} [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z] {ι : Type u}
    (O : ι → Opens Z) (s : ∀ i, Str (O i)), (∀ z, ∃ i, z ∈ O i) →
    (∀ i j, ∃ φ : O i → O j,
      IsMor (s i) (s j) ⟨Subtype.val ⁻¹' (O j : Set Z), (O j).isOpen.preimage continuous_subtype_val⟩
        φ ∧ ∀ x : O i, (x : Z) ∈ O j → (φ x : Z) = x) →
    ∃ t : Str Z, ∀ i, IsMor (s i) t ⊤ (Subtype.val : O i → Z)
  /-- (3) A globally hyperbolic spacetime is tarentin. -/
  tarentin : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).Tarentin
  /-- (3) It is arc-connected. -/
  causallyArcConnected : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).CausallyArcConnected
  /-- (3) The future of an open set is open. -/
  futureOpen : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).FutureOpen
  /-- (3) The past of an open set is open. -/
  pastOpen : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M), (causality s).GloballyHyperbolic →
    (causality s).PastOpen
  /-- (4) A connected Hausdorff, globally hyperbolic space of the class which has a Cauchy surface with
  a countable basis has a countable basis. -/
  secondCountable_of_cauchy : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (s : Str M), (causality s).GloballyHyperbolic → ∀ S : Set M, (causality s).IsCauchySurface S →
    SecondCountableTopology S → SecondCountableTopology M

namespace ShortGeometry

variable (𝔖 : ShortGeometry.{u})

/-- **Rigidity** (`def:rigid`): two morphisms from a connected open set to a Hausdorff space which
agree on a non-empty open set are equal. -/
def Rigid : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space N] (s : 𝔖.Str M)
    (t : 𝔖.Str N), IsRigidFor (𝔖.IsMor s t)

/-- **A common part** (`def:common-part`) of two globally hyperbolic spacetimes, with the Cauchy
surface `S` of the first. -/
structure IsCommonPart {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : 𝔖.Str M)
    (t : 𝔖.Str N) (U : Opens M) (f : M → N) (S : Set M) : Prop where
  isMor : 𝔖.IsMor s t U f
  injOn : InjOn f U
  causallyConvex : (𝔖.causality s).CausallyConvexIn (U : Set M) ⊤
  subset : S ⊆ U
  cauchy : (𝔖.causality s).IsCauchySurface S
  cauchy_image : (𝔖.causality t).IsCauchySurface (f '' S)

/-- **The restart property at a future point** (`def:restart`): if `p ∈ ∂U` and `q` are corresponding
points, by a sequence, with `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`, then `f` is the restriction of a morphism on a
strictly larger causally convex open set. -/
def RestartFuture : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] [T2Space N] [ConnectedSpace N] [SecondCountableTopology N]
    (s : 𝔖.Str M) (t : 𝔖.Str N) (U : Opens M) (f : M → N) (S : Set M),
    (𝔖.causality s).GloballyHyperbolic → (𝔖.causality t).GloballyHyperbolic →
    𝔖.IsCommonPart s t U f S → ∀ (p : M) (q : N), p ∈ frontier (U : Set M) →
    (∃ u : ℕ → M, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 p) ∧ Tendsto (f ∘ u) atTop (𝓝 q)) →
    (𝔖.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔖.causality s).Jplus ⊤ S = {p} →
    ∃ (U' : Opens M) (f' : M → N), U < U' ∧ (𝔖.causality s).CausallyConvexIn (U' : Set M) ⊤ ∧
      𝔖.IsMor s t U' f' ∧ EqOn f' f U

/-- **The restart property at a past point** (`def:restart`, past and future exchanged). -/
def RestartPast : Prop :=
  ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] [T2Space N] [ConnectedSpace N] [SecondCountableTopology N]
    (s : 𝔖.Str M) (t : 𝔖.Str N) (U : Opens M) (f : M → N) (S : Set M),
    (𝔖.causality s).GloballyHyperbolic → (𝔖.causality t).GloballyHyperbolic →
    𝔖.IsCommonPart s t U f S → ∀ (p : M) (q : N), p ∈ frontier (U : Set M) →
    (∃ u : ℕ → M, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 p) ∧ Tendsto (f ∘ u) atTop (𝓝 q)) →
    (𝔖.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔖.causality s).Jminus ⊤ S = {p} →
    ∃ (U' : Opens M) (f' : M → N), U < U' ∧ (𝔖.causality s).CausallyConvexIn (U' : Set M) ⊤ ∧
      𝔖.IsMor s t U' f' ∧ EqOn f' f U

/-! ## 3. The other fields -/

variable {𝔖}

/-- On an empty open set every map is a morphism. -/
theorem isMor_of_isEmpty {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : 𝔖.Str M)
    (t : 𝔖.Str N) {W : Opens M} (hW : ∀ x, x ∉ W) (f : M → N) : 𝔖.IsMor s t W f :=
  𝔖.isMor_of_locally fun x hx => absurd hx (hW x)

/-- The inverse of a transport is a morphism. -/
theorem isMor_transport_symm {M M' : Type u} [TopologicalSpace M] [TopologicalSpace M']
    (e : M ≃ₜ M') (s : 𝔖.Str M) : 𝔖.IsMor (𝔖.transport e s) s ⊤ e.symm := by
  rcases isEmpty_or_nonempty M with h | h
  · exact isMor_of_isEmpty _ _ (fun x _ => h.elim (e.symm x)) _
  have hinv := 𝔖.isMor_inv (𝔖.isMor_transport e s) e.injective.injOn
  refine 𝔖.isMor_congr (𝔖.isMor_mono hinv (fun x _ => ⟨e.symm x, trivial, e.apply_symm_apply x⟩))
    fun x _ => e.injective ?_
  rw [e.apply_symm_apply]
  exact invFunOn_eq (s := ((⊤ : Opens M) : Set M)) ⟨e.symm x, trivial, e.apply_symm_apply x⟩

/-- A map into `W` is a morphism to the restricted structure iff it is one to `M`. -/
theorem isMor_corestrict_iff {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : 𝔖.Str M)
    (W : Opens M) (t : 𝔖.Str N) (V : Opens N) (g : N → W) :
    𝔖.IsMor t (𝔖.restrict s W) V g ↔ 𝔖.IsMor t s V (Subtype.val ∘ g) := by
  refine ⟨fun h => 𝔖.isMor_comp (𝔖.isMor_restrict s W) h (fun _ _ => trivial), fun h => ?_⟩
  rcases isEmpty_or_nonempty W with hW | hW
  · exact isMor_of_isEmpty _ _ (fun x _ => hW.elim (g x)) _
  have hinv := 𝔖.isMor_inv (𝔖.isMor_restrict s W) Subtype.val_injective.injOn
  refine 𝔖.isMor_congr (𝔖.isMor_comp hinv h fun x _ => ⟨g x, trivial, rfl⟩) fun x _ =>
    Subtype.val_injective ?_
  exact invFunOn_eq (s := ((⊤ : Opens W) : Set W)) ⟨g x, trivial, rfl⟩

/-- **Gluing along open embeddings** from gluing along open subsets. -/
theorem glue_embeddings {Z : Type u} [TopologicalSpace Z] [T2Space Z] [PreconnectedSpace Z]
    {ι : Type u} (M : ι → Type u) [∀ i, TopologicalSpace (M i)] (s : ∀ i, 𝔖.Str (M i))
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)) (hcov : ∀ z, ∃ i, z ∈ range (e i))
    (hs : ∀ i j, ∃ φ : M i → M j,
      𝔖.IsMor (s i) (s j)
        ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) :
    ∃ t : 𝔖.Str Z, ∀ i, 𝔖.IsMor (s i) t ⊤ (e i) := by
  let O : ι → Opens Z := fun i => ⟨range (e i), (he i).isOpen_range⟩
  let h : ∀ i, M i ≃ₜ O i := fun i => (he i).isEmbedding.toHomeomorph
  have hh : ∀ i x, ((h i x : O i) : Z) = e i x := fun i x => rfl
  have hh' : ∀ i (y : O i), e i ((h i).symm y) = y := fun i y => by
    rw [← hh, (h i).apply_symm_apply]
  obtain ⟨t, ht⟩ := 𝔖.glue O (fun i => 𝔖.transport (h i) (s i)) hcov (fun i j => by
    obtain ⟨φ, hφ, hφe⟩ := hs i j
    refine ⟨fun y => h j (φ ((h i).symm y)), ?_, fun y hy => ?_⟩
    · refine 𝔖.isMor_comp (𝔖.isMor_transport (h j) (s j))
        (𝔖.isMor_comp hφ (𝔖.isMor_mono (isMor_transport_symm (h i) (s i)) le_top) ?_)
        (fun _ _ => trivial)
      intro y hy
      show e i ((h i).symm y) ∈ range (e j)
      rw [hh']
      exact hy
    · rw [hh, hφe _ (by rw [hh']; exact hy), hh'])
  refine ⟨t, fun i => ?_⟩
  have hi := 𝔖.isMor_comp (W := ⊤) (V := ⊤) (ht i) (𝔖.isMor_transport (h i) (s i))
    (fun _ _ => trivial)
  exact hi

section GH

variable {M N : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [SecondCountableTopology M] [TopologicalSpace N]

/-- Two nested open sets with the same Cauchy surface: the smaller is causally convex. -/
theorem causallyConvexIn_top (s : 𝔖.Str M) (hG : (𝔖.causality s).GloballyHyperbolic) {U : Opens M}
    {S : Set M} (hSU : S ⊆ U) (hS : (𝔖.causality s).IsCauchySurface S)
    (hSU' : (𝔖.causality s).IsCauchySurfaceOn U S) :
    (𝔖.causality s).CausallyConvexIn (U : Set M) ⊤ :=
  Causality.causallyConvexIn_of_isCauchySurfaceOn hG.1 (𝔖.causallyArcConnected s hG)
    (Causality.curvesExtendOn_of_t1_secondCountable _ _) le_top hSU hSU' hS

omit [T2Space M] [ConnectedSpace M] in
/-- A cluster point along `U`, by a sequence. -/
theorem exists_seq_of_mapClusterPt [FirstCountableTopology N] {U : Set M} {f : M → N} {p : M} {q : N}
    (h : MapClusterPt q (𝓝[U] p) f) :
    ∃ u : ℕ → M, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 p) ∧ Tendsto (f ∘ u) atTop (𝓝 q) := by
  have hne : (comap f (𝓝 q) ⊓ 𝓝[U] p).NeBot := by
    have h' : (𝓝 q ⊓ map f (𝓝[U] p)).NeBot := h
    rwa [← map_neBot_iff f, Filter.push_pull']
  obtain ⟨u, hu⟩ := exists_seq_tendsto (comap f (𝓝 q) ⊓ 𝓝[U] p)
  rw [tendsto_inf, tendsto_comap_iff, tendsto_nhdsWithin_iff] at hu
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hu.2.2
  refine ⟨fun n => u (n + n₀), fun n => hn₀ _ (Nat.le_add_left _ _),
    hu.2.1.comp (tendsto_add_atTop_nat n₀), hu.1.comp (tendsto_add_atTop_nat n₀)⟩

end GH

variable (𝔖) in
/-- **The short list gives a `Geometry`**: with rigidity and the restart property, every field of
`Causal.CBG.Geometry` follows from `ShortGeometry`, with the same structures, causalities and
morphisms. -/
def toGeometry (hR : 𝔖.Rigid) (hf : 𝔖.RestartFuture) (hp : 𝔖.RestartPast) : Geometry.{u} where
  toPreGeometry := 𝔖.toPreGeometry
  isMor_mono := 𝔖.isMor_mono
  isMor_of_locally := 𝔖.isMor_of_locally
  isMor_id := 𝔖.isMor_id
  isMor_comp := 𝔖.isMor_comp
  isMor_congr := 𝔖.isMor_congr
  isEMorphismOn_of_isMor := 𝔖.isEMorphismOn_of_isMor
  absolutelyMinimalOn s W := (𝔖.causality s).absolutelyMinimalOn W
  isMor_inv := 𝔖.isMor_inv
  restrict := 𝔖.restrict
  isMor_corestrict_iff := isMor_corestrict_iff
  transport := 𝔖.transport
  isMor_transport := 𝔖.isMor_transport
  glue := glue_embeddings
  rigid := hR
  causallyArcConnected := 𝔖.causallyArcConnected
  tarentin := 𝔖.tarentin
  futureOpen := 𝔖.futureOpen
  pastOpen := 𝔖.pastOpen
  secondCountable_of_cauchy := 𝔖.secondCountable_of_cauchy
  restart_future s t U ψ S h hinj hM hN _ _ hSU hS hSU' hS' _ p q hpU hfirst hq := by
    obtain ⟨U', f', hlt, hconv, hmor, heq⟩ := hf s t U ψ S hM hN
      ⟨h, hinj, causallyConvexIn_top s hM hSU hS hSU', hSU, hS, hS'⟩ p q hpU
      (exists_seq_of_mapClusterPt hq) hfirst
    exact ⟨U', f', hlt, hmor, heq,
      Causality.GloballyHyperbolicOn.of_causallyConvexIn (𝔖.causallyArcConnected s hM) hM hconv,
      Causality.IsCauchySurfaceOn.of_causallyConvexIn hS hconv (hSU.trans hlt.le)⟩
  restart_past s t U ψ S h hinj hM hN _ _ hSU hS hSU' hS' _ p q hpU hfirst hq := by
    obtain ⟨U', f', hlt, hconv, hmor, heq⟩ := hp s t U ψ S hM hN
      ⟨h, hinj, causallyConvexIn_top s hM hSU hS hSU', hSU, hS, hS'⟩ p q hpU
      (exists_seq_of_mapClusterPt hq) hfirst
    exact ⟨U', f', hlt, hmor, heq,
      Causality.GloballyHyperbolicOn.of_causallyConvexIn (𝔖.causallyArcConnected s hM) hM hconv,
      Causality.IsCauchySurfaceOn.of_causallyConvexIn hS hconv (hSU.trans hlt.le)⟩

/-! ## 4. The converse -/

/-- Every `Geometry` satisfies the short list, with the same structures, causalities and morphisms. -/
def ofGeometry (𝔊 : Geometry.{u}) : ShortGeometry.{u} where
  toPreGeometry := 𝔊.toPreGeometry
  isMor_mono := 𝔊.isMor_mono
  isMor_of_locally := 𝔊.isMor_of_locally
  isMor_id := 𝔊.isMor_id
  isMor_comp := 𝔊.isMor_comp
  isMor_congr := 𝔊.isMor_congr
  isEMorphismOn_of_isMor := 𝔊.isEMorphismOn_of_isMor
  isMor_inv := 𝔊.isMor_inv
  restrict := 𝔊.restrict
  isMor_restrict := 𝔊.isMor_val
  transport := 𝔊.transport
  isMor_transport := 𝔊.isMor_transport
  glue O s hcov hs := 𝔊.glue (fun i => O i) s (fun _ => Subtype.val)
    (fun i => (O i).isOpen.isOpenEmbedding_subtypeVal)
    (fun z => (hcov z).imp fun i hz => ⟨⟨z, hz⟩, rfl⟩) fun i j => by
      obtain ⟨φ, hφ, hφe⟩ := hs i j
      refine ⟨φ, 𝔊.isMor_mono hφ fun x hx => ?_, fun x hx => hφe x ?_⟩
      · obtain ⟨y, hy⟩ := hx
        exact (hy ▸ y.2 : x.1 ∈ O j)
      · obtain ⟨y, hy⟩ := hx
        exact hy ▸ y.2
  tarentin := 𝔊.tarentin
  causallyArcConnected := 𝔊.causallyArcConnected
  futureOpen := 𝔊.futureOpen
  pastOpen := 𝔊.pastOpen
  secondCountable_of_cauchy := 𝔊.secondCountable_of_cauchy

/-- **A `KGeometry` satisfies the short list.** -/
def ofKGeometry (𝔊 : KGeometry.{u}) : ShortGeometry.{u} := ofGeometry 𝔊.toGeometry

/-- From the short list to `Geometry` and back, nothing changes. -/
theorem ofGeometry_toGeometry (𝔖 : ShortGeometry.{u}) (hR : 𝔖.Rigid) (hf : 𝔖.RestartFuture)
    (hp : 𝔖.RestartPast) : ofGeometry (𝔖.toGeometry hR hf hp) = 𝔖 := rfl

/-- A `Geometry` is rigid. -/
theorem rigid_ofGeometry (𝔊 : Geometry.{u}) : (ofGeometry 𝔊).Rigid := 𝔊.rigid

/-- What the restart fields of `Geometry` ask of a common part, beyond `IsCommonPart`. -/
theorem IsCommonPart.fields {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] {s : 𝔖.Str M} {t : 𝔖.Str N} {U : Opens M} {f : M → N} {S : Set M}
    (h : 𝔖.IsCommonPart s t U f S) (hM : (𝔖.causality s).GloballyHyperbolic)
    (hN : (𝔖.causality t).GloballyHyperbolic) :
    (𝔖.causality s).GloballyHyperbolicOn U ∧ (𝔖.causality s).IsCauchySurfaceOn U S ∧
      (𝔖.causality t).GloballyHyperbolicOn
        ((𝔖.isEMorphismOn_of_isMor h.isMor).imageOpens U le_rfl) ∧
      (𝔖.causality t).IsCauchySurfaceOn
        ((𝔖.isEMorphismOn_of_isMor h.isMor).imageOpens U le_rfl) (f '' S) := by
  have hS := Causality.IsCauchySurfaceOn.of_causallyConvexIn h.cauchy h.causallyConvex h.subset
  have hfS := ((𝔖.isEMorphismOn_of_isMor h.isMor).isCauchySurfaceOn_image_iff h.injOn le_rfl
    (V := U) (U := (𝔖.isEMorphismOn_of_isMor h.isMor).imageOpens U le_rfl) rfl h.subset).1 hS
  exact ⟨Causality.GloballyHyperbolicOn.of_causallyConvexIn (𝔖.causallyArcConnected s hM) hM
      h.causallyConvex, hS,
    Causality.GloballyHyperbolicOn.of_causallyConvexIn (𝔖.causallyArcConnected t hN) hN
      (causallyConvexIn_top t hN (image_mono h.subset) h.cauchy_image hfS), hfS⟩

/-- The limit of a sequence is a cluster point. -/
theorem mapClusterPt_of_seq {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {U : Set M}
    {f : M → N} {p : M} {q : N}
    (h : ∃ u : ℕ → M, (∀ n, u n ∈ U) ∧ Tendsto u atTop (𝓝 p) ∧ Tendsto (f ∘ u) atTop (𝓝 q)) :
    MapClusterPt q (𝓝[U] p) f := by
  obtain ⟨u, hu, hp, hq⟩ := h
  exact MapClusterPt.of_comp (tendsto_nhdsWithin_iff.2 ⟨hp, Eventually.of_forall hu⟩) hq.mapClusterPt

/-- A `Geometry` has the restart property at future points. -/
theorem restartFuture_ofGeometry (𝔊 : Geometry.{u}) : (ofGeometry 𝔊).RestartFuture := by
  intro M N _ _ _ _ _ _ _ _ s t U f S hM hN h p q hp hu hfirst
  obtain ⟨h1, h2, h3, h4⟩ := h.fields hM hN
  obtain ⟨U', f', hlt, hmor, heq, -, hS⟩ := 𝔊.restart_future s t U f S h.isMor h.injOn hM hN h1 h3
    h.subset h.cauchy h2 h.cauchy_image h4 p q hp hfirst (mapClusterPt_of_seq hu)
  exact ⟨U', f', hlt, causallyConvexIn_top (𝔖 := ofGeometry 𝔊) s hM (h.subset.trans hlt.le) h.cauchy
    hS, hmor, heq⟩

/-- A `Geometry` has the restart property at past points. -/
theorem restartPast_ofGeometry (𝔊 : Geometry.{u}) : (ofGeometry 𝔊).RestartPast := by
  intro M N _ _ _ _ _ _ _ _ s t U f S hM hN h p q hp hu hfirst
  obtain ⟨h1, h2, h3, h4⟩ := h.fields hM hN
  obtain ⟨U', f', hlt, hmor, heq, -, hS⟩ := 𝔊.restart_past s t U f S h.isMor h.injOn hM hN h1 h3
    h.subset h.cauchy h2 h.cauchy_image h4 p q hp hfirst (mapClusterPt_of_seq hu)
  exact ⟨U', f', hlt, causallyConvexIn_top (𝔖 := ofGeometry 𝔊) s hM (h.subset.trans hlt.le) h.cauchy
    hS, hmor, heq⟩

/-- **The short list and `Geometry` say the same**: a pre-geometry underlies a `Geometry` iff it
underlies a rigid `ShortGeometry` with the restart property. -/
theorem exists_geometry_iff (𝔓 : PreGeometry.{u}) :
    (∃ 𝔊 : Geometry.{u}, 𝔊.toPreGeometry = 𝔓) ↔
      ∃ 𝔖 : ShortGeometry.{u}, 𝔖.toPreGeometry = 𝔓 ∧ 𝔖.Rigid ∧ 𝔖.RestartFuture ∧ 𝔖.RestartPast := by
  constructor
  · rintro ⟨𝔊, rfl⟩
    exact ⟨ofGeometry 𝔊, rfl, rigid_ofGeometry 𝔊, restartFuture_ofGeometry 𝔊,
      restartPast_ofGeometry 𝔊⟩
  · rintro ⟨𝔖, rfl, h1, h2, h3⟩
    exact ⟨𝔖.toGeometry h1 h2 h3, rfl⟩

end ShortGeometry

/-! ## 5. The conditions on `≪` which give a `KGeometry` -/

/-- The singular loci read on the causality: `sing₀` is the set of the points with an empty
chronological past near them, the other ones are empty. -/
def PreGeometry.causalSing (𝔓 : PreGeometry.{u}) {M : Type u} [TopologicalSpace M] (s : 𝔓.Str M) (α : ℝ) : Set M :=
  {x | α = 0 ∧ x ∈ (𝔓.causality s).locPastEmpty}

/-- On a T1 space, `sing₀` is the set of the points with an empty chronological past. -/
theorem PreGeometry.mem_causalSing_zero {𝔓 : PreGeometry.{u}} {M : Type u} [TopologicalSpace M] [T1Space M] {s : 𝔓.Str M} {x : M} :
    x ∈ 𝔓.causalSing s 0 ↔ (𝔓.causality s).Iminus ⊤ {x} = ∅ :=
  ⟨fun h => Causality.mem_locPastEmpty_iff.1 h.2, fun h => ⟨rfl, Causality.mem_locPastEmpty_iff.2 h⟩⟩

/-- **The conditions on `≪`** which a `KGeometry` adds to a `Geometry`, without `sing`, for the globally hyperbolic spacetimes: push-up;
each point `x` is a limit of points of `I⁺(x)`; it is also a limit of points of `I⁻(x)`, or `I⁻(x) = ∅` and `K⁻(x) = J⁻(x) ∖ {x}`. -/
def PreGeometry.ChronalConditions (𝔓 : PreGeometry.{u}) : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔓.Str M),
    (𝔓.causality s).GloballyHyperbolic → (𝔓.causality s).PushUp ∧
      (∀ x, x ∈ closure ((𝔓.causality s).Iplus ⊤ {x})) ∧
      ∀ x, x ∈ closure ((𝔓.causality s).Iminus ⊤ {x}) ∨
        ((𝔓.causality s).Iminus ⊤ {x} = ∅ ∧
          (𝔓.causality s).Kminus ⊤ {x} = (𝔓.causality s).Jminus ⊤ {x} \ {x})

namespace KGeometry

/-- **A `Geometry` with the conditions on `≪` is a `KGeometry`**, the singular loci being read on the causality. -/
def ofGeometry (𝔊 : Geometry.{u}) (h : 𝔊.ChronalConditions) : KGeometry.{u} :=
  have hZ : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔊.Str M),
      (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).StronglyTarentinPastOff (𝔊.causalSing s 0) :=
    fun s hG x hx N hN => by
      rcases (h s hG).2.2 x with h | h
      · rw [inter_comm]
        exact mem_closure_iff_nhds.1 h N hN
      · exact absurd (PreGeometry.mem_causalSing_zero.2 h.1) hx
  have hK : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M] (s : 𝔊.Str M),
      (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).KPastOn (𝔊.causalSing s 0) := fun s hG x hx => by
    rcases (h s hG).2.2 x with h | h
    · rw [PreGeometry.mem_causalSing_zero.1 hx, closure_empty] at h
      exact absurd h (notMem_empty x)
    · exact h.2
  { 𝔊 with
    sing := 𝔊.causalSing
    isMor_sing := fun h _ hx _ _ => and_congr_right fun _ =>
      Causality.mem_locPastEmpty_iff_of_isEMorphismOn (𝔊.isEMorphismOn_of_isMor h) hx
    pushUp := fun s hG => (h s hG).1
    stronglyTarentinFuture := fun s hG x N hN => by
      rw [inter_comm]
      exact mem_closure_iff_nhds.1 ((h s hG).2.1 x) N hN
    stronglyTarentinPast := hZ
    chronalPastEmpty := fun _ _ _ hx => PreGeometry.mem_causalSing_zero.1 hx
    kPast := hK
    kPastDense := fun s hG => Causality.KPastDenseOn.of_tarentin (𝔊.tarentin s hG) hG.1 (h s hG).1
      (𝔊.causallyArcConnected s hG) (hZ s hG) (fun _ hx => PreGeometry.mem_causalSing_zero.1 hx) (hK s hG) }

@[simp] theorem ofGeometry_toGeometry (𝔊 : Geometry.{u}) (h : 𝔊.ChronalConditions) : (ofGeometry 𝔊 h).toGeometry = 𝔊 := rfl

/-- A `KGeometry` satisfies the conditions on `≪`. -/
theorem chronalConditions (𝔊 : KGeometry.{u}) : 𝔊.ChronalConditions := fun s hG =>
  ⟨𝔊.pushUp s hG,
    fun x => mem_closure_iff_nhds.2 fun N hN => by
      rw [inter_comm]
      exact 𝔊.stronglyTarentinFuture s hG x N hN,
    fun x => by
      by_cases hx : x ∈ 𝔊.sing s 0
      · exact Or.inr ⟨𝔊.chronalPastEmpty s hG x hx, 𝔊.kPast s hG x hx⟩
      · refine Or.inl (mem_closure_iff_nhds.2 fun N hN => ?_)
        rw [inter_comm]
        exact 𝔊.stronglyTarentinPast s hG x hx N hN⟩

/-- **What `KGeometry` adds to `Geometry`**: the conditions on `≪`. -/
theorem exists_kGeometry_iff (𝔊 : Geometry.{u}) :
    (∃ 𝔎 : KGeometry.{u}, 𝔎.toGeometry = 𝔊) ↔ 𝔊.ChronalConditions :=
  ⟨by rintro ⟨𝔎, rfl⟩; exact 𝔎.chronalConditions, fun h => ⟨ofGeometry 𝔊 h, rfl⟩⟩

end KGeometry

end CBG

end Causal
