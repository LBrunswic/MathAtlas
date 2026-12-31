import Causal.Ode.Basic
import Causal.GluingCausality
import Causal.GluedPgcd
import Causal.CompactCauchy
import Causal.CauchySliceCausal
import Causal.CurvesExtendSecondCountable

/-!
# Solutions of an ordinary differential equation as structures on a space of dimension one

Target `T-loc-ode-maximal`, first file. No label of `ETT.tex` is marked. It is Definition `def:ode-geometry` and Lemma
`lem:ode-interval` of the lecture notes (`lectures/ett/14-ode.tex`):

> (1) Let $M$ be a topological space. An \emph{$f$-structure} on $M$ is a pair $(\tau,u)$, where $\tau:M\to\R$ is a local
> homeomorphism and $u:M\to E$ a map, such that each point of $M$ has an open neighbourhood $V$ which $\tau$ maps
> homeomorphically onto an open interval $J$, and for which the map $J\to E$, $t\mapsto u((\tau_{|V})^{-1}(t))$, is a solution. Its
> causality is the one for which $\tau$ is a local isomorphism to the time-like line.
> (2) […] A morphism $W\to N$ is a continuous map $\varphi:W\to N$ with $\tau'(\varphi(x))=\tau(x)$ and $u'(\varphi(x))=u(x)$ for all
> $x\in W$.
> **Lemma.** Let $M$ be a connected non-empty Hausdorff space with an $f$-structure $(\tau,u)$. Then $\tau$ is injective, and $M$
> is isomorphic to an open interval with a solution. In particular $M$ has a countable basis.

* `Ode.Structure F M`; `Structure.isLocalHomeomorph`; `Structure.causality`, with `Structure.localIsomorphism` and `Structure.causality_unique`;
  `Structure.IsMor`.
* `Structure.of_isSolAt`, `Structure.isSolAt`: a structure is a local homeomorphism `τ` and a map which is, near each point, a solution read
  in `τ` (`IsSolAt`).
* `ofSolution`: the open interval `J` with a solution.
* `Structure.injective_time`, `Structure.exists_interval`, `Structure.secondCountable`: the lemma.
* What the causality of a connected Hausdorff `M` with a structure is: `Structure.rel_iff_image`, `Structure.le_top_iff`; it is globally
  hyperbolic, tarentin, arc-connected, has the push-up property, and its Cauchy surfaces are its points
  (`Structure.isCauchySurface_singleton`, `Structure.subsingleton_of_isCauchySurface`).

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: a normed space, neither separable nor complete |
| `τ` is a local homeomorphism | ✓ a consequence of the second condition (`Structure.isLocalHomeomorph`) |
| lemma: `M` connected, non-empty, Hausdorff | ✓; non-empty for `exists_interval` only |

## SCOPE (disclosed)

* The proof of `injective_time` uses sections of `τ`, as in the notes, but not the largest one: any two points of `M` are joined by a section
  over the segment of their times, by connectedness.
* The interval of `exists_interval` is read in `ULift`, for `M` in any universe.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u v w

/-- **A local isomorphism is a morphism** (`Causal.IsEMorphism`): with gluing, the monotony on every open set follows from the one on
small ones. The half on the relations is also `LocalIso.strongMorphism` (`Causal.Flat.FlatSpacetime`, a module on a model). -/
theorem LocalIsomorphism.isEMorphism {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {C : Causality M}
    {D : Causality N} {φ : M → N} (h : LocalIsomorphism C D φ) : IsEMorphism C D φ := by
  refine IsEMorphismOn.of_locally C.glues fun x _ => ?_
  obtain ⟨V, hxV, hinj, hm⟩ := h.2 x
  have ho : ∀ V' : Opens M, IsOpen (φ '' V') := fun V' => h.1.isOpenMap _ V'.isOpen
  refine ⟨V, le_top, hxV, h.1.continuous.continuousOn, fun V' _ => ho V', fun V' U hV' hU y z hyz => ?_,
    fun V' U hV' hU y z hyz => ?_, fun y hy => ⟨V, le_rfl, hy, hinj, hm⟩⟩
  · exact D.le_mono (V := ⟨_, ho V'⟩) (image_subset_iff.2 hU)
      ((hm V' hV' ⟨_, ho V'⟩ rfl y (C.le_mem_left hyz) z (C.le_mem_right hyz)).1.1 hyz)
  · exact D.lt_mono (V := ⟨_, ho V'⟩) (image_subset_iff.2 hU)
      ((hm V' hV' ⟨_, ho V'⟩ rfl y (C.lt_mem_left hyz) z (C.lt_mem_right hyz)).2.1 hyz)

end Causal

namespace Causal.Ode

open Set Topology Filter Function TopologicalSpace

universe u v w

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Structures -/

/-- **An `f`-structure on `M`** (`def:ode-geometry` (1)): a time `τ : M → ℝ` and a value `u : M → E`, such that each point of `M` has an
open neighbourhood which `τ` maps homeomorphically onto an open interval `J`, on which `u`, read in `τ`, is a solution. -/
structure Structure (F : Field E) (M : Type u) [TopologicalSpace M] where
  /-- the time `τ` -/
  time : M → ℝ
  /-- the value `u` of the solution -/
  val : M → E
  exists_chart : ∀ x, ∃ e : OpenPartialHomeomorph M ℝ, x ∈ e.source ∧ time = e ∧ e.target.OrdConnected ∧
    F.IsSolution e.target (val ∘ e.symm)

variable {F : Field E} {M : Type u} {N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- `u` is, near `x`, a solution read in `τ`. -/
def IsSolAt (F : Field E) (τ : M → ℝ) (u : M → E) (x : M) : Prop :=
  (τ x, u x) ∈ F.dom ∧ ∃ ξ : ℝ → E, u =ᶠ[𝓝 x] ξ ∘ τ ∧ HasDerivAt ξ (F (τ x, u x)) (τ x)

/-- `IsSolAt` is pulled back. -/
theorem IsSolAt.comap {τ : M → ℝ} {u : M → E} {τ' : N → ℝ} {u' : N → E} {f : M → N} {x : M} (hf : ContinuousAt f x)
    (hτ : ∀ᶠ y in 𝓝 x, τ' (f y) = τ y) (hu : ∀ᶠ y in 𝓝 x, u' (f y) = u y) (h : IsSolAt F τ' u' (f x)) :
    IsSolAt F τ u x := by
  obtain ⟨hd, ξ, hξ, hξ'⟩ := h
  rw [hτ.self_of_nhds, hu.self_of_nhds] at hd hξ'
  refine ⟨hd, ξ, ?_, hξ'⟩
  filter_upwards [hτ, hu, hf.eventually hξ] with y h1 h2 h3
  rw [← h2, h3, comp_apply, h1, comp_apply]

/-- `IsSolAt` is pushed forward by an open map. -/
theorem IsSolAt.map {τ : M → ℝ} {u : M → E} {τ' : N → ℝ} {u' : N → E} {f : M → N} {x : M} (hf : map f (𝓝 x) = 𝓝 (f x))
    (hτ : ∀ᶠ y in 𝓝 x, τ' (f y) = τ y) (hu : ∀ᶠ y in 𝓝 x, u' (f y) = u y) (h : IsSolAt F τ u x) :
    IsSolAt F τ' u' (f x) := by
  obtain ⟨hd, ξ, hξ, hξ'⟩ := h
  rw [← hτ.self_of_nhds, ← hu.self_of_nhds] at hd hξ'
  refine ⟨hd, ξ, ?_, hξ'⟩
  rw [EventuallyEq, ← hf, eventually_map]
  filter_upwards [hτ, hu, hξ] with y h1 h2 h3
  rw [h2, h3, comp_apply, comp_apply, h1]

namespace Structure

variable (s : Structure F M)

/-- The time is a local homeomorphism. -/
theorem isLocalHomeomorph : IsLocalHomeomorph s.time := fun x => by
  obtain ⟨e, hx, he, -, -⟩ := s.exists_chart x
  exact ⟨e, hx, he⟩

theorem isSolAt (x : M) : IsSolAt F s.time s.val x := by
  obtain ⟨e, hx, he, -, hs⟩ := s.exists_chart x
  obtain ⟨hd, hder⟩ := hs (e x) (e.map_source hx)
  simp only [comp_apply, e.left_inv hx] at hd hder
  rw [← he] at hd hder
  refine ⟨hd, s.val ∘ e.symm, ?_, hder.hasDerivAt ?_⟩
  · filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [he, comp_apply, comp_apply, e.left_inv hy]
  · rw [he]; exact e.open_target.mem_nhds (e.map_source hx)

/-- A local homeomorphism to `ℝ` and a map which is a solution near each point make a structure. -/
def of_isSolAt (τ : M → ℝ) (u : M → E) (hτ : IsLocalHomeomorph τ) (hu : ∀ x, IsSolAt F τ u x) : Structure F M where
  time := τ
  val := u
  exists_chart x := by
    obtain ⟨e, hx, he⟩ := hτ x
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (e.open_target.mem_nhds (e.map_source hx))
    refine ⟨(e.symm.restrOpen (Ioo l r) isOpen_Ioo).symm, ?_, ?_, ?_, ?_⟩
    · simpa using ⟨hx, hlr⟩
    · rw [he]; rfl
    · have : (e.symm.restrOpen (Ioo l r) isOpen_Ioo).symm.target = Ioo l r := by
        simpa using hsub
      rw [this]; exact ordConnected_Ioo
    · have : (e.symm.restrOpen (Ioo l r) isOpen_Ioo).symm.target = Ioo l r := by
        simpa using hsub
      rw [this]
      intro t ht
      have hte := hsub ht
      have hτt : τ (e.symm t) = t := by rw [he]; exact e.right_inv hte
      obtain ⟨hd, ξ, hξ, hξ'⟩ := hu (e.symm t)
      rw [hτt] at hd hξ'
      refine ⟨hd, (hξ'.congr_of_eventuallyEq ?_).hasDerivWithinAt⟩
      have h1 := (e.symm.continuousAt (x := t) hte).eventually hξ
      filter_upwards [h1, e.open_target.mem_nhds hte] with t' ht' ht'e
      show u (e.symm t') = ξ t'
      rw [ht', comp_apply, he, e.right_inv ht'e]

@[simp] theorem of_isSolAt_time (τ : M → ℝ) (u : M → E) (hτ : IsLocalHomeomorph τ) (hu : ∀ x, IsSolAt F τ u x) :
    (of_isSolAt τ u hτ hu).time = τ := rfl

@[simp] theorem of_isSolAt_val (τ : M → ℝ) (u : M → E) (hτ : IsLocalHomeomorph τ) (hu : ∀ x, IsSolAt F τ u x) :
    (of_isSolAt τ u hτ hu).val = u := rfl

/-- The value is continuous. -/
theorem continuous_val : Continuous s.val := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨-, ξ, hξ, hξ'⟩ := s.isSolAt x
  exact (ContinuousAt.comp hξ'.continuousAt s.isLocalHomeomorph.continuous.continuousAt).congr hξ.symm

/-! ## 2. The causality -/

/-- **The causality of a structure**: the pull-back of the time-like line by the time. -/
noncomputable def causality : Causality M := GluedCausality.pullback timelikeLine s.isLocalHomeomorph

theorem localIsomorphism : LocalIsomorphism s.causality timelikeLine s.time :=
  Causality.pullback_localIsomorphism timelikeLine s.isLocalHomeomorph

/-- It is the only one for which the time is a local isomorphism. -/
theorem causality_unique {C : Causality M} (h : LocalIsomorphism C timelikeLine s.time) : C = s.causality :=
  (existsUnique_gluedCausality_localIsomorphism timelikeLine s.isLocalHomeomorph).unique h s.localIsomorphism

theorem isEMorphism_time : IsEMorphism s.causality timelikeLine s.time :=
  s.localIsomorphism.isEMorphism

/-! ## 3. Morphisms -/

/-- **A morphism** (`def:ode-geometry` (2)): a continuous map which commutes with the times and the values. -/
structure IsMor (s : Structure F M) (t : Structure F N) (W : Opens M) (f : M → N) : Prop where
  continuousOn : ContinuousOn f W
  time_eq : ∀ x ∈ W, t.time (f x) = s.time x
  val_eq : ∀ x ∈ W, t.val (f x) = s.val x

variable {s} {t : Structure F N} {W : Opens M} {f : M → N}

/-- **A morphism is locally an isomorphism of the causalities.** -/
theorem IsMor.isEMorphismOn (h : IsMor s t W f) : IsEMorphismOn s.causality t.causality W f := by
  refine IsEMorphismOn.of_locally s.causality.glues fun x hx => ?_
  haveI : Nonempty N := ⟨f x⟩
  obtain ⟨V, -, hxV, hinj, -⟩ := t.isEMorphism_time.locally (f x) trivial
  let V' : Opens M := ⟨(W : Set M) ∩ f ⁻¹' V, h.continuousOn.isOpen_inter_preimage W.isOpen V.isOpen⟩
  have hg : LeftInvOn (invFunOn t.time V) t.time V := hinj.leftInvOn_invFunOn
  have hV : IsEMorphismOn t.causality timelikeLine V t.time := t.isEMorphism_time.mono le_top
  have hc := (hV.inv_of_glues hinj timelikeLine.glues hg).comp_mapsTo
    (s.isEMorphism_time.mono (le_top : V' ≤ ⊤)) fun y hy => ⟨f y, hy.2, h.time_eq y hy.1⟩
  refine ⟨V', fun y hy => hy.1, ⟨hx, hxV⟩, hc.congr fun y hy => ?_⟩
  rw [comp_apply, ← h.time_eq y hy.1, hg hy.2]

/-- **Two morphisms on a connected open set, with values in a Hausdorff space, which are equal at one point are equal.** The equation is not
used, only the time. -/
theorem IsMor.eqOn [T2Space N] {g : M → N} (hf : IsMor s t W f) (hg : IsMor s t W g) (hW : IsPreconnected (W : Set M)) {x : M}
    (hx : x ∈ W) (h : f x = g x) : EqOn f g W :=
  (T2Space.isSeparatedMap t.time).eqOn_of_comp_eqOn t.isLocalHomeomorph.isLocallyInjective hW hf.continuousOn hg.continuousOn
    (fun y hy => (hf.time_eq y hy).trans (hg.time_eq y hy).symm) hx h

/-! ## 4. An open interval with a solution -/

/-- **An open interval with a solution**: the time is the identity, the value is the solution. -/
def _root_.Causal.Ode.ofSolution (J : Opens ℝ) (ξ : ℝ → E) (h : F.IsSolution J ξ) : Structure F (ULift.{u} J) :=
  of_isSolAt (fun x => x.down) (fun x => ξ x.down)
    (J.isOpen.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding).isLocalHomeomorph fun x =>
    ⟨(h _ x.down.2).1, ξ, EventuallyEq.rfl, (h _ x.down.2).2.hasDerivAt (J.isOpen.mem_nhds x.down.2)⟩

/-! ## 5. The time of a connected Hausdorff space is injective -/

/-- Two points joined by a section of the time over the segment of their times. -/
private def Joined (τ : M → ℝ) (x y : M) : Prop :=
  ∃ σ : ℝ → M, ContinuousOn σ (uIcc (τ x) (τ y)) ∧ (∀ t ∈ uIcc (τ x) (τ y), τ (σ t) = t) ∧ σ (τ x) = x ∧ σ (τ y) = y

variable (s)

/-- **The time is injective** (`lem:ode-interval`), `M` connected and Hausdorff. -/
theorem injective_time [T2Space M] [PreconnectedSpace M] : Injective s.time := by
  classical
  have hsep := T2Space.isSeparatedMap s.time
  have hloc := s.isLocalHomeomorph.isLocallyInjective
  have key : ∀ x y, Joined s.time x y := by
    refine fun x y => PreconnectedSpace.induction₂' (Joined s.time) (fun x => ?_) ⟨fun x y z hxy hyz => ?_⟩ x y
    · obtain ⟨e, hx, he, hJ, -⟩ := s.exists_chart x
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      have hsub : uIcc (s.time x) (s.time y) ⊆ e.target := by
        rw [he]; exact hJ.uIcc_subset (e.map_source hx) (e.map_source hy)
      have h1 : Joined s.time x y := by
        refine ⟨e.symm, e.symm.continuousOn.mono hsub, fun t ht => ?_, ?_, ?_⟩
        · rw [he]; exact e.right_inv (hsub ht)
        · rw [he]; exact e.left_inv hx
        · rw [he]; exact e.left_inv hy
      refine ⟨h1, ?_⟩
      obtain ⟨σ, h1, h2, h3, h4⟩ := h1
      exact ⟨σ, by rwa [uIcc_comm], by rwa [uIcc_comm], h4, h3⟩
    · obtain ⟨σ, h1, h2, h3, h4⟩ := hxy
      obtain ⟨ρ, k1, k2, k3, k4⟩ := hyz
      have heq : EqOn σ ρ (uIcc (s.time x) (s.time y) ∩ uIcc (s.time y) (s.time z)) :=
        hsep.eqOn_of_comp_eqOn hloc (ordConnected_uIcc.inter ordConnected_uIcc).isPreconnected (h1.mono inter_subset_left)
          (k1.mono inter_subset_right) (fun t ht => (h2 t ht.1).trans (k2 t ht.2).symm)
          (a := s.time y) ⟨right_mem_uIcc, left_mem_uIcc⟩ (h4.trans k3.symm)
      let θ : ℝ → M := (uIcc (s.time x) (s.time y)).piecewise σ ρ
      have hθ₁ : EqOn θ σ (uIcc (s.time x) (s.time y)) := piecewise_eqOn _ _ _
      have hθ₂ : EqOn θ ρ (uIcc (s.time y) (s.time z)) := fun t ht => by
        by_cases h : t ∈ uIcc (s.time x) (s.time y)
        · rw [hθ₁ h, heq ⟨h, ht⟩]
        · exact piecewise_eq_of_notMem _ _ _ h
      have hsub : uIcc (s.time x) (s.time z) ⊆ uIcc (s.time x) (s.time y) ∪ uIcc (s.time y) (s.time z) := uIcc_subset_uIcc_union_uIcc
      refine ⟨θ, ((h1.congr hθ₁).union_of_isClosed (k1.congr hθ₂) isClosed_Icc isClosed_Icc).mono hsub, fun t ht => ?_, ?_, ?_⟩
      · rcases hsub ht with h | h
        · rw [hθ₁ h, h2 t h]
        · rw [hθ₂ h, k2 t h]
      · rw [hθ₁ left_mem_uIcc, h3]
      · rw [hθ₂ right_mem_uIcc, k4]
  intro x y hxy
  obtain ⟨σ, -, -, h1, h2⟩ := key x y
  rw [← h1, ← h2, hxy]

/-! ## 6. The causality of a connected Hausdorff space with a structure -/

section Connected

variable [T2Space M] [PreconnectedSpace M]

theorem isOpenEmbedding_time : IsOpenEmbedding s.time := s.isLocalHomeomorph.isOpenEmbedding_of_injective s.injective_time

include s in
/-- `M` has a countable basis (`lem:ode-interval`, last sentence). -/
theorem secondCountable : SecondCountableTopology M := s.isOpenEmbedding_time.isEmbedding.secondCountableTopology

omit [T2Space M] in
theorem ordConnected_range : (range s.time).OrdConnected :=
  (isPreconnected_range s.isLocalHomeomorph.continuous).ordConnected

/-- The image of an open set by the time. -/
def imageOpens (V : Opens M) : Opens ℝ := ⟨s.time '' V, s.isLocalHomeomorph.isOpenMap _ V.isOpen⟩

/-- **The relations of `V` are those of the time-like line in `τ(V)`.** -/
theorem rel_iff_image (V : Opens M) (x y : M) :
    (s.causality.le V x y ↔ timelikeLine.le (s.imageOpens V) (s.time x) (s.time y)) ∧
      (s.causality.lt V x y ↔ timelikeLine.lt (s.imageOpens V) (s.time x) (s.time y)) := by
  have hinj := s.injective_time
  have hmem : ∀ {x}, s.time x ∈ s.imageOpens V → x ∈ V := by
    rintro x ⟨y, hy, hyx⟩; exact hinj hyx ▸ hy
  have hmaps : MapsTo s.time V (s.imageOpens V) := fun x hx => ⟨x, hx, rfl⟩
  exact ⟨⟨fun h => s.isEMorphism_time.map_le V _ le_top hmaps h, fun h =>
      (s.isEMorphism_time.rel_of_glues hinj.injOn le_top rfl (timelikeLine.glues _) (hmem (timelikeLine.le_mem_left h))
        (hmem (timelikeLine.le_mem_right h))).1 h⟩,
    ⟨fun h => s.isEMorphism_time.map_lt V _ le_top hmaps h, fun h =>
      (s.isEMorphism_time.rel_of_glues hinj.injOn le_top rfl (timelikeLine.glues _) (hmem (timelikeLine.lt_mem_left h))
        (hmem (timelikeLine.lt_mem_right h))).2 h⟩⟩

omit [T2Space M] in
theorem Icc_subset_imageOpens_top (x y : M) : Icc (s.time x) (s.time y) ⊆ (s.imageOpens ⊤ : Set ℝ) := by
  have : (s.imageOpens ⊤ : Set ℝ) = range s.time := by simp [imageOpens]
  rw [this]; exact s.ordConnected_range.out ⟨x, rfl⟩ ⟨y, rfl⟩

/-- `x ≤ y` iff `τ(x) ≤ τ(y)`. -/
theorem le_top_iff {x y : M} : s.causality.le ⊤ x y ↔ s.time x ≤ s.time y := by
  rw [(s.rel_iff_image ⊤ x y).1, timelikeLine_le]
  exact and_iff_left (s.Icc_subset_imageOpens_top x y)

/-- `x ≪ y` iff `τ(x) < τ(y)`. -/
theorem lt_top_iff {x y : M} : s.causality.lt ⊤ x y ↔ s.time x < s.time y := by
  rw [(s.rel_iff_image ⊤ x y).2, timelikeLine_lt]
  exact and_iff_left (s.Icc_subset_imageOpens_top x y)

theorem globallyHyperbolic : s.causality.GloballyHyperbolic := by
  refine ⟨fun x y hxy hyx => s.injective_time (le_antisymm (s.le_top_iff.1 hxy) (s.le_top_iff.1 hyx)), fun p q => ?_⟩
  rw [s.isOpenEmbedding_time.isInducing.isCompact_iff]
  have : s.time '' s.causality.diamond ⊤ p q = Icc (s.time p) (s.time q) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Causality.mem_diamond, s.le_top_iff, s.le_top_iff] at hx
      exact hx
    · intro ht
      obtain ⟨x, rfl⟩ := s.ordConnected_range.out ⟨p, rfl⟩ ⟨q, rfl⟩ ht
      exact ⟨x, by rw [Causality.mem_diamond, s.le_top_iff, s.le_top_iff]; exact ht, rfl⟩
  rw [this]; exact isCompact_Icc

omit [T2Space M] [PreconnectedSpace M] in
/-- In each neighbourhood of `x` there are events before and after `x`. -/
theorem exists_time_lt_lt {x : M} {U : Set M} (hU : U ∈ 𝓝 x) : ∃ p ∈ U, ∃ q ∈ U, s.time p < s.time x ∧ s.time x < s.time q := by
  have h : s.time '' U ∈ 𝓝 (s.time x) := by
    rw [← s.isLocalHomeomorph.map_nhds_eq x]; exact image_mem_map hU
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨a, ha, ha'⟩ := exists_between hl
  obtain ⟨b, hb, hb'⟩ := exists_between hr
  obtain ⟨p, hp, rfl⟩ := hsub ⟨ha, ha'.trans hr⟩
  obtain ⟨q, hq, rfl⟩ := hsub ⟨hl.trans hb, hb'⟩
  exact ⟨p, hp, q, hq, ha', hb⟩

theorem tarentin : s.causality.Tarentin := by
  intro x U hU
  obtain ⟨p, hp, q, hq, h1, h2⟩ := s.exists_time_lt_lt hU
  refine ⟨p, hp, q, hq, mem_interior.2 ⟨s.time ⁻¹' Ioo (s.time p) (s.time q), fun z hz => ?_,
    isOpen_Ioo.preimage s.isLocalHomeomorph.continuous, h1, h2⟩⟩
  rw [Causality.mem_diamond, s.le_top_iff, s.le_top_iff]
  exact ⟨hz.1.le, hz.2.le⟩

theorem pushUp : s.causality.PushUp := by
  have h := Causality.pushUp_iff.1 timelikeLine_pushUp
  refine Causality.pushUp_iff.2 fun U x y z => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [(s.rel_iff_image U _ _).2] at h1 ⊢
    rw [(s.rel_iff_image U _ _).1] at h2
    exact (h _).1 h1 h2
  · rw [(s.rel_iff_image U _ _).2] at h2 ⊢
    rw [(s.rel_iff_image U _ _).1] at h1
    exact (h _).2 h1 h2

theorem causallyArcConnected : s.causality.CausallyArcConnected := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact fun U _ p => hM.elim p
  have hinj := s.injective_time
  have hg : LeftInvOn (invFun s.time) s.time (⊤ : Opens M) := fun x _ => leftInverse_invFun hinj x
  have hinv := s.isEMorphism_time.inv_of_glues hinj.injOn timelikeLine.glues hg
  have hline := Causality.causallyArcConnectedOn_iff.1 timelikeLine_causallyArcConnected
  refine Causality.causallyArcConnectedOn_iff.2 fun U _ p q => ?_
  have hUt : s.imageOpens U ≤ s.isEMorphism_time.imageOpens ⊤ le_rfl := image_mono fun _ _ => trivial
  have hmaps : MapsTo (invFun s.time) (s.imageOpens U) U := by
    rintro _ ⟨x, hx, rfl⟩; rw [leftInverse_invFun hinj x]; exact hx
  rw [(s.rel_iff_image U p q).1, (s.rel_iff_image U p q).2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hline _ le_top _ _).1 h
    exact ⟨_, hinv.causalCurveOn_comp hUt hmaps hc, by rw [comp_apply, h0, leftInverse_invFun hinj],
      by rw [comp_apply, h1, leftInverse_invFun hinj]⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hline _ le_top _ _).2 h
    exact ⟨_, hinv.chronalCurveOn_comp hUt hmaps hc, by rw [comp_apply, h0, leftInverse_invFun hinj],
      by rw [comp_apply, h1, leftInverse_invFun hinj]⟩

/-- **A point is a Cauchy surface.** -/
theorem isCauchySurface_singleton (x : M) : s.causality.IsCauchySurface {x} := by
  rw [← Causality.isCauchySurfaceOn_top, s.isEMorphism_time.isCauchySurfaceOn_image_iff s.injective_time.injOn le_rfl
    (U := s.imageOpens ⊤) rfl (fun _ _ => trivial), image_singleton]
  refine Causality.IsCauchySurfaceOn.of_causallyConvexIn (timelikeLine_isCauchySurface_singleton (s.time x))
    ⟨fun _ _ => trivial, ?_⟩ (singleton_subset_iff.2 ⟨x, trivial, rfl⟩)
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩
  rw [timelikeLine_diamond_top]
  exact s.Icc_subset_imageOpens_top p q

/-- **A Cauchy surface is a point**, or is empty if `M` is. -/
theorem subsingleton_of_isCauchySurface {S : Set M} (hS : s.causality.IsCauchySurface S) : S.Subsingleton := by
  haveI := s.secondCountable
  have key : ∀ x ∈ S, ∀ y ∈ S, s.time x ≤ s.time y → x = y := by
    intro x hx y hy hxy
    obtain ⟨c, hc, h0, h1⟩ := (Causality.causallyArcConnectedOn_iff.1 s.causallyArcConnected ⊤ le_rfl x y).1 (s.le_top_iff.2 hxy)
    obtain ⟨J, γ, hγ, hsub⟩ := Causality.exists_inextensible_of_t1_secondCountable (hc.causalCurveIn_Icc zero_le_one)
    obtain ⟨z, -, hz⟩ := hS J γ hγ
    exact (hz x ⟨hsub ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, hx⟩).trans (hz y ⟨hsub ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, hy⟩).symm
  intro x hx y hy
  rcases le_total (s.time x) (s.time y) with h | h
  · exact key x hx y hy h
  · exact (key y hy x hx h).symm

theorem isCompact_Jplus_inter_Jminus {S : Set M} (hS : s.causality.IsCauchySurface S) (p : M) :
    IsCompact (s.causality.Jplus ⊤ S ∩ s.causality.Jminus ⊤ {p}) := by
  rcases (s.subsingleton_of_isCauchySurface hS).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp
  · rw [inter_comm]; exact s.globallyHyperbolic.2 x p

theorem isCompact_Jminus_inter_Jplus {S : Set M} (hS : s.causality.IsCauchySurface S) (p : M) :
    IsCompact (s.causality.Jminus ⊤ S ∩ s.causality.Jplus ⊤ {p}) := by
  rcases (s.subsingleton_of_isCauchySurface hS).eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · simp
  · exact s.globallyHyperbolic.2 p x

/-! ## 7. A connected space with a structure is an interval with a solution -/

/-- The value of the structure, read in the time. -/
theorem exists_isSolution_range : ∃ ξ : ℝ → E, F.IsSolution (range s.time) ξ ∧ ∀ x, ξ (s.time x) = s.val x := by
  classical
  have hinj := s.injective_time
  refine ⟨fun t => if h : ∃ x, s.time x = t then s.val h.choose else 0, ?_, fun x => ?_⟩
  swap
  · have h : ∃ y, s.time y = s.time x := ⟨x, rfl⟩
    exact (dif_pos h).trans (by rw [hinj h.choose_spec])
  · have hv : ∀ x, (if h : ∃ y, s.time y = s.time x then s.val h.choose else 0) = s.val x := fun x => by
      have h : ∃ y, s.time y = s.time x := ⟨x, rfl⟩
      rw [dif_pos h, hinj h.choose_spec]
    rintro _ ⟨x, rfl⟩
    obtain ⟨hd, ξ, hξ, hξ'⟩ := s.isSolAt x
    simp only [hv]
    refine ⟨hd, (hξ'.congr_of_eventuallyEq ?_).hasDerivWithinAt⟩
    rw [EventuallyEq, ← s.isLocalHomeomorph.map_nhds_eq x, eventually_map]
    filter_upwards [hξ] with y hy
    rw [hv, hy, comp_apply]

/-- **A connected Hausdorff space with a structure is isomorphic to an open interval with a solution** (`lem:ode-interval`). -/
theorem exists_interval [Nonempty M] : ∃ (J : Opens ℝ) (ξ : ℝ → E) (h : F.IsSolution J ξ) (e : M ≃ₜ ULift.{u} J),
    (J : Set ℝ).Nonempty ∧ (J : Set ℝ).OrdConnected ∧ IsMor s (ofSolution J ξ h) ⊤ e ∧ IsMor (ofSolution J ξ h) s ⊤ e.symm := by
  obtain ⟨ξ, h, hξ⟩ := s.exists_isSolution_range
  let J : Opens ℝ := ⟨range s.time, s.isLocalHomeomorph.isOpenMap.isOpen_range⟩
  let e : M ≃ₜ ULift.{u} J := s.isOpenEmbedding_time.isEmbedding.toHomeomorph.trans Homeomorph.ulift.symm
  have he : ∀ x, ((e x).down : ℝ) = s.time x := fun x => rfl
  have he' : ∀ y, s.time (e.symm y) = y.down := fun y => by rw [← he, e.apply_symm_apply]
  exact ⟨J, ξ, h, e, range_nonempty _, s.ordConnected_range, ⟨e.continuous.continuousOn, fun x _ => rfl, fun x _ => hξ x⟩,
    ⟨e.symm.continuous.continuousOn, fun y _ => he' y, fun y _ => by rw [← hξ, he']; rfl⟩⟩

end Connected

end Structure

end Causal.Ode
