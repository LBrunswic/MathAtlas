import GX.Singular.Atlas
import GX.Topology.PortlyExamples
import GX.BBS.FutPastLine

/-!
# The two notions of singular `(G, X)`-manifold compared: a maximal almost everywhere atlas, and a marked set with an atlas of its complement

Target `T-gx-singular-compare` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger
label). 0 `sorry`, standard axioms only. No row of a paper is claimed.

lean-gx has two notions of singular `(G, X)`-manifold.

* `GX.SingularGXStructure G X M` (the definition of *gx*): one maximal almost everywhere atlas. The
  singular set `Sing(M)` is the complement of its support; it is determined, and skeletal.
* `GX.SingularChartStructure G X M` (used by *bbs*), called here a *presentation*: a set `sing` of marked
  points and an atlas whose domains cover exactly the complement. The marks are a datum: a marked
  point may be a regular point.

The first is the second without removable marks, up to compatible charts. `(G, X)` is any rigid pair
with `X` locally connected and Hausdorff; `M` is any topological space.

## Main declarations

* **On atlases**: `GX.existsUnique_maximalAEAtlas_of_isSkeletal`. `S` skeletal and a `(G, X)`-atlas with
  domains covering exactly `M ∖ S` determine one maximal a.e. atlas, and a point is regular for it iff a
  chart around it is compatible with the atlas.
* **Presentations** (namespace `GX.SingularChartStructure`): `IsCompatibleChart`, `IsRemovable` (a
  compatible chart reaches the point), `HasNoRemovableMark`, `IsCompletePresentation`, `IsCompatible`
  (two presentations); `IsIso.isCompatibleChart_trans`, `IsIso.isRemovable_iff` (isomorphisms of open sets
  carry them; no hypothesis on `(G, X)`).
* **From a presentation to a manifold**, the marks skeletal: `toSingularGXStructure`; the maximal atlas is
  the set of the compatible charts, `mem_maximalAEAtlas_iff`; **the singular set of the maximal atlas is
  the set of the marked points that are not removable**, `sing_toSingularGXStructure`; it is the marked set
  iff no mark is removable, `sing_toSingularGXStructure_eq_iff`.
* **From a manifold to a presentation**: `GX.SingularGXStructure.toChartStructure`. **The composites**:
  the first is the identity, `GX.SingularGXStructure.toSingularGXStructure_toChartStructure`; the second
  forgets the removable marks and completes the atlas, `toChartStructure_toSingularGXStructure`, and is
  the identity exactly on the complete presentations, `toChartStructure_toSingularGXStructure_eq_iff`.
* **Two presentations define the same manifold iff their charts are compatible**:
  `toSingularGXStructure_eq_iff`. Without removable marks they then mark the same set,
  `IsCompatible.sing_eq`; each presentation has a compatible one without removable marks, and the marks
  of that one are determined, `exists_isCompatible_hasNoRemovableMark`. As bijections:
  `GX.SingularGXStructure.equivQuotient` (presentations with skeletal marks up to compatibility),
  `GX.SingularGXStructure.equivComplete` (complete presentations).
* **Isomorphisms**: `isIso_iff_isAEMorphism`, a homeomorphism is an isomorphism of the presentations iff
  it is an a.e. `(G, X)`-morphism of the manifolds and respects the marks;
  `isIso_iff_isAEMorphism_of_hasNoRemovableMark`, without removable marks the two notions agree;
  `isIso_iff_toChartStructure`, the same between open sets; `isIso_refl_iff`;
  `isAEMorphism_of_eventually`, for maps that may branch.
* **When the marks are skeletal**: `isSkeletal_sing_of_local`, a local test at the marked points.

## Hypothesis checklist

| target | here |
|---|---|
| `(G, X)` rigid, `X` locally connected and Hausdorff | ✓ carried where used (`IsRigidAction`, `LocallyConnectedSpace`, `T2Space`); `X` connected and the action faithful are not used |
| « when the complement of `sing` is portly » | ✓ `IsSkeletal A.sing`; no other hypothesis on `M`, not even Hausdorff or locally connected |
| « a homeomorphism from a neighbourhood onto an open set of `X` compatible with the atlas » | ✓ `IsRemovable`: an `OpenPartialHomeomorph` with the point in its source, differing by an element of `G` from each chart near each common point |
| « an isomorphism of D2 is an a.e. isomorphism of D1, the converse iff it respects the marks » | ✓ both, and between open sets |

## SCOPE (disclosed)

* **(a)** Skeletal marks are asked wherever a manifold is made: nothing is claimed for a marked set with
  interior, or one which separates locally. There two compatible charts need not be compatible with each
  other, and several maximal structures may contain the same charts.
* **(b)** Compatibility of two presentations is asked near the points which neither marks. It is an
  equivalence relation on the presentations with skeletal marks (`compatibleSetoid`).
* **(c)** The instances are in `GX.BBS.SingularCompare`: the cone over `HS²` marked at its vertex, whose mark
  is removable, and lines where nothing is removable.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace GX

open Set Filter Topology

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-! ## 1. Compatible charts and removable marks of a presentation -/

namespace SingularChartStructure

/-- A chart `ψ` of `M` is *compatible* with the presentation `A`: near every point of its overlap
with a chart of `A`, it differs from it by an element of `G`. Nothing is asked at the marked points,
which no chart of `A` reaches; `ψ` may contain some of them. -/
def IsCompatibleChart (A : SingularChartStructure G X M) (ψ : OpenPartialHomeomorph M X) : Prop :=
  ∀ e ∈ A.atlas, ∀ y ∈ ψ.source ∩ e.source, ∃ g : G, ∀ᶠ z in 𝓝 y, e z = g • ψ z

/-- **`x` is removable** for the presentation `A`: a homeomorphism from a neighbourhood of `x` onto an
open set of `X` is compatible with the charts of `A`. A point which is not marked is removable
(`isRemovable_of_notMem`); the notion is meant for the marked ones. -/
def IsRemovable (A : SingularChartStructure G X M) (x : M) : Prop :=
  ∃ ψ : OpenPartialHomeomorph M X, x ∈ ψ.source ∧ A.IsCompatibleChart ψ

/-- **No mark is removable**: no compatible chart reaches a marked point. When the marks are skeletal, they
are then the singular points of the maximal atlas (`sing_toSingularGXStructure_eq_iff`). -/
def HasNoRemovableMark (A : SingularChartStructure G X M) : Prop :=
  ∀ x ∈ A.sing, ¬ A.IsRemovable x

/-- The presentation is *complete*: its atlas contains every chart compatible with it. -/
def IsCompletePresentation (A : SingularChartStructure G X M) : Prop :=
  ∀ ψ : OpenPartialHomeomorph M X, A.IsCompatibleChart ψ → ψ ∈ A.atlas

/-- Two presentations on `M` are *compatible*: their charts differ by elements of `G`, near every
point which neither marks. The marked sets may differ. -/
def IsCompatible (A B : SingularChartStructure G X M) : Prop :=
  ∀ e ∈ A.atlas, ∀ e' ∈ B.atlas, e.symm.trans e' ∈ gxGroupoid G X

variable {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}

theorem notMem_sing_of_mem_atlas {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) {x : M}
    (hx : x ∈ e.source) : x ∉ A.sing := by
  have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx⟩
  rwa [A.support_eq] at this

/-- The charts of `A` are compatible with `A`. -/
theorem isCompatibleChart_of_mem {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) :
    A.IsCompatibleChart e := fun e' he' _ hy =>
  eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hy.1 hy.2

theorem isRemovable_of_notMem {x : M} (hx : x ∉ A.sing) : A.IsRemovable x := by
  obtain ⟨e, he, hxe⟩ := A.exists_chart hx
  exact ⟨e, hxe, isCompatibleChart_of_mem he⟩

variable (A) in
/-- The removable points form an open set. -/
theorem isOpen_setOf_isRemovable : IsOpen {x | A.IsRemovable x} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨ψ, hx, hψ⟩ =>
    mem_of_superset (ψ.open_source.mem_nhds hx) fun _ hy => ⟨ψ, hy, hψ⟩

/-- **An isomorphism of open sets pulls a compatible chart back to a compatible chart.** -/
theorem IsIso.isCompatibleChart_trans {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ)
    {ψ : OpenPartialHomeomorph N X} (hψ : B.IsCompatibleChart ψ) :
    A.IsCompatibleChart (φ.trans ψ) := by
  intro e he y hy
  have hyφ : y ∈ φ.source := by
    have := hy.1; rw [OpenPartialHomeomorph.trans_source] at this; exact this.1
  have hyψ : φ y ∈ ψ.source := by
    have := hy.1; rw [OpenPartialHomeomorph.trans_source] at this; exact this.2
  have hys : y ∉ A.sing := notMem_sing_of_mem_atlas he hy.2
  obtain ⟨e', he', hye'⟩ := B.exists_chart fun hs => hys ((h.1 y hyφ).1 hs)
  obtain ⟨g, hg⟩ := hψ e' he' (φ y) ⟨hyψ, hye'⟩
  obtain ⟨g', hg'⟩ := h.2 y hyφ hys e he hy.2 e' he' hye'
  refine ⟨g'⁻¹ * g, ?_⟩
  filter_upwards [(φ.continuousAt hyφ).eventually hg, hg'] with z h1 h2
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, mul_smul, ← h1, h2, inv_smul_smul]

/-- **Isomorphisms of open sets match the removable points.** -/
theorem IsIso.isRemovable_iff {φ : OpenPartialHomeomorph M N} (h : A.IsIso B φ) {x : M}
    (hx : x ∈ φ.source) : B.IsRemovable (φ x) ↔ A.IsRemovable x := by
  constructor
  · rintro ⟨ψ, hψx, hψ⟩
    exact ⟨φ.trans ψ, by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hψx⟩,
      h.isCompatibleChart_trans hψ⟩
  · rintro ⟨ψ, hψx, hψ⟩
    refine ⟨φ.symm.trans ψ, ?_, h.symm.isCompatibleChart_trans hψ⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hψx⟩

/-! ## 2. From a presentation to a singular `(G, X)`-manifold -/

section ToSingular

variable [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]

omit [LocallyConnectedSpace X] [T2Space X] in
/-- If the marked set is skeletal, the charts of a presentation form an almost everywhere atlas. -/
theorem isAEAtlas (hA : IsSkeletal A.sing) : IsAEAtlas G A.atlas :=
  ⟨isGXAtlas_of_symm_trans_mem A.compatible, by rw [A.support_eq]; exact hA⟩

variable (A) in
/-- **From a presentation to a singular `(G, X)`-manifold**: when the marked set is skeletal, the
charts generate a maximal almost everywhere atlas. -/
@[reducible] def toSingularGXStructure (hA : IsSkeletal A.sing) : SingularGXStructure G X M :=
  ⟨maximalAEAtlas G A.atlas, (isAEAtlas hA).isMaximalAEAtlas_maximalAEAtlas⟩

/-- **The maximal atlas is the set of the compatible charts.** -/
theorem mem_maximalAEAtlas_iff (hA : IsSkeletal A.sing) {ψ : OpenPartialHomeomorph M X} :
    ψ ∈ maximalAEAtlas G A.atlas ↔ A.IsCompatibleChart ψ := by
  have h := isAEAtlas hA
  constructor
  · intro hψ e he y hy
    exact h.maximalAEAtlas.1.eventually_smul_eq hψ (h.subset_maximalAEAtlas he) hy.1 hy.2
  · intro hψ
    have hGX : IsGXAtlas G (insert ψ A.atlas) := by
      refine isGXAtlas_of_eventually fun e he e' he' x hx => ?_
      rcases he with rfl | he <;> rcases he' with rfl | he'
      · exact ⟨1, Eventually.of_forall fun _ => (one_smul G _).symm⟩
      · exact hψ e' he' x hx
      · obtain ⟨g, hg⟩ := hψ e he x ⟨hx.2, hx.1⟩
        exact ⟨g⁻¹, by filter_upwards [hg] with z hz; rw [hz, inv_smul_smul]⟩
      · exact h.1.eventually_smul_eq he he' hx.1 hx.2
    exact subset_maximalAEAtlas
      ⟨hGX, h.2.mono (support_mono (subset_insert _ _)) (isOpen_support _)⟩
      (hGX.isThinner_completion_of_subset (subset_insert _ _)) (mem_insert _ _)

theorem isRemovable_iff_mem_support (hA : IsSkeletal A.sing) {x : M} :
    A.IsRemovable x ↔ x ∈ support (maximalAEAtlas G A.atlas) := by
  rw [mem_support]
  exact ⟨fun ⟨ψ, hx, hψ⟩ => ⟨ψ, (mem_maximalAEAtlas_iff hA).2 hψ, hx⟩,
    fun ⟨ψ, hψ, hx⟩ => ⟨ψ, hx, (mem_maximalAEAtlas_iff hA).1 hψ⟩⟩

/-- **The singular set of the maximal atlas is the set of the marked points that are not
removable.** -/
theorem sing_toSingularGXStructure (hA : IsSkeletal A.sing) :
    letI := A.toSingularGXStructure hA
    Sing G X M = {x ∈ A.sing | ¬ A.IsRemovable x} := by
  ext x
  show x ∉ support (maximalAEAtlas G A.atlas) ↔ _
  rw [← isRemovable_iff_mem_support hA]
  exact ⟨fun h => ⟨by_contra fun hx => h (isRemovable_of_notMem hx), h⟩, fun h => h.2⟩

/-- The singular set lies in the marked set. -/
theorem sing_toSingularGXStructure_subset (hA : IsSkeletal A.sing) :
    letI := A.toSingularGXStructure hA
    Sing G X M ⊆ A.sing := by
  rw [sing_toSingularGXStructure hA]; exact fun _ h => h.1

/-- **Nothing is forgotten iff no mark is removable.** -/
theorem sing_toSingularGXStructure_eq_iff (hA : IsSkeletal A.sing) :
    letI := A.toSingularGXStructure hA
    Sing G X M = A.sing ↔ A.HasNoRemovableMark := by
  rw [sing_toSingularGXStructure hA]
  exact ⟨fun h x hx => (h.symm.subset hx).2, fun h =>
    Subset.antisymm (fun _ hx => hx.1) fun x hx => ⟨hx, h x hx⟩⟩

end ToSingular

end SingularChartStructure

/-! ## 3. The statement on atlases -/

/-- **A skeletal set and an atlas of its complement determine one maximal almost everywhere atlas.**
Let `(G, X)` be rigid, `X` locally connected and Hausdorff, `S ⊆ M` skeletal and `𝒜` a `(G, X)`-atlas
whose domains cover exactly `M ∖ S`. One and only one maximal almost everywhere atlas on `M` contains
`𝒜`; and a point `x` of `M` is regular for it iff a homeomorphism from an open neighbourhood of `x` onto
an open set of `X` is compatible with every element of `𝒜`: near each common point, they differ by an
element of `G`. -/
theorem existsUnique_maximalAEAtlas_of_isSkeletal [LocallyConnectedSpace X] [T2Space X]
    [IsRigidAction G X] {S : Set M} (hS : IsSkeletal S) {𝒜 : Set (OpenPartialHomeomorph M X)}
    (h𝒜 : IsGXAtlas G 𝒜) (hsupp : support 𝒜 = Sᶜ) :
    (∃! 𝓜 : Set (OpenPartialHomeomorph M X), IsMaximalAEAtlas G 𝓜 ∧ 𝒜 ⊆ 𝓜) ∧
      ∀ 𝓜 : Set (OpenPartialHomeomorph M X), IsMaximalAEAtlas G 𝓜 → 𝒜 ⊆ 𝓜 → ∀ x : M,
        x ∈ support 𝓜 ↔ ∃ ψ : OpenPartialHomeomorph M X, x ∈ ψ.source ∧
          ∀ e ∈ 𝒜, ∀ y ∈ ψ.source ∩ e.source, ∃ g : G, ∀ᶠ z in 𝓝 y, e z = g • ψ z := by
  have hae : IsAEAtlas G 𝒜 := ⟨h𝒜, by rw [hsupp]; exact hS⟩
  have huniq : ∀ 𝓜 : Set (OpenPartialHomeomorph M X), IsMaximalAEAtlas G 𝓜 → 𝒜 ⊆ 𝓜 →
      𝓜 = maximalAEAtlas G 𝒜 := fun 𝓜 h h' => by
    rw [maximalAEAtlas_eq_of_aeLe hae h.1 (h.1.1.isThinner_completion_of_subset h'),
      h.maximalAEAtlas_eq]
  refine ⟨⟨_, ⟨hae.isMaximalAEAtlas_maximalAEAtlas, hae.subset_maximalAEAtlas⟩,
    fun 𝓜 h => huniq 𝓜 h.1 h.2⟩, fun 𝓜 h h' x => ?_⟩
  rw [huniq 𝓜 h h']
  exact (SingularChartStructure.isRemovable_iff_mem_support (A :=
    ⟨S, 𝒜, fun _ he _ he' => h𝒜.symm_trans_mem he he', hsupp⟩) hS).symm

/-! ## 4. From a singular `(G, X)`-manifold to a presentation; the two composites -/

section ToChart

variable [LocallyConnectedSpace X]

/-- **From a singular `(G, X)`-manifold to a presentation**: mark `Sing(M)`, and take the maximal
atlas. -/
def SingularGXStructure.toChartStructure (S : SingularGXStructure G X M) :
    SingularChartStructure G X M where
  sing := Sing G X M
  atlas := GX.aeAtlas G X M
  compatible _ he _ he' := (GX.isMaximalAEAtlas_aeAtlas G X M).1.1.symm_trans_mem he he'
  support_eq := (compl_compl _).symm

theorem SingularGXStructure.sing_toChartStructure (S : SingularGXStructure G X M) :
    S.toChartStructure.sing = Sing G X M := rfl

theorem SingularGXStructure.atlas_toChartStructure (S : SingularGXStructure G X M) :
    S.toChartStructure.atlas = GX.aeAtlas G X M := rfl

theorem SingularGXStructure.isSkeletal_toChartStructure (S : SingularGXStructure G X M) :
    IsSkeletal S.toChartStructure.sing := isSkeletal_sing G X M

omit [ContinuousConstSMul G X] [LocallyConnectedSpace X] in
/-- A singular `(G, X)`-structure is its maximal atlas. -/
theorem SingularGXStructure.ext_aeAtlas {S T : SingularGXStructure G X M}
    (h : S.aeAtlas = T.aeAtlas) : S = T := by
  cases S; cases T; cases h; rfl

/-- The presentation of a singular `(G, X)`-manifold is complete. -/
theorem SingularGXStructure.isCompletePresentation_toChartStructure [IsRigidAction G X]
    (S : SingularGXStructure G X M) : S.toChartStructure.IsCompletePresentation :=
  fun _ hψ => (GX.isMaximalAEAtlas_aeAtlas G X M).mem_of_compatible hψ

variable [T2Space X] [IsRigidAction G X]

/-- **The first composite is the identity**: the singular `(G, X)`-manifold presented by `Sing(M)`
and its maximal atlas is the one we started from. -/
theorem SingularGXStructure.toSingularGXStructure_toChartStructure (S : SingularGXStructure G X M) :
    S.toChartStructure.toSingularGXStructure S.isSkeletal_toChartStructure = S :=
  SingularGXStructure.ext_aeAtlas (GX.isMaximalAEAtlas_aeAtlas G X M).maximalAEAtlas_eq

namespace SingularChartStructure

variable {A A' : SingularChartStructure G X M} {B : SingularChartStructure G X N}

omit [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] in
/-- A complete presentation has no removable mark. -/
theorem IsCompletePresentation.hasNoRemovableMark (h : A.IsCompletePresentation) :
    A.HasNoRemovableMark := fun _ hx ⟨ψ, hψx, hψ⟩ => notMem_sing_of_mem_atlas (h ψ hψ) hψx hx

omit [T2Space X] in
/-- The presentation of a singular `(G, X)`-manifold has no removable mark. -/
theorem _root_.GX.SingularGXStructure.hasNoRemovableMark_toChartStructure
    (S : SingularGXStructure G X M) : S.toChartStructure.HasNoRemovableMark :=
  S.isCompletePresentation_toChartStructure.hasNoRemovableMark

/-- **The second composite forgets the removable marks and completes the atlas.** -/
theorem toChartStructure_toSingularGXStructure (hA : IsSkeletal A.sing) :
    (A.toSingularGXStructure hA).toChartStructure.sing = {x ∈ A.sing | ¬ A.IsRemovable x} ∧
      (A.toSingularGXStructure hA).toChartStructure.atlas = {ψ | A.IsCompatibleChart ψ} ∧
      A.atlas ⊆ (A.toSingularGXStructure hA).toChartStructure.atlas :=
  ⟨sing_toSingularGXStructure hA, ext fun _ => mem_maximalAEAtlas_iff hA,
    (isAEAtlas hA).subset_maximalAEAtlas⟩

omit [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] in
/-- The marked set is the complement of the support, so a presentation is its atlas. -/
theorem ext_atlas (h : A.atlas = A'.atlas) : A = A' := by
  have hs : A.sing = A'.sing := by
    rw [← compl_inj_iff, ← A.support_eq, ← A'.support_eq, h]
  cases A; cases A'; cases h; cases hs; rfl

/-- **The second composite is the identity exactly on the complete presentations.** -/
theorem toChartStructure_toSingularGXStructure_eq_iff (hA : IsSkeletal A.sing) :
    (A.toSingularGXStructure hA).toChartStructure = A ↔ A.IsCompletePresentation := by
  constructor
  · intro h
    rw [← h]
    exact SingularGXStructure.isCompletePresentation_toChartStructure _
  · intro h
    refine ext_atlas (Subset.antisymm (fun ψ hψ => h ψ ?_)
      (toChartStructure_toSingularGXStructure hA).2.2)
    exact (mem_maximalAEAtlas_iff hA).1 hψ

/-! ## 5. When two presentations define the same structure -/

/-- **Two presentations with skeletal marks define the same singular `(G, X)`-manifold iff their
charts are compatible.** -/
theorem toSingularGXStructure_eq_iff (hA : IsSkeletal A.sing) (hA' : IsSkeletal A'.sing) :
    A.toSingularGXStructure hA = A'.toSingularGXStructure hA' ↔ A.IsCompatible A' := by
  constructor
  · intro h e he e' he'
    have hm : maximalAEAtlas G A.atlas = maximalAEAtlas G A'.atlas :=
      congrArg (fun S : SingularGXStructure G X M => S.aeAtlas) h
    exact (isAEAtlas hA).maximalAEAtlas.1.symm_trans_mem ((isAEAtlas hA).subset_maximalAEAtlas he)
      (hm ▸ (isAEAtlas hA').subset_maximalAEAtlas he')
  · intro h
    have key : ∀ {P Q : SingularChartStructure G X M}, IsSkeletal P.sing → IsSkeletal Q.sing →
        P.IsCompatible Q → maximalAEAtlas G Q.atlas ⊆ maximalAEAtlas G P.atlas := by
      intro P Q hP hQ hPQ
      have hsub : Q.atlas ⊆ maximalAEAtlas G P.atlas := fun e' he' =>
        (mem_maximalAEAtlas_iff hP).2 fun e he y hy => by
          obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (hPQ e he e' he') hy.2 hy.1
          exact ⟨g⁻¹, by filter_upwards [hg] with z hz; rw [hz, inv_smul_smul]⟩
      have hPm := (isAEAtlas hP).maximalAEAtlas
      rw [maximalAEAtlas_eq_of_aeLe (isAEAtlas hQ) hPm
        (hPm.1.isThinner_completion_of_subset hsub)]
      exact (isAEAtlas hP).isMaximalAEAtlas_maximalAEAtlas.maximalAEAtlas_eq.subset
    have h' : A'.IsCompatible A := fun e' he' e he => symm_trans_mem_gxGroupoid fun x hx => by
      obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (h e he e' he') hx.2 hx.1
      exact ⟨g⁻¹, by filter_upwards [hg] with z hz; rw [hz, inv_smul_smul]⟩
    exact SingularGXStructure.ext_aeAtlas (Subset.antisymm (key hA' hA h') (key hA hA' h))

/-- **Without removable marks, compatible presentations mark the same set**: it is the singular set
of the manifold they define. -/
theorem IsCompatible.sing_eq (h : A.IsCompatible A') (hA : IsSkeletal A.sing)
    (hA' : IsSkeletal A'.sing) (hn : A.HasNoRemovableMark) (hn' : A'.HasNoRemovableMark) :
    A.sing = A'.sing := by
  rw [← (sing_toSingularGXStructure_eq_iff hA).2 hn,
    ← (sing_toSingularGXStructure_eq_iff hA').2 hn', (toSingularGXStructure_eq_iff hA hA').2 h]

/-- Every presentation with skeletal marks is compatible with the one without removable marks: the
marks on the removable points can be forgotten. -/
theorem isCompatible_toChartStructure (hA : IsSkeletal A.sing) :
    A.IsCompatible (A.toSingularGXStructure hA).toChartStructure := by
  rw [← toSingularGXStructure_eq_iff hA (SingularGXStructure.isSkeletal_toChartStructure _),
    SingularGXStructure.toSingularGXStructure_toChartStructure]

/-- **Each presentation with skeletal marks has a presentation without removable marks, and the marks of
the latter are determined**: some presentation compatible with `A` has no removable mark, and every
such presentation marks exactly the points which `A` marks and which are not removable for `A`. -/
theorem exists_isCompatible_hasNoRemovableMark (hA : IsSkeletal A.sing) :
    (∃ A' : SingularChartStructure G X M, A.IsCompatible A' ∧ IsSkeletal A'.sing ∧
      A'.HasNoRemovableMark) ∧
    ∀ A' : SingularChartStructure G X M, A.IsCompatible A' → IsSkeletal A'.sing →
      A'.HasNoRemovableMark → A'.sing = {x ∈ A.sing | ¬ A.IsRemovable x} := by
  refine ⟨⟨_, isCompatible_toChartStructure hA, SingularGXStructure.isSkeletal_toChartStructure _,
    SingularGXStructure.hasNoRemovableMark_toChartStructure _⟩, fun A' h hA' hn => ?_⟩
  rw [← sing_toSingularGXStructure hA, (toSingularGXStructure_eq_iff hA hA').2 h]
  exact ((sing_toSingularGXStructure_eq_iff hA').2 hn).symm

omit [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] in
/-- **The identity is an isomorphism of presentations iff they are compatible and mark the same
points.** -/
theorem isIso_refl_iff : A.IsIso A' (OpenPartialHomeomorph.refl M) ↔
    A.IsCompatible A' ∧ A.sing = A'.sing := by
  constructor
  · intro h
    refine ⟨fun e he e' he' => symm_trans_mem_gxGroupoid fun x hx =>
      h.2 x trivial (notMem_sing_of_mem_atlas he hx.1) e he hx.1 e' he' hx.2, ?_⟩
    ext x
    exact (h.1 x trivial).symm
  · rintro ⟨h, hs⟩
    exact ⟨fun x _ => by rw [hs]; rfl, fun x _ _ e he hxe e' he' hxe' =>
      eventually_smul_eq_of_mem_gxGroupoid (h e he e' he') hxe hxe'⟩

end SingularChartStructure

variable (G X M) in
/-- **A singular `(G, X)`-manifold is a complete presentation with skeletal marks**: the two
constructions are inverse bijections. -/
def SingularGXStructure.equivComplete : SingularGXStructure G X M ≃
    {A : SingularChartStructure G X M // IsSkeletal A.sing ∧ A.IsCompletePresentation} where
  toFun S := ⟨S.toChartStructure, S.isSkeletal_toChartStructure,
    S.isCompletePresentation_toChartStructure⟩
  invFun A := A.1.toSingularGXStructure A.2.1
  left_inv S := S.toSingularGXStructure_toChartStructure
  right_inv A := Subtype.ext
    ((SingularChartStructure.toChartStructure_toSingularGXStructure_eq_iff A.2.1).2 A.2.2)

variable (G X M) in
/-- Compatibility, on the presentations with skeletal marks: an equivalence relation. -/
def SingularChartStructure.compatibleSetoid :
    Setoid {A : SingularChartStructure G X M // IsSkeletal A.sing} where
  r A B := A.1.IsCompatible B.1
  iseqv := by
    refine ⟨fun A => A.1.compatible, fun {A B} h => ?_, fun {A B C} h h' => ?_⟩
    · exact (SingularChartStructure.toSingularGXStructure_eq_iff B.2 A.2).1
        ((SingularChartStructure.toSingularGXStructure_eq_iff A.2 B.2).2 h).symm
    · exact (SingularChartStructure.toSingularGXStructure_eq_iff A.2 C.2).1
        (((SingularChartStructure.toSingularGXStructure_eq_iff A.2 B.2).2 h).trans
          ((SingularChartStructure.toSingularGXStructure_eq_iff B.2 C.2).2 h'))

variable (G X M) in
/-- **The singular `(G, X)`-manifolds are the presentations with skeletal marks, up to
compatibility.** -/
def SingularGXStructure.equivQuotient :
    Quotient (SingularChartStructure.compatibleSetoid G X M) ≃ SingularGXStructure G X M where
  toFun := Quotient.lift (fun A => A.1.toSingularGXStructure A.2) fun A B h =>
    (SingularChartStructure.toSingularGXStructure_eq_iff A.2 B.2).2 h
  invFun S := Quotient.mk _ ⟨S.toChartStructure, S.isSkeletal_toChartStructure⟩
  left_inv q := Quotient.inductionOn q fun A => Quotient.sound
    ((SingularChartStructure.compatibleSetoid G X M).symm
      (SingularChartStructure.isCompatible_toChartStructure A.2))
  right_inv S := S.toSingularGXStructure_toChartStructure

end ToChart

/-! ## 6. Isomorphisms -/

section Iso

variable [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X]

/-- **For singular `(G, X)`-manifolds the two notions of isomorphism agree**: a homeomorphism is an
isomorphism of the presentations iff it is an almost everywhere `(G, X)`-morphism. It then matches
the singular sets. -/
theorem SingularGXStructure.isIso_toChartStructure_iff (S : SingularGXStructure G X M)
    (T : SingularGXStructure G X N) (f : M ≃ₜ N) :
    S.toChartStructure.IsIso T.toChartStructure f.toOpenPartialHomeomorph ↔
      IsAEMorphism G X f := by
  have hS := GX.isMaximalAEAtlas_aeAtlas G X M
  have hT := GX.isMaximalAEAtlas_aeAtlas G X N
  constructor
  · intro h
    refine (isAEMorphismOf_iff hT.1).2 ⟨f.continuous, _, hS.1.2, ?_⟩
    have hmaps : MapsTo f (support (GX.aeAtlas G X M)) (support (GX.aeAtlas G X N)) := fun x hx => by
      by_contra hfx
      exact (h.1 x trivial).1 hfx hx
    refine IsRegularOn.of_exists hS.1.1 hT.1.1 (isOpen_support _) subset_rfl hmaps
      f.continuous.continuousOn fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := mem_support.1 hx
    obtain ⟨e', he', hxe'⟩ := mem_support.1 (hmaps hx)
    exact ⟨e, he, e', he', hxe, hxe', h.2 x trivial (fun hs => hs hx) e he hxe e' he' hxe'⟩
  · intro h
    have hpre := (IsAEMorphism.preimage_reg_sing h f.isLocalHomeomorph).2
    refine ⟨fun x _ => (Set.ext_iff.1 hpre x), fun x _ _ e he hxe e' he' hxe' => ?_⟩
    have hx : x ∈ regLocusOf G (GX.aeAtlas G X M) (GX.aeAtlas G X N) f := by
      rw [IsAEMorphismOf.regLocusOf_eq hS.1 hT.1 h]
      exact ⟨mem_support.2 ⟨e, he, hxe⟩, mem_support.2 ⟨e', he', hxe'⟩⟩
    exact (isRegularOn_regLocusOf (G := G) _ _ f).exists_smul_eq x hx e he e' he' hxe hxe'

namespace SingularChartStructure

variable {A : SingularChartStructure G X M} {B : SingularChartStructure G X N}

/-- **The isomorphisms of open sets, compared**: a homeomorphism `φ` between open sets of `M` and `N`
is an isomorphism of the presentations iff it is one for the singular `(G, X)`-manifolds they define,
and respects the marks. -/
theorem isIso_iff_toChartStructure (hA : IsSkeletal A.sing) (hB : IsSkeletal B.sing)
    {φ : OpenPartialHomeomorph M N} : A.IsIso B φ ↔
      (A.toSingularGXStructure hA).toChartStructure.IsIso
        (B.toSingularGXStructure hB).toChartStructure φ ∧
      ∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing := by
  constructor
  · intro h
    refine ⟨⟨fun x hx => ?_, fun x hx _ e he hxe e' he' hxe' => ?_⟩, h.1⟩
    · show φ x ∉ support (maximalAEAtlas G B.atlas) ↔ x ∉ support (maximalAEAtlas G A.atlas)
      rw [← isRemovable_iff_mem_support hB, ← isRemovable_iff_mem_support hA, h.isRemovable_iff hx]
    · have hm : φ.trans e' ∈ maximalAEAtlas G A.atlas := (mem_maximalAEAtlas_iff hA).2
        (h.isCompatibleChart_trans ((mem_maximalAEAtlas_iff hB).1 he'))
      exact (isAEAtlas hA).maximalAEAtlas.1.eventually_smul_eq he hm hxe
        (by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hxe'⟩)
  · rintro ⟨h, hs⟩
    refine ⟨hs, fun x hx hxs e he hxe e' he' hxe' => ?_⟩
    exact h.2 x hx (fun h' => hxs (sing_toSingularGXStructure_subset hA h')) e
      ((isAEAtlas hA).subset_maximalAEAtlas he) hxe e' ((isAEAtlas hB).subset_maximalAEAtlas he') hxe'

/-- **The isomorphisms compared**: a homeomorphism is an isomorphism of the presentations iff it is
an isomorphism of the singular `(G, X)`-manifolds they define (an almost everywhere
`(G, X)`-morphism), and respects the marks. -/
theorem isIso_iff_isAEMorphism (hA : IsSkeletal A.sing) (hB : IsSkeletal B.sing) (f : M ≃ₜ N) :
    letI := A.toSingularGXStructure hA
    letI := B.toSingularGXStructure hB
    A.IsIso B f.toOpenPartialHomeomorph ↔
      IsAEMorphism G X f ∧ ∀ x, f x ∈ B.sing ↔ x ∈ A.sing := by
  rw [isIso_iff_toChartStructure hA hB, SingularGXStructure.isIso_toChartStructure_iff]
  exact and_congr_right fun _ => ⟨fun h x => h x trivial, fun h x _ => h x⟩

/-- **Without removable marks the two notions of isomorphism agree.** -/
theorem isIso_iff_isAEMorphism_of_hasNoRemovableMark (hA : IsSkeletal A.sing)
    (hB : IsSkeletal B.sing) (hnA : A.HasNoRemovableMark) (hnB : B.HasNoRemovableMark)
    (f : M ≃ₜ N) :
    letI := A.toSingularGXStructure hA
    letI := B.toSingularGXStructure hB
    A.IsIso B f.toOpenPartialHomeomorph ↔ IsAEMorphism G X f := by
  letI := A.toSingularGXStructure hA
  letI := B.toSingularGXStructure hB
  rw [isIso_iff_isAEMorphism hA hB]
  refine and_iff_left_of_imp fun h x => ?_
  rw [← (sing_toSingularGXStructure_eq_iff hA).2 hnA, ← (sing_toSingularGXStructure_eq_iff hB).2 hnB]
  exact Set.ext_iff.1 (h.preimage_reg_sing f.isLocalHomeomorph).2 x

/-- The presentations of a singular `(G, X)`-manifold, seen from a homeomorphism `f`: the singular
manifolds defined by `A` and `B` are isomorphic through `f` iff `f` is an isomorphism once the
removable marks of both are forgotten. -/
theorem isAEMorphism_iff_isIso_toChartStructure (hA : IsSkeletal A.sing) (hB : IsSkeletal B.sing)
    (f : M ≃ₜ N) :
    letI := A.toSingularGXStructure hA
    letI := B.toSingularGXStructure hB
    IsAEMorphism G X f ↔ (A.toSingularGXStructure hA).toChartStructure.IsIso
      (B.toSingularGXStructure hB).toChartStructure f.toOpenPartialHomeomorph :=
  (SingularGXStructure.isIso_toChartStructure_iff _ _ f).symm

/-- **A map that reads in `G` off the marks is a morphism**: `f` continuous, sending the unmarked
points to unmarked points and reading in charts as an element of `G` near each of them, is an almost
everywhere `(G, X)`-morphism of the singular manifolds defined. It need not be injective: a branched
covering is one. -/
theorem isAEMorphism_of_eventually (hA : IsSkeletal A.sing) (hB : IsSkeletal B.sing) {f : M → N}
    (hf : Continuous f) (hmaps : ∀ x, x ∉ A.sing → f x ∉ B.sing)
    (h : ∀ x, x ∉ A.sing → ∃ e ∈ A.atlas, ∃ e' ∈ B.atlas, x ∈ e.source ∧ f x ∈ e'.source ∧
      ∃ g : G, ∀ᶠ y in 𝓝 x, e' (f y) = g • e y) :
    letI := A.toSingularGXStructure hA
    letI := B.toSingularGXStructure hB
    IsAEMorphism G X f := by
  have hAa := isAEAtlas hA
  have hBa := isAEAtlas hB
  refine (isAEMorphismOf_iff hBa.maximalAEAtlas).2 ⟨hf, _, hA, ?_⟩
  refine IsRegularOn.of_exists hAa.maximalAEAtlas.1 hBa.maximalAEAtlas.1 A.isOpen_compl_sing ?_ ?_
    hf.continuousOn fun x hx => ?_
  · rw [← A.support_eq]; exact support_mono hAa.subset_maximalAEAtlas
  · intro x hx
    refine support_mono hBa.subset_maximalAEAtlas ?_
    rw [B.support_eq]; exact hmaps x hx
  · obtain ⟨e, he, e', he', h1, h2, h3⟩ := h x hx
    exact ⟨e, hAa.subset_maximalAEAtlas he, e', hBa.subset_maximalAEAtlas he', h1, h2, h3⟩

end SingularChartStructure

end Iso

/-! ## 7. When the marks are skeletal -/

/-- **The local test for a presentation**, `X` locally connected: the marked set is skeletal when each
marked point has arbitrarily small open neighbourhoods whose unmarked part is connected and not
empty (`GX.isSkeletal_of_local`; nothing is to be checked at the other points). -/
theorem SingularChartStructure.isSkeletal_sing_of_local [LocallyConnectedSpace X]
    (A : SingularChartStructure G X M)
    (h : ∀ x ∈ A.sing, ∀ U ∈ 𝓝 x, ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing)) :
    IsSkeletal A.sing := by
  refine isSkeletal_of_local A.isClosed_sing fun x U hU => ?_
  by_cases hx : x ∈ A.sing
  · obtain ⟨V, hVU, hVo, hxV, hVc⟩ := h x hx U hU
    exact ⟨V, hVo, hxV, hVU, hVc.nonempty, hVc.isPreconnected⟩
  · obtain ⟨e, he, hxe⟩ := A.exists_chart hx
    have hxV : x ∈ interior U ∩ e.source := ⟨mem_interior_iff_mem_nhds.2 hU, hxe⟩
    set V := connectedComponentIn (interior U ∩ e.source) x
    have hVs : V ⊆ interior U ∩ e.source := connectedComponentIn_subset _ _
    have hV : V ∩ A.singᶜ = V := inter_eq_left.2 fun y hy =>
      notMem_sing_of_mem_atlas he (hVs hy).2
    refine ⟨V, isOpen_connectedComponentIn_of_subset_source e
      (isOpen_interior.inter e.open_source) inter_subset_right x, mem_connectedComponentIn hxV,
      hVs.trans (inter_subset_left.trans interior_subset), ?_, ?_⟩ <;> rw [hV]
    · exact ⟨x, mem_connectedComponentIn hxV⟩
    · exact isPreconnected_connectedComponentIn

end GX
