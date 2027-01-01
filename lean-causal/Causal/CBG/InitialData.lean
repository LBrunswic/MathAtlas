import Causal.CBG.Maximal
import Causal.CExtConnexeCauchy.Basic

/-!
# The maximal development of initial data (Sbierski Thms 2.7, 2.8 for data) over a CBG geometry

Programme target `T-abs-cbg-initial-data` (`programme/roadmap.toml`; layer 1: it imports
`Causal.CBG.Maximal` and `Causal.CExtConnexeCauchy.Basic`, both ETT-layer; no model, no metric notion
in a statement). **No label is marked**: layer 3 (the Einstein geometry, its local well-posedness) is
owed. Served, in `papers/sbierski-mghd/legacy/labeled/Maximal_GHD2.tex`:
`mghddef:globally_hyperbolic_development_ghd` (l.360), `mghddef:extension` (l.369),
`mghddef:PreDefCGHD` (Def 2.3, l.374), `mghdthm:LocalTheory` (Thm 2.6, l.403, second half, as a
hypothesis), `mghdthm:CommonExtension` (Thm 2.7, l.411), `mghdthm:MGHD` (Thm 2.8, l.417).

> Given initial data for the vacuum Einstein equations, there exists a GHD, and for any two GHDs of
> the same initial data, there exists a CGHD. (Thm 2.6)

> Given two GHDs $M$ and $M'$ of the same initial data, there exists a GHD $\tilde{M}$ that is an
> extension of $M$ and $M'$. (Thm 2.7)

> Given initial data there exists a GHD $\tilde{M}$ that is an extension of any other GHD of the same
> initial data. The GHD $\tilde{M}$ is unique up to isometry and is called the maximal globally
> hyperbolic development (MGHD) of the given initial data. (Thm 2.8)

## The datum

`Causal.CBG.cbg` takes a globally hyperbolic spacetime `M₀` as datum. Here the datum is a topological
space `Sig` with a class `𝒟` of developments: `DataDev 𝔊 Sig` is a globally hyperbolic admissible
spacetime with `Sig` embedded onto a Cauchy surface, a morphism over `Sig` a structure morphism
commuting with the embeddings, and `𝒟 : Set (DataDev 𝔊 Sig)` **any** set of them (Sbierski's: those
with `ι^*g = ḡ`, `ι^*k = k̄`). What is assumed of `𝒟` is always an explicit hypothesis:

| hypothesis | what it is | what it is used for |
|---|---|---|
| `DataLocalUniqueness 𝒟` | Thm 2.6, second half | the common extension, hence every map into the maximal one |
| `ClosedUnderExtension 𝒟` | an extension of a member is a member | only that the glued spacetime is *in* `𝒟`; the maps into it do not need it (`DataDev.HasCommonSubDev.exists_isMorphism_ofDev`) |
| `ClosedUnderSubDev 𝒟` | a sub-development of a member is a member | only the converses (necessity of local uniqueness); not Thms 2.7, 2.8 |
| `𝒟.Nonempty` | Thm 2.6, first half | existence |
| `N₀.SurfaceRigid`, one `N₀ ∈ 𝒟` | first-order step of Cor 3.2 (l.453) | only the *uniqueness of the morphism*; not existence, not uniqueness up to isomorphism |

**The field equation belongs to `Geometry.Str`, never to `𝒟`.** The class may only impose conditions
at `ι(Sig)`: the metric, `k`, the smoothness of `ι`. Then `ClosedUnderExtension` holds: a morphism
over `Sig`, a local isometry with `f ∘ ι = ι'`, carries all three from `ι` to `ι'`, and the extension
solves the equation because every `DataDev` does. In a geometry of all Lorentzian metrics, with
« vacuum » a condition of the class, an extension of a vacuum development need not be vacuum:
`ClosedUnderExtension` fails and the theorems do not apply.

**What a smooth-vacuum model owes** (layer 3): a `Geometry` whose structures are the time-oriented
smooth *vacuum* Lorentzian metrics and whose morphisms are the local isometries preserving the time
orientation, with every field; for the class of the `(M, g, ι)`, `ι` smooth, `ι^*g = ḡ`, `ι^*k = k̄`:
non-emptiness and `DataLocalUniqueness` (Thm 2.6), `ClosedUnderExtension` (as above); for the unique
morphism, `SurfaceRigid` at one member (Cor 3.2's first-order step); for the converses,
`ClosedUnderSubDev`.

## What is proved (no `sorry`)

* **Thm 2.7 for data**, `exists_common_extension_data`.
* **Thm 2.8 for data as printed**: `isMaximalIn_ofDev` (the maximal development of the spacetime
  `N₀`, for *any one* `N₀ ∈ 𝒟`, is a development of the datum receiving every other),
  `exists_isMaximalIn`, and uniqueness up to isomorphism over `Sig`, `DataDev.IsMaximalIn.exists_iso`
  (indeed every morphism out of it is bijective, `DataDev.IsMaximalIn.bijective`).
* **The universal reading (DEC-59)**: `isUniversalIn_ofDev`, `exists_isUniversalIn`,
  `DataDev.IsUniversalIn.existsUnique_iso`, under `SurfaceRigid` at one development.
  `DataDev.IsMaximalIn.isUniversalIn_iff`: a maximal member is universal iff morphisms over `Sig`
  between members are unique, so the universal reading needs that uniqueness from somewhere.
* **The ETT/Barbot reading**: `DataDev.isMaximalIn_iff_forall_bijective`.
* **Local uniqueness is necessary**: two developments have a common sub-development iff they have a
  common extension (`DataDev.hasCommonSubDev_iff_hasCommonExtension`); hence
  `dataLocalUniqueness_iff_exists_isMaximalIn` and `not_exists_isMaximalIn_of_not_hasCommonSubDev`.
* **The classes with these properties**: `germClass N₀`, the developments sharing a Cauchy
  sub-development with `N₀`, satisfies the two closures and local uniqueness in every geometry, for a
  connected datum
  (`closedUnderExtension_germClass`, `closedUnderSubDev_germClass`, `dataLocalUniqueness_germClass`),
  and, for a connected datum, the non-empty classes with these properties are exactly the
  `germClass N₀` (`DataLocalUniqueness.eq_germClass`; the empty class has them too,
  `dataClass_empty`). This is formal: that Sbierski's class is `germClass N₀` is Thm 2.6 (SCOPE).

## Hypothesis checklist

| paper | here |
|---|---|
| GHD of `(M̄, ḡ, k̄)` (Def 2.1) | ⚠ reading: `DataDev` and membership in `𝒟`; `ι` a topological embedding onto a Cauchy surface (ETT's: met exactly once by every inextensible *causal* curve) |
| extension: « time orientation preserving isometric embedding » with `ψ ∘ ι = ι'` (Def 2.2) | ✓ `DataDev.IsMorphism`; `IsMor` preserves the causal order (`Geometry.isEMorphismOn_of_isMor`), hence the time orientation; injectivity derived (`DataDev.IsMorphism.injective`, Lemma 3.3) |
| CGHD (Def 2.3) | ✓ `DataDev.HasCommonSubDev`; in `𝒟` in `DataLocalUniqueness` |
| Thm 2.6 | ⚠ named: a localisation hypothesis, `DataLocalUniqueness 𝒟`, and `𝒟.Nonempty` |
| (implicit) an extension of a GHD of the data is a GHD of the data | ⚠ named: `ClosedUnderExtension 𝒟` |
| `M̄` connected | ✓ `[ConnectedSpace Sig]`, only for the converses and `germClass` |
| second countable | ✓ carried by `DataDev` (as `Dev`); proved for the maximal one, inside `cbg` |
| morphisms unique (not in Thm 2.8; Cor 3.2) | ⚠ `SurfaceRigid` at one development, for the universal reading only |

## SCOPE (disclosed)

* `DataLocalUniqueness` is the predicate `T-lad-development-nodes` plans as `data_local_uniqueness`.
* **`SurfaceRigid` and A1** (`Geometry.rigid`). A1 starts from agreement on an open set; morphisms over
  `Sig` agree on `ι(Sig)`. The witness that A1 does not give the second,
  `isRigidFor_affine_not_surfaceRigid` (the increasing affine maps of the timelike line), has a
  one-point Cauchy surface: it is **`d = 0`**, where Sbierski assumes `d ≥ 1` (l.343). It is a morphism
  predicate on one spacetime; that it extends to a `Geometry` (affine 1-manifolds) is argued, not in
  Lean. **For `d ≥ 1` independence from A1 is not shown.** The auditor's sketch of a causal route
  there, unchecked: a morphism over `Sig` has a causally convex image, so it carries
  `J⁻(x) ∩ ι(Sig)` onto `J⁻(f x) ∩ ι'(Sig)`; if these traces separate the points near `ι(Sig)`, two
  morphisms agree on an open set and A1 concludes, with no metric input. For `cbg` the question does
  not arise, `M₀` being open in its developments.
* **Local uniqueness of `germClass N₀` is formal** and carries no PDE content. That the class of
  Sbierski's `(ḡ, k̄)`-developments equals `germClass N₀` is Thm 2.6 itself; `germClass N₀` must not be
  taken for « the developments of the same data ».
* Witnesses are in `campaign/T-abs-cbg-initial-data/Probe.lean`, which imports the flat model: in
  `flatGeometry d`, `germClass` of Minkowski space with its slice `ℝ^d` satisfies every hypothesis,
  `SurfaceRigid` included, and has two members neither of which extends the other; the class of all
  developments of `ℝ^(d+1)` has no local uniqueness and no maximal member.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u v

namespace CBG

/-! ### Developments of a datum -/

section Defs

/-- **A development of the datum `Sig`** (Sbierski Def 2.1, `Maximal_GHD2.tex:360`), over a
geometry: an admissible spacetime (Hausdorff, connected, second countable, a structure), globally
hyperbolic, with a topological embedding `emb : Sig → carrier` whose range is a Cauchy surface. No
globally hyperbolic `M₀` is given: this is what separates it from `CBG.Dev`. The conditions
`ι^*g = ḡ`, `ι^*k = k̄` are not here; they select a class of `DataDev`s. -/
structure DataDev (𝔊 : PreGeometry.{u}) (Sig : Type v) [TopologicalSpace Sig] where
  /-- The carrier. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [conn : ConnectedSpace carrier]
  [sc : SecondCountableTopology carrier]
  /-- The structure. -/
  str : 𝔊.Str carrier
  /-- The identification of `Sig` with a Cauchy surface. -/
  emb : Sig → carrier
  isEmbedding : IsEmbedding emb
  globallyHyperbolic : (𝔊.causality str).GloballyHyperbolic
  isCauchySurface : (𝔊.causality str).IsCauchySurface (range emb)

attribute [instance] DataDev.top DataDev.t2 DataDev.conn DataDev.sc

variable {𝔊 : PreGeometry.{u}} {Sig : Type v} [TopologicalSpace Sig]

/-- **A morphism over `Sig`** (Sbierski Def 2.2, `Maximal_GHD2.tex:369`: « a time orientation
preserving isometric embedding `ψ : M → M'` that preserves the initial data, i.e. `ψ ∘ ι = ι'` »): a
structure morphism commuting with the identifications of the Cauchy surface. `IsMor` preserves the
causal order (`Geometry.isEMorphismOn_of_isMor`), hence the time orientation. `N'` is an *extension* of `N`
when there is one. Its injectivity is a theorem (`DataDev.IsMorphism.injective`). -/
def DataDev.IsMorphism (N N' : DataDev 𝔊 Sig) (f : N.carrier → N'.carrier) : Prop :=
  𝔊.IsMor N.str N'.str ⊤ f ∧ f ∘ N.emb = N'.emb

/-- **A common Cauchy sub-development** of `N₁` and `N₂` exists (Sbierski's CGHD, the symmetric
Def 2.3, `Maximal_GHD2.tex:374`): a development of which both are extensions. -/
def DataDev.HasCommonSubDev (N₁ N₂ : DataDev 𝔊 Sig) : Prop :=
  ∃ (U : DataDev 𝔊 Sig) (f₁ : U.carrier → N₁.carrier) (f₂ : U.carrier → N₂.carrier),
    U.IsMorphism N₁ f₁ ∧ U.IsMorphism N₂ f₂

/-- **A common extension** of `N₁` and `N₂` exists (the conclusion of Sbierski Thm 2.7). -/
def DataDev.HasCommonExtension (N₁ N₂ : DataDev 𝔊 Sig) : Prop :=
  ∃ (P : DataDev 𝔊 Sig) (f₁ : N₁.carrier → P.carrier) (f₂ : N₂.carrier → P.carrier),
    N₁.IsMorphism P f₁ ∧ N₂.IsMorphism P f₂

/-- **Closure under extensions** of a class of developments: a development extending a member is a
member. For Sbierski's datum it holds when the field equation is part of `Geometry.Str`, so that every
`DataDev` solves it, and the class only imposes conditions at `ι(M̄)` (`ι^*g = ḡ`, `ι^*k = k̄`, `ι`
smooth): a morphism over `Sig` carries the metric, `k` and the smoothness of `ι`. It fails for a class
that imposes the equation itself. Used only to put the maximal development *in* the class. -/
def ClosedUnderExtension (𝒟 : Set (DataDev 𝔊 Sig)) : Prop :=
  ∀ N ∈ 𝒟, ∀ (N' : DataDev 𝔊 Sig) (f : N.carrier → N'.carrier), N.IsMorphism N' f → N' ∈ 𝒟

/-- **Closure under sub-developments** of a class of developments. Used only for the converses
(`DataLocalUniqueness` from a common extension), never for Thms 2.7 and 2.8. -/
def ClosedUnderSubDev (𝒟 : Set (DataDev 𝔊 Sig)) : Prop :=
  ∀ N ∈ 𝒟, ∀ (N' : DataDev 𝔊 Sig) (f : N'.carrier → N.carrier), N'.IsMorphism N f → N' ∈ 𝒟

/-- **Local uniqueness for the data** (`data_local_uniqueness`; Sbierski Thm 2.6, second half,
`Maximal_GHD2.tex:403`: « for any two GHDs of the same initial data, there exists a CGHD »): any two
developments of the class have a common Cauchy sub-development in the class. A localisation
hypothesis: for Einstein's equations it is local well-posedness. -/
def DataLocalUniqueness (𝒟 : Set (DataDev 𝔊 Sig)) : Prop :=
  ∀ N₁ ∈ 𝒟, ∀ N₂ ∈ 𝒟, ∃ U ∈ 𝒟, ∃ (f₁ : U.carrier → N₁.carrier) (f₂ : U.carrier → N₂.carrier),
    U.IsMorphism N₁ f₁ ∧ U.IsMorphism N₂ f₂

/-- **Maximal in the class, as printed** (Sbierski Thm 2.8, `Maximal_GHD2.tex:417`: « a GHD that is
an extension of any other GHD of the same initial data »): a member into which every member maps.
No uniqueness of the map is asked. -/
def DataDev.IsMaximalIn (𝒟 : Set (DataDev 𝔊 Sig)) (M : DataDev 𝔊 Sig) : Prop :=
  M ∈ 𝒟 ∧ ∀ N ∈ 𝒟, ∃ f : N.carrier → M.carrier, N.IsMorphism M f

/-- **Universal in the class** (the reading of DEC-59, for data): every member maps into it by a
unique morphism over `Sig`. -/
def DataDev.IsUniversalIn (𝒟 : Set (DataDev 𝔊 Sig)) (M : DataDev 𝔊 Sig) : Prop :=
  M ∈ 𝒟 ∧ ∀ N ∈ 𝒟, ∃! f : N.carrier → M.carrier, N.IsMorphism M f

/-- **Rigidity along the Cauchy surface** at `N₀` (the first-order step of Sbierski Cor 3.2,
`Maximal_GHD2.tex:453`): two morphisms defined on a neighbourhood `W` of `ι(Sig)`, both over `Sig`
with the same target, agree on some non-empty open subset of `W`. A localisation hypothesis, local
at `ι(Sig)`: `Geometry.rigid` (A1) starts from agreement on an open set and says nothing of
morphisms that agree on `ι(Sig)` only. -/
def DataDev.SurfaceRigid (N₀ : DataDev 𝔊 Sig) : Prop :=
  ∀ (N' : DataDev 𝔊 Sig) (W : Opens N₀.carrier), range N₀.emb ⊆ W →
    ∀ h₁ h₂ : N₀.carrier → N'.carrier, 𝔊.IsMor N₀.str N'.str W h₁ → 𝔊.IsMor N₀.str N'.str W h₂ →
      h₁ ∘ N₀.emb = N'.emb → h₂ ∘ N₀.emb = N'.emb →
        ∃ O : Opens N₀.carrier, O ≤ W ∧ (O : Set N₀.carrier).Nonempty ∧ EqOn h₁ h₂ O

/-- **The class generated by one development**: the developments having a common Cauchy
sub-development with `N₀`. It is not by definition the class of the developments of the same data
`(ḡ, k̄)`: that the two are equal is Sbierski's Thm 2.6. -/
def germClass (N₀ : DataDev 𝔊 Sig) : Set (DataDev 𝔊 Sig) := {N | N₀.HasCommonSubDev N}

end Defs

variable {𝔊 : Geometry.{u}} {Sig : Type v} [TopologicalSpace Sig]

namespace DataDev

/-! ### The category of developments over `Sig`, and the passage to `CBG.Dev` -/

theorem IsMorphism.id (N : DataDev 𝔊.toPreGeometry Sig) : N.IsMorphism N id :=
  ⟨𝔊.isMor_id _ _, rfl⟩

theorem IsMorphism.comp {N N' N'' : DataDev 𝔊.toPreGeometry Sig} {f : N.carrier → N'.carrier}
    {g : N'.carrier → N''.carrier} (hg : N'.IsMorphism N'' g) (hf : N.IsMorphism N' f) :
    N.IsMorphism N'' (g ∘ f) :=
  ⟨𝔊.isMor_comp hg.1 hf.1 (fun _ _ => trivial), by rw [comp_assoc, hf.2, hg.2]⟩

theorem isAcausal (N : DataDev 𝔊.toPreGeometry Sig) :
    (𝔊.causality N.str).IsAcausal (range N.emb) :=
  N.isCauchySurface.isAcausal (𝔊.causallyArcConnected N.str N.globallyHyperbolic)
    (Causality.curvesExtend_of_t1_secondCountable _)

/-- **Lemma 3.3 for a morphism over `Sig`** (Sbierski's remark after it: Def 2.2 need not ask an
embedding): it is injective, by `injOn_of_injOn_cauchy` and the theorem `Geometry.timeFunction`. -/
theorem IsMorphism.injective {N N' : DataDev 𝔊.toPreGeometry Sig} {f : N.carrier → N'.carrier}
    (hf : N.IsMorphism N' f) : Injective f := by
  obtain ⟨T, hTc, hTs⟩ := 𝔊.timeFunction N.str N.globallyHyperbolic
  have himg : f '' range N.emb = range N'.emb := by rw [← range_comp, hf.2]
  refine injective_of_injOn_cauchy (𝔊.isEMorphismOn_of_isMor hf.1) hTc hTs N.isCauchySurface
    ?_ (himg ▸ N'.isAcausal) N'.globallyHyperbolic.1
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  have : N'.emb a = N'.emb b := by rw [← hf.2]; exact hab
  rw [N'.isEmbedding.injective this]

/-- A morphism over `Sig` is a Cauchy embedding. -/
theorem IsMorphism.isCauchyEmbedding {N N' : DataDev 𝔊.toPreGeometry Sig}
    {f : N.carrier → N'.carrier} (hf : N.IsMorphism N' f) :
    IsCauchyEmbedding (𝔊.causality N.str) (𝔊.causality N'.str) f :=
  ⟨N.globallyHyperbolic, N'.globallyHyperbolic, 𝔊.isEMorphismOn_of_isMor hf.1, hf.injective,
    range N.emb, N.isCauchySurface, by rw [← range_comp, hf.2]; exact N'.isCauchySurface⟩

/-- **An extension of `N`, as a Cauchy development of the globally hyperbolic spacetime `N`**: the
passage from the datum `Sig` to the datum `M₀ := N` of `cbg`. -/
def toDev {N N' : DataDev 𝔊.toPreGeometry Sig} {f : N.carrier → N'.carrier}
    (hf : N.IsMorphism N' f) : Dev 𝔊.toPreGeometry N.str where
  carrier := N'.carrier
  str := N'.str
  emb := f
  isCauchyEmbedding := hf.isCauchyEmbedding
  isMor := hf.1

/-- **A Cauchy development of the spacetime `N`, as a development of the datum**: `Sig` is embedded
through `N`. -/
def ofDev (N : DataDev 𝔊.toPreGeometry Sig) (P : Dev 𝔊.toPreGeometry N.str) :
    DataDev 𝔊.toPreGeometry Sig where
  carrier := P.carrier
  str := P.str
  emb := P.emb ∘ N.emb
  isEmbedding := by
    have hE := P.isCauchyEmbedding.isEMorphism
    have hc : Continuous P.emb := by
      have := hE.continuousOn; rwa [Opens.coe_top, continuousOn_univ] at this
    exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hc P.isCauchyEmbedding.injective
      fun V hV => hE.isOpen_image ⟨V, hV⟩ le_top).isEmbedding.comp N.isEmbedding
  globallyHyperbolic := P.isCauchyEmbedding.globallyHyperbolic_target
  isCauchySurface := by
    rw [range_comp]; exact P.isCauchyEmbedding.isCauchySurface_image N.isCauchySurface

theorem ofDev_isMorphism (N : DataDev 𝔊.toPreGeometry Sig) (P : Dev 𝔊.toPreGeometry N.str) :
    N.IsMorphism (N.ofDev P) P.emb :=
  ⟨P.isMor, rfl⟩

/-- **An open neighbourhood of `ι(Sig)` in which `ι(Sig)` is Cauchy, as a development of the
datum** (`Geometry.restrict`): global hyperbolicity is derived, by causal convexity. -/
def restrict (N : DataDev 𝔊.toPreGeometry Sig) (W : Opens N.carrier) (hW : range N.emb ⊆ W)
    (hconn : IsConnected (W : Set N.carrier))
    (hS : (𝔊.causality N.str).IsCauchySurfaceOn W (range N.emb)) :
    DataDev 𝔊.toPreGeometry Sig where
  carrier := W
  conn := isConnected_iff_connectedSpace.1 hconn
  str := 𝔊.restrict N.str W
  emb a := ⟨N.emb a, hW (mem_range_self a)⟩
  isEmbedding := N.isEmbedding.codRestrict _ _
  globallyHyperbolic := by
    rw [Geometry.causality_restrict]
    have hac := 𝔊.causallyArcConnected N.str N.globallyHyperbolic
    exact Causality.globallyHyperbolic_toSubtype
      (Causality.GloballyHyperbolicOn.of_causallyConvexIn hac N.globallyHyperbolic
        (Causality.causallyConvexIn_of_isCauchySurfaceOn N.globallyHyperbolic.1 hac
          (Causality.curvesExtendOn_top.2 (Causality.curvesExtend_of_t1_secondCountable _))
          le_top hW hS N.isCauchySurface))
  isCauchySurface := by
    have hval : IsEMorphism (𝔊.causality (𝔊.restrict N.str W)) (𝔊.causality N.str)
        Subtype.val := 𝔊.isEMorphismOn_of_isMor (𝔊.isMor_val N.str W)
    have hU : (W : Set N.carrier) = Subtype.val '' ((⊤ : Opens W) : Set W) := by
      rw [Opens.coe_top, image_univ, Subtype.range_coe]
    refine (hval.isCauchySurfaceOn_image_iff Subtype.val_injective.injOn le_rfl hU
      (subset_univ _)).2 ?_
    rw [← range_comp]
    exact hS

theorem restrict_isMorphism (N : DataDev 𝔊.toPreGeometry Sig) (W : Opens N.carrier)
    (hW : range N.emb ⊆ W) (hconn : IsConnected (W : Set N.carrier))
    (hS : (𝔊.causality N.str).IsCauchySurfaceOn W (range N.emb)) :
    (N.restrict W hW hconn hS).IsMorphism N Subtype.val :=
  ⟨𝔊.isMor_val N.str W, rfl⟩

/-! ### Common sub-development and common extension -/

/-- **Sbierski Thm 2.7, from a common sub-development** (`Maximal_GHD2.tex:411`): take the common
sub-development `U` as the spacetime `M₀` of `exists_common_extension`. -/
theorem HasCommonSubDev.hasCommonExtension {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig}
    (h : N₁.HasCommonSubDev N₂) : N₁.HasCommonExtension N₂ := by
  obtain ⟨U, a, b, ha, hb⟩ := h
  obtain ⟨P, f₁, f₂, h₁, h₂, -, -⟩ := exists_common_extension (toDev ha) (toDev hb)
  refine ⟨U.ofDev P, f₁, f₂, ⟨h₁.1, ?_⟩, ⟨h₂.1, ?_⟩⟩
  · rw [← ha.2, ← comp_assoc]; exact congrArg (· ∘ U.emb) h₁.2
  · rw [← hb.2, ← comp_assoc]; exact congrArg (· ∘ U.emb) h₂.2

/-- The image of a development in an extension is an open set in which `ι(Sig)` is Cauchy. -/
theorem IsMorphism.isCauchySurfaceOn_image {N P : DataDev 𝔊.toPreGeometry Sig}
    {f : N.carrier → P.carrier} (hf : N.IsMorphism P f) :
    (𝔊.causality P.str).IsCauchySurfaceOn
      ((𝔊.isEMorphismOn_of_isMor hf.1).imageOpens ⊤ le_rfl) (range P.emb) := by
  have h := ((𝔊.isEMorphismOn_of_isMor hf.1).isCauchySurfaceOn_image_iff hf.injective.injOn
    le_rfl (U := (𝔊.isEMorphismOn_of_isMor hf.1).imageOpens ⊤ le_rfl) rfl
    (subset_univ (range N.emb))).1 N.isCauchySurface
  have himg : f '' range N.emb = range P.emb := by rw [← range_comp, hf.2]
  rwa [himg] at h

/-- The inverse of a morphism over `Sig`, on its image: a morphism, over `Sig`. -/
theorem IsMorphism.exists_inv {N P : DataDev 𝔊.toPreGeometry Sig} {f : N.carrier → P.carrier}
    (hf : N.IsMorphism P f) : ∃ g : P.carrier → N.carrier,
      𝔊.IsMor P.str N.str ((𝔊.isEMorphismOn_of_isMor hf.1).imageOpens ⊤ le_rfl) g ∧
        LeftInverse g f ∧ g ∘ P.emb = N.emb := by
  have hl : LeftInverse (invFunOn f ((⊤ : Opens N.carrier) : Set N.carrier)) f := fun x =>
    hf.injective.injOn.leftInvOn_invFunOn (show x ∈ ((⊤ : Opens N.carrier) : Set _) from trivial)
  refine ⟨_, 𝔊.isMor_inv hf.1 hf.injective.injOn, hl, ?_⟩
  rw [← hf.2]
  funext a
  exact hl (N.emb a)

/-- **Conversely, two developments with a common extension have a common Cauchy sub-development**,
for a connected datum: the intersection of their images. `ι(Sig)` is Cauchy in it
(`Causality.isCauchySurfaceOn_inf_of_secondCountable`) and it is connected
(`Causality.isPreconnected_inf`). So local uniqueness is not only sufficient for Thm 2.7 but
necessary. -/
theorem HasCommonExtension.hasCommonSubDev [ConnectedSpace Sig]
    {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig} (h : N₁.HasCommonExtension N₂) :
    N₁.HasCommonSubDev N₂ := by
  obtain ⟨P, f₁, f₂, h₁, h₂⟩ := h
  obtain ⟨g₁, hg₁, -, hge₁⟩ := h₁.exists_inv
  obtain ⟨g₂, hg₂, -, hge₂⟩ := h₂.exists_inv
  set A := (𝔊.isEMorphismOn_of_isMor h₁.1).imageOpens ⊤ le_rfl
  set B := (𝔊.isEMorphismOn_of_isMor h₂.1).imageOpens ⊤ le_rfl
  have hA := h₁.isCauchySurfaceOn_image
  have hB := h₂.isCauchySurfaceOn_image
  have hcaus := P.globallyHyperbolic.1
  have hsub : range P.emb ⊆ ((A ⊓ B : Opens P.carrier) : Set P.carrier) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨⟨N₁.emb a, trivial, congrFun h₁.2 a⟩, ⟨N₂.emb a, trivial, congrFun h₂.2 a⟩⟩
  have hconn : IsConnected ((A ⊓ B : Opens P.carrier) : Set P.carrier) :=
    ⟨(range_nonempty P.emb).mono hsub, Causality.isPreconnected_inf hcaus
      (Causality.curvesExtend_of_t1_secondCountable _) P.isCauchySurface hA hB hsub
      (isPreconnected_range P.isEmbedding.continuous)⟩
  have hS := Causality.isCauchySurfaceOn_inf_of_secondCountable hcaus P.isCauchySurface hA hB
  refine ⟨P.restrict (A ⊓ B) hsub hconn hS, g₁ ∘ Subtype.val, g₂ ∘ Subtype.val, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩
  · exact Geometry.IsMor.restrict 𝔊 (𝔊.isMor_mono hg₁ inf_le_left)
  · exact hge₁
  · exact Geometry.IsMor.restrict 𝔊 (𝔊.isMor_mono hg₂ inf_le_right)
  · exact hge₂

/-- **Common sub-development ⇔ common extension** (connected datum). -/
theorem hasCommonSubDev_iff_hasCommonExtension [ConnectedSpace Sig]
    {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig} :
    N₁.HasCommonSubDev N₂ ↔ N₁.HasCommonExtension N₂ :=
  ⟨HasCommonSubDev.hasCommonExtension, HasCommonExtension.hasCommonSubDev⟩

theorem HasCommonSubDev.refl (N : DataDev 𝔊.toPreGeometry Sig) : N.HasCommonSubDev N :=
  ⟨N, id, id, IsMorphism.id N, IsMorphism.id N⟩

theorem HasCommonSubDev.symm {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig} (h : N₁.HasCommonSubDev N₂) :
    N₂.HasCommonSubDev N₁ := by
  obtain ⟨U, a, b, ha, hb⟩ := h
  exact ⟨U, b, a, hb, ha⟩

/-- **Having a common Cauchy sub-development is transitive** (connected datum): two
sub-developments of `N₂` have the common extension `N₂`, hence a common sub-development. -/
theorem HasCommonSubDev.trans [ConnectedSpace Sig] {N₁ N₂ N₃ : DataDev 𝔊.toPreGeometry Sig}
    (h : N₁.HasCommonSubDev N₂) (h' : N₂.HasCommonSubDev N₃) : N₁.HasCommonSubDev N₃ := by
  obtain ⟨U, a, b, ha, hb⟩ := h
  obtain ⟨V, c, d, hc, hd⟩ := h'
  obtain ⟨W, e₁, e₂, h₁, h₂⟩ := HasCommonExtension.hasCommonSubDev ⟨_, b, c, hb, hc⟩
  exact ⟨W, a ∘ e₁, d ∘ e₂, ha.comp h₁, hd.comp h₂⟩

end DataDev

/-! ### Sbierski Thms 2.7 and 2.8 for data -/

section Principal

variable {𝒟 : Set (DataDev 𝔊.toPreGeometry Sig)}

/-- **Global uniqueness for data** (Sbierski Thm 2.7, `Maximal_GHD2.tex:411`): in a class with
local uniqueness, closed under extensions, any two members have a common extension in the class, by
injective morphisms. -/
theorem exists_common_extension_data (hloc : DataLocalUniqueness 𝒟)
    (hext : ClosedUnderExtension 𝒟) {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig} (h₁ : N₁ ∈ 𝒟)
    (h₂ : N₂ ∈ 𝒟) :
    ∃ P ∈ 𝒟, ∃ (f₁ : N₁.carrier → P.carrier) (f₂ : N₂.carrier → P.carrier),
      N₁.IsMorphism P f₁ ∧ N₂.IsMorphism P f₂ ∧ Injective f₁ ∧ Injective f₂ := by
  obtain ⟨U, -, a, b, ha, hb⟩ := hloc N₁ h₁ N₂ h₂
  obtain ⟨P, f₁, f₂, hf₁, hf₂⟩ := DataDev.HasCommonSubDev.hasCommonExtension ⟨U, a, b, ha, hb⟩
  exact ⟨P, hext N₁ h₁ P f₁ hf₁, f₁, f₂, hf₁, hf₂, hf₁.injective, hf₂.injective⟩

/-- **The maximal development of `N₀` receives every development sharing a Cauchy sub-development
with `N₀`**: `N → P → M̄`, `P` a common extension of `N₀` and `N`, which is a development of the
spacetime `N₀`. No class, no closure property. -/
theorem DataDev.HasCommonSubDev.exists_isMorphism_ofDev {N₀ N : DataDev 𝔊.toPreGeometry Sig}
    (h : N₀.HasCommonSubDev N) {Mbar : Dev 𝔊.toPreGeometry N₀.str} (hM : Mbar.IsUniversal) :
    ∃ f : N.carrier → Mbar.carrier, N.IsMorphism (N₀.ofDev Mbar) f := by
  obtain ⟨P, i, j, hi, hj⟩ := h.hasCommonExtension
  obtain ⟨k, hk, -⟩ := hM (DataDev.toDev hi)
  have hk' : P.IsMorphism (N₀.ofDev Mbar) k :=
    ⟨hk.1, by rw [← hi.2, ← comp_assoc]; exact congrArg (· ∘ N₀.emb) hk.2⟩
  exact ⟨k ∘ j, hk'.comp hj⟩

/-- **The maximal development of any one development is maximal for the datum** (Sbierski Thm 2.8 as
printed, `Maximal_GHD2.tex:417`): `N₀` any member of the class, `M̄` any universal Cauchy
development of the *spacetime* `N₀` (`cbg`). -/
theorem isMaximalIn_ofDev (hloc : DataLocalUniqueness 𝒟) (hext : ClosedUnderExtension 𝒟)
    {N₀ : DataDev 𝔊.toPreGeometry Sig} (h₀ : N₀ ∈ 𝒟) {Mbar : Dev 𝔊.toPreGeometry N₀.str}
    (hM : Mbar.IsUniversal) : (N₀.ofDev Mbar).IsMaximalIn 𝒟 := by
  refine ⟨hext N₀ h₀ _ _ (N₀.ofDev_isMorphism Mbar), fun N hN => ?_⟩
  obtain ⟨U, -, a, b, ha, hb⟩ := hloc N₀ h₀ N hN
  exact DataDev.HasCommonSubDev.exists_isMorphism_ofDev ⟨U, a, b, ha, hb⟩ hM

/-- **Existence of the maximal development of a datum** (Sbierski Thm 2.8, existence): a non-empty
class of developments with local uniqueness, closed under extensions, has a maximal member. -/
theorem exists_isMaximalIn (hloc : DataLocalUniqueness 𝒟) (hext : ClosedUnderExtension 𝒟)
    (hne : 𝒟.Nonempty) : ∃ M, DataDev.IsMaximalIn 𝒟 M := by
  obtain ⟨N₀, h₀⟩ := hne
  obtain ⟨Mbar, hM⟩ := cbg N₀.str N₀.globallyHyperbolic N₀.isCauchySurface
  exact ⟨_, isMaximalIn_ofDev hloc hext h₀ hM⟩

/-- **Every morphism over `Sig` out of a maximal development is bijective**, no rigidity along the
surface being assumed. With `P` a maximal Cauchy development of the spacetime `M` and `e : P → M`,
`M` is itself a development of `M` through `e ∘ ι_P`, so `e` is a morphism out of the ETT-maximal
`P`, hence bijective; then so is any `f : M → X`, `f ∘ e` being a morphism out of `P`. -/
theorem DataDev.IsMaximalIn.bijective (hext : ClosedUnderExtension 𝒟)
    {M : DataDev 𝔊.toPreGeometry Sig} (hM : M.IsMaximalIn 𝒟) {X : DataDev 𝔊.toPreGeometry Sig}
    {f : M.carrier → X.carrier} (hf : M.IsMorphism X f) : Bijective f := by
  obtain ⟨P, hP⟩ := cbg_isETTMaximal M.str M.globallyHyperbolic M.isCauchySurface
  have hi := M.ofDev_isMorphism P
  obtain ⟨e, he⟩ := hM.2 _ (hext M hM.1 _ _ hi)
  have key : ∀ {Y : DataDev 𝔊.toPreGeometry Sig} {k : P.carrier → Y.carrier},
      (M.ofDev P).IsMorphism Y k → Bijective k := fun hk =>
    hP (DataDev.toDev (hk.comp hi)) _ ⟨hk.1, rfl⟩
  have he' := key he
  have hfe := key (hf.comp he)
  exact ⟨hf.injective, fun y => by
    obtain ⟨p, hp⟩ := hfe.2 y
    exact ⟨e p, hp⟩⟩

/-- **A bijective morphism over `Sig` is an isomorphism**. -/
theorem DataDev.IsMorphism.exists_inv_of_bijective {M X : DataDev 𝔊.toPreGeometry Sig}
    {f : M.carrier → X.carrier} (hf : M.IsMorphism X f) (hb : Bijective f) :
    ∃ g : X.carrier → M.carrier, X.IsMorphism M g ∧ g ∘ f = _root_.id ∧ f ∘ g = _root_.id := by
  obtain ⟨g, hg, hl, hge⟩ := hf.exists_inv
  have htop : (𝔊.isEMorphismOn_of_isMor hf.1).imageOpens ⊤ le_rfl = ⊤ := by
    apply SetLike.coe_injective
    rw [IsEMorphismOn.coe_imageOpens, Opens.coe_top, image_univ_of_surjective hb.2, Opens.coe_top]
  rw [htop] at hg
  exact ⟨g, ⟨hg, hge⟩, funext hl, funext (hl.rightInverse_of_surjective hb.2)⟩

/-- **Uniqueness of the maximal development up to isomorphism over `Sig`** (Sbierski Thm 2.8,
« unique up to isometry »): every morphism between two maximal members is an isomorphism, and there
is one. No rigidity along the surface. -/
theorem DataDev.IsMaximalIn.exists_iso (hext : ClosedUnderExtension 𝒟)
    {M₁ M₂ : DataDev 𝔊.toPreGeometry Sig} (h₁ : M₁.IsMaximalIn 𝒟) (h₂ : M₂.IsMaximalIn 𝒟) :
    ∃ (f : M₁.carrier → M₂.carrier) (g : M₂.carrier → M₁.carrier),
      M₁.IsMorphism M₂ f ∧ M₂.IsMorphism M₁ g ∧ g ∘ f = id ∧ f ∘ g = id := by
  obtain ⟨f, hf⟩ := h₂.2 M₁ h₁.1
  obtain ⟨g, hg, hgf, hfg⟩ := hf.exists_inv_of_bijective (h₁.bijective hext hf)
  exact ⟨f, g, hf, hg, hgf, hfg⟩

/-- **The ETT/Barbot reading of « maximal » for data**: under local uniqueness, a member is maximal
iff every morphism over `Sig` out of it is bijective. -/
theorem DataDev.isMaximalIn_iff_forall_bijective (hloc : DataLocalUniqueness 𝒟)
    (hext : ClosedUnderExtension 𝒟) {M : DataDev 𝔊.toPreGeometry Sig} (hM : M ∈ 𝒟) :
    M.IsMaximalIn 𝒟 ↔ ∀ (X : DataDev 𝔊.toPreGeometry Sig) (f : M.carrier → X.carrier),
      M.IsMorphism X f → Bijective f := by
  refine ⟨fun h X f hf => h.bijective hext hf, fun h => ⟨hM, fun N hN => ?_⟩⟩
  obtain ⟨P, -, i, j, hi, hj, -⟩ := exists_common_extension_data hloc hext hM hN
  obtain ⟨g, hg, -⟩ := hi.exists_inv_of_bijective (h P i hi)
  exact ⟨g ∘ j, hg.comp hj⟩

/-! ### Uniqueness of the morphisms: rigidity along the surface -/

/-- **Under rigidity along the surface at `N₀`, morphisms over `Sig` out of a development sharing a
Cauchy sub-development with `N₀` are unique** (Sbierski Cor 3.2): `f ∘ b ∘ a⁻¹` and `g ∘ b ∘ a⁻¹`
are morphisms on the neighbourhood `a(U)` of `ι(Sig)` in `N₀`; they agree on an open set, so `f` and
`g` do, and A1 concludes on the connected `N`. -/
theorem DataDev.SurfaceRigid.eq_of_isMorphism {N₀ N N' : DataDev 𝔊.toPreGeometry Sig}
    (hrig : N₀.SurfaceRigid) (h : N₀.HasCommonSubDev N) {f g : N.carrier → N'.carrier}
    (hf : N.IsMorphism N' f) (hg : N.IsMorphism N' g) : f = g := by
  obtain ⟨U, a, b, ha, hb⟩ := h
  obtain ⟨c, hc, hca, hce⟩ := ha.exists_inv
  set W := (𝔊.isEMorphismOn_of_isMor ha.1).imageOpens ⊤ le_rfl
  have hW : range N₀.emb ⊆ W := by
    rintro _ ⟨x, rfl⟩; exact ⟨U.emb x, trivial, congrFun ha.2 x⟩
  have hmor : ∀ {k : N.carrier → N'.carrier}, N.IsMorphism N' k →
      𝔊.IsMor N₀.str N'.str W ((k ∘ b) ∘ c) ∧ ((k ∘ b) ∘ c) ∘ N₀.emb = N'.emb := fun hk =>
    ⟨𝔊.isMor_comp (hk.comp hb).1 hc (fun _ _ => trivial), by
      rw [comp_assoc, hce]; exact (hk.comp hb).2⟩
  obtain ⟨O, hOW, ⟨_, hx⟩, heq⟩ := hrig N' W hW _ _ (hmor hf).1 (hmor hg).1 (hmor hf).2 (hmor hg).2
  obtain ⟨x, -, rfl⟩ := hOW hx
  have hac : Continuous a := by
    have := (𝔊.isEMorphismOn_of_isMor ha.1).continuousOn
    rwa [Opens.coe_top, continuousOn_univ] at this
  let V : Opens N.carrier := (𝔊.isEMorphismOn_of_isMor hb.1).imageOpens
    ⟨a ⁻¹' O, O.isOpen.preimage hac⟩ le_top
  have hV : EqOn f g V := by
    rintro _ ⟨y, hy, rfl⟩
    have := heq hy
    simpa only [comp_apply, hca y] using this
  funext z
  exact 𝔊.rigid N.str N'.str ⊤ (by rw [Opens.coe_top]; exact isConnected_univ) f g hf.1 hg.1 V
    le_top ⟨b x, x, hx, rfl⟩ hV (show z ∈ (⊤ : Opens N.carrier) from trivial)

/-- **The maximal development of any one development of the datum is universal for the datum**
(Sbierski Thm 2.8, universal reading of DEC-59), when that one development is rigid along the
surface: every development of the datum maps into it by a unique morphism over `Sig`. -/
theorem isUniversalIn_ofDev (hloc : DataLocalUniqueness 𝒟) (hext : ClosedUnderExtension 𝒟)
    {N₀ : DataDev 𝔊.toPreGeometry Sig} (h₀ : N₀ ∈ 𝒟) (hrig : N₀.SurfaceRigid)
    {Mbar : Dev 𝔊.toPreGeometry N₀.str} (hM : Mbar.IsUniversal) :
    (N₀.ofDev Mbar).IsUniversalIn 𝒟 := by
  have hmax := isMaximalIn_ofDev hloc hext h₀ hM
  refine ⟨hmax.1, fun N hN => ?_⟩
  obtain ⟨f, hf⟩ := hmax.2 N hN
  obtain ⟨U, -, a, b, ha, hb⟩ := hloc N₀ h₀ N hN
  exact ⟨f, hf, fun g hg => hrig.eq_of_isMorphism ⟨U, a, b, ha, hb⟩ hg hf⟩

/-- **Existence of the universal development of a datum**, from one development rigid along the
surface. -/
theorem exists_isUniversalIn (hloc : DataLocalUniqueness 𝒟) (hext : ClosedUnderExtension 𝒟)
    {N₀ : DataDev 𝔊.toPreGeometry Sig} (h₀ : N₀ ∈ 𝒟) (hrig : N₀.SurfaceRigid) :
    ∃ M, DataDev.IsUniversalIn 𝒟 M := by
  obtain ⟨Mbar, hM⟩ := cbg N₀.str N₀.globallyHyperbolic N₀.isCauchySurface
  exact ⟨_, isUniversalIn_ofDev hloc hext h₀ hrig hM⟩

theorem DataDev.IsUniversalIn.isMaximalIn {M : DataDev 𝔊.toPreGeometry Sig}
    (h : M.IsUniversalIn 𝒟) : M.IsMaximalIn 𝒟 :=
  ⟨h.1, fun N hN => (h.2 N hN).exists⟩

/-- **What the word « uniquely » costs, exactly**: a maximal member is universal iff morphisms over
`Sig` between members are unique. -/
theorem DataDev.IsMaximalIn.isUniversalIn_iff {M : DataDev 𝔊.toPreGeometry Sig}
    (hM : M.IsMaximalIn 𝒟) : M.IsUniversalIn 𝒟 ↔ ∀ N ∈ 𝒟, ∀ N' ∈ 𝒟,
      ∀ f g : N.carrier → N'.carrier, N.IsMorphism N' f → N.IsMorphism N' g → f = g := by
  constructor
  · intro h N hN N' hN' f g hf hg
    obtain ⟨k, hk⟩ := hM.2 N' hN'
    exact hk.injective.comp_left ((h.2 N hN).unique (hk.comp hf) (hk.comp hg))
  · intro h
    refine ⟨hM.1, fun N hN => ?_⟩
    obtain ⟨f, hf⟩ := hM.2 N hN
    exact ⟨f, hf, fun g hg => h N hN M hM.1 g f hg hf⟩

/-- **Uniqueness up to unique isomorphism over `Sig`** of the universal development. -/
theorem DataDev.IsUniversalIn.existsUnique_iso {M₁ M₂ : DataDev 𝔊.toPreGeometry Sig}
    (h₁ : M₁.IsUniversalIn 𝒟) (h₂ : M₂.IsUniversalIn 𝒟) :
    ∃! f : M₁.carrier → M₂.carrier, M₁.IsMorphism M₂ f ∧
      ∃ g : M₂.carrier → M₁.carrier, M₂.IsMorphism M₁ g ∧ g ∘ f = id ∧ f ∘ g = id := by
  obtain ⟨f, hf, hfu⟩ := h₂.2 M₁ h₁.1
  obtain ⟨g, hg, -⟩ := h₁.2 M₂ h₂.1
  exact ⟨f, ⟨hf, g, hg, (h₁.2 M₁ h₁.1).unique (hg.comp hf) (DataDev.IsMorphism.id M₁),
    (h₂.2 M₂ h₂.1).unique (hf.comp hg) (DataDev.IsMorphism.id M₂)⟩, fun k hk => hfu k hk.1⟩

/-! ### Local uniqueness is necessary; the classes that have it -/

/-- **Local uniqueness is necessary** (connected datum): if a class closed under sub-developments
has a maximal member, it has local uniqueness. -/
theorem DataDev.IsMaximalIn.dataLocalUniqueness [ConnectedSpace Sig]
    (hsub : ClosedUnderSubDev 𝒟) {M : DataDev 𝔊.toPreGeometry Sig} (hM : M.IsMaximalIn 𝒟) :
    DataLocalUniqueness 𝒟 := by
  intro N₁ h₁ N₂ h₂
  obtain ⟨f₁, hf₁⟩ := hM.2 N₁ h₁
  obtain ⟨f₂, hf₂⟩ := hM.2 N₂ h₂
  obtain ⟨U, a, b, ha, hb⟩ := DataDev.HasCommonExtension.hasCommonSubDev ⟨M, f₁, f₂, hf₁, hf₂⟩
  exact ⟨U, hsub N₁ h₁ U a ha, a, b, ha, hb⟩

/-- **Local uniqueness ⇔ a maximal development exists**, for a connected datum and a non-empty class
closed under extensions and sub-developments. -/
theorem dataLocalUniqueness_iff_exists_isMaximalIn [ConnectedSpace Sig]
    (hext : ClosedUnderExtension 𝒟) (hsub : ClosedUnderSubDev 𝒟) (hne : 𝒟.Nonempty) :
    DataLocalUniqueness 𝒟 ↔ ∃ M, DataDev.IsMaximalIn 𝒟 M :=
  ⟨fun h => exists_isMaximalIn h hext hne, fun ⟨_, hM⟩ => hM.dataLocalUniqueness hsub⟩

/-- **Where local uniqueness fails, so does the conclusion** (any class, connected datum): two
members with no common Cauchy sub-development forbid a maximal member. -/
theorem not_exists_isMaximalIn_of_not_hasCommonSubDev [ConnectedSpace Sig]
    {N₁ N₂ : DataDev 𝔊.toPreGeometry Sig} (h₁ : N₁ ∈ 𝒟) (h₂ : N₂ ∈ 𝒟)
    (h : ¬ N₁.HasCommonSubDev N₂) : ¬ ∃ M, DataDev.IsMaximalIn 𝒟 M := by
  rintro ⟨M, hM⟩
  obtain ⟨f₁, hf₁⟩ := hM.2 N₁ h₁
  obtain ⟨f₂, hf₂⟩ := hM.2 N₂ h₂
  exact h (DataDev.HasCommonExtension.hasCommonSubDev ⟨M, f₁, f₂, hf₁, hf₂⟩)

theorem self_mem_germClass (N₀ : DataDev 𝔊.toPreGeometry Sig) : N₀ ∈ germClass N₀ :=
  DataDev.HasCommonSubDev.refl N₀

/-- The class generated by `N₀` is closed under extensions. -/
theorem closedUnderExtension_germClass (N₀ : DataDev 𝔊.toPreGeometry Sig) :
    ClosedUnderExtension (germClass N₀) := by
  rintro N ⟨U, a, b, ha, hb⟩ N' f hf
  exact ⟨U, a, f ∘ b, ha, hf.comp hb⟩

/-- The class generated by `N₀` is closed under sub-developments (connected datum). -/
theorem closedUnderSubDev_germClass [ConnectedSpace Sig] (N₀ : DataDev 𝔊.toPreGeometry Sig) :
    ClosedUnderSubDev (germClass N₀) := fun _ hN N' f hf =>
  DataDev.HasCommonSubDev.trans hN ⟨N', f, id, hf, DataDev.IsMorphism.id N'⟩

/-- **The class generated by `N₀` has local uniqueness** (connected datum), in every geometry: an
instance of the hypotheses of Thm 2.8 for data. It is formal (transitivity of
`DataDev.HasCommonSubDev`), with no PDE content: that Sbierski's class of `(ḡ, k̄)`-developments is
`germClass N₀` is Thm 2.6. -/
theorem dataLocalUniqueness_germClass [ConnectedSpace Sig] (N₀ : DataDev 𝔊.toPreGeometry Sig) :
    DataLocalUniqueness (germClass N₀) := by
  intro N₁ h₁ N₂ h₂
  obtain ⟨U, a, b, ha, hb⟩ := (DataDev.HasCommonSubDev.symm h₁).trans h₂
  exact ⟨U, closedUnderSubDev_germClass N₀ N₁ h₁ U a ha, a, b, ha, hb⟩

/-- The empty class has the three properties, and is no `germClass`: hence the member asked by
`DataLocalUniqueness.eq_germClass`. -/
theorem dataClass_empty : DataLocalUniqueness (∅ : Set (DataDev 𝔊.toPreGeometry Sig)) ∧
    ClosedUnderExtension (∅ : Set (DataDev 𝔊.toPreGeometry Sig)) ∧
    ClosedUnderSubDev (∅ : Set (DataDev 𝔊.toPreGeometry Sig)) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩

/-- **A non-empty class with local uniqueness, closed both ways, is the class generated by any of its
members.** With `dataLocalUniqueness_germClass`: for a connected datum, the non-empty classes with
these properties are exactly the `germClass N₀`. -/
theorem DataLocalUniqueness.eq_germClass (hloc : DataLocalUniqueness 𝒟)
    (hext : ClosedUnderExtension 𝒟) (hsub : ClosedUnderSubDev 𝒟)
    {N₀ : DataDev 𝔊.toPreGeometry Sig} (h₀ : N₀ ∈ 𝒟) : 𝒟 = germClass N₀ := by
  ext N
  constructor
  · intro hN
    obtain ⟨U, -, a, b, ha, hb⟩ := hloc N₀ h₀ N hN
    exact ⟨U, a, b, ha, hb⟩
  · rintro ⟨U, a, b, ha, hb⟩
    exact hext U (hsub N₀ h₀ U a ha) N b hb

end Principal

/-! ### Rigidity along the surface and A1 at `d = 0`: the affine maps of the timelike line -/

/-- Increasing affine maps on an open set of `ℝ`, a morphism predicate on the timelike line. -/
def IsIncreasingAffineOn (V : Opens ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ EqOn f (fun x => a * x + b) V

/-- **A1 does not give rigidity along the surface, for a one-point surface (`d = 0`)**: on the timelike
line the increasing affine maps are abstract morphisms, they are rigid in the sense of A1
(`IsRigidFor`), and `x ↦ x`, `x ↦ 2x` agree on the Cauchy surface `{0}` and on no non-empty open set.
A predicate on one spacetime, not a `Geometry`; nothing is shown for `d ≥ 1`, Sbierski's case. -/
theorem isRigidFor_affine_not_surfaceRigid :
    IsRigidFor IsIncreasingAffineOn ∧
      (∀ f, IsIncreasingAffineOn ⊤ f → IsEMorphism timelikeLine timelikeLine f) ∧
      timelikeLine.IsCauchySurface {0} ∧
      ∃ f g : ℝ → ℝ, IsIncreasingAffineOn ⊤ f ∧ IsIncreasingAffineOn ⊤ g ∧ EqOn f g {0} ∧
        ∀ O : Opens ℝ, (O : Set ℝ).Nonempty → ¬ EqOn f g O := by
  have two : ∀ O : Opens ℝ, (O : Set ℝ).Nonempty → ∃ x ∈ O, ∃ y ∈ O, x ≠ y := by
    rintro O ⟨x, hx⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 O.isOpen x hx
    refine ⟨x, hx, x + ε / 2, hball ?_, by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨?_, ?_, timelikeLine_isCauchySurface_zero, fun x => 1 * x + 0, fun x => 2 * x + 0,
    ⟨1, 0, one_pos, fun _ _ => rfl⟩, ⟨2, 0, two_pos, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro V - f g ⟨a, b, -, hf⟩ ⟨a', b', -, hg⟩ O hOV hO hfg
    obtain ⟨x, hx, y, hy, hxy⟩ := two O hO
    have h1 : a * x + b = a' * x + b' := (hf (hOV hx)).symm.trans ((hfg hx).trans (hg (hOV hx)))
    have h2 : a * y + b = a' * y + b' := (hf (hOV hy)).symm.trans ((hfg hy).trans (hg (hOV hy)))
    have ha : a = a' := mul_right_cancel₀ (sub_ne_zero.2 hxy) (by linarith)
    subst ha
    have hb : b = b' := by linarith
    subst hb
    exact fun z hz => (hf hz).trans (hg hz).symm
  · rintro f ⟨a, b, ha, hf⟩
    have hf' : f = fun x => a * x + b := funext fun x => hf (show x ∈ (⊤ : Opens ℝ) from trivial)
    rw [hf']
    exact isEMorphism_timelikeLine_of_strictMono
      (fun x y hxy => by simpa using mul_lt_mul_of_pos_left hxy ha) (by fun_prop)
  · intro x hx
    rw [mem_singleton_iff.1 hx]; norm_num
  · intro O hO h
    obtain ⟨x, hx, y, hy, hxy⟩ := two O hO
    have h1 : 1 * x + 0 = 2 * x + 0 := h hx
    have h2 : 1 * y + 0 = 2 * y + 0 := h hy
    exact hxy (by linarith)

end CBG

end Causal
