import Causal.CBG.SubExtensionAbstract
import Causal.ErsUniqueness
import Causal.NoGluing.Curves

/-!
# Cauchy embeddings, rigidity and common sub-extensions of precausalities

Programme target `T-abs-gluing-retype-dens` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label of `ETT.tex` is certified by this file. ETT-layer imports only.

> There exists a common sub-extension $\pgcd$ of $M_1$ and $M_2$ which is maximal, and it is
> unique up to equivalence. (`ETT.tex:1947–1948`)

* **The copied predicates**, each `Causal.Precausality.X`, word for word the original `Causal.X` or
  `Causal.Causality.X`: `IsCauchyEmbedding`, `IsRigid`, `CommonSubExtension` with `IsMorphism`,
  `Equivalent`, `IsMaximal`, `base`; `IsCommonDevelopment`, `maxCommonDevelopment`.
* **The bridges** `Causality.x_iff_toPrecausality`: field by field for the structures. For
  `CommonSubExtension`, whose terms are data, the bridge is the map `CommonSubExtension.toPre`, and
  morphisms and equivalence agree through it.
* **`Precausality.CauchyPgcdOpenChronology`** — the abstract `prop:Cauchy_pgcd` over precausalities
  with `OpenChronology`: `Causal.CauchyPgcdAbstract` with each causality replaced by such a
  precausality, the carriers of the common sub-extensions included.
* **The lemmas the restated theorems use**: push-up and chronal neighbours give causal openness and
  causal plainness; a precausality of `ℝ` going up and containing the timelike line's relations has
  the timelike line's causal and chronal curves, its Cauchy surfaces, its chronal neighbours and its
  future one-connectedness.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the causalities `C₀`, `C₁`, `C₂` of `CauchyPgcdAbstract` | ⚠ restated: precausalities with `OpenChronology`, gluing not asked |
| the carrier of a common sub-extension: a causality | ⚠ restated: a precausality with `OpenChronology` (a field of the structure) |
| `M₀` connected, `M₁` and `M₂` Hausdorff, `i₁` and `i₂` Cauchy embeddings, `IsRigid` | ✓ carried |

## SCOPE (disclosed)

* `CommonSubExtension` has one field more than the original, `openChronology`: the original has it
  inside its `Causality`. Without it a carrier would be any precausality, and `IsMaximal` would
  quantify over more objects.
* The converse of `CommonSubExtension.toPre` uses that today a precausality with an open chronology is
  a causality. At step 3 it needs gluing, so it is in `CausalScaffold.NoGluing.AgreementDens`, which
  goes at step 3, and not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function

universe u v

namespace Precausality

/-! ### Causal openness and plainness from push-up and chronal neighbours -/

section Ladder

variable {M : Type u} [TopologicalSpace M] {P : Precausality M}

/-- `push_up ∧ chronal_neighbours ⇒ causally_open`, for a precausality with an open chronology
(`Causality.PushUp.causallyOpen_of_chronalNeighbours`). -/
theorem PushUp.causallyOpen_of_chronalNeighbours (hP : P.PushUp) (hO : P.OpenChronology)
    (hN : P.ChronalNeighbours) : P.CausallyOpen := by
  refine ⟨fun U V hVU => isOpen_iff_mem_nhds.2 ?_, fun U V hVU => isOpen_iff_mem_nhds.2 ?_⟩
  · rintro y ⟨x, hx, hxy⟩
    obtain ⟨p, hpV, hpx⟩ := hN.1 V x hx
    have hpx' : P.lt U p x := P.lt_mono hVU hpx
    filter_upwards [(hO.isOpen_lt_right U p).mem_nhds ((pushUp_iff.1 hP U).1 hpx' hxy)] with z hz
    exact ⟨p, hpV, hO.le_of_lt hz⟩
  · rintro y ⟨x, hx, hyx⟩
    obtain ⟨p, hpV, hxp⟩ := hN.2 V x hx
    have hxp' : P.lt U x p := P.lt_mono hVU hxp
    filter_upwards [(hO.isOpen_lt_left U p).mem_nhds ((pushUp_iff.1 hP U).2 hyx hxp')] with z hz
    exact ⟨p, hpV, hO.le_of_lt hz⟩

/-- `push_up ∧ chronal_neighbours ⇒ causally_plain`
(`Causality.PushUp.causallyPlain_of_chronalNeighbours`). -/
theorem PushUp.causallyPlain_of_chronalNeighbours (hP : P.PushUp) (hN : P.ChronalNeighbours) :
    P.CausallyPlain := by
  refine fun U A => ⟨interior_subset.trans ?_, interior_subset.trans ?_⟩
  · rintro y ⟨a, ha, hay⟩
    rw [mem_closure_iff_nhds]
    intro N hNy
    obtain ⟨z, hz, hyz⟩ := hN.2 (U ⊓ ⟨interior N, isOpen_interior⟩) y
      ⟨P.le_mem_right hay, mem_interior_iff_mem_nhds.2 hNy⟩
    exact ⟨z, interior_subset hz.2, a, ha, (pushUp_iff.1 hP U).2 hay (P.lt_mono inf_le_left hyz)⟩
  · rintro y ⟨a, ha, hya⟩
    rw [mem_closure_iff_nhds]
    intro N hNy
    obtain ⟨z, hz, hzy⟩ := hN.1 (U ⊓ ⟨interior N, isOpen_interior⟩) y
      ⟨P.le_mem_left hya, mem_interior_iff_mem_nhds.2 hNy⟩
    exact ⟨z, interior_subset hz.2, a, ha, (pushUp_iff.1 hP U).1 (P.lt_mono inf_le_left hzy) hya⟩

/-- `chronal_neighbours ⇒ has_chronal_neighbour`. -/
theorem ChronalNeighbours.hasChronalNeighbourEverywhere (hN : P.ChronalNeighbours) :
    P.HasChronalNeighbourEverywhere := fun p =>
  let ⟨z, _, hz⟩ := hN.2 ⊤ p trivial
  Or.inl ⟨z, mem_Iplus_singleton.2 hz⟩

end Ladder

/-! ### Cauchy embeddings, rigidity -/

section Embedding

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {P : Precausality M} {Q : Precausality N} {W : Opens M} {φ : M → N}

/-- The image of an open subset of `W`, as an open set. -/
def IsEMorphismOn.imageOpens (h : IsEMorphismOn P Q W φ) (V : Opens M) (hV : V ≤ W) : Opens N :=
  ⟨φ '' V, h.isOpen_image V hV⟩

/-- The identity is an abstract morphism. -/
theorem IsEMorphism.id : IsEMorphism P P id where
  continuousOn := continuous_id.continuousOn
  isOpen_image V _ := by rw [image_id]; exact V.isOpen
  map_le V U _ hmaps _ _ hxy := P.le_mono (show V ≤ U from fun _ hz => hmaps hz) hxy
  map_lt V U _ hmaps _ _ hxy := P.lt_mono (show V ≤ U from fun _ hz => hmaps hz) hxy
  locally x _ := ⟨⊤, le_rfl, trivial, injOn_id _, fun V' _ U hU _ _ _ _ => by
    have : U = V' := SetLike.coe_injective (by rw [hU, image_id])
    subst this
    exact ⟨Iff.rfl, Iff.rfl⟩⟩

/-- `def:cauchy_embedding_cauchy_extension`, abstractly: between globally hyperbolic spacetimes, an
injective abstract `𝕄≥0`-morphism carrying some Cauchy surface of `M` onto a Cauchy surface of
`N`. Then `(N, φ)` is a Cauchy extension of `M`. -/
structure IsCauchyEmbedding (P : Precausality M) (Q : Precausality N) (φ : M → N) : Prop where
  globallyHyperbolic_source : P.GloballyHyperbolic
  globallyHyperbolic_target : Q.GloballyHyperbolic
  isEMorphism : IsEMorphism P Q φ
  injective : Injective φ
  exists_cauchy : ∃ S : Set M, P.IsCauchySurface S ∧ Q.IsCauchySurface (φ '' S)

/-- The identity of `M` is a Cauchy embedding as soon as `M` has a Cauchy extension. -/
theorem IsCauchyEmbedding.isCauchyEmbedding_id (h : IsCauchyEmbedding P Q φ) :
    IsCauchyEmbedding P P id := by
  obtain ⟨S, hS, -⟩ := h.exists_cauchy
  exact ⟨h.globallyHyperbolic_source, h.globallyHyperbolic_source, IsEMorphism.id, injective_id,
    ⟨S, hS, by rw [image_id]; exact hS⟩⟩

/-- **Rigidity (`rem:CBG_analytique`), carried as a named hypothesis** (kb/0012): two abstract
morphisms defined on a connected open set and agreeing on a non-empty open subset of it agree on
it. The paper quotes it for `𝕄≥0`-morphisms from the analyticity of `(Isom(𝕄), 𝕄, 𝕄≥0)`; it is not
a consequence of the abstraction (`timelikeLine_not_isRigid`). -/
def IsRigid (P : Precausality M) (Q : Precausality N) : Prop :=
  ∀ V : Opens M, IsConnected (V : Set M) → ∀ f g : M → N, IsEMorphismOn P Q V f →
    IsEMorphismOn P Q V g → ∀ O : Opens M, O ≤ V → (O : Set M).Nonempty → EqOn f g O →
      EqOn f g V

end Embedding

/-! ### Common sub-extensions -/

section SubExtension

variable {M₀ M₁ M₂ : Type u} [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {P₀ : Precausality M₀} {P₁ : Precausality M₁} {P₂ : Precausality M₂} {i₁ : M₀ → M₁}
  {i₂ : M₀ → M₂}

variable (P₀ P₁ P₂ i₁ i₂) in
/-- `def:common_sub_extension`, abstractly: a space `X` with a precausality, its chronology open,
and Cauchy embeddings `a : M₀ → X`, `b : X → M₁`, `c : X → M₂` such that `b ∘ a = i₁` and
`c ∘ a = i₂`. The carrier lives in the universe of `M₀, M₁, M₂` (harmless: it injects into `M₁`), and
is **not** required connected, Hausdorff or second countable, as a singular flat spacetime is
(`ETT.tex:255`, `ETT.tex:1502`). -/
structure CommonSubExtension where
  carrier : Type u
  [top : TopologicalSpace carrier]
  causality : Precausality carrier
  openChronology : causality.OpenChronology
  a : M₀ → carrier
  b : carrier → M₁
  c : carrier → M₂
  ha : IsCauchyEmbedding P₀ causality a
  hb : IsCauchyEmbedding causality P₁ b
  hc : IsCauchyEmbedding causality P₂ c
  comm₁ : b ∘ a = i₁
  comm₂ : c ∘ a = i₂

attribute [instance] CommonSubExtension.top

namespace CommonSubExtension

/-- `def:common_sub_extension`: a morphism of common sub-extensions, an abstract morphism commuting
with the embeddings into `M₁` and `M₂`. -/
def IsMorphism (X Y : CommonSubExtension P₀ P₁ P₂ i₁ i₂) (f : X.carrier → Y.carrier) : Prop :=
  IsEMorphism X.causality Y.causality f ∧ Y.b ∘ f = X.b ∧ Y.c ∘ f = X.c

/-- `def:common_sub_extension`: equivalent common sub-extensions — a bijective morphism. -/
def Equivalent (X Y : CommonSubExtension P₀ P₁ P₂ i₁ i₂) : Prop :=
  ∃ f, X.IsMorphism Y f ∧ Bijective f

/-- `def:common_sub_extension`: a maximal common sub-extension — every morphism from it is
bijective. -/
def IsMaximal (X : CommonSubExtension P₀ P₁ P₂ i₁ i₂) : Prop :=
  ∀ (Y : CommonSubExtension P₀ P₁ P₂ i₁ i₂) (f : X.carrier → Y.carrier), X.IsMorphism Y f →
    Bijective f

/-- The trivial common sub-extension `M₀` itself. -/
def base (h₀ : P₀.OpenChronology) (h₁ : IsCauchyEmbedding P₀ P₁ i₁)
    (h₂ : IsCauchyEmbedding P₀ P₂ i₂) : CommonSubExtension P₀ P₁ P₂ i₁ i₂ where
  carrier := M₀
  causality := P₀
  openChronology := h₀
  a := id
  b := i₁
  c := i₂
  ha := h₁.isCauchyEmbedding_id
  hb := h₁
  hc := h₂
  comm₁ := rfl
  comm₂ := rfl

/-- When `i₁` is bijective, the trivial common sub-extension is maximal. -/
theorem base_isMaximal (h₀ : P₀.OpenChronology) (h₁ : IsCauchyEmbedding P₀ P₁ i₁)
    (h₂ : IsCauchyEmbedding P₀ P₂ i₂) (hbij : Bijective i₁) : (base h₀ h₁ h₂).IsMaximal := by
  rintro Y f ⟨-, hb, -⟩
  have hb' : ∀ x, Y.b (f x) = i₁ x := fun x => congrFun hb x
  refine ⟨fun x y hxy => hbij.1 (by rw [← hb', ← hb', hxy]), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hbij.2 (Y.b y)
  exact ⟨x, Y.hb.injective (by rw [hb', hx])⟩

end CommonSubExtension

end SubExtension

/-- **The abstract `prop:Cauchy_pgcd` for precausalities with an open chronology**:
`Causal.CauchyPgcdAbstract` with each causality replaced by a precausality with `OpenChronology`,
gluing not asked. With `M₀` connected, `M₁`, `M₂` Hausdorff, `i₁`, `i₂` Cauchy embeddings and the
rigidity `IsRigid P₁ P₂`, a maximal common sub-extension exists and any two maximal ones are
equivalent. It is false (`NoGluing.not_cauchyPgcdAbstract`). -/
def CauchyPgcdOpenChronology : Prop :=
  ∀ (M₀ M₁ M₂ : Type u) [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
    (P₀ : Precausality M₀) (P₁ : Precausality M₁) (P₂ : Precausality M₂) (i₁ : M₀ → M₁)
    (i₂ : M₀ → M₂), P₀.OpenChronology → P₁.OpenChronology → P₂.OpenChronology →
    ConnectedSpace M₀ → T2Space M₁ → T2Space M₂ → IsCauchyEmbedding P₀ P₁ i₁ →
      IsCauchyEmbedding P₀ P₂ i₂ → IsRigid P₁ P₂ →
      (∃ X : CommonSubExtension P₀ P₁ P₂ i₁ i₂, X.IsMaximal) ∧
        ∀ X Y : CommonSubExtension P₀ P₁ P₂ i₁ i₂, X.IsMaximal → Y.IsMaximal → X.Equivalent Y

/-! ### Common developments -/

section Development

variable {M : Type u} [TopologicalSpace M] (P : Precausality M)

/-- A **common development** of `U₁` and `U₂`: an open `V ⊆ U₁ ∩ U₂` containing `S`, on which the two
solutions agree, of which `S` is a Cauchy surface (`Causality.IsCommonDevelopment`). -/
structure IsCommonDevelopment (S : Set M) (U₁ U₂ : Opens M) (agree : Opens M → Prop)
    (V : Opens M) : Prop where
  le : V ≤ U₁ ⊓ U₂
  subset : S ⊆ V
  agree : agree V
  cauchy : P.IsCauchySurfaceOn V S

/-- The **maximal common development**: the union of the common developments
(`Causality.maxCommonDevelopment`). -/
def maxCommonDevelopment (S : Set M) (U₁ U₂ : Opens M) (agree : Opens M → Prop) : Opens M :=
  sSup {V | P.IsCommonDevelopment S U₁ U₂ agree V}

end Development

/-! ### Precausalities of `ℝ` with the curves of the timelike line -/

section Timelike

variable {D : Precausality ℝ}

section Causal

variable (hup : ∀ {U : Opens ℝ} {x y : ℝ}, D.le U x y → x ≤ y)
  (hsub : ∀ {U : Opens ℝ} {x y : ℝ}, timelikeLine.le U x y → D.le U x y)
include hup hsub

/-- **A precausality on `ℝ` going up and containing the timelike line's relations has the timelike
line's causal curves**: a relation of a small open interval around a point of the curve is one of
the timelike line. -/
theorem causalCurveOn_iff_timelike {W : Opens ℝ} {c : ℝ → ℝ} {a b : ℝ} :
    D.CausalCurveOn W c a b ↔ timelikeLine.toPrecausality.CausalCurveOn W c a b := by
  constructor
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hlu, hsubN⟩ := mem_nhds_iff_exists_Ioo_subset.1 (N.isOpen.mem_nhds hct)
    let N' : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    have hN'N : N' ≤ N := fun _ hz => hsubN hz
    obtain ⟨l', u', hl', hu', hrel⟩ := h.rel t ht N' (hN'N.trans hNW) hlu
    refine ⟨l', u', hl', hu', fun s hs s' hs' h1 h2 h3 => ?_⟩
    have hD := hrel s hs s' hs' h1 h2 h3
    have hs1 : c s ∈ Ioo l u := D.le_mem_left hD
    have hs2 : c s' ∈ Ioo l u := D.le_mem_right hD
    exact ⟨hup hD, fun z hz => hsubN ⟨hs1.1.trans_le hz.1, hz.2.trans_lt hs2.2⟩⟩
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht N hNW hct
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => hsub (hrel s hs s' hs' h1 h2 h3)⟩

theorem causalCurveIn_iff_timelike {W : Opens ℝ} {I : Set ℝ} {c : ℝ → ℝ} :
    D.CausalCurveIn W I c ↔ timelikeLine.toPrecausality.CausalCurveIn W I c :=
  ⟨fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      (causalCurveOn_iff_timelike hup hsub).1 (h.curve a ha b hb)⟩,
    fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      (causalCurveOn_iff_timelike hup hsub).2 (h.curve a ha b hb)⟩⟩

theorem inextensible_iff_timelike {W : Opens ℝ} {I : Set ℝ} {c : ℝ → ℝ} :
    D.Inextensible W I c ↔ timelikeLine.toPrecausality.Inextensible W I c := by
  have hext : D.Extensible W I c ↔ timelikeLine.toPrecausality.Extensible W I c :=
    ⟨fun ⟨I', c', h⟩ => ⟨I', c', ⟨(causalCurveIn_iff_timelike hup hsub).1 h.curve, h.reparam,
        h.grows⟩⟩,
      fun ⟨I', c', h⟩ => ⟨I', c', ⟨(causalCurveIn_iff_timelike hup hsub).2 h.curve, h.reparam,
        h.grows⟩⟩⟩
  exact and_congr (causalCurveIn_iff_timelike hup hsub) (not_congr hext)

/-- The Cauchy surfaces are the timelike line's. -/
theorem isCauchySurfaceOn_iff_timelike {W : Opens ℝ} {S : Set ℝ} :
    D.IsCauchySurfaceOn W S ↔ timelikeLine.IsCauchySurfaceOn W S :=
  (forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_left (inextensible_iff_timelike hup hsub)).trans
    (timelikeLine.isCauchySurfaceOn_iff_toPrecausality W S).symm

/-- `x ≤_ℝ y` iff `x ≤ y`. -/
theorem le_top_iff_of_timelike {x y : ℝ} : D.le ⊤ x y ↔ x ≤ y :=
  ⟨hup, fun h => hsub ⟨h, fun _ _ => trivial⟩⟩

/-- The diamonds of `ℝ` are the segments. -/
theorem diamond_top_of_timelike (p q : ℝ) : D.diamond ⊤ p q = Icc p q := by
  ext z
  rw [mem_diamond, le_top_iff_of_timelike hup hsub, le_top_iff_of_timelike hup hsub]; rfl

theorem globallyHyperbolic_of_timelike : D.GloballyHyperbolic :=
  ⟨fun _ _ hxy hyx => le_antisymm (hup hxy) (hup hyx), fun p q => by
    rw [diamond_top_of_timelike hup hsub]; exact isCompact_Icc⟩

theorem tarentin_of_timelike : D.Tarentin := by
  intro x N hN
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  refine ⟨(l + x) / 2, hlu ⟨by linarith, by linarith⟩, (x + u) / 2,
    hlu ⟨by linarith, by linarith⟩, ?_⟩
  rw [openDiamond, diamond_top_of_timelike hup hsub]
  exact interior_maximal Ioo_subset_Icc_self isOpen_Ioo ⟨by linarith, by linarith⟩

theorem stronglyCausalOpen_of_timelike : D.StronglyCausalOpen := by
  intro x N hN
  obtain ⟨l, u, hx, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  refine ⟨⟨Ioo l u, isOpen_Ioo⟩, hx, hlu, fun _ _ => trivial, fun p hp q hq => ?_⟩
  rw [diamond_top_of_timelike hup hsub]
  exact fun z hz => ⟨hp.1.trans_le hz.1, hz.2.trans_lt hq.2⟩

omit hsub in
theorem hasTimeFunction_of_timelike : D.HasTimeFunction :=
  ⟨id, continuous_id, fun _ _ h hne => lt_of_le_of_ne (hup h) hne⟩

end Causal

/-- A precausality of `ℝ` containing the timelike line's chronology has chronal neighbours, as the
timelike line does. -/
theorem chronalNeighbours_of_timelike
    (hsub : ∀ {U : Opens ℝ} {x y : ℝ}, timelikeLine.lt U x y → D.lt U x y) :
    D.ChronalNeighbours := by
  obtain ⟨hP, hF⟩ := timelikeLine.chronalNeighbours_iff_toPrecausality.1 timelikeLine_chronalNeighbours
  refine ⟨fun V v hv => ?_, fun V v hv => ?_⟩
  · obtain ⟨p, hp, h⟩ := hP V v hv
    exact ⟨p, hp, hsub h⟩
  · obtain ⟨p, hp, h⟩ := hF V v hv
    exact ⟨p, hp, hsub h⟩

/-- **A precausality of `ℝ` whose chronology goes up and contains the timelike line's has the
timelike line's chronal curves**: the chronal form of `causalCurveOn_iff_timelike`. -/
theorem chronalCurveOn_iff_timelike
    (hup : ∀ {U : Opens ℝ} {x y : ℝ}, D.lt U x y → x < y)
    (hsub : ∀ {U : Opens ℝ} {x y : ℝ}, timelikeLine.lt U x y → D.lt U x y)
    {W : Opens ℝ} {c : ℝ → ℝ} {a b : ℝ} :
    D.ChronalCurveOn W c a b ↔ timelikeLine.ChronalCurveOn W c a b := by
  constructor
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hlu, hsubN⟩ := mem_nhds_iff_exists_Ioo_subset.1 (N.isOpen.mem_nhds hct)
    let N' : Opens ℝ := ⟨Ioo l u, isOpen_Ioo⟩
    have hN'N : N' ≤ N := fun _ hz => hsubN hz
    obtain ⟨l', u', hl', hu', hrel⟩ := h.rel t ht N' (hN'N.trans hNW) hlu
    refine ⟨l', u', hl', hu', fun s hs s' hs' h1 h2 h3 => ?_⟩
    have hD := hrel s hs s' hs' h1 h2 h3
    have hs1 : c s ∈ Ioo l u := D.lt_mem_left hD
    have hs2 : c s' ∈ Ioo l u := D.lt_mem_right hD
    exact ⟨hup hD, fun z hz => hsubN ⟨hs1.1.trans_le hz.1, hz.2.trans_lt hs2.2⟩⟩
  · intro h
    refine ⟨h.mem, fun t ht N hNW hct => ?_⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht N hNW hct
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => hsub (hrel s hs s' hs' h1 h2 h3)⟩

/-- **A precausality of `ℝ` whose chronology goes up and contains the timelike line's is future
one-connected on every open set**: its chronal curves are the timelike line's, and so are those of
the convex-combination homotopy of `timelikeLine_futureOneConnectedOn`. -/
theorem futureOneConnectedOn_of_timelike
    (hup : ∀ {U : Opens ℝ} {x y : ℝ}, D.lt U x y → x < y)
    (hsub : ∀ {U : Opens ℝ} {x y : ℝ}, timelikeLine.lt U x y → D.lt U x y) (W : Opens ℝ) :
    D.FutureOneConnectedOn W := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  obtain ⟨Γ, hΓ⟩ := timelikeLine_futureOneConnectedOn W p q γ₀ γ₁
    ((chronalCurveOn_iff_timelike hup hsub).1 h₀) hp₀ hq₀
    ((chronalCurveOn_iff_timelike hup hsub).1 h₁) hp₁ hq₁
  exact ⟨Γ, hΓ.continuousOn, fun t ht => (chronalCurveOn_iff_timelike hup hsub).2
    (hΓ.chronalCurveOn t ht), hΓ.fix_zero, hΓ.fix_one, hΓ.eqOn_zero, hΓ.eqOn_one⟩

end Timelike

end Precausality

/-! ### The bridges -/

namespace Causality

section Bridges

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] (C : Causality M)
  (D : Causality N)

theorem isCauchyEmbedding_iff_toPrecausality (φ : M → N) :
    Causal.IsCauchyEmbedding C D φ ↔ C.toPrecausality.IsCauchyEmbedding D.toPrecausality φ := by
  constructor
  · rintro ⟨h₁, h₂, h₃, h₄, S, h₅, h₆⟩
    exact ⟨h₁, h₂, (C.isEMorphism_iff_toPrecausality D φ).1 h₃, h₄, S,
      (C.isCauchySurface_iff_toPrecausality S).1 h₅,
      (D.isCauchySurface_iff_toPrecausality _).1 h₆⟩
  · rintro ⟨h₁, h₂, h₃, h₄, S, h₅, h₆⟩
    exact ⟨h₁, h₂, (C.isEMorphism_iff_toPrecausality D φ).2 h₃, h₄, S,
      (C.isCauchySurface_iff_toPrecausality S).2 h₅,
      (D.isCauchySurface_iff_toPrecausality _).2 h₆⟩

theorem isRigid_iff_toPrecausality :
    Causal.IsRigid C D ↔ C.toPrecausality.IsRigid D.toPrecausality :=
  forall_congr' fun V => forall_congr' fun _ => forall_congr' fun f => forall_congr' fun g =>
    imp_congr (C.isEMorphismOn_iff_toPrecausality D V f)
      (imp_congr (C.isEMorphismOn_iff_toPrecausality D V g) Iff.rfl)

theorem isCommonDevelopment_iff_toPrecausality (S : Set M) (U₁ U₂ : Opens M)
    (agree : Opens M → Prop) (V : Opens M) :
    C.IsCommonDevelopment S U₁ U₂ agree V ↔
      C.toPrecausality.IsCommonDevelopment S U₁ U₂ agree V :=
  ⟨fun h => ⟨h.le, h.subset, h.agree, (C.isCauchySurfaceOn_iff_toPrecausality V S).1 h.cauchy⟩,
    fun h => ⟨h.le, h.subset, h.agree, (C.isCauchySurfaceOn_iff_toPrecausality V S).2 h.cauchy⟩⟩

theorem maxCommonDevelopment_eq_toPrecausality (S : Set M) (U₁ U₂ : Opens M)
    (agree : Opens M → Prop) :
    C.maxCommonDevelopment S U₁ U₂ agree =
      C.toPrecausality.maxCommonDevelopment S U₁ U₂ agree :=
  congrArg sSup (Set.ext fun V => C.isCommonDevelopment_iff_toPrecausality S U₁ U₂ agree V)

end Bridges

section SubExtension

variable {M₀ M₁ M₂ : Type u} [TopologicalSpace M₀] [TopologicalSpace M₁] [TopologicalSpace M₂]
  {C₀ : Causality M₀} {C₁ : Causality M₁} {C₂ : Causality M₂} {i₁ : M₀ → M₁} {i₂ : M₀ → M₂}

/-- A common sub-extension of causalities is one of their precausalities. -/
def _root_.Causal.CommonSubExtension.toPre (X : Causal.CommonSubExtension C₀ C₁ C₂ i₁ i₂) :
    Precausality.CommonSubExtension C₀.toPrecausality C₁.toPrecausality C₂.toPrecausality i₁ i₂ where
  carrier := X.carrier
  causality := X.causality.toPrecausality
  openChronology := X.causality.openChronology
  a := X.a
  b := X.b
  c := X.c
  ha := (C₀.isCauchyEmbedding_iff_toPrecausality X.causality X.a).1 X.ha
  hb := (X.causality.isCauchyEmbedding_iff_toPrecausality C₁ X.b).1 X.hb
  hc := (X.causality.isCauchyEmbedding_iff_toPrecausality C₂ X.c).1 X.hc
  comm₁ := X.comm₁
  comm₂ := X.comm₂

theorem commonSubExtension_isMorphism_iff_toPrecausality
    (X Y : Causal.CommonSubExtension C₀ C₁ C₂ i₁ i₂) (f : X.carrier → Y.carrier) :
    X.IsMorphism Y f ↔ X.toPre.IsMorphism Y.toPre f :=
  and_congr (X.causality.isEMorphism_iff_toPrecausality Y.causality f) Iff.rfl

theorem commonSubExtension_equivalent_iff_toPrecausality
    (X Y : Causal.CommonSubExtension C₀ C₁ C₂ i₁ i₂) :
    X.Equivalent Y ↔ X.toPre.Equivalent Y.toPre :=
  exists_congr fun f =>
    and_congr (commonSubExtension_isMorphism_iff_toPrecausality X Y f) Iff.rfl

end SubExtension

end Causality

end Causal
