import Causal.CausalIsoInvariance
import Causal.OneRelation
import Causal.OpenSetDictionary
import Causal.Sheaf
import Causal.Transport
import Mathlib.Topology.Sheaves.Stalks

/-!
# The germs of a causality

Target `T-abs-category-germs`, items 1 and 4; layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The
categorical view ». The causalities on the open sets of a space form a sheaf (`causalityPresheaf_isSheaf`, `Causal.Sheaf`). Here are its stalks.
The properties read on the germs are in `GermsLocal`, rigidity in `GermsRigid`.

## What is proved

* `causalityGerm C x hx`: the germ at `x` of a causality `C` on the open set `W`, in mathlib's stalk. **`causalityGerm_eq_iff`**: two germs are equal
  iff the causalities induce the same one on an open neighbourhood of `x`.
* **A causality is determined by its germs**: `eq_iff_forall_causalityGerm_eq`.
* **Which families of germs are those of a causality**: `existsUnique_causality_of_germs_iff`, iff each point has an open neighbourhood with a causality
  whose germs are those of the family.
* The same without the stalks, for causalities on the whole space: `GermEq C D x` (the two causalities agree on the open subsets of a neighbourhood of
  `x`), `causalityGerm_onOpen_eq_iff`, `eq_iff_forall_germEq`, `existsUnique_germEq_iff`.
* `GermIso C D x y`: the germs of `C` at `x` and of `D` at `y` are isomorphic, by a homeomorphism between open neighbourhoods. `GermIso.refl`, `symm`,
  `trans`, `forget`; `LocalIsomorphism.germIso`: a local isomorphism gives isomorphic germs; `GermEq.germIso`.
* **A germ is not a limit**: `isLimitNhds`. On a T1 space, the limit of the ordered spaces `(U, ≤_U)`, for the open neighbourhoods `U` of `x` and the
  inclusions, is the space `{x}`. So it is the same for all the causalities (`nhdsCone_pt`). `iInter_openNhds_eq`: the intersection is `{x}`.

## Hypothesis checklist

| the notes | here |
|---|---|
| germs of causalities, stalks | ✓ mathlib's stalks of `causalityPresheaf` |
| the points of `M` are closed, for the limit over the neighbourhoods | ✓ `T1Space` |

## SCOPE (disclosed)

* The germs contain `≤` and `≪`. For the germ of `≤` alone take the germ of `C.forget`, which has an empty `≪`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace Causal

open GluingGeneric

/-! ## 1. The stalks of the sheaf of the causalities -/

section Stalks

variable {X : TopCat.{u}} {W V : Opens X}

/-- **The germ at `x`** of a causality on the open set `W`. -/
noncomputable def causalityGerm (C : Causality W) (x : X) (hx : x ∈ W) : (causalityPresheaf X).stalk x := (causalityPresheaf X).germ W x hx C

/-- The germ of an induced causality. -/
theorem causalityGerm_res (C : Causality W) (h : V ≤ W) {x : X} (hx : x ∈ V) : causalityGerm (C.res h) x hx = causalityGerm C x (h hx) :=
  TopCat.Presheaf.germ_res_apply (causalityPresheaf X) (homOfLE h) x hx C

/-- **Two germs are equal iff the causalities are the same near the point.** -/
theorem causalityGerm_eq_iff {C : Causality W} {D : Causality V} {x : X} (hxW : x ∈ W) (hxV : x ∈ V) :
    causalityGerm C x hxW = causalityGerm D x hxV ↔ ∃ (O : Opens X) (h : O ≤ W) (h' : O ≤ V), x ∈ O ∧ C.res h = D.res h' := by
  constructor
  · intro h
    obtain ⟨O, hxO, i, j, e⟩ := TopCat.Presheaf.germ_eq (causalityPresheaf X) x hxW hxV C D h
    exact ⟨O, i.le, j.le, hxO, e⟩
  · rintro ⟨O, h, h', hxO, e⟩
    rw [← causalityGerm_res C h hxO, ← causalityGerm_res D h' hxO, e]

/-- Every germ is the germ of a causality on an open neighbourhood. -/
theorem exists_causalityGerm_eq {x : X} (γ : (causalityPresheaf X).stalk x) :
    ∃ (O : Opens X) (hx : x ∈ O) (C : Causality O), causalityGerm C x hx = γ :=
  TopCat.Presheaf.exists_germ_eq (causalityPresheaf X) γ

/-- **A causality is determined by its germs.** -/
theorem eq_iff_forall_causalityGerm_eq {C D : Causality W} : C = D ↔ ∀ x (hx : x ∈ W), causalityGerm C x hx = causalityGerm D x hx :=
  ⟨fun h _ _ => h ▸ rfl, fun h => TopCat.Presheaf.section_ext (causalitySheaf X) W C D h⟩

/-- **A family of germs is that of a causality on `W`, and of one only, iff each point of `W` has an open neighbourhood with a causality whose germs
are those of the family.** -/
theorem existsUnique_causality_of_germs_iff (γ : ∀ x : W, (causalityPresheaf X).stalk x.1) :
    (∃! C : Causality W, ∀ x : W, causalityGerm C x.1 x.2 = γ x) ↔
      ∀ x : W, ∃ (V : Opens X) (h : V ≤ W) (_ : x.1 ∈ V) (D : Causality V), ∀ y (hy : y ∈ V), causalityGerm D y hy = γ ⟨y, h hy⟩ := by
  constructor
  · rintro ⟨C, hC, -⟩ x
    exact ⟨W, le_rfl, x.2, C, fun y hy => hC ⟨y, hy⟩⟩
  · intro h
    choose V hVW hxV D hD using h
    have hcov : ⨆ x, V x = W := le_antisymm (iSup_le hVW) fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
    obtain ⟨C, hC⟩ := Causality.exists_res_eq hcov D fun x y => eq_iff_forall_causalityGerm_eq.2 fun z hz => by
      rw [causalityGerm_res, causalityGerm_res, hD x z hz.1, hD y z hz.2]
    have hC' : ∀ x : W, causalityGerm C x.1 x.2 = γ x := fun x => by
      rw [← causalityGerm_res C (hVW x) (hxV x), ← hD x x.1 (hxV x)]
      exact congrArg (fun E => causalityGerm E x.1 (hxV x)) (hC x)
    exact ⟨C, hC', fun C' h' => eq_iff_forall_causalityGerm_eq.2 fun x hx => (h' ⟨x, hx⟩).trans (hC' ⟨x, hx⟩).symm⟩

end Stalks

/-! ## 2. Without the stalks -/

section Elementary

variable {M : Type u} [TopologicalSpace M] {C D E : Causality M} {x : M}

/-- **The causalities `C` and `D` have the same germ at `x`**: they agree on the open subsets of a neighbourhood of `x`. -/
def GermEq (C D : Causality M) (x : M) : Prop := ∃ O : Opens M, x ∈ O ∧ AgreeOn C D O

theorem GermEq.refl (C : Causality M) (x : M) : GermEq C C x := ⟨⊤, trivial, fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

theorem GermEq.symm (h : GermEq C D x) : GermEq D C x := let ⟨O, hx, h⟩ := h; ⟨O, hx, h.symm⟩

theorem GermEq.trans (h : GermEq C D x) (h' : GermEq D E x) : GermEq C E x := by
  obtain ⟨O, hx, h⟩ := h
  obtain ⟨O', hx', h'⟩ := h'
  exact ⟨O ⊓ O', ⟨hx, hx'⟩, fun V hV a b => ⟨(h V (hV.trans inf_le_left) a b).1.trans (h' V (hV.trans inf_le_right) a b).1,
    (h V (hV.trans inf_le_left) a b).2.trans (h' V (hV.trans inf_le_right) a b).2⟩⟩

/-- **« Equal germs » in the stalk is « equal on a neighbourhood ».** -/
theorem causalityGerm_onOpen_eq_iff {W V : Opens M} (hxW : x ∈ W) (hxV : x ∈ V) :
    causalityGerm (X := TopCat.of M) (GluedCausality.onOpen C W) x hxW = causalityGerm (X := TopCat.of M) (GluedCausality.onOpen D V) x hxV ↔
      GermEq C D x := by
  rw [causalityGerm_eq_iff]
  constructor
  · rintro ⟨O, h, h', hxO, e⟩
    rw [Causality.res_onOpen, Causality.res_onOpen] at e
    exact ⟨O, hxO, fun V hV a b => Causality.restrict_toSubtype_eq_iff.1 e V hV a b⟩
  · rintro ⟨O, hxO, h⟩
    refine ⟨O ⊓ (W ⊓ V), inf_le_right.trans inf_le_left, inf_le_right.trans inf_le_right, ⟨hxO, hxW, hxV⟩, ?_⟩
    rw [Causality.res_onOpen, Causality.res_onOpen]
    exact Causality.restrict_toSubtype_eq_iff.2 fun U hU a b => h U (hU.trans inf_le_left) a b

/-- **A causality is determined by its germs.** -/
theorem eq_iff_forall_germEq : C = D ↔ ∀ x, GermEq C D x := ⟨fun h x => h ▸ .refl C x, fun h => Causality.eq_of_agreeOn_nhds h⟩

/-- **A family of germs is that of a causality, and of one only, iff it is so near each point**: the germ at `x` is given as that of a causality `D x`. -/
theorem existsUnique_germEq_iff (D : M → Causality M) :
    (∃! C : Causality M, ∀ x, GermEq C (D x) x) ↔ ∀ x, ∃ O : Opens M, x ∈ O ∧ ∀ y ∈ O, GermEq (D x) (D y) y := by
  constructor
  · rintro ⟨C, hC, -⟩ x
    obtain ⟨O, hxO, hO⟩ := hC x
    exact ⟨O, hxO, fun y hy => GermEq.trans ⟨O, hy, hO.symm⟩ (hC y)⟩
  · intro h
    choose O hxO hO using h
    obtain ⟨C, hC, -⟩ := existsUnique_absolutelyMinimalOn_all_of_agree_locally (U := O) (C := D) (fun x => ⟨x, hxO x⟩)
      (fun i W _ => (D i).absolutelyMinimalOn W) fun i j x hx => (hO i x hx.1).trans (hO j x hx.2).symm
    exact ⟨C, fun x => ⟨O x, hxO x, hC x⟩, fun C' h' => eq_iff_forall_germEq.2 fun x => (h' x).trans (GermEq.symm ⟨O x, hxO x, hC x⟩)⟩

end Elementary

/-! ## 3. Isomorphic germs -/

section Iso

variable {M : Type u} {N : Type v} {P : Type w} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] {C : Causality M} {D : Causality N}
  {E : Causality P} {x : M} {y : N} {z : P}

/-- **The germs of `C` at `x` and of `D` at `y` are isomorphic**: a homeomorphism from an open neighbourhood of `x` to an open neighbourhood of `y`, which
sends `x` to `y`, is an isomorphism of the induced causalities. -/
def GermIso (C : Causality M) (D : Causality N) (x : M) (y : N) : Prop :=
  ∃ e : OpenPartialHomeomorph M N, x ∈ e.source ∧ e x = y ∧ ChartIso C D e

/-- The inverse of an isomorphism between open sets is one. -/
theorem chartIso_symm {e : OpenPartialHomeomorph M N} (h : ChartIso C D e) : ChartIso D C e.symm := by
  intro U hU a ha b hb
  have hUt : (U : Set N) ⊆ e.target := hU
  have hV : chartImage e.symm U ≤ chartSource e := by
    rintro _ ⟨c, hc, rfl⟩
    exact e.map_target hc.1
  have hVU : chartImage e (chartImage e.symm U) = U := by
    ext c
    constructor
    · rintro ⟨_, ⟨_, d, hd, rfl⟩, rfl⟩
      rw [e.right_inv hd.1]
      exact hd.2
    · intro hc
      exact ⟨e.symm c, ⟨e.map_target (hUt hc), c, ⟨hUt hc, hc⟩, rfl⟩, e.right_inv (hUt hc)⟩
  have := h _ hV (e.symm a) ⟨a, ⟨hUt ha, ha⟩, rfl⟩ (e.symm b) ⟨b, ⟨hUt hb, hb⟩, rfl⟩
  rw [hVU, e.right_inv (hUt ha), e.right_inv (hUt hb)] at this
  exact ⟨this.1.symm, this.2.symm⟩

/-- The composite of two isomorphisms between open sets is one. -/
theorem chartIso_trans {e : OpenPartialHomeomorph M N} {e' : OpenPartialHomeomorph N P} (h : ChartIso C D e) (h' : ChartIso D E e') :
    ChartIso C E (e.trans e') := by
  intro U hU a ha b hb
  have hUs : ∀ c ∈ U, c ∈ e.source ∧ e c ∈ e'.source := fun c hc => by
    have : c ∈ (e.trans e').source := hU hc
    rwa [OpenPartialHomeomorph.trans_source] at this
  have hV : chartImage e U ≤ chartSource e' := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hUs c hc.2).2
  have hVU : chartImage e' (chartImage e U) = chartImage (e.trans e') U := by
    ext c
    constructor
    · rintro ⟨_, ⟨_, d, hd, rfl⟩, rfl⟩
      exact ⟨d, ⟨hU hd.2, hd.2⟩, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨e d, ⟨(hUs d hd.2).2, d, ⟨(hUs d hd.2).1, hd.2⟩, rfl⟩, rfl⟩
  have h1 := h U (fun c hc => (hUs c hc).1) a ha b hb
  have h2 := h' _ hV (e a) ⟨a, ⟨(hUs a ha).1, ha⟩, rfl⟩ (e b) ⟨b, ⟨(hUs b hb).1, hb⟩, rfl⟩
  rw [hVU] at h2
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem GermIso.symm (h : GermIso C D x y) : GermIso D C y x := by
  obtain ⟨e, hx, rfl, h⟩ := h
  exact ⟨e.symm, e.map_source hx, e.left_inv hx, chartIso_symm h⟩

theorem GermIso.trans (h : GermIso C D x y) (h' : GermIso D E y z) : GermIso C E x z := by
  obtain ⟨e, hx, rfl, h⟩ := h
  obtain ⟨e', hy, rfl, h'⟩ := h'
  exact ⟨e.trans e', by rw [OpenPartialHomeomorph.trans_source]; exact ⟨hx, hy⟩, rfl, chartIso_trans h h'⟩

/-- An isomorphism of the germs is one for `≤` alone. -/
theorem GermIso.forget (h : GermIso C D x y) : GermIso C.forget D.forget x y :=
  let ⟨e, hx, hy, h⟩ := h
  ⟨e, hx, hy, fun U hU a ha b hb => ⟨(h U hU a ha b hb).1, Iff.rfl⟩⟩

/-- Equal germs are isomorphic. -/
theorem GermEq.germIso {C D : Causality M} (h : GermEq C D x) : GermIso C D x x := by
  obtain ⟨O, hxO, h⟩ := h
  refine ⟨OpenPartialHomeomorph.ofSet O O.isOpen, hxO, rfl, fun U hU a _ b _ => ?_⟩
  have e : chartImage (OpenPartialHomeomorph.ofSet (O : Set M) O.isOpen) U = U := by
    ext c
    exact ⟨by rintro ⟨d, hd, rfl⟩; exact hd.2, fun hc => ⟨c, ⟨hU hc, hc⟩, rfl⟩⟩
  rw [e]
  exact h U hU a b

theorem GermIso.refl (C : Causality M) (x : M) : GermIso C C x x := (GermEq.refl C x).germIso

/-- **A local isomorphism gives isomorphic germs.** -/
theorem LocalIsomorphism.germIso {φ : M → N} (h : LocalIsomorphism C D φ) (x : M) : GermIso C D x (φ x) := by
  obtain ⟨V, hxV, -, hV⟩ := h.2 x
  obtain ⟨e, hxe, rfl⟩ := h.1 x
  refine ⟨e.restrOpen V V.isOpen, by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hxe, hxV⟩, rfl, fun U hU a ha b hb => ?_⟩
  have hUs : ∀ c ∈ U, c ∈ e.source ∧ c ∈ V := fun c hc => by
    have : c ∈ (e.restrOpen V V.isOpen).source := hU hc
    rwa [OpenPartialHomeomorph.restrOpen_source] at this
  exact hV U (fun c hc => (hUs c hc).2) (chartImage (e.restrOpen V V.isOpen) U) (coe_chartImage_of_le (e := e.restrOpen V V.isOpen) hU) a ha b hb

end Iso

/-! ## 4. The limit over the neighbourhoods -/

section Limit

variable {M : Type u} [TopologicalSpace M]

/-- On a T1 space, the intersection of the open neighbourhoods of a point is this point. -/
theorem iInter_openNhds_eq [T1Space M] (x : M) : ⋂ (U : Opens M) (_ : x ∈ U), (U : Set M) = {x} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_iInter₂.2 fun _ h => h, fun y hy => ?_⟩
  by_contra hne
  exact mem_iInter₂.1 hy ⟨{y}ᶜ, isOpen_compl_singleton⟩ (fun h : x = y => hne h.symm) rfl

/-- The ordered spaces `(U, ≤_U)`, for the open neighbourhoods `U` of `x`, with the inclusions. -/
def nhdsDiagram (C : Causality M) (x : M) : OpenNhds (X := TopCat.of M) x ⥤ OTop.{u} :=
  OpenNhds.inclusion (X := TopCat.of M) x ⋙ (OrderFamily.ofCausality C).functor

/-- The point `x`, with its inclusions in the neighbourhoods. -/
def nhdsCone (C : Causality M) (x : M) : Cone (nhdsDiagram C x) where
  pt := { carrier := PUnit.{u + 1}, le := fun _ _ => True, le_refl := fun _ => trivial, le_trans := fun _ _ => trivial }
  π :=
    { app := fun U => OTop.ofHom ⟨fun _ => ⟨x, U.2⟩, fun _ => C.le_refl U.2, continuous_const⟩
      naturality := fun _ _ _ => rfl }

/-- **The limit of the neighbourhoods is one point**: on a T1 space, the limit of the ordered spaces `(U, ≤_U)`, for the open neighbourhoods `U` of `x`, is
the space `{x}`, whatever the causality is. -/
def isLimitNhds [T1Space M] (C : Causality M) (x : M) : IsLimit (nhdsCone C x) where
  lift _ := OTop.ofHom ⟨fun _ => PUnit.unit, fun _ => trivial, continuous_const⟩
  fac s U := OTop.hom_ext fun p => Subtype.ext (by
    show x = ((OTop.hom (s.π.app U)).toFun p).1
    have hmem : ∀ V : OpenNhds (X := TopCat.of M) x, ((OTop.hom (s.π.app U)).toFun p).1 ∈ V.1 := fun V => by
      have hU : U ⊓ V ⟶ U := homOfLE inf_le_left
      have h1 : ((OTop.hom (s.π.app (U ⊓ V))).toFun p).1 = ((OTop.hom (s.π.app U)).toFun p).1 :=
        congrArg Subtype.val (OTop.congr_toFun (s.w hU) p)
      have h2 : ((OTop.hom (s.π.app (U ⊓ V))).toFun p).1 ∈ V.1 := ((OTop.hom (s.π.app (U ⊓ V))).toFun p).2.2
      exact h1 ▸ h2
    have h : ((OTop.hom (s.π.app U)).toFun p).1 ∈ ⋂ (V : Opens M) (_ : x ∈ V), (V : Set M) := mem_iInter₂.2 fun V hV => hmem ⟨V, hV⟩
    rw [iInter_openNhds_eq] at h
    exact h.symm)
  uniq _ _ _ := OTop.hom_ext fun _ => rfl

/-- The limit does not depend on the causality. -/
theorem nhdsCone_pt (C D : Causality M) (x : M) : (nhdsCone C x).pt = (nhdsCone D x).pt := rfl

end Limit

end Causal
