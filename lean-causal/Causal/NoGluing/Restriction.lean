import Causal.GluingGeneric.Pullback
import Causal.NoGluing.Morphisms

/-!
# Restriction, pullback and chart transport of a precausality

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label of `ETT.tex` is certified by this file. ETT-layer imports only. It serves the
transparent-point line (`NoGluing.TransparentLine`), whose restriction to `ℝ ∖ {0}` is not absolutely
minimal, in each of the forms the library has for a restriction.

* **The copied constructors**, on precausalities, word for word the originals without the three
  clauses on `≪`: `Precausality.restrict`, `Precausality.relativeTo`, `LocalPrecausality.toSubtype`,
  `Precausality.pullback`, `Precausality.chartLocal`, `Precausality.chartTransport`; and the copied
  predicate `Precausality.ChartIso`.
* **The bridges** say that each constructor commutes with `toPrecausality`, by `rfl`
  (`Causality.restrict_toLocalPrecausality`, `relativeTo_toPrecausality`,
  `toSubtype_toPrecausality`, `pullback_toPrecausality`, `chartTransport_toPrecausality`), and
  `Causality.chartIso_iff_toPrecausality` by `Iff.rfl`.
* **The three restrictions are absolutely minimal exactly when the open subset is**:
  `Precausality.restrict_toSubtype_absolutelyMinimal_iff`, `pullback_val_absolutelyMinimal_iff`,
  `chartTransport_subtypeCoe_absolutelyMinimal_iff`; and `relativeTo_absolutelyMinimal`.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| a causality `C` | ⚠ weakened: any precausality |
| `Causality.pullback`: `φ` continuous | ⚠ dropped: it serves the openness of `≪` only, which a precausality does not have |

## SCOPE (disclosed)

* The gluing of a pullback along an open map, and of a transported causality, stay on `Causality`
  (`Causal.GluingGeneric.Pullback`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Relation Function GluingGeneric

universe u v w

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-! ### Restriction to an open subset -/

/-- The restriction of a precausality on `M` to an open subset. -/
def Precausality.restrict (P : Precausality M) (W : Opens M) : LocalPrecausality W where
  le := P.le
  lt := P.lt
  le_mem_left _ h := P.le_mem_left h
  le_mem_right _ h := P.le_mem_right h
  lt_mem_left _ h := P.lt_mem_left h
  lt_mem_right _ h := P.lt_mem_right h
  le_refl _ hx := P.le_refl hx
  le_trans _ h₁ h₂ := P.le_trans h₁ h₂
  lt_trans _ h₁ h₂ := P.lt_trans h₁ h₂
  le_mono _ hVU _ _ h := P.le_mono hVU h
  lt_mono _ hVU _ _ h := P.lt_mono hVU h

/-- The precausality `L` on `W`, read on the subspace `↥W`: the bridge between the library's
`LocalPrecausality W` and the paper's "`W` carries a topological spacetime structure". -/
def LocalPrecausality.toSubtype {W : Opens M} (L : LocalPrecausality W) : Precausality W where
  le V x y := L.le (imageOpens V) x y
  lt V x y := L.lt (imageOpens V) x y
  le_mem_left h := val_mem_imageOpens.1 (L.le_mem_left (imageOpens_le _) h)
  le_mem_right h := val_mem_imageOpens.1 (L.le_mem_right (imageOpens_le _) h)
  lt_mem_left h := val_mem_imageOpens.1 (L.lt_mem_left (imageOpens_le _) h)
  lt_mem_right h := val_mem_imageOpens.1 (L.lt_mem_right (imageOpens_le _) h)
  le_refl hx := L.le_refl (imageOpens_le _) (val_mem_imageOpens.2 hx)
  le_trans h₁ h₂ := L.le_trans (imageOpens_le _) h₁ h₂
  lt_trans h₁ h₂ := L.lt_trans (imageOpens_le _) h₁ h₂
  le_mono h _ _ h' := L.le_mono (imageOpens_le _) (imageOpens_mono h) h'
  lt_mono h _ _ h' := L.lt_mono (imageOpens_le _) (imageOpens_mono h) h'

/-- `Causality.relativeTo`: the restriction to `U`, extended by the diagonal to `M`. -/
def Precausality.relativeTo (P : Precausality M) (U : Opens M) : Precausality M :=
  (P.restrict U).extend

namespace LocalPrecausality

variable {W : Opens M} (L : LocalPrecausality W)

/-- **Absolute minimality of the subspace is absolute minimality of the image**: the causality `L`
of `W`, read on `↥W`, is absolutely minimal on `V'` iff its extension is absolutely minimal on the
image of `V'` in `M`. -/
theorem toSubtype_absolutelyMinimalOn_iff (V' : Opens W) :
    L.toSubtype.AbsolutelyMinimalOn V' ↔ L.extend.AbsolutelyMinimalOn (imageOpens V') := by
  constructor
  · intro h S hS V hV x y
    have hVW : V ≤ W := hV.trans (imageOpens_le V')
    have hVs : imageOpens (traceOpens W V) = V := imageOpens_traceOpens hVW
    have hVsV' : traceOpens W V ≤ V' := fun z hz => val_mem_imageOpens.1 (hV hz)
    have hS' : ∀ z ∈ V', ∃ O' ∈ traceOpens W '' S, z ∈ O' := fun z hz => by
      obtain ⟨O, hO, hzO⟩ := hS z.1 (val_mem_imageOpens.2 hz)
      exact ⟨traceOpens W O, mem_image_of_mem _ hO, hzO⟩
    have hstep : ∀ O : Opens M, imageOpens (traceOpens W V ⊓ traceOpens W O) = V ⊓ O := by
      intro O
      apply SetLike.coe_injective
      ext p
      constructor
      · rintro ⟨z, ⟨hzV, hzO⟩, rfl⟩
        exact ⟨hzV, hzO⟩
      · rintro ⟨hpV, hpO⟩
        exact ⟨⟨p, hVW hpV⟩, ⟨hpV, hpO⟩, rfl⟩
    refine ⟨fun hxy => ?_, fun hxy => ?_⟩
    · rw [LocalPrecausality.extend_le_iff hVW] at hxy
      have hx : x ∈ W := hVW (L.le_mem_left hVW hxy)
      have hy : y ∈ W := hVW (L.le_mem_right hVW hxy)
      have hxy' : L.toSubtype.le (traceOpens W V) ⟨x, hx⟩ ⟨y, hy⟩ := by
        show L.le (imageOpens (traceOpens W V)) x y
        rw [hVs]; exact hxy
      refine TransGen.lift Subtype.val (fun a b hab => ?_) ((h _ hS' _ hVsV' _ _).1 hxy')
      obtain ⟨_, ⟨O, hO, rfl⟩, hab⟩ := hab
      refine ⟨O, hO, (LocalPrecausality.extend_le_iff (inf_le_left.trans hVW)).2 ?_⟩
      have hab' : L.le (imageOpens (traceOpens W V ⊓ traceOpens W O)) a b := hab
      rwa [hstep] at hab'
    · rw [LocalPrecausality.extend_lt_iff hVW] at hxy
      have hx : x ∈ W := hVW (L.lt_mem_left hVW hxy)
      have hy : y ∈ W := hVW (L.lt_mem_right hVW hxy)
      have hxy' : L.toSubtype.lt (traceOpens W V) ⟨x, hx⟩ ⟨y, hy⟩ := by
        show L.lt (imageOpens (traceOpens W V)) x y
        rw [hVs]; exact hxy
      refine TransGen.lift Subtype.val (fun a b hab => ?_) ((h _ hS' _ hVsV' _ _).2 hxy')
      obtain ⟨_, ⟨O, hO, rfl⟩, hab⟩ := hab
      refine ⟨O, hO, (LocalPrecausality.extend_lt_iff (inf_le_left.trans hVW)).2 ?_⟩
      have hab' : L.lt (imageOpens (traceOpens W V ⊓ traceOpens W O)) a b := hab
      rwa [hstep] at hab'
  · intro h S' hS' Vs hVs a b
    have hVV' : imageOpens Vs ≤ imageOpens V' := imageOpens_mono hVs
    have hS : ∀ z ∈ imageOpens V', ∃ O ∈ imageOpens '' S', z ∈ O := by
      intro z hz
      obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨O', hO', hzO'⟩ := hS' z hz
      exact ⟨imageOpens O', mem_image_of_mem _ hO', val_mem_imageOpens.2 hzO'⟩
    have hmem : ∀ {c : M} {O : Opens M}, c ∈ imageOpens Vs ⊓ O →
        c ∈ Subtype.val '' (univ : Set W) :=
      fun {c} {O} hc => ⟨⟨c, imageOpens_le Vs hc.1⟩, trivial, rfl⟩
    refine ⟨fun hab => ?_, fun hab => ?_⟩
    · have hab' : L.extend.le (imageOpens Vs) a b :=
        (LocalPrecausality.extend_le_iff (imageOpens_le Vs)).2 hab
      refine transGen_of_image (f := Subtype.val) (s := univ) ?_ ?_ trivial trivial
        ((h _ hS _ hVV' a b).1 hab')
      · rintro c d ⟨O, -, hcd⟩
        exact hmem (L.extend.le_mem_left hcd)
      · rintro p - q - ⟨_, ⟨O', hO', rfl⟩, hpq⟩
        refine ⟨O', hO', ?_⟩
        rw [← imageOpens_inf] at hpq
        exact (LocalPrecausality.extend_le_iff (imageOpens_le _)).1 hpq
    · have hab' : L.extend.lt (imageOpens Vs) a b :=
        (LocalPrecausality.extend_lt_iff (imageOpens_le Vs)).2 hab
      refine transGen_of_image (f := Subtype.val) (s := univ) ?_ ?_ trivial trivial
        ((h _ hS _ hVV' a b).2 hab')
      · rintro c d ⟨O, -, hcd⟩
        exact hmem (L.extend.lt_mem_left hcd)
      · rintro p - q - ⟨_, ⟨O', hO', rfl⟩, hpq⟩
        refine ⟨O', hO', ?_⟩
        rw [← imageOpens_inf] at hpq
        exact (LocalPrecausality.extend_lt_iff (imageOpens_le _)).1 hpq

end LocalPrecausality

namespace Precausality

variable {P : Precausality M} {U W : Opens M}

/-- `relativeTo U` has the relations of `P` on the open subsets of `U`. -/
theorem relativeTo_agree (hV : W ≤ U) (x y : M) :
    ((P.relativeTo U).le W x y ↔ P.le W x y) ∧ ((P.relativeTo U).lt W x y ↔ P.lt W x y) :=
  ⟨LocalPrecausality.extend_le_iff hV, LocalPrecausality.extend_lt_iff hV⟩

theorem relativeTo_absolutelyMinimalOn_iff (hW : W ≤ U) :
    (P.relativeTo U).AbsolutelyMinimalOn W ↔ P.AbsolutelyMinimalOn W :=
  Precausality.absolutelyMinimalOn_congr fun _ hV x y => relativeTo_agree (hV.trans hW) x y

/-- **Restriction carried by `M`, M-only form**: `P` absolutely minimal ⇒ `P.relativeTo U`
absolutely minimal, for every open `U`. -/
theorem relativeTo_absolutelyMinimal (h : P.AbsolutelyMinimal) (U : Opens M) :
    (P.relativeTo U).AbsolutelyMinimal := by
  rw [Precausality.absolutelyMinimal_iff] at h ⊢
  intro S hS V _ x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · have hxy' : (x = y ∧ x ∈ V) ∨ P.le (V ⊓ U) x y := hxy
    rcases hxy' with ⟨rfl, hx⟩ | hxy'
    · obtain ⟨O, hO, hxO⟩ := hS x trivial
      exact TransGen.single ⟨O, hO, Or.inl ⟨rfl, hx, hxO⟩⟩
    · refine TransGen.mono ?_ ((h S hS (V ⊓ U) le_top x y).1 hxy')
      rintro a b ⟨O, hO, hab⟩
      refine ⟨O, hO, Or.inr ?_⟩
      show P.le (V ⊓ O ⊓ U) a b
      rwa [inf_right_comm]
  · have hxy' : P.lt (V ⊓ U) x y := hxy
    refine TransGen.mono ?_ ((h S hS (V ⊓ U) le_top x y).2 hxy')
    rintro a b ⟨O, hO, hab⟩
    refine ⟨O, hO, ?_⟩
    show P.lt (V ⊓ O ⊓ U) a b
    rwa [inf_right_comm]

/-- The restriction of `P` to `W`, as a spacetime of its own, is absolutely minimal on `V'` iff `P`
is absolutely minimal on the image of `V'`. -/
theorem restrict_toSubtype_absolutelyMinimalOn_iff (P : Precausality M) (W : Opens M)
    (V' : Opens W) :
    ((P.restrict W).toSubtype).AbsolutelyMinimalOn V' ↔ P.AbsolutelyMinimalOn (imageOpens V') := by
  exact ((P.restrict W).toSubtype_absolutelyMinimalOn_iff V').trans
    (relativeTo_absolutelyMinimalOn_iff (P := P) (imageOpens_le V'))

/-- **Restriction as a spacetime, M-only form**: it is absolute minimality of `P` on `W`. -/
theorem restrict_toSubtype_absolutelyMinimal_iff (P : Precausality M) (W : Opens M) :
    ((P.restrict W).toSubtype).AbsolutelyMinimal ↔ P.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, restrict_toSubtype_absolutelyMinimalOn_iff,
    imageOpens_top]

end Precausality

/-! ### The pullback along a map -/

section Pullback

/-- The precausality pulled back along the map `φ`: chains of relations read through `φ`
in open sets on which `φ` is injective. -/
def Precausality.pullback (Q : Precausality M) (φ : N → M) : Precausality N where
  le V x y := (x = y ∧ x ∈ V) ∨ TransGen (PullLink Q.le φ V) x y
  lt V x y := TransGen (PullLink Q.lt φ V) x y
  le_mem_left := by
    rintro V x y (⟨-, hx⟩ | h)
    · exact hx
    · exact PullLink.transGen_mem_left h
  le_mem_right := by
    rintro V x y (⟨rfl, hx⟩ | h)
    · exact hx
    · exact PullLink.transGen_mem_right h
  lt_mem_left h := PullLink.transGen_mem_left h
  lt_mem_right h := PullLink.transGen_mem_right h
  le_refl hx := Or.inl ⟨rfl, hx⟩
  le_trans := by
    rintro V x y z (⟨rfl, -⟩ | h₁) h₂
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | h₂
      · exact Or.inr h₁
      · exact Or.inr (h₁.trans h₂)
  lt_trans h₁ h₂ := h₁.trans h₂
  le_mono := by
    rintro U V hVU x y (⟨rfl, hx⟩ | h)
    · exact Or.inl ⟨rfl, hVU hx⟩
    · exact Or.inr (TransGen.mono (fun _ _ => PullLink.mono hVU) h)
  lt_mono hVU _ _ h := TransGen.mono (fun _ _ => PullLink.mono hVU) h

namespace Precausality

/-- Along an injective map `e`, the pulled-back precausality reads
the relations of `P` on the image: for `U = e(V)`, `x ≤_V y` iff `e x ≤_U e y`, and likewise for
`≪`. -/
theorem pullback_le_lt_iff_of_injective {X : Type u} [TopologicalSpace X]
    {Z : Type w} [TopologicalSpace Z] (P : Precausality Z) {e : X → Z}
    (hi : Injective e) {V : Opens X} {U : Opens Z} (hU : (U : Set Z) = e '' V) (x y : X) :
    ((P.pullback e).le V x y ↔ P.le U (e x) (e y)) ∧
      ((P.pullback e).lt V x y ↔ P.lt U (e x) (e y)) := by
  have hmem : ∀ {a : X}, e a ∈ U → a ∈ V := fun {a} ha => by
    rw [← SetLike.mem_coe, hU] at ha
    obtain ⟨b, hb, e'⟩ := ha
    exact hi e' ▸ hb
  refine ⟨⟨?_, fun h => ?_⟩, ⟨PullLink.transGen_imp P.isRelFamily_lt hU, fun h => ?_⟩⟩
  · rintro (⟨rfl, hx⟩ | h)
    · exact P.le_refl (by rw [← SetLike.mem_coe, hU]; exact mem_image_of_mem _ hx)
    · exact PullLink.transGen_imp P.isRelFamily_le hU h
  · exact Or.inr (Relation.TransGen.single ⟨V, le_rfl, hi.injOn, hmem (P.le_mem_left h),
      hmem (P.le_mem_right h), U, hU, h⟩)
  · exact Relation.TransGen.single ⟨V, le_rfl, hi.injOn, hmem (P.lt_mem_left h),
      hmem (P.lt_mem_right h), U, hU, h⟩

/-- The pullback along the inclusion of an open set `W` is the restriction to `W` read on `↥W`. -/
theorem pullback_val_agree (P : Precausality M) (W : Opens M) (V : Opens W) (x y : W) :
    ((P.pullback Subtype.val).le V x y ↔ ((P.restrict W).toSubtype).le V x y) ∧
      ((P.pullback Subtype.val).lt V x y ↔ ((P.restrict W).toSubtype).lt V x y) := by
  exact P.pullback_le_lt_iff_of_injective Subtype.val_injective
    (V := V) (U := imageOpens V) rfl x y

theorem pullback_val_absolutelyMinimalOn_iff (P : Precausality M) (W : Opens M) (V : Opens W) :
    (P.pullback Subtype.val).AbsolutelyMinimalOn V ↔
      P.AbsolutelyMinimalOn (imageOpens V) := by
  exact (Precausality.absolutelyMinimalOn_congr fun V' _ x y => P.pullback_val_agree W V' x y).trans
    (P.restrict_toSubtype_absolutelyMinimalOn_iff W V)

/-- **Pullback along an open embedding, M-only form**: along the inclusion of `W` it is absolute
minimality of `P` on `W`, which `P.AbsolutelyMinimal` does not give. -/
theorem pullback_val_absolutelyMinimal_iff (P : Precausality M) (W : Opens M) :
    (P.pullback (Subtype.val : W → M)).AbsolutelyMinimal ↔
      P.AbsolutelyMinimalOn W := by
  rw [Precausality.absolutelyMinimal_iff, pullback_val_absolutelyMinimalOn_iff, imageOpens_top]

end Precausality

end Pullback

/-! ### The transport along a chart -/

section Chart

variable {X : Type w} [TopologicalSpace X]

/-- The chart `e` is an **isomorphism of topological spacetimes** from its source, with the
precausality `P`, onto its target, with `Q` (`Causal.ChartIso`, word for word): for every open `U` in
the source and all `x, y ∈ U`, `x ≤_U y ↔ e x ≤_{e(U)} e y` and `x ≪_U y ↔ e x ≪_{e(U)} e y`. -/
def Precausality.ChartIso (P : Precausality M) (Q : Precausality X)
    (e : OpenPartialHomeomorph M X) : Prop :=
  ∀ U : Opens M, U ≤ chartSource e → ∀ x ∈ U, ∀ y ∈ U,
    (P.le U x y ↔ Q.le (chartImage e U) (e x) (e y)) ∧
      (P.lt U x y ↔ Q.lt (chartImage e U) (e x) (e y))

/-- The precausality `Q` of the model, transported to the source of the chart `e`: `x ≤_U y` if
`x, y ∈ U` and `e x ≤_{e(U)} e y`. -/
def Precausality.chartLocal (Q : Precausality X) (e : OpenPartialHomeomorph M X) :
    LocalPrecausality (chartSource e) where
  le U x y := x ∈ U ∧ y ∈ U ∧ Q.le (chartImage e U) (e x) (e y)
  lt U x y := x ∈ U ∧ y ∈ U ∧ Q.lt (chartImage e U) (e x) (e y)
  le_mem_left _ h := h.1
  le_mem_right _ h := h.2.1
  lt_mem_left _ h := h.1
  lt_mem_right _ h := h.2.1
  le_refl hU hx := ⟨hx, hx, Q.le_refl (mem_chartImage_of_mem (hU hx) hx)⟩
  le_trans _ h₁ h₂ := ⟨h₁.1, h₂.2.1, Q.le_trans h₁.2.2 h₂.2.2⟩
  lt_trans _ h₁ h₂ := ⟨h₁.1, h₂.2.1, Q.lt_trans h₁.2.2 h₂.2.2⟩
  le_mono _ hVU _ _ h := ⟨hVU h.1, hVU h.2.1, Q.le_mono (chartImage_mono hVU) h.2.2⟩
  lt_mono _ hVU _ _ h := ⟨hVU h.1, hVU h.2.1, Q.lt_mono (chartImage_mono hVU) h.2.2⟩

namespace Precausality

/-- The precausality `Q` transported along the chart `e`, extended to `M` (`Causal.Local`); only its
restriction to the source of `e` is ever read. -/
def chartTransport (Q : Precausality X) (e : OpenPartialHomeomorph M X) : Precausality M :=
  (Q.chartLocal e).extend

/-- The transported precausality makes the chart an isomorphism: existence, chart by chart. -/
theorem chartTransport_chartIso (Q : Precausality X) (e : OpenPartialHomeomorph M X) :
    Precausality.ChartIso (Q.chartTransport e) Q e := by
  intro U hU x hx y hy
  refine ⟨?_, ?_⟩
  · rw [chartTransport, LocalPrecausality.extend_le_iff hU]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩
  · rw [chartTransport, LocalPrecausality.extend_lt_iff hU]
    exact ⟨fun h => h.2.2, fun h => ⟨hx, hy, h⟩⟩

/-- Along the chart of an open subset `W` of the model, the transported causality is the
restriction of the model to `W`, read on `↥W`. -/
theorem chartTransport_subtypeCoe_agree (Q : Precausality X) (W : Opens X) (hW : Nonempty W)
    (V : Opens W) (x y : W) :
    ((Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).le V x y ↔
        ((Q.restrict W).toSubtype).le V x y) ∧
      ((Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).lt V x y ↔
        ((Q.restrict W).toSubtype).lt V x y) := by
  set e := W.openPartialHomeomorphSubtypeCoe hW with he_def
  have he : ∀ z : W, e z = z.1 := fun z => by simp [e]
  have hsrc : V ≤ chartSource e := fun z _ => by simp [chartSource, e]
  have hiso := Q.chartTransport_chartIso e V hsrc
  have himg : chartImage e V = imageOpens V := by
    apply SetLike.coe_injective
    rw [coe_chartImage_of_le hsrc]
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (he z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, he z⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := ((hiso x ((Q.chartTransport e).le_mem_left h) y
      ((Q.chartTransport e).le_mem_right h)).1).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((Q.restrict W).toSubtype).le_mem_left h
    have hy : y ∈ V := ((Q.restrict W).toSubtype).le_mem_right h
    refine ((hiso x hx y hy).1).2 ?_
    rw [himg, he, he]
    exact h
  · have := ((hiso x ((Q.chartTransport e).lt_mem_left h) y
      ((Q.chartTransport e).lt_mem_right h)).2).1 h
    rw [himg, he, he] at this
    exact this
  · have hx : x ∈ V := ((Q.restrict W).toSubtype).lt_mem_left h
    have hy : y ∈ V := ((Q.restrict W).toSubtype).lt_mem_right h
    refine ((hiso x hx y hy).2).2 ?_
    rw [himg, he, he]
    exact h

/-- **Chart transport, M-only form**: along the chart of `W` it is absolute minimality of the
model on `W`, which the model's absolute minimality does not give. -/
theorem chartTransport_subtypeCoe_absolutelyMinimal_iff (Q : Precausality X) (W : Opens X)
    (hW : Nonempty W) :
    (Q.chartTransport (W.openPartialHomeomorphSubtypeCoe hW)).AbsolutelyMinimal ↔
      Q.AbsolutelyMinimalOn W := by
  exact Precausality.absolutelyMinimal_iff.trans
    ((Precausality.absolutelyMinimalOn_congr fun V _ x y =>
      chartTransport_subtypeCoe_agree Q W hW V x y).trans
      (Precausality.absolutelyMinimal_iff.symm.trans
        (Precausality.restrict_toSubtype_absolutelyMinimal_iff Q W)))

end Precausality

end Chart

/-! ### The bridges: the constructors commute with `toPrecausality` -/

namespace Causality

variable {X : Type w} [TopologicalSpace X] (C : Causality M)

theorem restrict_toLocalPrecausality (W : Opens M) :
    (C.restrict W).toLocalPrecausality = C.toPrecausality.restrict W := rfl

theorem relativeTo_toPrecausality (U : Opens M) :
    (C.relativeTo U).toPrecausality = C.toPrecausality.relativeTo U := rfl

theorem toSubtype_toPrecausality {W : Opens M} (L : LocalCausality W) :
    L.toSubtype.toPrecausality = L.toLocalPrecausality.toSubtype := rfl

theorem pullback_toPrecausality {φ : N → M} (hφ : Continuous φ) :
    (C.pullback hφ).toPrecausality = C.toPrecausality.pullback φ := rfl

theorem chartIso_iff_toPrecausality (D : Causality X) (e : OpenPartialHomeomorph M X) :
    Causal.ChartIso C D e ↔ C.toPrecausality.ChartIso D.toPrecausality e := Iff.rfl

theorem chartTransport_toPrecausality (e : OpenPartialHomeomorph N M) :
    (C.chartTransport e).toPrecausality = C.toPrecausality.chartTransport e := rfl

end Causality

end Causal
