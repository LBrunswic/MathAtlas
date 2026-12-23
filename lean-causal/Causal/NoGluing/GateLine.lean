import Causal.GateLineLocal
import Causal.NoGluing.Curves

/-!
# The gated line, as a precausality that does not glue

Programme target `T-abs-gluing-retype` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§ 4, step 2). No label of `ETT.tex` is certified by this file. ETT-layer imports only, no model, no
metric notion. It restates, for the precausality `gateLine`, every theorem of
`Causal.CBG.CausalConvex`, `Causal.GateLineLocal` and `Causal.GluingModels.NonMinimal` on the
former causality `Causal.gateLine`, under the same name.

* **The object** — `gateLine`, `gateLine_openChronology`, `gateLine_not_glues`: over the cover
  `{line, {⋆}}` a chain of localised relations from a point of the line stays on the line, so
  `0 ≤ ⋆` is not generated.
* **The history it carries** (DEC-309) — `gateLine_cauchyInclusion_not_causallyConvex`: without
  gluing, a Cauchy inclusion into a causal Hausdorff space with curves extending need not be
  causally convex; `gateLine_separates_causallyOpen`: the printed `J⁺` form of
  `def:causally_open_spacetime_open` (`ETT.tex:694`) is weaker than the two-sided one (DEC-8), even
  with two-sided local causal openness; `gateLine_separates_pushUp`: local push-up does not give
  push-up without causal arc-connectedness.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the gated line as a causality | ⚠ restated: a precausality with `OpenChronology`, without `Glues` |

## SCOPE (disclosed)

* The separations have `OpenChronology` as first conjunct; for the other theorems it is
  `gateLine_openChronology`, and the failure of gluing is `gateLine_not_glues`.
* **These are no longer statements about causalities.** Under DEC-167 a causality glues, and with
  gluing local two-sided causal openness gives causal openness
  (`Causality.AbsolutelyMinimal.causallyOpen_of_locallyCausallyOpen`). The separations say that the
  gluing axiom cannot be dropped, and nothing about an ETT causality.
* The open sets `gateLineOpens`, `gateStar`, `gateA`, `gateLineTrace`, `gateLineLine` and the map
  `gateArc` are those of `Causal.CBG.CausalConvex` and `Causal.GateLineLocal`: they name no
  relation, and stay there.
* `gateLine_not_causallyArcConnected` had no name of its own; it follows here from the failure of
  absolute minimality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Function Sum

open scoped Interval

/-! ### The object -/

/-- **The gated line**, a precausality on `ℝ ⊕ Unit`: the timelike line, plus an isolated point
`⋆ = inr ()` with `inl a ≤_U ⋆` iff `a ≤ 10` and `inl a`, `⋆` and the gate `inl 5` lie in `U`; `≪` only
on the line. It has an open chronology (`gateLine_openChronology`) and does not glue
(`gateLine_not_glues`). -/
def gateLine : Precausality (ℝ ⊕ Unit) where
  le U x y := match x, y with
    | inl a, inl b => a ≤ b ∧ Icc a b ⊆ inl ⁻¹' (U : Set (ℝ ⊕ Unit))
    | inr _, inr _ => (inr () : ℝ ⊕ Unit) ∈ U
    | inl a, inr _ => a ≤ 10 ∧ (inl a : ℝ ⊕ Unit) ∈ U ∧ (inr () : ℝ ⊕ Unit) ∈ U ∧
        (inl 5 : ℝ ⊕ Unit) ∈ U
    | inr _, inl _ => False
  lt U x y := match x, y with
    | inl a, inl b => a < b ∧ Icc a b ⊆ inl ⁻¹' (U : Set (ℝ ⊕ Unit))
    | _, _ => False
  le_mem_left := by
    intro U x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact h.2 (left_mem_Icc.2 h.1)
    · exact h.2.1
    · exact h.elim
    · exact h
  le_mem_right := by
    intro U x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact h.2 (right_mem_Icc.2 h.1)
    · exact h.2.2.1
    · exact h.elim
    · exact h
  lt_mem_left := by
    intro U x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact h.2 (left_mem_Icc.2 h.1.le)
    all_goals exact h.elim
  lt_mem_right := by
    intro U x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact h.2 (right_mem_Icc.2 h.1.le)
    all_goals exact h.elim
  le_refl := by
    intro U x hx
    rcases x with a | ⟨⟩
    · exact ⟨le_rfl, fun z hz => by rw [Icc_self] at hz; rw [mem_singleton_iff.1 hz]; exact hx⟩
    · exact hx
  le_trans := by
    intro U x y z h₁ h₂
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> rcases z with c | ⟨⟩
    · exact ⟨h₁.1.trans h₂.1, fun w hw => by
        rcases le_total w b with h | h
        · exact h₁.2 ⟨hw.1, h⟩
        · exact h₂.2 ⟨h, hw.2⟩⟩
    · exact ⟨h₁.1.trans h₂.1, h₁.2 (left_mem_Icc.2 h₁.1), h₂.2.2.1, h₂.2.2.2⟩
    · exact h₂.elim
    · exact h₁
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · exact h₁
  lt_trans := by
    intro U x y z h₁ h₂
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩ <;> rcases z with c | ⟨⟩
    · exact ⟨h₁.1.trans h₂.1, fun w hw => by
        rcases le_total w b with h | h
        · exact h₁.2 ⟨hw.1, h⟩
        · exact h₂.2 ⟨h, hw.2⟩⟩
    all_goals first | exact h₁.elim | exact h₂.elim
  le_mono := by
    intro U V hVU x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact ⟨h.1, fun z hz => hVU (h.2 hz)⟩
    · exact ⟨h.1, hVU h.2.1, hVU h.2.2.1, hVU h.2.2.2⟩
    · exact h.elim
    · exact hVU h
  lt_mono := by
    intro U V hVU x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact ⟨h.1, fun z hz => hVU (h.2 hz)⟩
    all_goals exact h.elim

/-- The gated line has an open chronology: it is a causality but for gluing. -/
theorem gateLine_openChronology : gateLine.OpenChronology where
  le_of_lt := by
    intro U x y h
    rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · exact ⟨h.1.le, h.2⟩
    all_goals exact h.elim
  isOpen_lt_right := by
    intro U x
    rw [isOpen_sum_iff]
    rcases x with a | ⟨⟩
    · refine ⟨isOpen_setOf_lt_and_Icc_subset_right
        ⟨inl ⁻¹' (U : Set (ℝ ⊕ Unit)), U.isOpen.preimage continuous_inl⟩ a, ?_⟩
      convert isOpen_empty
      ext ⟨⟩; simp [gateLine]
    · constructor
      · convert isOpen_empty; ext b; simp [gateLine]
      · convert isOpen_empty; ext ⟨⟩; simp [gateLine]
  isOpen_lt_left := by
    intro U x
    rw [isOpen_sum_iff]
    rcases x with a | ⟨⟩
    · refine ⟨isOpen_setOf_lt_and_Icc_subset_left
        ⟨inl ⁻¹' (U : Set (ℝ ⊕ Unit)), U.isOpen.preimage continuous_inl⟩ a, ?_⟩
      convert isOpen_empty
      ext ⟨⟩; simp [gateLine]
    · constructor
      · convert isOpen_empty; ext b; simp [gateLine]
      · convert isOpen_empty; ext ⟨⟩; simp [gateLine]

variable {U V W : Opens (ℝ ⊕ Unit)} {a b : ℝ} {u v : Unit}

@[simp] theorem gateLine_le_inl_inl :
    gateLine.le U (inl a) (inl b) ↔ a ≤ b ∧ Icc a b ⊆ inl ⁻¹' (U : Set (ℝ ⊕ Unit)) := Iff.rfl

@[simp] theorem gateLine_le_inl_inr :
    gateLine.le U (inl a) (inr u) ↔ a ≤ 10 ∧ (inl a : ℝ ⊕ Unit) ∈ U ∧ (inr () : ℝ ⊕ Unit) ∈ U ∧
      (inl 5 : ℝ ⊕ Unit) ∈ U := Iff.rfl

@[simp] theorem gateLine_le_inr_inl : ¬ gateLine.le U (inr u) (inl b) := id

@[simp] theorem gateLine_le_inr_inr :
    gateLine.le U (inr u) (inr v) ↔ (inr () : ℝ ⊕ Unit) ∈ U := Iff.rfl

/-- `≤_U` is antisymmetric on every open set of the gated line. -/
theorem gateLine_le_antisymm {x y : ℝ ⊕ Unit} (h₁ : gateLine.le U x y) (h₂ : gateLine.le U y x) :
    x = y := by
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
  · exact congrArg inl (le_antisymm h₁.1 h₂.1)
  · exact h₂.elim
  · exact h₁.elim
  · rfl

/-- The gated line is causal. -/
theorem gateLine_isCausal : gateLine.IsCausal := fun _ _ h₁ h₂ => gateLine_le_antisymm h₁ h₂

/-- A diamond of `U` between two points of the line is the segment between them. -/
theorem gateLine_diamond_inl_inl (h : gateLine.le U (inl a) (inl b)) :
    gateLine.diamond U (inl a) (inl b) = inl '' Icc a b := by
  ext z
  rw [Precausality.mem_diamond]
  rcases z with c | ⟨⟩
  · simp only [gateLine_le_inl_inl, mem_image, inl.injEq, exists_eq_right, mem_Icc]
    constructor
    · rintro ⟨⟨h1, -⟩, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun w hw => h.2 ⟨hw.1, hw.2.trans h2⟩⟩, h2, fun w hw => h.2 ⟨h1.trans hw.1, hw.2⟩⟩
  · simp

/-- **The gated line is globally hyperbolic on `⊤` and on every open set missing the gate.** -/
theorem gateLine_globallyHyperbolicOn (hU : U = ⊤ ∨ (inl 5 : ℝ ⊕ Unit) ∉ U) :
    gateLine.GloballyHyperbolicOn U := by
  refine ⟨fun x y h₁ h₂ => gateLine_le_antisymm h₁ h₂, fun p q => ?_⟩
  by_cases hpq : gateLine.le U p q
  swap
  · have : gateLine.diamond U p q = ∅ := eq_empty_of_forall_notMem fun z hz =>
      hpq (gateLine.le_trans (Precausality.mem_diamond.1 hz).1 (Precausality.mem_diamond.1 hz).2)
    rw [this]; exact isCompact_empty
  rcases p with a | ⟨⟩ <;> rcases q with b | ⟨⟩
  · rw [gateLine_diamond_inl_inl hpq]; exact isCompact_Icc.image continuous_inl
  · have hU' : U = ⊤ := hU.resolve_right fun h => h hpq.2.2.2
    subst hU'
    have : gateLine.diamond ⊤ (inl a) (inr ()) = inl '' Icc a 10 ∪ {inr ()} := by
      ext z
      rw [Precausality.mem_diamond]
      rcases z with c | ⟨⟩
      · simp [Opens.coe_top]
      · simp only [mem_union, mem_image, reduceCtorEq, and_false, exists_false,
          mem_singleton_iff, or_true, iff_true]
        exact ⟨by simpa using hpq, by simp⟩
    rw [this]; exact (isCompact_Icc.image continuous_inl).union isCompact_singleton
  · exact hpq.elim
  · have : gateLine.diamond U (inr ()) (inr ()) = {inr ()} := by
      ext z
      rw [Precausality.mem_diamond]
      rcases z with c | ⟨⟩
      · simp
      · simp only [gateLine_le_inr_inr, mem_singleton_iff, and_self, iff_true]; exact hpq
    rw [this]; exact isCompact_singleton

/-- Curves extend on the gated line: `inl a ↦ a`, `⋆ ↦ 11` is a continuous time function. -/
theorem gateLine_curvesExtend : gateLine.CurvesExtend := by
  rw [← Precausality.curvesExtendOn_top (P := gateLine)]
  refine Precausality.curvesExtendOn_of_timeFunction (T := Sum.elim id fun _ => (11 : ℝ))
    (continuous_id.sumElim continuous_const) (fun x y h hne => ?_) ⊤
  rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
  · exact lt_of_le_of_ne h.1 fun h' => hne (congrArg inl h')
  · simp only [elim_inl, id_eq, elim_inr]; linarith [h.1]
  · exact h.elim
  · exact (hne rfl).elim

/-- A causal curve of the gated line stays on the line or at `⋆`: `Sum.isLeft ∘ c` is continuous
on every segment of the (preconnected) interval, into the discrete `Bool`. -/
theorem gateLine_curve_cases {W : Opens (ℝ ⊕ Unit)} {I : Set ℝ} {c : ℝ → ℝ ⊕ Unit}
    (hc : gateLine.CausalCurveIn W I c) :
    (∀ t ∈ I, (c t).isLeft = true) ∨ ∀ t ∈ I, c t = inr () := by
  obtain ⟨t₀, ht₀⟩ := hc.nonempty
  have hsame : ∀ t ∈ I, (c t).isLeft = (c t₀).isLeft := by
    intro t ht
    have hsub : [[t₀, t]] ⊆ I := hc.ordConnected.uIcc_subset ht₀ ht
    have hcont : ContinuousOn c [[t₀, t]] := by
      rw [uIcc]
      exact hc.continuousOn_Icc (hsub (by simp [uIcc])) (hsub (by simp [uIcc]))
    have hpre : IsPreconnected ((isLeft ∘ c) '' [[t₀, t]]) :=
      isPreconnected_uIcc.image _ (continuous_isLeft.comp_continuousOn hcont)
    exact hpre.subsingleton ⟨t, right_mem_uIcc, rfl⟩ ⟨t₀, left_mem_uIcc, rfl⟩
  cases h₀ : (c t₀).isLeft
  · refine Or.inr fun t ht => ?_
    have h := hsame t ht
    rw [h₀] at h
    rcases hct : c t with a | ⟨⟩
    · rw [hct] at h; exact absurd h (by simp)
    · rfl
  · exact Or.inl fun t ht => (hsame t ht).trans h₀

/-! ### It does not glue -/

/-- **The gated line lies outside the CBG framework's Level A**: it is not absolutely minimal (on
`⊤`), i.e. it is a non-local precausality. Over the cover `{line, ⋆}`, a chain of localised relations
starting on the line stays on the line, so `0 ≤ ⋆` is not generated. On a second countable space absolute
minimality (the design's standing assumption on `Geometry.causality`) replaces causal arc-connectedness
in §3 step 3 (convexity): `IsCauchyInclusion.causallyConvexIn_of_glues` (`Causal.GluedPgcd`). -/
theorem gateLine_not_absolutelyMinimalOn :
    ¬ Precausality.AbsolutelyMinimalOn gateLine ⊤ := by
  intro h
  have hcov : ∀ x ∈ (⊤ : Opens (ℝ ⊕ Unit)),
      ∃ O ∈ ({gateLineOpens IsOpenMap.id, gateStar} : Set (Opens (ℝ ⊕ Unit))), x ∈ O := by
    rintro (a | ⟨⟩) -
    · exact ⟨_, Or.inl rfl, ⟨a, trivial, rfl⟩⟩
    · exact ⟨_, Or.inr rfl, ⟨(), rfl⟩⟩
  have hrel : gateLine.le ⊤ (inl 0 : ℝ ⊕ Unit) (inr ()) :=
    ⟨by norm_num, trivial, trivial, trivial⟩
  have hgen := ((h _ hcov ⊤ le_rfl (inl 0) (inr ())).1 hrel)
  -- a localised step from a point of the line lands on the line
  have hstep : ∀ a b : ℝ ⊕ Unit, (∃ O ∈ ({gateLineOpens IsOpenMap.id, gateStar} :
      Set (Opens (ℝ ⊕ Unit))), gateLine.le (⊤ ⊓ O) a b) → a.isLeft = true → b.isLeft = true := by
    rintro a b ⟨O, hO, hab⟩ ha
    have haO : a ∈ O := ((inf_le_right : ⊤ ⊓ O ≤ O) (gateLine.le_mem_left hab))
    have hbO : b ∈ O := ((inf_le_right : ⊤ ⊓ O ≤ O) (gateLine.le_mem_right hab))
    rcases hO with rfl | rfl
    · obtain ⟨w, -, rfl⟩ := hbO; rfl
    · obtain ⟨u, rfl⟩ := haO; exact absurd ha (by simp)
  have hend : ∀ b, Relation.TransGen (fun a b => ∃ O ∈ ({gateLineOpens IsOpenMap.id, gateStar} :
      Set (Opens (ℝ ⊕ Unit))), gateLine.le (⊤ ⊓ O) a b) (inl 0) b → b.isLeft = true := by
    intro b hb
    induction hb with
    | single h => exact hstep _ _ h rfl
    | tail _ h ih => exact hstep _ _ h ih
  exact absurd (hend _ hgen) (by simp)

/-- **The gated line does not glue** (DEC-167). -/
theorem gateLine_not_glues : ¬ gateLine.Glues :=
  Precausality.not_glues_of_not_absolutelyMinimalOn gateLine_not_absolutelyMinimalOn

theorem GluingModels.gateLine_not_minimal : ¬ gateLine.AbsolutelyMinimal := fun h =>
  gateLine_not_absolutelyMinimalOn (Precausality.absolutelyMinimal_iff.1 h)

theorem GluingModels.gateLine_not_hereditary : ¬ ∀ W, gateLine.AbsolutelyMinimalOn W :=
  gateLine_not_glues

/-- The gated line is not causally arc-connected: it is not absolutely minimal. -/
theorem gateLine_not_causallyArcConnected : ¬ gateLine.CausallyArcConnected := fun h =>
  GluingModels.gateLine_not_minimal h.absolutelyMinimal

/-! ### Cauchy surfaces -/

/-- **`inl ∘ g` is an abstract morphism from the timelike line to the gated line**, for `g`
strictly increasing, continuous and open. -/
theorem gateLine_isEMorphism_inl_comp {g : ℝ → ℝ} (hgm : StrictMono g) (hgc : Continuous g)
    (hgo : IsOpenMap g) : timelikeLine.toPrecausality.IsEMorphism gateLine (inl ∘ g) := by
  have himg : ∀ {x y : ℝ}, x ≤ y → g '' Icc x y = Icc (g x) (g y) := fun {x y} hxy =>
    Subset.antisymm (image_subset_iff.2 fun w hw => ⟨hgm.monotone hw.1, hgm.monotone hw.2⟩)
      (intermediate_value_Icc hxy hgc.continuousOn)
  refine
    { continuousOn := (continuous_inl.comp hgc).continuousOn
      isOpen_image := fun V _ => (isOpenMap_inl.comp hgo) _ V.isOpen
      map_le := fun V U _ hmaps x y hxy => ?_
      map_lt := fun V U _ hmaps x y hxy => ?_
      locally := fun x _ => ⟨⊤, le_rfl, trivial, (inl_injective.comp hgm.injective).injOn,
        fun V' _ U hU y _ z _ => ?_⟩ }
  · obtain ⟨hxy, hsub⟩ := timelikeLine_le.1 hxy
    refine ⟨hgm.monotone hxy, ?_⟩
    rw [← himg hxy]
    rintro _ ⟨w, hw, rfl⟩
    exact hmaps (hsub hw)
  · obtain ⟨hxy, hsub⟩ := timelikeLine_lt.1 hxy
    refine ⟨hgm hxy, ?_⟩
    rw [← himg hxy.le]
    rintro _ ⟨w, hw, rfl⟩
    exact hmaps (hsub hw)
  · have hpre : inl ⁻¹' (U : Set (ℝ ⊕ Unit)) = g '' V' := by
      rw [hU, image_comp, preimage_image_eq _ inl_injective]
    have hsub : y ≤ z → (Icc y z ⊆ (V' : Set ℝ) ↔ Icc (g y) (g z) ⊆ inl ⁻¹' (U : Set (ℝ ⊕ Unit))) :=
      fun h => by rw [hpre, ← himg h, image_subset_image_iff hgm.injective]
    constructor
    · show (y ≤ z ∧ Icc y z ⊆ (V' : Set ℝ)) ↔ (g y ≤ g z ∧ _)
      rw [hgm.le_iff_le]
      exact and_congr_right hsub
    · show (y < z ∧ Icc y z ⊆ (V' : Set ℝ)) ↔ (g y < g z ∧ _)
      rw [hgm.lt_iff_lt]
      exact and_congr_right fun h => hsub h.le

/-- **Cauchy surfaces of the line transported to the gated line**: `{inl (g s)}` is a Cauchy
surface of the part of the line over `g(ℝ)` when `{s}` is one of the timelike line. -/
theorem gateLine_isCauchySurfaceOn_lineOpens {g : ℝ → ℝ} (hgm : StrictMono g) (hgc : Continuous g)
    (hgo : IsOpenMap g) {s : ℝ} (hs : timelikeLine.IsCauchySurface {s}) :
    gateLine.IsCauchySurfaceOn (gateLineOpens hgo) {inl (g s)} := by
  have h := Precausality.IsEMorphismOn.isCauchySurfaceOn_image_iff (gateLine_isEMorphism_inl_comp hgm hgc hgo)
    (inl_injective.comp hgm.injective).injOn (V := ⊤) le_rfl (U := gateLineOpens hgo)
    (by simp [gateLineOpens]) (S := {s}) (subset_univ _)
  rw [image_singleton] at h
  exact h.1 ((timelikeLine.isCauchySurface_iff_toPrecausality {s}).1 hs)

/-- **A Cauchy surface of the gated line, component by component**: if the line part `L` of an
open `O` has the Cauchy surface `{p}`, then `{p, ⋆}` is a Cauchy surface of `O`. -/
theorem gateLine_isCauchySurfaceOn_of_line {O L : Opens (ℝ ⊕ Unit)}
    (hL : (L : Set (ℝ ⊕ Unit)) = (O : Set (ℝ ⊕ Unit)) ∩ range inl) {p : ℝ ⊕ Unit}
    (hLC : gateLine.IsCauchySurfaceOn L {p}) :
    gateLine.IsCauchySurfaceOn O {p, inr ()} := by
  have hLO : L ≤ O := fun x hx => by
    have h : x ∈ (L : Set (ℝ ⊕ Unit)) := hx
    rw [hL] at h; exact h.1
  intro I c hc
  rcases gateLine_curve_cases hc.1 with hl | hr
  · have hmem : ∀ t ∈ I, c t ∈ L := fun t ht => by
      show c t ∈ (L : Set (ℝ ⊕ Unit))
      rw [hL]
      refine ⟨hc.1.mem ht, ?_⟩
      have h := hl t ht
      rcases hct : c t with a | ⟨⟩
      · exact ⟨a, rfl⟩
      · rw [hct] at h; exact absurd h (by simp)
    obtain ⟨x, ⟨hx1, hx2⟩, huniq⟩ := hLC I c (Precausality.inextensible_of_le_of_mem hLO hc hmem)
    refine ⟨x, ⟨hx1, Or.inl hx2⟩, fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := hy
    rcases hy2 with hy2 | hy2
    · exact huniq y ⟨hy1, hy2⟩
    · obtain ⟨t, ht, rfl⟩ := hy1
      have h := hl t ht
      rw [mem_singleton_iff.1 hy2] at h
      exact absurd h (by simp)
  · obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
    refine ⟨inr (), ⟨⟨t₀, ht₀, hr t₀ ht₀⟩, Or.inr rfl⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, -⟩
    exact hr t ht

/-- **Witness (kb/0011, kb/0019): among non-local precausalities, causal arc-connectedness cannot be
dropped from §3 step 3 (convexity).** On the gated line — the timelike line plus an isolated
point `⋆`, with `a ≤ ⋆` for `a ≤ 10` in every open set containing `a`, `⋆` and the gate `5` — the
open set `A = ]-1, 1[ ∪ {⋆}` is Cauchy-included in the whole space with the common Cauchy surface
`{g 0, ⋆}`; the space is causal, Hausdorff, with curves extending (a continuous time function),
and globally hyperbolic; yet `A` is **not** causally convex: `g 0 ≤ 5 ≤ ⋆` with `5 ∉ A`. The
relation `5 ≤ ⋆` is realised by no causal curve, so the gated line is not causally
arc-connected; and `0 ≤ ⋆` is realised by no chain of localised relations, so it is **not
absolutely minimal** (last conjunct, `gateLine_not_absolutelyMinimalOn`). **Scope**: "a Cauchy
inclusion into a causal T2 spacetime with `CurvesExtend` is causally convex" (design §3 step 3)
is false without arc-connectedness **for non-absolutely-minimal (non-local) precausalities**; under
Level A (absolutely minimal on every open), the setting the design concerns, it holds without it when the
space is second countable (`IsCauchyInclusion.causallyConvexIn_of_glues`, `Causal.GluedPgcd`). -/
theorem gateLine_cauchyInclusion_not_causallyConvex :
    gateLine.OpenChronology ∧
      gateLine.IsCausal ∧ gateLine.CurvesExtend ∧ gateLine.IsCauchyInclusion gateA ⊤ ∧
      ¬ gateLine.CausallyConvexIn (gateA : Set (ℝ ⊕ Unit)) ⊤ ∧
      ¬ gateLine.CausallyArcConnected ∧
      ¬ gateLine.AbsolutelyMinimalOn ⊤ := by
  have hstarA : (inr () : ℝ ⊕ Unit) ∈ gateA := Or.inr ⟨(), rfl⟩
  have hpA : (inl (gateArc 0) : ℝ ⊕ Unit) ∈ gateA := Or.inl ⟨0, trivial, rfl⟩
  have hLA : (gateLineOpens gateArc_isOpenMap : Set (ℝ ⊕ Unit)) =
      (gateA : Set (ℝ ⊕ Unit)) ∩ range inl := by
    ext x
    constructor
    · rintro ⟨w, -, rfl⟩; exact ⟨Or.inl ⟨w, trivial, rfl⟩, ⟨_, rfl⟩⟩
    · rintro ⟨hx | ⟨u, hu⟩, ⟨a, ha⟩⟩
      · exact hx
      · exact absurd (ha.trans hu.symm) inl_ne_inr
  have hLtop : (gateLineOpens IsOpenMap.id : Set (ℝ ⊕ Unit)) =
      ((⊤ : Opens (ℝ ⊕ Unit)) : Set (ℝ ⊕ Unit)) ∩ range inl := by
    ext x
    simp only [gateLineOpens, Opens.coe_mk, Opens.coe_top, univ_inter, image_univ, comp_id]
  have hCA : gateLine.IsCauchySurfaceOn gateA {inl (gateArc 0), inr ()} :=
    gateLine_isCauchySurfaceOn_of_line hLA
      (gateLine_isCauchySurfaceOn_lineOpens gateArc_strictMono gateArc_continuous gateArc_isOpenMap
        timelikeLine_isCauchySurface_zero)
  have hCtop : gateLine.IsCauchySurfaceOn ⊤ {inl (gateArc 0), inr ()} :=
    gateLine_isCauchySurfaceOn_of_line hLtop
      (gateLine_isCauchySurfaceOn_lineOpens strictMono_id continuous_id IsOpenMap.id
        (timelikeLine_isCauchySurface_singleton (gateArc 0)))
  have hincl : gateLine.IsCauchyInclusion gateA ⊤ :=
    ⟨le_top, gateLine_globallyHyperbolicOn (Or.inr gate_notMem_gateA),
      gateLine_globallyHyperbolicOn (Or.inl rfl), _,
      insert_subset hpA (singleton_subset_iff.2 hstarA), hCA, hCtop⟩
  have hnc : ¬ gateLine.CausallyConvexIn (gateA : Set (ℝ ⊕ Unit)) ⊤ := fun h =>
    gate_notMem_gateA (h.2 _ hpA _ hstarA (Precausality.mem_diamond.2
      ⟨⟨by linarith [gateArc_lt_one 0], fun _ _ => trivial⟩,
        ⟨by norm_num, trivial, trivial, trivial⟩⟩))
  exact ⟨gateLine_openChronology, gateLine_isCausal, gateLine_curvesExtend, hincl, hnc,
    gateLine_not_causallyArcConnected, gateLine_not_absolutelyMinimalOn⟩

/-! ### Push-up: local, not global -/

/-- **Push-up on every open missing `⋆` or the gate**: the only failure of push-up is
`x ≪_U y ≤_U ⋆`, and `y ≤_U ⋆` needs `⋆` and `inl 5` in `U`. -/
theorem gateLine_pushUpOn
    (hW : (inr () : ℝ ⊕ Unit) ∉ W ∨ (inl 5 : ℝ ⊕ Unit) ∉ W) : gateLine.PushUpOn W := by
  intro U hUW x y z
  refine ⟨fun hxy hyz => ?_, fun hxy hyz => ?_⟩
  · rcases x with a | ⟨⟩ <;> rcases y with b | ⟨⟩
    · rcases z with c | ⟨⟩
      · exact ⟨hxy.1.trans_le hyz.1, Icc_subset_Icc_union_Icc.trans (union_subset hxy.2 hyz.2)⟩
      · exfalso
        rcases hW with h | h
        · exact h (hUW hyz.2.2.1)
        · exact h (hUW hyz.2.2.2)
    all_goals exact hxy.elim
  · rcases y with b | ⟨⟩ <;> rcases z with c | ⟨⟩
    · rcases x with a | ⟨⟩
      · exact ⟨hxy.1.trans_lt hyz.1, Icc_subset_Icc_union_Icc.trans (union_subset hxy.2 hyz.2)⟩
      · exact hxy.elim
    all_goals exact hyz.elim

/-- **The gated line has local push-up** (`locally_push_up`): the line and `{⋆}` are open
neighbourhoods with push-up. -/
theorem gateLine_locallyPushUp : gateLine.LocallyPushUp := by
  rintro (a | ⟨⟩)
  · refine ⟨gateLineLine, ⟨a, rfl⟩, gateLine_pushUpOn (Or.inl fun h => ?_)⟩
    obtain ⟨b, hb⟩ := h
    exact inl_ne_inr hb
  · refine ⟨gateStar, ⟨(), rfl⟩, gateLine_pushUpOn (Or.inr fun h => ?_)⟩
    obtain ⟨u, hu⟩ := h
    exact inr_ne_inl hu

/-- **The gated line has not push-up**: `0 ≪ 1 ≤ ⋆` in `M`, but nothing is `≪ ⋆`. -/
theorem gateLine_not_pushUp : ¬ gateLine.PushUp := by
  intro h
  have h₁ : gateLine.lt ⊤ (inl 0 : ℝ ⊕ Unit) (inl 1) := ⟨zero_lt_one, fun _ _ => trivial⟩
  have h₂ : gateLine.le ⊤ (inl 1 : ℝ ⊕ Unit) (inr ()) := ⟨by norm_num, trivial, trivial, trivial⟩
  exact (((Precausality.pushUp_iff.1 h) ⊤).1 h₁ h₂).elim

/-! ### Causal openness in the future -/

/-- **The line part of `J⁺_U(A)` is the timelike line's** `J⁺` of the traces: `⋆` is in nobody's
past on the line. -/
theorem gateLine_preimage_inl_Jplus (U : Opens (ℝ ⊕ Unit)) (A : Set (ℝ ⊕ Unit)) :
    inl ⁻¹' gateLine.Jplus U A = timelikeLine.Jplus (gateLineTrace U) (inl ⁻¹' A) := by
  ext b
  constructor
  · rintro ⟨x, hx, hxb⟩
    rcases x with a | ⟨⟩
    · exact ⟨a, hx, hxb⟩
    · exact hxb.elim
  · rintro ⟨a, ha, hab⟩
    exact ⟨inl a, ha, hab⟩

/-- `J⁺_U(V)` is open for every open `V ≤ U`: its line part is open as on the timelike line, and
`⋆` is isolated. -/
theorem gateLine_isOpen_Jplus (hVU : V ≤ U) : IsOpen (gateLine.Jplus U V) := by
  rw [isOpen_sum_iff]
  refine ⟨?_, isOpen_discrete _⟩
  rw [gateLine_preimage_inl_Jplus]
  exact timelikeLine_causallyOpen_of_chronalNeighbours.1 (gateLineTrace U) (gateLineTrace V)
    fun _ hx => hVU hx

/-- **The gated line is causally open in the future** (`causally_open_future`,
`def:causally_open_spacetime_open` as printed). -/
theorem gateLine_causallyOpenFuture : gateLine.CausallyOpenFuture :=
  fun _ _ hVU => gateLine_isOpen_Jplus hVU

/-! ### Causal openness in the past: local, not global -/

/-- **The line part of `J⁻_U(A)` is the timelike line's**, when `U` misses `⋆` or the gate. -/
theorem gateLine_preimage_inl_Jminus
    (hU : (inr () : ℝ ⊕ Unit) ∉ U ∨ (inl 5 : ℝ ⊕ Unit) ∉ U) (A : Set (ℝ ⊕ Unit)) :
    inl ⁻¹' gateLine.Jminus U A = timelikeLine.Jminus (gateLineTrace U) (inl ⁻¹' A) := by
  ext a
  constructor
  · rintro ⟨x, hx, hax⟩
    rcases x with b | ⟨⟩
    · exact ⟨b, hx, hax⟩
    · exfalso
      rcases hU with h | h
      · exact h hax.2.2.1
      · exact h hax.2.2.2
  · rintro ⟨b, hb, hab⟩
    exact ⟨inl b, hb, hab⟩

/-- `J⁻_U(V)` is open for every open `V ≤ U`, when `U` misses `⋆` or the gate. -/
theorem gateLine_isOpen_Jminus
    (hU : (inr () : ℝ ⊕ Unit) ∉ U ∨ (inl 5 : ℝ ⊕ Unit) ∉ U) (hVU : V ≤ U) :
    IsOpen (gateLine.Jminus U V) := by
  rw [isOpen_sum_iff]
  refine ⟨?_, isOpen_discrete _⟩
  rw [gateLine_preimage_inl_Jminus hU]
  exact timelikeLine_causallyOpen_of_chronalNeighbours.2 (gateLineTrace U) (gateLineTrace V)
    fun _ hx => hVU hx

/-- **The gated line is locally causally open, on both sides** (`locally_causally_open`, DEC-8):
the line is a neighbourhood of `inl a`, `{⋆}` one of `⋆`. -/
theorem gateLine_locallyCausallyOpen : gateLine.LocallyCausallyOpen := by
  rw [Precausality.locallyCausallyOpen_iff]
  rintro (a | ⟨⟩)
  · refine ⟨gateLineLine, ⟨a, rfl⟩, fun _ _ _ hVU => gateLine_isOpen_Jplus hVU,
      fun U _ hU hVU => gateLine_isOpen_Jminus (Or.inl fun h => ?_) hVU⟩
    obtain ⟨b, hb⟩ := hU h
    exact inl_ne_inr hb
  · refine ⟨gateStar, ⟨(), rfl⟩, fun _ _ _ hVU => gateLine_isOpen_Jplus hVU,
      fun U _ hU hVU => gateLine_isOpen_Jminus (Or.inr fun h => ?_) hVU⟩
    obtain ⟨u, hu⟩ := hU h
    exact inr_ne_inl hu

/-- **The causal past of `⋆`**: `J⁻_M(⋆) = (−∞, 10] ∪ {⋆}`. -/
theorem gateLine_Jminus_star :
    gateLine.Jminus ⊤ {inr ()} = inl '' Iic (10 : ℝ) ∪ {inr ()} := by
  ext x
  rw [Precausality.mem_Jminus_singleton]
  rcases x with a | ⟨⟩
  · simp
  · simp

/-- **`J⁻_M({⋆})` is not open**, `{⋆}` being open: its line part `(−∞, 10]` is not. -/
theorem gateLine_not_isOpen_Jminus_star :
    ¬ IsOpen (gateLine.Jminus ⊤ (gateStar : Set (ℝ ⊕ Unit))) := by
  intro h
  have hstar : (gateStar : Set (ℝ ⊕ Unit)) = {inr ()} := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      rfl
    · rintro rfl
      exact ⟨(), rfl⟩
  rw [hstar, gateLine_Jminus_star] at h
  have h' := h.preimage continuous_inl
  have hpre : inl ⁻¹' (inl '' Iic (10 : ℝ) ∪ {inr ()} : Set (ℝ ⊕ Unit)) = Iic 10 := by
    ext a
    simp
  rw [hpre] at h'
  rcases isClopen_iff.1 ⟨isClosed_Iic, h'⟩ with h0 | h1
  · have h10 : (10 : ℝ) ∈ Iic (10 : ℝ) := self_mem_Iic
    rw [h0] at h10
    exact h10
  · have h11 : (11 : ℝ) ∈ Iic (10 : ℝ) := h1 ▸ mem_univ _
    norm_num at h11

/-- **The gated line is not causally open in the past**: `C.dual` is not causally open in the
future. -/
theorem gateLine_not_causallyOpenPast : ¬ gateLine.dual.CausallyOpenFuture := fun h =>
  gateLine_not_isOpen_Jminus_star (h ⊤ gateStar le_top)

/-- **The gated line is not causally open** in DEC-8's reading (`causally_open`). -/
theorem gateLine_not_causallyOpen : ¬ gateLine.CausallyOpen := fun h =>
  gateLine_not_isOpen_Jminus_star (h.2 ⊤ gateStar le_top)

/-! ### Strong causality -/

/-- **The gated line is strongly causal, open form** (`strongly_causal_open`): a segment of the
line, or `{⋆}`, is causally convex in `M`; nothing lies between two points of the line but the
segment between them (`⋆` precedes nothing on the line), and nothing is above `⋆` but `⋆`. -/
theorem gateLine_stronglyCausalOpen : gateLine.StronglyCausalOpen := by
  rintro (a | ⟨⟩) N hN
  · have hN' : inl ⁻¹' N ∈ 𝓝 a := continuous_inl.continuousAt.preimage_mem_nhds hN
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN'
    refine ⟨⟨inl '' Ioo l u, isOpenMap_inl _ isOpen_Ioo⟩, ⟨a, ⟨hl, hu⟩, rfl⟩, ?_,
      fun _ _ => trivial, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact hsub hb
    · rintro _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ z hz
      obtain ⟨hpz, hzq⟩ := Precausality.mem_diamond.1 hz
      rcases z with d | ⟨⟩
      · exact ⟨d, ⟨hb.1.trans_le hpz.1, hzq.1.trans_lt hc.2⟩, rfl⟩
      · exact hzq.elim
  · refine ⟨gateStar, ⟨(), rfl⟩, ?_, fun _ _ => trivial, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact mem_of_mem_nhds hN
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ z hz
      obtain ⟨hpz, -⟩ := Precausality.mem_diamond.1 hz
      rcases z with d | ⟨⟩
      · exact hpz.elim
      · exact ⟨(), rfl⟩

/-- **The gated line is strongly causal** (`strongly_causal`, DEC-7). -/
theorem gateLine_stronglyCausal : gateLine.StronglyCausal :=
  gateLine_stronglyCausalOpen.stronglyCausal

/-! ### The separations -/

/-- **The printed causal openness is strictly weaker than DEC-8's two-sided one** (for
precausalities: the gated line does not glue)
(`causally_open_future ⇏ causally_open`; also `locally_causally_open`, `globally_hyperbolic`,
`is_causal`, `strongly_causal(_open)`, `curves_extend`, `locally_push_up ⇏ causally_open`). The
gated line is causally open in the future (`def:causally_open_spacetime_open` as printed), locally
causally open on both sides, globally hyperbolic, causal, strongly causal (both forms), with
curves extending and local push-up, and not causally open; it is not absolutely minimal, which
`prop:topological_spacetime_absolutely_minimal` (DEC-8 reading,
`AbsolutelyMinimal.causallyOpen_of_locallyCausallyOpen`) shows necessary. -/
theorem gateLine_separates_causallyOpen :
    gateLine.OpenChronology ∧
      gateLine.CausallyOpenFuture ∧ gateLine.LocallyCausallyOpen ∧ gateLine.GloballyHyperbolic ∧
      gateLine.IsCausal ∧ gateLine.StronglyCausalOpen ∧ gateLine.StronglyCausal ∧
      gateLine.CurvesExtend ∧ gateLine.LocallyPushUp ∧
      ¬ gateLine.AbsolutelyMinimal ∧ ¬ gateLine.CausallyOpen :=
  ⟨gateLine_openChronology, gateLine_causallyOpenFuture, gateLine_locallyCausallyOpen,
    Precausality.globallyHyperbolicOn_top.1 (gateLine_globallyHyperbolicOn (Or.inl rfl)),
    gateLine_isCausal, gateLine_stronglyCausalOpen, gateLine_stronglyCausal, gateLine_curvesExtend,
    gateLine_locallyPushUp,
    GluingModels.gateLine_not_minimal,
    gateLine_not_causallyOpen⟩

/-- **Local push-up does not give push-up without causal arc-connectedness**
(`locally_push_up ⇏ push_up`; also `globally_hyperbolic`, `is_causal`, `strongly_causal(_open)`,
`curves_extend`, `causally_open_future`, `locally_causally_open ⇏ push_up`): the cover of
`lem:pushup_local` exists on the gated line, which is globally hyperbolic, causal, strongly causal
(both forms), with curves extending, causally open in the future and locally causally open on both
sides, not causally arc-connected, and has not push-up. -/
theorem gateLine_separates_pushUp :
    gateLine.OpenChronology ∧
      gateLine.LocallyPushUp ∧ gateLine.GloballyHyperbolic ∧ gateLine.IsCausal ∧
      gateLine.StronglyCausalOpen ∧ gateLine.StronglyCausal ∧ gateLine.CurvesExtend ∧
      gateLine.CausallyOpenFuture ∧ gateLine.LocallyCausallyOpen ∧
      ¬ gateLine.CausallyArcConnected ∧ ¬ gateLine.PushUp :=
  ⟨gateLine_openChronology, gateLine_locallyPushUp,
    Precausality.globallyHyperbolicOn_top.1 (gateLine_globallyHyperbolicOn (Or.inl rfl)),
    gateLine_isCausal, gateLine_stronglyCausalOpen, gateLine_stronglyCausal, gateLine_curvesExtend,
    gateLine_causallyOpenFuture,
    gateLine_locallyCausallyOpen, gateLine_not_causallyArcConnected,
    gateLine_not_pushUp⟩

end Causal
