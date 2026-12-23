import Causal.NoGluing.ChainsAllRelated

/-!
# Points joined by a path of the open set: the causality whose curves are those of `allRelated`

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label is certified by this file. It serves `lem:past_BTZ` — `ETT.tex:1515`.

> The objects that do not glue are restated as statements about precausalities. Their findings are
> kept as history and none is retired. (DEC-309, `lean-causal/docs/GLUING-DESIGN.md:14`)

* **`NoGluing.LineDevelopment.pathRelated X`** — on a locally path-connected `X`, `x ≤_U y` and
  `x ≪_U y` iff a path of `U` joins `x` to `y`. It is a causality; it is causally arc-connected
  (`pathRelatedPre_causallyArcConnected`), so it glues (`pathRelatedPre_glues`).
* **It has the causal curves of `allRelated X`** (`pathRelated_causalCurveOn_iff_allRelated`), hence its
  inextensible curves (`allRelated_inextensible_iff_pathRelated`). The findings on `allRelated` that
  speak of curves therefore hold of a causality: `pathRelated_circle_line`, a circle in a non-causal
  spacetime.

## Hypothesis checklist

| hypothesis | here |
|---|---|
| `X` locally path-connected | ⚠ added: it gives the openness of `I^±_U(x)`; the gluing does not use it |

## SCOPE (disclosed)

* The object is new: the old library has no causality with these curves. When the field `glues` exists,
  `pathRelated` takes `pathRelatedPre_glues`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoGluing

namespace LineDevelopment

open Set Filter Topology TopologicalSpace Function Relation

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The precausality of `pathRelated`: two points of `U` are related when a path of `U` joins them. -/
def pathRelatedPre (X : Type u) [TopologicalSpace X] : Precausality X where
  le U x y := JoinedIn (U : Set X) x y
  lt U x y := JoinedIn (U : Set X) x y
  le_mem_left h := h.source_mem
  le_mem_right h := h.target_mem
  lt_mem_left h := h.source_mem
  lt_mem_right h := h.target_mem
  le_refl hx := JoinedIn.refl hx
  le_trans h₁ h₂ := h₁.trans h₂
  lt_trans h₁ h₂ := h₁.trans h₂
  le_mono h _ _ h' := h'.mono h
  lt_mono h _ _ h' := h'.mono h

/-- A continuous map of `[a, b]` into `W` joins its values by paths of the open sets it stays in. -/
theorem joinedIn_of_continuousOn {F : Set X} {c : ℝ → X} {s s' : ℝ} (h : s ≤ s')
    (hc : ContinuousOn c (Icc s s')) (hF : MapsTo c (Icc s s') F) : JoinedIn F (c s) (c s') := by
  have hA : MapsTo (fun t : ℝ => s + t * (s' - s)) (Icc 0 1) (Icc s s') := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine JoinedIn.ofLine (f := fun t => c (s + t * (s' - s)))
    (hc.comp (by fun_prop) hA) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hF (hA ht)

/-- **The chronal curves of `pathRelatedPre`** are the continuous maps. -/
theorem pathRelatedPre_chronalCurveOn_iff {W : Opens X} {c : ℝ → X} {a b : ℝ} :
    (pathRelatedPre X).ChronalCurveOn W c a b ↔
      ContinuousOn c (Icc a b) ∧ MapsTo c (Icc a b) W := by
  refine ⟨fun h => ⟨CurveOn.continuousOn (pathRelatedPre X).isRelFamily_lt h, h.mem⟩,
    fun h => ⟨fun t ht => h.2 ht, fun t ht N _ htN => ?_⟩⟩
  obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (h.1 t ht (N.isOpen.mem_nhds htN))
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 hO
  exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
    joinedIn_of_continuousOn h2.le (h.1.mono (Icc_subset_Icc hs.1 hs'.2)) fun r hr =>
      hsub ⟨hlu ⟨h1.trans_le hr.1, hr.2.trans_lt h3⟩, hs.1.trans hr.1, hr.2.trans hs'.2⟩⟩

theorem pathRelatedPre_causalCurveOn_iff {W : Opens X} {c : ℝ → X} {a b : ℝ} :
    (pathRelatedPre X).CausalCurveOn W c a b ↔
      ContinuousOn c (Icc a b) ∧ MapsTo c (Icc a b) W :=
  pathRelatedPre_chronalCurveOn_iff

theorem pathRelatedPre_causallyArcConnected (X : Type u) [TopologicalSpace X] :
    (pathRelatedPre X).CausallyArcConnected := by
  intro U _ p q
  have key : JoinedIn (U : Set X) p q ↔
      ∃ c : ℝ → X, (pathRelatedPre X).ChronalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q := by
    constructor
    · rintro ⟨γ, hγ⟩
      refine ⟨γ.extend, pathRelatedPre_chronalCurveOn_iff.2
        ⟨γ.continuous_extend.continuousOn, fun t ht => ?_⟩, γ.extend_zero, γ.extend_one⟩
      rw [γ.extend_apply ht]
      exact hγ _
    · rintro ⟨c, hc, rfl, rfl⟩
      obtain ⟨h1, h2⟩ := pathRelatedPre_chronalCurveOn_iff.1 hc
      exact joinedIn_of_continuousOn zero_le_one h1 h2
  exact ⟨key, key⟩

theorem pathRelatedPre_glues (X : Type u) [TopologicalSpace X] : (pathRelatedPre X).Glues :=
  fun _ => Precausality.CausallyArcConnectedOn.absolutelyMinimalOn fun U _ =>
    pathRelatedPre_causallyArcConnected X U le_top

/-- **Points joined by a path**: on a locally path-connected space, the causality with `x ≤_U y` and
`x ≪_U y` iff a path of `U` joins `x` to `y`. It glues (`pathRelatedPre_glues`). -/
def pathRelated (X : Type u) [TopologicalSpace X] [LocPathConnectedSpace X] : Causality X where
  toPrecausality := pathRelatedPre X
  le_of_lt h := h
  isOpen_lt_right U x := U.isOpen.pathComponentIn x
  isOpen_lt_left U x := by
    have h : {y | (pathRelatedPre X).lt U y x} = pathComponentIn (U : Set X) x := by
      ext y
      exact ⟨fun h => JoinedIn.symm h, fun h => JoinedIn.symm h⟩
    rw [h]
    exact U.isOpen.pathComponentIn x

/-! ### The same curves as `allRelated` -/

theorem pathRelated_causalCurveOn_iff_allRelated {W : Opens X} {c : ℝ → X} {a b : ℝ} :
    (pathRelatedPre X).CausalCurveOn W c a b ↔ (allRelated X).CausalCurveOn W c a b :=
  pathRelatedPre_causalCurveOn_iff.trans allRelated_causalCurveOn_iff.symm

theorem allRelated_causalCurveIn_iff_pathRelated {W : Opens X} {I : Set ℝ} {c : ℝ → X} :
    (allRelated X).CausalCurveIn W I c ↔ (pathRelatedPre X).CausalCurveIn W I c :=
  ⟨fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      pathRelated_causalCurveOn_iff_allRelated.2 (h.curve a ha b hb)⟩,
    fun h => ⟨h.nonempty, h.ordConnected, fun a ha b hb =>
      pathRelated_causalCurveOn_iff_allRelated.1 (h.curve a ha b hb)⟩⟩

/-- **`allRelated` and `pathRelated` have the same inextensible curves.** -/
theorem allRelated_inextensible_iff_pathRelated {W : Opens X} {I : Set ℝ} {c : ℝ → X} :
    (allRelated X).Inextensible W I c ↔ (pathRelatedPre X).Inextensible W I c :=
  and_congr allRelated_causalCurveIn_iff_pathRelated (not_congr
    ⟨fun ⟨I', c', h⟩ => ⟨I', c', allRelated_causalCurveIn_iff_pathRelated.1 h.curve, h.reparam,
        h.grows⟩,
      fun ⟨I', c', h⟩ => ⟨I', c', allRelated_causalCurveIn_iff_pathRelated.2 h.curve, h.reparam,
        h.grows⟩⟩)

/-! ### The circle, on a causality -/

instance circle_locPathConnectedSpace (P : ℝ) : LocPathConnectedSpace (AddCircle P) :=
  inferInstanceAs (LocPathConnectedSpace (Quotient _))

/-- **A circle in a non-causal spacetime**: `circle_line` on a causality, which glues. The periodic
`γ = (↑)` satisfies the conclusion of `exists_line` (and of `BTZAxioms.line` with `S₀` the circle), the
closed embedding vacuously, the causality not being causal; and it is not a closed embedding. -/
theorem pathRelated_circle_line (P : ℝ) [Fact (0 < P)] :
    (pathRelated (AddCircle P)).Glues ∧
      ¬ (pathRelated (AddCircle P)).IsCausal ∧
      (fun t : ℝ => (t : AddCircle P)) 0 = 0 ∧
      ((pathRelated (AddCircle P)).IsCausal → IsClosedEmbedding (fun t : ℝ => (t : AddCircle P))) ∧
      (pathRelated (AddCircle P)).Inextensible ⊤ univ (fun t : ℝ => (t : AddCircle P)) ∧
      (∀ a b, (pathRelated (AddCircle P)).ChronalCurveOn ⊤ (fun t : ℝ => (t : AddCircle P)) a b) ∧
      range (fun t : ℝ => (t : AddCircle P)) = connectedComponentIn univ 0 ∧
      ¬ IsClosedEmbedding (fun t : ℝ => (t : AddCircle P)) := by
  obtain ⟨-, -, h0, -, hinex, hchron, hrange, hemb⟩ := circle_line P
  have hcont : Continuous (fun t : ℝ => (t : AddCircle P)) := AddCircle.continuous_mk' P
  have hjoin : ∀ s s' : ℝ, s ≤ s' →
      (pathRelated (AddCircle P)).le ⊤ (s : AddCircle P) (s' : AddCircle P) := fun s s' h =>
    joinedIn_of_continuousOn (c := fun t : ℝ => (t : AddCircle P)) h hcont.continuousOn
      fun _ _ => trivial
  have hnc : ¬ (pathRelated (AddCircle P)).IsCausal := fun h => by
    have hP : 0 < P := Fact.out
    have h1 := hjoin 0 (P / 2) (by linarith)
    exact Causal.LineDevelopment.circle_half_ne_zero P (h (JoinedIn.symm h1) h1)
  exact ⟨pathRelatedPre_glues _, hnc, h0, fun h => absurd h hnc,
    ((pathRelated (AddCircle P)).inextensible_iff_toPrecausality _ _ _).2
      (allRelated_inextensible_iff_pathRelated.1 hinex),
    fun a b => pathRelatedPre_chronalCurveOn_iff.2 (allRelated_chronalCurveOn_iff.1 (hchron a b)),
    hrange, hemb⟩

end LineDevelopment

end NoGluing

end Causal
