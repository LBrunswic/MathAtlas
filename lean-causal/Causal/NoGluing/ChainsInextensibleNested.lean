import Causal.InextensibleNestedBasics
import Causal.NoGluing.ChainsPathRelated

/-!
# The nesting of inextensible curves, into `allRelated` and on the coarse space

Programme target `T-abs-gluing-retype-chains` (DEC-167, DEC-309; `lean-causal/docs/GLUING-DESIGN.md`,
§§ 2–4). No label is certified by this file. It restates the theorems of
`Causal.InextensibleNestedBasics` on `allRelated`.

> The objects that do not glue are restated as statements about precausalities. Their findings are
> kept as history and none is retired. (DEC-309, `lean-causal/docs/GLUING-DESIGN.md:14`)

* **The coarse space keeps its causality.** `CoarsePoint` is preirreducible, so `allRelated` glues
  there and is the causality `LineDevelopment.allRelatedCausality CoarsePoint`. Hence
  **`NoGluing.not_inextensibleNestedOn_mono` is the old statement, about causalities**, and so are the
  theorems `NoGluing.CoarsePoint.…` behind it: `separates_inextensibleNestedOn_mono` says that both of
  its causalities glue.
* **On `ℝ` it is a precausality**: `timelikeLine_inextensibleNestedOn_allRelated` and
  `timelikeLine_inextensibleNested_basics`. The first follows from the same statement into the
  causality `LineDevelopment.pathRelated ℝ`, which has the same curves
  (`timelikeLine_inextensibleNestedOn_pathRelated`).
* **Copied predicate**: `Precausality.InextensibleNestedOn`, with its bridge, its `refl`, `trans` and
  `dual`, and what the last needs (`CausalCurveIn.reverse`, `Extensible.of_dual_reverse`,
  `Inextensible.dual_reverse`, `Inextensible.of_dual_reverse`).

## Hypothesis checklist

| hypothesis | here |
|---|---|
| the refutation of monotonicity: two causalities on one space | ✓ carried; both glue |
| the space | as in `Causal.InextensibleNestedBasics`: not T0, hence not one of ETT's spacetimes |

## SCOPE (disclosed)

* The space `CoarsePoint`, its open sets, the causality `CoarsePoint.diag`, the step and `NearOpenOn` are
  those of `Causal.InextensibleNestedBasics`, which keeps them.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ### The nesting of inextensible curves, for precausalities -/

namespace Precausality

/-- **Nesting for the inextensible curves of `W`** — a localisation hypothesis: every inextensible
causal curve of `W` for the narrower `P` is an inextensible causal curve of `W` for `P'`. -/
def InextensibleNestedOn (P P' : Precausality M) (W : Opens M) : Prop :=
  ∀ ⦃I : Set ℝ⦄ ⦃c : ℝ → M⦄, P.Inextensible W I c → P'.Inextensible W I c

variable {P P' P'' : Precausality M} {W : Opens M} {I : Set ℝ} {c : ℝ → M}

/-- **Reflexivity** of the nesting of inextensible curves. -/
theorem InextensibleNestedOn.refl (P : Precausality M) (W : Opens M) : P.InextensibleNestedOn P W :=
  fun _ _ h => h

/-- **Transitivity** of the nesting of inextensible curves. -/
theorem InextensibleNestedOn.trans (h : P.InextensibleNestedOn P' W)
    (h' : P'.InextensibleNestedOn P'' W) : P.InextensibleNestedOn P'' W :=
  fun _ _ hc => h' (h hc)

/-- Time reversal: a future causal curve of `P`, run backwards, is a future causal curve of
`P.dual`. -/
theorem CausalCurveIn.reverse (hc : P.CausalCurveIn W I c) :
    P.dual.CausalCurveIn W (-I) (fun t => c (-t)) where
  nonempty := by
    obtain ⟨t, ht⟩ := hc.nonempty
    exact ⟨-t, by simpa using ht⟩
  ordConnected := ⟨fun x hx y hy z hz =>
    hc.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  curve a ha b hb := CurveOn.neg (hc.curve (-b) hb (-a) ha)

/-- Extensibility for the reversed precausality, of the reversed curve, is extensibility. -/
theorem Extensible.of_dual_reverse (h : P.dual.Extensible W (-I) (fun t => c (-t))) :
    P.Extensible W I c := by
  obtain ⟨I', c', hcurve, ⟨φ, hφ, hφmaps, hφoc, hφeq⟩, ⟨t', ht', hgrow⟩⟩ := h
  have hneg : ∀ {t : ℝ}, t ∈ I → -t ∈ -I := fun ht => by simpa using ht
  refine ⟨-I', fun t => c' (-t), hcurve.reverse, ⟨fun t => -φ (-t), ?_, ?_, ?_, ?_⟩,
    ⟨-t', by simpa using ht', ?_⟩⟩
  · intro s hs s' hs' h
    exact neg_lt_neg (hφ (hneg hs') (hneg hs) (neg_lt_neg h))
  · intro s hs
    show -(-φ (-s)) ∈ I'
    rw [neg_neg]
    exact hφmaps (hneg hs)
  · refine ⟨fun x hx y hy z hz => ?_⟩
    obtain ⟨s₁, hs₁, rfl⟩ := hx
    obtain ⟨s₂, hs₂, rfl⟩ := hy
    have hz' : -z ∈ Icc (φ (-s₂)) (φ (-s₁)) :=
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    obtain ⟨w, hw, hwz⟩ := hφoc.out (mem_image_of_mem φ (hneg hs₂))
      (mem_image_of_mem φ (hneg hs₁)) hz'
    refine ⟨-w, hw, ?_⟩
    show -φ (-(-w)) = z
    rw [neg_neg, hwz, neg_neg]
  · intro t ht
    show c' (-(-φ (-t))) = c t
    rw [neg_neg, hφeq (-t) (hneg ht), neg_neg]
  · intro t ht
    have := hgrow (-t) (hneg ht)
    simpa using this

/-- An inextensible curve, run backwards, is inextensible for the reversed precausality. -/
theorem Inextensible.dual_reverse (h : P.Inextensible W I c) :
    P.dual.Inextensible W (-I) (fun t => c (-t)) :=
  ⟨h.1.reverse, fun he => h.2 he.of_dual_reverse⟩

/-- An inextensible curve of the reversed precausality, run backwards, is inextensible. -/
theorem Inextensible.of_dual_reverse (h : P.dual.Inextensible W (-I) (fun t => c (-t))) :
    P.Inextensible W I c := by
  have h' := h.dual_reverse
  simp only [neg_neg] at h'
  exact h'

/-- **Time reversal**: the nesting passes to the reversed precausalities. -/
theorem InextensibleNestedOn.dual (h : P.InextensibleNestedOn P' W) :
    P.dual.InextensibleNestedOn P'.dual W := fun _ _ hc =>
  Inextensible.of_dual_reverse (P := P'.dual) (h hc.dual_reverse)

end Precausality

theorem Causality.inextensibleNestedOn_iff_toPrecausality (C C' : Causality M) (W : Opens M) :
    C.InextensibleNestedOn C' W ↔ C.toPrecausality.InextensibleNestedOn C'.toPrecausality W :=
  forall₂_congr fun I c =>
    imp_congr (C.inextensible_iff_toPrecausality W I c) (C'.inextensible_iff_toPrecausality W I c)

namespace NoGluing

/-! ### The timelike line, nested in the relation of any two points -/

/-- The timelike line is inextensibly nested, at `M`, in the causality of `ℝ` joining the points of an
open set by paths: a nesting of two different causalities, which glue. -/
theorem timelikeLine_inextensibleNestedOn_pathRelated :
    timelikeLine.InextensibleNestedOn (LineDevelopment.pathRelated ℝ) ⊤ :=
  Causal.Causality.GloballyHyperbolic.inextensibleNestedOn_top timelikeLine_tarentin
    timelikeLine_globallyHyperbolic timelikeLine_causallyArcConnected timelikeLine_Jminus_ne
    timelikeLine_Jplus_ne fun _ _ _ hc =>
      LineDevelopment.pathRelated_causalCurveOn_iff_allRelated.2
        (Causality.curveNestedOn_allRelated timelikeLine ⊤ hc)

/-- The timelike line is inextensibly nested in `allRelated` at `M`: `allRelated` has the inextensible
curves of `pathRelated`. -/
theorem timelikeLine_inextensibleNestedOn_allRelated :
    timelikeLine.toPrecausality.InextensibleNestedOn (LineDevelopment.allRelated ℝ) ⊤ :=
  fun _ _ hc => LineDevelopment.allRelated_inextensible_iff_pathRelated.2
    ((timelikeLine.inextensibleNestedOn_iff_toPrecausality (LineDevelopment.pathRelated ℝ) ⊤).1
      timelikeLine_inextensibleNestedOn_pathRelated hc)

/-- **Witnesses** (kb/0011): the hypotheses of `trans` and `dual` are satisfiable, on the timelike
line nested in itself and in `allRelated`. -/
theorem timelikeLine_inextensibleNested_basics :
    timelikeLine.InextensibleNestedOn timelikeLine ⊤ ∧
      timelikeLine.toPrecausality.InextensibleNestedOn (LineDevelopment.allRelated ℝ) ⊤ ∧
      timelikeLine.toPrecausality.dual.InextensibleNestedOn (LineDevelopment.allRelated ℝ).dual ⊤ :=
  ⟨Causal.Causality.InextensibleNestedOn.refl _ _, timelikeLine_inextensibleNestedOn_allRelated,
    timelikeLine_inextensibleNestedOn_allRelated.dual⟩

/-! ### The coarse space: `allRelated` is a causality there -/

/-- Every non-empty open set of the coarse space contains the near points. -/
theorem CoarsePoint.nearSet_subset_of_nonempty {U : Set CoarsePoint} (hU : IsOpen U)
    (hne : U.Nonempty) : CoarsePoint.nearSet ⊆ U := by
  obtain ⟨z, hz⟩ := hne
  cases z with
  | near b => exact Causal.CoarsePoint.nearSet_subset ⟨U, hU⟩ hz
  | far S =>
    have h := Causal.CoarsePoint.eq_univ_of_far_mem ⟨U, hU⟩ hz
    exact fun w _ => h.symm.subset trivial

instance CoarsePoint.preirreducibleSpace : PreirreducibleSpace CoarsePoint :=
  ⟨fun _ _ hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ⟨.near true, trivial,
    CoarsePoint.nearSet_subset_of_nonempty hu ⟨a, ha⟩ ⟨true, rfl⟩,
    CoarsePoint.nearSet_subset_of_nonempty hv ⟨b, hb⟩ ⟨true, rfl⟩⟩⟩

namespace CoarsePoint

open Causal.CoarsePoint

variable {I J : Set ℝ} {c d : ℝ → CoarsePoint}

/-! #### The near side: a step from one near point to the other -/

theorem causalCurveIn_step :
    (LineDevelopment.allRelatedCausality CoarsePoint).CausalCurveIn nearOpens univ step := by
  refine ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => ⟨fun t _ => step_mem t, ?_⟩⟩
  intro t _ N _ htN
  obtain ⟨b', hb'⟩ := step_mem t
  have hsub := nearSet_subset N (b := b') (hb' ▸ htN)
  exact ⟨t - 1, t + 1, by linarith, by linarith, fun s _ s' _ _ _ _ =>
    ⟨hsub (step_mem s), hsub (step_mem s')⟩⟩

/-- **The step is inextensible in the near points** for `allRelated`: its image is all of them. -/
theorem inextensible_step :
    (LineDevelopment.allRelatedCausality CoarsePoint).Inextensible nearOpens univ step := by
  refine ⟨causalCurveIn_step, ?_⟩
  rintro ⟨I', c', hs⟩
  obtain ⟨t', ht', hne⟩ := hs.grows
  obtain ⟨b, hb⟩ : c' t' ∈ nearSet := hs.curve.mem ht'
  cases b
  · exact hne (-1) trivial (by rw [← hb]; simp [step])
  · exact hne 1 trivial (by rw [← hb]; simp [step])

/-- On the near points, `allRelated` is not inextensibly nested in `diag`. -/
theorem not_allRelated_inextensibleNestedOn_nearOpens :
    ¬ (LineDevelopment.allRelatedCausality CoarsePoint).InextensibleNestedOn diag nearOpens := fun h =>
  not_diag_causalCurveIn_step (h inextensible_step).1

/-! #### The whole space: no causal curve of `allRelated` is inextensible -/

theorem causalCurveIn_of_nearOpenOn (hJ : J.Nonempty) (hJc : J.OrdConnected)
    (h : NearOpenOn c J) : (LineDevelopment.allRelatedCausality CoarsePoint).CausalCurveIn ⊤ J c := by
  refine ⟨hJ, hJc, fun a ha b hb => ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩⟩
  have htJ : t ∈ J := hJc.out ha hb ht
  by_cases hfar : ∃ S, far S ∈ N
  · obtain ⟨S, hS⟩ := hfar
    have hN := eq_univ_of_far_mem N hS
    refine ⟨t - 1, t + 1, by linarith, by linarith, fun s _ s' _ _ _ _ => ?_⟩
    show c s ∈ (N : Set CoarsePoint) ∧ c s' ∈ (N : Set CoarsePoint)
    rw [hN]
    exact ⟨trivial, trivial⟩
  · have hnear : c t ∈ nearSet := by
      cases hct : c t with
      | near b => exact ⟨b, rfl⟩
      | far S => exact absurd ⟨S, hct ▸ htN⟩ hfar
    obtain ⟨b', hb'⟩ := hnear
    have hsub := nearSet_subset N (b := b') (hb' ▸ htN)
    obtain ⟨l, hl, u, hu, hw⟩ := h t htJ ⟨b', hb'⟩
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 =>
      ⟨hsub (hw s (hJc.out ha hb hs) h1 (h2.trans h3)),
        hsub (hw s' (hJc.out ha hb hs') (h1.trans h2) h3)⟩⟩

theorem nearOpenOn_of_causalCurveIn
    (hc : (LineDevelopment.allRelatedCausality CoarsePoint).CausalCurveIn ⊤ J c) : NearOpenOn c J := by
  intro t ht htn
  have hL : ∃ l < t, ∀ s ∈ J, l < s → s ≤ t → c s ∈ nearSet := by
    by_cases h : ∃ a ∈ J, a < t
    · obtain ⟨a, ha, hat⟩ := h
      obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve a ha t ht).rel t ⟨hat.le, le_rfl⟩ nearOpens
        le_top htn
      refine ⟨max l a, max_lt hl hat, fun s _ hls hst => ?_⟩
      rcases hst.lt_or_eq with hst | rfl
      · exact (hrel s ⟨(le_max_right _ _).trans hls.le, hst.le⟩ t ⟨hat.le, le_rfl⟩
          ((le_max_left _ _).trans_lt hls) hst hu).1
      · exact htn
    · simp only [not_exists, not_and, not_lt] at h
      exact ⟨t - 1, by linarith, fun s hs _ hst => (le_antisymm hst (h s hs)) ▸ htn⟩
  have hR : ∃ u, t < u ∧ ∀ s ∈ J, t ≤ s → s < u → c s ∈ nearSet := by
    by_cases h : ∃ b ∈ J, t < b
    · obtain ⟨b, hb, htb⟩ := h
      obtain ⟨l, u, hl, hu, hrel⟩ := (hc.curve t ht b hb).rel t ⟨le_rfl, htb.le⟩ nearOpens
        le_top htn
      refine ⟨min u b, lt_min hu htb, fun s _ hts hsu => ?_⟩
      rcases hts.lt_or_eq with hts | rfl
      · exact (hrel t ⟨le_rfl, htb.le⟩ s ⟨hts.le, (hsu.trans_le (min_le_right _ _)).le⟩
          hl hts (hsu.trans_le (min_le_left _ _))).2
      · exact htn
    · simp only [not_exists, not_and, not_lt] at h
      exact ⟨t + 1, by linarith, fun s hs hts _ => (le_antisymm (h s hs) hts) ▸ htn⟩
  obtain ⟨l, hl, hwl⟩ := hL
  obtain ⟨u, hu, hwu⟩ := hR
  refine ⟨l, hl, u, hu, fun s hs hls hsu => ?_⟩
  rcases le_total s t with hst | hts
  · exact hwl s hs hls hst
  · exact hwu s hs hts hsu

/-- **A causal curve of `allRelated` over a parameter set below `2` extends** by a new far point
`x` at the parameter `2`, after a pause at its last point if it has one. -/
theorem extensible_of_lt_two (hJ : J.Nonempty) (hJc : J.OrdConnected) (hJ2 : ∀ t ∈ J, t < 2)
    (hd : NearOpenOn d J) {x : CoarsePoint} (hx : x ∉ nearSet) (hxd : ∀ t ∈ J, x ≠ d t) :
    (LineDevelopment.allRelatedCausality CoarsePoint).Extensible ⊤ J d := by
  classical
  set I' : Set ℝ := {s | (∃ t ∈ J, t ≤ s) ∧ s ≤ 2} with hI'
  set c' : ℝ → CoarsePoint := fun s =>
    if s ∈ J then d s else if s < 2 ∧ sSup J ∈ J then d (sSup J) else x with hc'
  have hbdd : BddAbove J := ⟨2, fun j hj => (hJ2 j hj).le⟩
  obtain ⟨t₀, ht₀⟩ := hJ
  have hJI' : ∀ t ∈ J, t ∈ I' := fun t ht => ⟨⟨t, ht, le_rfl⟩, (hJ2 t ht).le⟩
  have h2 : (2 : ℝ) ∈ I' := ⟨⟨t₀, ht₀, (hJ2 t₀ ht₀).le⟩, le_rfl⟩
  have h2J : (2 : ℝ) ∉ J := fun h => lt_irrefl _ (hJ2 2 h)
  have hI'c : I'.OrdConnected := ⟨fun s₁ hs₁ s₂ hs₂ s hs => by
    obtain ⟨⟨t, ht, hts₁⟩, -⟩ := hs₁
    exact ⟨⟨t, ht, hts₁.trans hs.1⟩, hs.2.trans hs₂.2⟩⟩
  -- outside `J`, a parameter of `I'` lies after all of `J`
  have hafter : ∀ s ∈ I', s ∉ J → ∀ j ∈ J, j < s := by
    intro s hs hsJ j hj
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨⟨t, ht, hts⟩, -⟩ := hs
    exact hsJ (hJc.out ht hj ⟨hts, hle⟩)
  have hnear : NearOpenOn c' I' := by
    intro t ht htn
    by_cases htJ : t ∈ J
    · have hct : c' t = d t := if_pos htJ
      obtain ⟨l, hl, u, hu, hw⟩ := hd t htJ (hct ▸ htn)
      by_cases hmax : ∃ t₂ ∈ J, t < t₂
      · obtain ⟨t₂, ht₂, htt₂⟩ := hmax
        refine ⟨l, hl, min u t₂, lt_min hu htt₂, fun s hs hls hsu => ?_⟩
        have hsJ : s ∈ J := by
          obtain ⟨⟨t', ht', hts'⟩, -⟩ := hs
          exact hJc.out ht' ht₂ ⟨hts', (hsu.trans_le (min_le_right _ _)).le⟩
        rw [show c' s = d s from if_pos hsJ]
        exact hw s hsJ hls (hsu.trans_le (min_le_left _ _))
      · simp only [not_exists, not_and, not_lt] at hmax
        have hsup : sSup J = t := IsGreatest.csSup_eq ⟨htJ, fun j hj => hmax j hj⟩
        refine ⟨l, hl, min u 2, lt_min hu (hJ2 t htJ), fun s hs hls hsu => ?_⟩
        by_cases hsJ : s ∈ J
        · rw [show c' s = d s from if_pos hsJ]
          exact hw s hsJ hls (hsu.trans_le (min_le_left _ _))
        · have hcs : c' s = d (sSup J) := by
            simp only [hc', if_neg hsJ]
            rw [if_pos ⟨hsu.trans_le (min_le_right _ _), hsup ▸ htJ⟩]
          rw [hcs, hsup, ← hct]
          exact htn
    · have hcond : t < 2 ∧ sSup J ∈ J := by
        by_contra hcon
        have hcx : c' t = x := by simp only [hc', if_neg htJ, if_neg hcon]
        exact hx (hcx ▸ htn)
      have hct : c' t = d (sSup J) := by simp only [hc', if_neg htJ, if_pos hcond]
      refine ⟨sSup J, hafter t ht htJ _ hcond.2, 2, hcond.1, fun s hs hls hsu => ?_⟩
      have hsJ : s ∉ J := fun hsJ => (le_csSup hbdd hsJ).not_gt hls
      have hcs : c' s = d (sSup J) := by
        simp only [hc', if_neg hsJ]
        rw [if_pos (show s < 2 ∧ sSup J ∈ J from ⟨hsu, hcond.2⟩)]
      rw [hcs, ← hct]
      exact htn
  refine ⟨I', c', causalCurveIn_of_nearOpenOn ⟨t₀, hJI' t₀ ht₀⟩ hI'c hnear,
    ⟨id, strictMono_id.strictMonoOn _, fun t ht => hJI' t ht, by rw [image_id]; exact hJc,
      fun t ht => if_pos ht⟩, ⟨2, h2, fun t ht => ?_⟩⟩
  have hc2 : c' 2 = x := by simp only [hc', if_neg h2J, lt_irrefl, false_and, if_false]
  rw [hc2]
  exact hxd t ht

/-- **No causal curve of `allRelated` on the whole space is inextensible**: its image misses a far
point (Cantor), which it reaches after squeezing its parameters below `π / 2` by `arctan`. -/
theorem allRelated_extensible (hc : (LineDevelopment.allRelatedCausality CoarsePoint).CausalCurveIn ⊤ I c) :
    (LineDevelopment.allRelatedCausality CoarsePoint).Extensible ⊤ I c := by
  obtain ⟨S, hS⟩ : ∃ S, ∀ t, toSet (c t) ≠ S := by
    have := cantor_surjective (fun t => toSet (c t))
    simpa [Surjective] using this
  have hcn := nearOpenOn_of_causalCurveIn hc
  have hdn : NearOpenOn (fun s => c (Real.tan s)) (Real.arctan '' I) := by
    rintro _ ⟨t₀, ht₀, rfl⟩ htn
    have htn' : c t₀ ∈ nearSet := by simpa [Real.tan_arctan] using htn
    obtain ⟨l, hl, u, hu, hw⟩ := hcn t₀ ht₀ htn'
    refine ⟨Real.arctan l, Real.arctan_strictMono hl, Real.arctan u, Real.arctan_strictMono hu, ?_⟩
    rintro _ ⟨s₀, hs₀, rfl⟩ h1 h2
    show c (Real.tan (Real.arctan s₀)) ∈ nearSet
    rw [Real.tan_arctan]
    exact hw s₀ hs₀ (Real.arctan_strictMono.lt_iff_lt.1 h1) (Real.arctan_strictMono.lt_iff_lt.1 h2)
  have hlt : ∀ t ∈ Real.arctan '' I, t < 2 := by
    rintro _ ⟨t₀, -, rfl⟩
    have := Real.arctan_lt_pi_div_two t₀
    linarith [Real.pi_le_four]
  have hext := extensible_of_lt_two (hc.nonempty.image _)
    ((hc.ordConnected.isPreconnected.image _ Real.continuous_arctan.continuousOn).ordConnected)
    hlt hdn (x := far S) (by rintro ⟨b, hb⟩; cases hb)
    (fun t _ h => hS (Real.tan t) (by rw [← h]; rfl))
  exact hext.of_comp (Real.arctan_strictMono.strictMonoOn _) (mapsTo_image _ _) (surjOn_image _ _)
    fun t _ => by simp [Real.tan_arctan]

/-- On the whole space, `allRelated` is inextensibly nested in `diag`, vacuously. -/
theorem allRelated_inextensibleNestedOn_top :
    (LineDevelopment.allRelatedCausality CoarsePoint).InextensibleNestedOn diag ⊤ := fun _ _ hc =>
  absurd (allRelated_extensible hc.1) hc.2

/-- **The witness, bundled**: the near points are an open set of the coarse space; `allRelated` is
inextensibly nested in `diag` on the whole space and not on the near points; both causalities
are absolutely minimal on every open set (so the witness stands in either form of DEC-167's
gluing), and `diag` is causal. -/
theorem separates_inextensibleNestedOn_mono :
    nearOpens ≤ ⊤ ∧
      (LineDevelopment.allRelatedCausality CoarsePoint).InextensibleNestedOn diag ⊤ ∧
      ¬ (LineDevelopment.allRelatedCausality CoarsePoint).InextensibleNestedOn diag nearOpens ∧
      (∀ W, (LineDevelopment.allRelatedCausality CoarsePoint).AbsolutelyMinimalOn W) ∧
      (∀ W, diag.AbsolutelyMinimalOn W) ∧ diag.IsCausal :=
  ⟨le_top, allRelated_inextensibleNestedOn_top, not_allRelated_inextensibleNestedOn_nearOpens,
    fun W => absolutelyMinimalOn _ W, fun W => absolutelyMinimalOn _ W, diag_isCausal⟩

end CoarsePoint

/-- **The nesting of inextensible curves does not pass to a smaller open set**: on the coarse
space `CoarsePoint`, `allRelated` is inextensibly nested in `diag` on the whole space and not on
the open set of the two near points. -/
theorem not_inextensibleNestedOn_mono :
    ¬ ∀ (M : Type) [TopologicalSpace M] (C C' : Causality M) (V W : Opens M), V ≤ W →
      C.InextensibleNestedOn C' W → C.InextensibleNestedOn C' V := fun h =>
  CoarsePoint.not_allRelated_inextensibleNestedOn_nearOpens
    (h CoarsePoint _ _ CoarsePoint.nearOpens ⊤ le_top
      CoarsePoint.allRelated_inextensibleNestedOn_top)

end NoGluing

end Causal
