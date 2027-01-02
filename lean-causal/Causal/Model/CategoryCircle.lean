import Causal.Model.CategoryFunctions
import Mathlib.Topology.Covering.AddCircle

/-!
# The intersection of two causalities; the point put back on the line

Examples on the circle and on the line. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on `≤`.

* `circleCausality`: the causality of the circle `ℝ/ℤ` given by the rotation: `x ≤_U y` iff `y` is on the positive orbit arc of `x`, inside `U` (`circleCausality_le_iff`). It is the final
  causality of `ℝ → ℝ/ℤ`, and the projection is a local isomorphism (`localIsoLe_circle`). Its dual is given by the rotation in the other direction.
* `Precausality.inter`: the intersection of the relations of two precausalities.
* **`not_inter_glues`**: the intersection of these two causalities of the circle does not glue. In it all the points of the circle are related on the whole circle (`circle_inter_le_top`),
  and nothing is related to another point in a small open set. **`inf_circle_eq_bot`**: their greatest lower bound is `⊥`.
* **`below_line_of_onOpen`**, **`line_isGreatest_punctured`**: the line is the largest of the causalities of `ℝ` whose restriction to `ℝ ∖ {0}` is below that of the line. The same for every
  dense open set in place of `ℝ ∖ {0}`.

## Hypothesis checklist

| the brief | here |
|---|---|
| a space with two flows, `p ≤ q` for both, `p ≠ q` | ✓ the circle, the rotation and the opposite rotation |
| `ℝ ∖ {0}` | ⚠ weakened: any dense open subset of `ℝ` |

## SCOPE (disclosed)

* The brief suggests the cylinder with two flows; the circle is the space chosen here.
* Compare with `timelikeLine_no_closure` (`Causal.SingularClosure`): near `0` the limits of the relations of `ℝ ∖ {0}` are not the relations of a causality. The largest extension is
  another construction, and it always exists.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u

namespace Causal

/-! ## 1. The circle and its two rotations -/

/-- The projection `ℝ → ℝ/ℤ`. -/
def toCircle (t : ℝ) : AddCircle (1 : ℝ) := (t : AddCircle (1 : ℝ))

theorem continuous_toCircle : Continuous toCircle := continuous_quotient_mk'

theorem isLocalHomeomorph_toCircle : IsLocalHomeomorph toCircle := (AddCircle.isCoveringMap_coe 1).isLocalHomeomorph

theorem toCircle_surjective : Function.Surjective toCircle := Quotient.mk_surjective

theorem toCircle_add_int (t : ℝ) (n : ℤ) : toCircle (t + n) = toCircle t := by
  have : ((n : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨n, by simp⟩
  unfold toCircle
  rw [AddCircle.coe_add, this, add_zero]

theorem toCircle_eq_iff {s t : ℝ} : toCircle s = toCircle t ↔ ∃ n : ℤ, t = s + n := by
  refine ⟨fun h => ?_, fun ⟨n, hn⟩ => by rw [hn, toCircle_add_int]⟩
  have : ((t - s : ℝ) : AddCircle (1 : ℝ)) = 0 := by rw [AddCircle.coe_sub]; exact sub_eq_zero.2 h.symm
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff 1).1 this
  exact ⟨n, by rw [zsmul_eq_mul, mul_one] at hn; linarith⟩

/-- **The causality of the circle, for the rotation**: the final causality of `ℝ → ℝ/ℤ`. -/
def circleCausality : Causality (AddCircle (1 : ℝ)) := Causality.final (fun _ : Unit => toCircle) (fun _ => continuous_toCircle) fun _ => lightlikeLine

/-- **`x ≤_U y` if and only if `y` is on the positive orbit arc of `x`, inside `U`.** -/
theorem circleCausality_le_iff {U : Opens (AddCircle (1 : ℝ))} {x y : AddCircle (1 : ℝ)} :
    circleCausality.le U x y ↔ ∃ s t : ℝ, s ≤ t ∧ toCircle s = x ∧ toCircle t = y ∧ ∀ r ∈ Icc s t, toCircle r ∈ U := by
  constructor
  · intro h
    have hl : ∀ a b, Causality.FinalLink (fun _ : Unit => toCircle) (fun _ => continuous_toCircle) (fun _ => lightlikeLine) U a b →
        ∃ s t : ℝ, s ≤ t ∧ toCircle s = a ∧ toCircle t = b ∧ ∀ r ∈ Icc s t, toCircle r ∈ U := by
      rintro a b (⟨rfl, ha⟩ | ⟨_, p, q, rfl, rfl, hpq⟩)
      · obtain ⟨s, rfl⟩ := toCircle_surjective a
        refine ⟨s, s, le_rfl, rfl, rfl, fun r hr => ?_⟩
        rw [Icc_self, mem_singleton_iff] at hr
        rw [hr]; exact ha
      · exact ⟨p, q, hpq.1, rfl, rfl, fun r hr => hpq.2 hr⟩
    have h' : TransGen _ x y := h
    clear h
    induction h' with
    | single h => exact hl _ _ h
    | tail _ h ih =>
      obtain ⟨s, t, hst, rfl, e, h1⟩ := ih
      obtain ⟨s', t', hst', e', rfl, h2⟩ := hl _ _ h
      obtain ⟨n, rfl⟩ := toCircle_eq_iff.1 (e.trans e'.symm)
      refine ⟨s, t' - n, by linarith, rfl, ?_, fun r hr => ?_⟩
      · have := toCircle_add_int (t' - n) n
        rw [sub_add_cancel] at this
        exact this.symm
      · rcases le_total r t with hrt | hrt
        · exact h1 r ⟨hr.1, hrt⟩
        · rw [← toCircle_add_int r n]
          exact h2 _ ⟨by linarith, by linarith [hr.2]⟩
  · rintro ⟨s, t, hst, rfl, rfl, h⟩
    exact .single (.inr ⟨(), s, t, rfl, rfl, hst, h⟩)

/-- The projection from the line to the circle is a local isomorphism. -/
theorem localIsoLe_circle : LocalIsoLe lightlikeLine circleCausality toCircle :=
  localIsoLe_final_of_deck lightlikeLine isLocalHomeomorph_toCircle fun a b hab => by
    obtain ⟨n, rfl⟩ := toCircle_eq_iff.1 hab
    exact ⟨fun t => t + n, causalMap_line_iff.2 ⟨by fun_prop, fun x y h => by linarith [h.1]⟩, fun z => toCircle_add_int z n, rfl⟩

/-- On the whole circle, every point is `≤` every other one. -/
theorem circleCausality_le_top (x y : AddCircle (1 : ℝ)) : circleCausality.le ⊤ x y := by
  obtain ⟨s, rfl⟩ := toCircle_surjective x
  obtain ⟨t, rfl⟩ := toCircle_surjective y
  refine circleCausality_le_iff.2 ⟨s, t + ⌈s - t⌉, by linarith [Int.le_ceil (s - t)], rfl, toCircle_add_int _ _, fun _ _ => trivial⟩

/-! ## 2. The intersection of two causalities -/

/-- **The intersection of two precausalities.** It is a precausality. -/
def Precausality.inter {M : Type u} [TopologicalSpace M] (P Q : Precausality M) : Precausality M where
  le U x y := P.le U x y ∧ Q.le U x y
  lt U x y := P.lt U x y ∧ Q.lt U x y
  le_mem_left h := P.le_mem_left h.1
  le_mem_right h := P.le_mem_right h.1
  lt_mem_left h := P.lt_mem_left h.1
  lt_mem_right h := P.lt_mem_right h.1
  le_refl h := ⟨P.le_refl h, Q.le_refl h⟩
  le_trans h h' := ⟨P.le_trans h.1 h'.1, Q.le_trans h.2 h'.2⟩
  lt_trans h h' := ⟨P.lt_trans h.1 h'.1, Q.lt_trans h.2 h'.2⟩
  le_mono h _ _ h' := ⟨P.le_mono h h'.1, Q.le_mono h h'.2⟩
  lt_mono h _ _ h' := ⟨P.lt_mono h h'.1, Q.lt_mono h h'.2⟩

/-- If the intersection glues, it is the greatest lower bound. -/
theorem inter_le_iff_of_glues {M : Type u} [TopologicalSpace M] {C D : Causality M} (h : (C.toPrecausality.inter D.toPrecausality).Glues) {U : Opens M} {x y : M} :
    (C.toPrecausality.inter D.toPrecausality).le U x y ↔ (Causality.inf fun b : Bool => cond b C D).le U x y := by
  let P : OrderFamily M := ⟨fun U x y => C.le U x y ∧ D.le U x y, fun h => C.le_mem_left h.1, fun h => C.le_mem_right h.1, fun h => ⟨C.le_refl h, D.le_refl h⟩,
    fun h h' => ⟨C.le_trans h.1 h'.1, D.le_trans h.2 h'.2⟩, fun h _ _ h' => ⟨C.le_mono h h'.1, D.le_mono h h'.2⟩⟩
  have hP : P.Glues := fun U S hS x y => (h U S hS U le_rfl x y).1
  constructor
  · refine fun hxy => Causality.below_inf (fun b : Bool => cond b C D) (D := OrderFamily.toCausality hP) (fun b => ?_) U hxy
    cases b
    · exact fun _ _ _ h => h.2
    · exact fun _ _ _ h => h.1
  · exact fun hxy => ⟨Causality.inf_below (fun b : Bool => cond b C D) true U hxy, Causality.inf_below (fun b : Bool => cond b C D) false U hxy⟩

/-- In the intersection of the causalities of the two rotations, all the points are related on the whole circle. -/
theorem circle_inter_le_top (x y : AddCircle (1 : ℝ)) : (circleCausality.toPrecausality.inter circleCausality.dual.toPrecausality).le ⊤ x y :=
  ⟨circleCausality_le_top x y, circleCausality_le_top y x⟩

/-- **The greatest lower bound of the causalities of the two rotations is `⊥`**: `x ≤_U y` only if `x = y`. -/
theorem inf_circle_eq_bot : (Causality.inf fun b : Bool => cond b circleCausality circleCausality.dual) = Causality.bot (AddCircle (1 : ℝ)) := by
  refine Causality.eq_of_below (Causality.not_initial_lt _ _) (fun _ _ _ => id) (fun U x y hxy => ?_) (Causality.bot_below _)
  refine (Causality.inf fun b : Bool => cond b circleCausality circleCausality.dual).map_le_of_local (D := Causality.bot _) (f := id) (fun p hp => ?_) hxy
  obtain ⟨s, rfl⟩ := toCircle_surjective p
  obtain ⟨V, hs, hinj, hV⟩ := localIsoLe_circle.2 s
  refine ⟨⟨_, isLocalHomeomorph_toCircle.isOpenMap _ V.isOpen⟩, ⟨s, hs, rfl⟩, fun a b hab => ?_⟩
  have h1 := Causality.inf_below (fun b : Bool => cond b circleCausality circleCausality.dual) true _ hab
  have h2 := Causality.inf_below (fun b : Bool => cond b circleCausality circleCausality.dual) false _ hab
  obtain ⟨haU, u, hu, rfl⟩ := Precausality.le_mem_left _ hab
  obtain ⟨hbU, v, hv, rfl⟩ := Precausality.le_mem_right _ hab
  have hW := hV (preimageOpens continuous_toCircle U ⊓ V) inf_le_right (U ⊓ ⟨_, isLocalHomeomorph_toCircle.isOpenMap _ V.isOpen⟩) (image_preimage_inter toCircle V U).symm
  have h3 := (hW u ⟨haU, hu⟩ v ⟨hbU, hv⟩).2 h1
  have h4 := (hW v ⟨hbU, hv⟩ u ⟨haU, hu⟩).2 h2
  exact ⟨congrArg toCircle (le_antisymm h3.1 h4.1), haU⟩

/-- **The intersection of two causalities is not a causality**: for the two rotations of the circle it does not glue. -/
theorem not_inter_glues : ¬ (circleCausality.toPrecausality.inter circleCausality.dual.toPrecausality).Glues := by
  intro h
  have h1 := (inter_le_iff_of_glues h).1 (circle_inter_le_top (toCircle 0) (toCircle (1 / 2)))
  rw [inf_circle_eq_bot] at h1
  obtain ⟨n, hn⟩ := toCircle_eq_iff.1 h1.1
  have h2 : (1 : ℝ) = ((2 * n : ℤ) : ℝ) := by push_cast; linarith
  have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
  omega

/-! ## 3. The point put back -/

/-- **A causality of `ℝ` whose restriction to a dense open set is below that of the line is below the line.** -/
theorem below_line_of_onOpen {W : Opens ℝ} (hW : Dense (W : Set ℝ)) {D : Causality ℝ}
    (h : (GluedCausality.onOpen D W).Below (GluedCausality.onOpen lightlikeLine W)) : D.Below lightlikeLine := by
  rw [Causality.onOpen_below_onOpen_iff] at h
  intro U x y hxy
  have hle : x ≤ y := by
    by_contra hlt
    obtain ⟨c, hcW, hyc, hcx⟩ := hW.exists_between (not_le.1 hlt)
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (W.isOpen.mem_nhds hcW)
    have key := D.rel_of_local (r := fun a b => c ≤ a → c ≤ b) (fun _ _ _ h1 h2 h3 => h2 (h1 h3)) (fun p _ => ?_) hxy
    · exact absurd (key hcx.le) (not_le.2 hyc)
    rcases lt_trichotomy p c with hp | rfl | hp
    · exact ⟨⟨Iio c, isOpen_Iio⟩, hp, fun a b hab ha => absurd ha (not_le.2 (D.le_mem_left hab).2)⟩
    · refine ⟨⟨Ioo l r, isOpen_Ioo⟩, hlr, fun a b hab ha => ha.trans ?_⟩
      exact (h _ (inf_le_right.trans hsub) _ _ hab).1
    · exact ⟨⟨Ioi c, isOpen_Ioi⟩, hp, fun a b hab _ => (D.le_mem_right hab).2.le⟩
  refine ⟨hle, fun z hz => ?_⟩
  by_contra hzU
  have hne : ∀ p ∈ U, p ≠ z := fun p hp e => hzU (e ▸ hp)
  have key := D.rel_of_local (r := fun a b => a < z → b < z) (fun _ _ _ h1 h2 h3 => h2 (h1 h3)) (fun p hp => ?_) hxy
  · exact absurd (key (lt_of_le_of_ne hz.1 (hne x (D.le_mem_left hxy)))) (not_lt.2 hz.2)
  rcases lt_or_gt_of_ne (hne p hp) with hp | hp
  · exact ⟨⟨Iio z, isOpen_Iio⟩, hp, fun a b hab _ => (D.le_mem_right hab).2⟩
  · exact ⟨⟨Ioi z, isOpen_Ioi⟩, hp, fun a b hab ha => absurd ha (not_lt.2 (D.le_mem_left hab).2.le)⟩

/-- **The point put back**: the line is the largest causality of `ℝ` whose restriction to `ℝ ∖ {0}` is below that of the line. -/
theorem line_isGreatest_punctured :
    IsGreatest {D : OrderCausality ℝ | (GluedCausality.onOpen D.1 puncturedLine).Below (GluedCausality.onOpen lightlikeLine puncturedLine)}
      (OrderCausality.mk lightlikeLine fun _ _ _ => id) :=
  ⟨Causality.Below.refl _, fun _ hD => below_line_of_onOpen (dense_compl_singleton 0) hD⟩

end Causal
