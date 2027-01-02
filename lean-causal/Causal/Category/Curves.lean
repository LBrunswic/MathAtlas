import Causal.Category.Basic
import Causal.Inextensible

/-!
# Causal curves are causal maps from the line, and they determine an arc-connected causality

Layer 1: no model. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ». Everything is on `≤`.

* `lineOn I`: the causality of an interval `I` of `ℝ` (any `Set.OrdConnected` set): `x ≤_U y` iff `x ≤ y` and every point of `I` between `x` and `y` is
  in `U`. `lineOn_below_initial`, `initial_below_lineOn`: it is the causality induced by the line, the initial causality of the inclusion.
* **`causalMap_line_iff_curve`**: `c : ℝ → M` is a causal map from the line iff it is a causal curve on every segment.
* **`causalMap_lineOn_iff`**: for any interval `I`, `c` is a causal map from `I` iff it is a causal curve over `I` (`CausalCurveIn`);
  `causalMap_lineOn_Icc_iff`: for `I = [a, b]`, iff `C.CausalCurveOn ⊤ c a b`; `causalCurveOn_iff_causalMap`: the same for a curve of an open `U`.
* `Causality.ofCurves C`: the final causality of all the causal maps `[0,1] → M`. `ofCurves_le_iff`: `x ≤_U y` in it iff a causal curve of `U` joins
  `x` to `y`. `ofCurves_below`.
* **`causallyArcConnected_iff_ofCurves`**: `C` is causally arc-connected on `≤` iff it has the `≤` of `ofCurves C`; `…_iff_eq`: iff
  `C.forget = C.ofCurves`.

## Hypothesis checklist

| the notes | here |
|---|---|
| causal curves over any non-empty interval | ✓ `causalMap_lineOn_iff`, for the restriction of a map on `ℝ` |
| causally arc-connected, on `≤` alone | ✓ `C.forget.CausallyArcConnected` |

## SCOPE (disclosed)

* « Causally arc-connected » is on `≤` only: `C.forget.CausallyArcConnected`, unfolded by `forget_causallyArcConnected_iff`. For a `C` which is
  causally arc-connected with its `≪` this holds (`CausallyArcConnected.forget`).
* The library's causal curves are maps `ℝ → M` read on a segment. The causal maps from `I` are maps on the subtype `I`; the equivalences are stated for
  the restriction to `I` of a map on `ℝ`, and every map on `I` is such a restriction (`ofCurves_le_iff` uses it).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Relation

universe u

namespace Causal

/-! ## The causality of an interval -/

/-- **The causality of an interval** `I` of `ℝ`: `x ≤_U y` iff `x ≤ y` and the points of `I` between them are in `U`. Its `≪` is empty. -/
def lineOn (I : Set ℝ) [hI : I.OrdConnected] : Causality I where
  le U x y := x ≤ y ∧ Icc x y ⊆ (U : Set I)
  lt _ _ _ := False
  le_mem_left h := h.2 (left_mem_Icc.2 h.1)
  le_mem_right h := h.2 (right_mem_Icc.2 h.1)
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨le_rfl, by simpa using hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, Icc_subset_Icc_union_Icc.trans (union_subset h₁.2 h₂.2)⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, fun _ hz => h (h'.2 hz)⟩
  lt_mono _ _ _ h := h
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := isOpen_empty
  isOpen_lt_left _ _ := isOpen_empty
  glues W S hS V hV x y := by
    refine ⟨fun ⟨hxy, hsub⟩ => ?_, fun h => h.elim⟩
    have hO : ∀ i : S, ∃ O : Set ℝ, IsOpen O ∧ Subtype.val ⁻¹' O = ((V ⊓ i.1 : Opens I) : Set I) := fun i =>
      isOpen_induced_iff.1 (V ⊓ i.1).isOpen
    choose O hOo hOV using hO
    have hmem : ∀ z ∈ Icc (x : ℝ) y, z ∈ I := fun z hz => hI.out x.2 y.2 hz
    obtain ⟨t, ht0, hmono, ⟨m, hm⟩, htmem, ht⟩ := exists_subdivision_Icc (show (x : ℝ) ≤ y from hxy) hOo (fun z hz => by
      have hzV : (⟨z, hmem z hz⟩ : I) ∈ V := hsub ⟨hz.1, hz.2⟩
      obtain ⟨Q, hQ, hzQ⟩ := hS _ (hV hzV)
      refine mem_iUnion.2 ⟨⟨Q, hQ⟩, ?_⟩
      have : (⟨z, hmem z hz⟩ : I) ∈ Subtype.val ⁻¹' O ⟨Q, hQ⟩ := by rw [hOV]; exact ⟨hzV, hzQ⟩
      exact this)
    have hchain : ∀ n, TransGen (fun a b : I => ∃ Q ∈ S, a ≤ b ∧ Icc a b ⊆ ((V ⊓ Q : Opens I) : Set I)) x ⟨t n, hmem _ (htmem n)⟩ := by
      intro n
      induction n with
      | zero =>
        have hxV : x ∈ V := hsub (left_mem_Icc.2 hxy)
        obtain ⟨Q, hQ, hxQ⟩ := hS x (hV hxV)
        have e : (⟨t 0, hmem _ (htmem 0)⟩ : I) = x := Subtype.ext ht0
        rw [e]
        exact .single ⟨Q, hQ, le_rfl, by simpa using ⟨hxV, hxQ⟩⟩
      | succ n ih =>
        obtain ⟨i, hi⟩ := ht n
        refine ih.tail ⟨i.1, i.2, hmono (Nat.le_succ n), fun z hz => ?_⟩
        rw [← hOV]
        exact hi ⟨hz.1, hz.2⟩
    have := hchain m
    have e : (⟨t m, hmem _ (htmem m)⟩ : I) = y := Subtype.ext (hm m le_rfl)
    rwa [e] at this

section LineOn

variable {I : Set ℝ} [I.OrdConnected] {U : Opens I} {x y : I}

theorem lineOn_le : (lineOn I).le U x y ↔ x ≤ y ∧ Icc x y ⊆ (U : Set I) := Iff.rfl

/-- The inclusion of an interval is a causal map to the line. -/
theorem causalMap_lineOn_val : CausalMap (lineOn I) lightlikeLine Subtype.val :=
  ⟨continuous_subtype_val, fun _ x y h => ⟨h.1, fun z hz => by
    have hzI : z ∈ I := ‹I.OrdConnected›.out x.2 y.2 hz
    exact h.2 (show (⟨z, hzI⟩ : I) ∈ Icc x y from ⟨hz.1, hz.2⟩)⟩⟩

/-- `lineOn I` is the causality induced by the line, first half. -/
theorem lineOn_below_initial : (lineOn I).Below (Causality.initial (fun _ : Unit => (Subtype.val : I → ℝ)) fun _ => lightlikeLine) :=
  Causality.below_initial _ _ fun _ => causalMap_lineOn_val

/-- `lineOn I` is the causality induced by the line, second half. -/
theorem initial_below_lineOn : (Causality.initial (fun _ : Unit => (Subtype.val : I → ℝ)) fun _ => lightlikeLine).Below (lineOn I) := by
  intro U x y h
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 U.isOpen
  have hU : U = preimageOpens (continuous_subtype_val (p := (· ∈ I))) ⟨O, hO⟩ := SetLike.coe_injective hOU.symm
  rw [hU] at h ⊢
  have h' := (Causality.causalMap_initial (fun _ : Unit => (Subtype.val : I → ℝ)) (fun _ => continuous_subtype_val)
    (fun _ => lightlikeLine) ()).map_le ⟨O, hO⟩ h
  exact ⟨h'.1, fun z hz => h'.2 ⟨hz.1, hz.2⟩⟩

end LineOn

variable {M : Type u} [TopologicalSpace M] {C : Causality M}

/-! ## Causal curves are causal maps from an interval -/

/-- **A map `c : ℝ → M` is a causal map from the line if and only if it is a causal curve on every segment.** -/
theorem causalMap_line_iff_curve {c : ℝ → M} : CausalMap lightlikeLine C c ↔ ∀ a b, C.CausalCurveOn ⊤ c a b := by
  refine ⟨fun h => weakMorphism_lightlikeLine_iff.1 ⟨h.continuous, fun t U htU =>
    ⟨preimageOpens h.continuous U, htU, fun _ h => h, h.map_le U, fun _ _ h => h.elim⟩⟩, fun h => ?_⟩
  refine ⟨continuous_of_curveOn C.isRelFamily_le h, fun V x y hxy => ?_⟩
  exact Causality.CausalCurveOn.le_of_le (CurveOn.restrict (h x y) le_rfl le_rfl le_top fun t ht => hxy.2 ht) le_rfl hxy.1 le_rfl

/-- **A map is a causal map from the interval `I` if and only if it is a causal curve over `I`.** -/
theorem causalMap_lineOn_iff {I : Set ℝ} [hI : I.OrdConnected] (hne : I.Nonempty) {c : ℝ → M} :
    CausalMap (lineOn I) C (fun t : I => c t) ↔ C.CausalCurveIn ⊤ I c := by
  constructor
  · refine fun h => ⟨hne, hI, fun a ha b hb => ⟨fun _ _ => trivial, fun t ht N _ htN => ?_⟩⟩
    have hab : Icc a b ⊆ I := hI.out ha hb
    obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (preimageOpens h.continuous N).isOpen
    have htO : t ∈ O := by
      have : (⟨t, hab ht⟩ : I) ∈ Subtype.val ⁻¹' O := by rw [hON]; exact htN
      exact this
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hO.mem_nhds htO)
    refine ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ?_⟩
    refine h.map_le N (x := ⟨s, hab hs⟩) (y := ⟨s', hab hs'⟩) ⟨h2.le, fun z hz => ?_⟩
    rw [← hON]
    exact hlu ⟨h1.trans_le hz.1, lt_of_le_of_lt hz.2 h3⟩
  · intro h
    have hrel : ∀ (V : Opens M) (x y : I), x ≤ y → (∀ z ∈ Icc x y, c z ∈ V) → C.le V (c x) (c y) := fun V x y hxy hV =>
      Causality.CausalCurveOn.le_of_le (CurveOn.restrict (h.curve x x.2 y y.2) le_rfl le_rfl le_top fun t ht =>
        hV ⟨t, hI.out x.2 y.2 ht⟩ ⟨ht.1, ht.2⟩) le_rfl hxy le_rfl
    refine ⟨continuous_iff_continuousAt.2 fun t => ?_, fun V x y hxy => hrel V x y hxy.1 hxy.2⟩
    -- continuity at `t`: the curve over the segments on both sides
    have hcont : ∀ a ∈ I, ∀ b ∈ I, ContinuousOn c (Icc a b) := fun a ha b hb => CurveOn.continuousOn C.isRelFamily_le (h.curve a ha b hb)
    have hL : ContinuousWithinAt (fun s : I => c s) (Iic t) t := by
      by_cases hmin : ∃ a : I, a < t
      · obtain ⟨a, hat⟩ := hmin
        have h1 : ContinuousWithinAt c (Icc a t) t := hcont a a.2 t t.2 t ⟨hat.le, le_rfl⟩
        have h2 : ContinuousWithinAt (fun s : I => c s) (Icc a t) t :=
          h1.comp continuous_subtype_val.continuousWithinAt fun s hs => ⟨hs.1, hs.2⟩
        refine h2.mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Ioi a, isOpen_Ioi, hat, fun s hs => ⟨le_of_lt hs.1, hs.2⟩⟩
      · push Not at hmin
        have : Iic t = {t} := Subset.antisymm (fun s hs => le_antisymm hs (hmin s)) (by simp)
        rw [this]; exact continuousWithinAt_singleton
    have hR : ContinuousWithinAt (fun s : I => c s) (Ici t) t := by
      by_cases hmax : ∃ b : I, t < b
      · obtain ⟨b, hat⟩ := hmax
        have h1 : ContinuousWithinAt c (Icc t b) t := hcont t t.2 b b.2 t ⟨le_rfl, hat.le⟩
        have h2 : ContinuousWithinAt (fun s : I => c s) (Icc t b) t :=
          h1.comp continuous_subtype_val.continuousWithinAt fun s hs => ⟨hs.1, hs.2⟩
        refine h2.mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, hat, fun s hs => ⟨hs.2, le_of_lt hs.1⟩⟩
      · push Not at hmax
        have : Ici t = {t} := Subset.antisymm (fun s hs => le_antisymm (hmax s) hs) (by simp)
        rw [this]; exact continuousWithinAt_singleton
    have := hL.union hR
    rwa [Iic_union_Ici, continuousWithinAt_univ] at this

/-- **For a segment**: a causal map from `[a, b]` is a causal curve over `[a, b]`. -/
theorem causalMap_lineOn_Icc_iff {a b : ℝ} (hab : a ≤ b) {c : ℝ → M} :
    CausalMap (lineOn (Icc a b)) C (fun t : Icc a b => c t) ↔ C.CausalCurveOn ⊤ c a b := by
  rw [causalMap_lineOn_iff ⟨a, left_mem_Icc.2 hab⟩]
  exact ⟨fun h => h.curve a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab),
    fun h => ⟨⟨a, left_mem_Icc.2 hab⟩, ordConnected_Icc, fun _ ha _ hb => CurveOn.restrict h ha.1 hb.2 le_rfl fun _ _ => trivial⟩⟩

/-- **A causal curve of the open set `U` over `[a, b]`** is a causal map from `[a, b]` with values in `U`. -/
theorem causalCurveOn_iff_causalMap {U : Opens M} {a b : ℝ} (hab : a ≤ b) {c : ℝ → M} :
    C.CausalCurveOn U c a b ↔ CausalMap (lineOn (Icc a b)) C (fun t : Icc a b => c t) ∧ ∀ t ∈ Icc a b, c t ∈ U := by
  rw [causalMap_lineOn_Icc_iff hab]
  exact ⟨fun h => ⟨CurveOn.mono_opens C.isRelFamily_le h le_top, h.mem⟩, fun h => CurveOn.restrict h.1 le_rfl le_rfl le_top h.2⟩

/-! ## The final causality of the causal curves -/

namespace Causality

variable (C)

/-- **The causal curves of `C`** over `[0, 1]`: the causal maps from `[0, 1]`. -/
abbrev Curve01 : Type u := {c : Icc (0 : ℝ) 1 → M // CausalMap (lineOn (Icc (0 : ℝ) 1)) C c}

/-- **The causality given by the causal curves of `C`**: the final causality of all the causal maps `[0, 1] → M`. -/
def ofCurves : Causality M :=
  final (fun c : C.Curve01 => c.1) (fun c => c.2.continuous) fun _ => lineOn (Icc (0 : ℝ) 1)

/-- It is below `C`. -/
theorem ofCurves_below : C.ofCurves.Below C := final_below _ _ _ fun c => c.2

variable {C}

/-- **`x ≤_U y` for the causal curves if and only if a causal curve of `U` joins `x` to `y`.** -/
theorem ofCurves_le_iff {U : Opens M} {x y : M} : C.ofCurves.le U x y ↔ ∃ c : ℝ → M, C.CausalCurveOn U c 0 1 ∧ c 0 = x ∧ c 1 = y := by
  constructor
  · have link : ∀ a b, FinalLink (fun c : C.Curve01 => c.1) (fun c => c.2.continuous) (fun _ => lineOn (Icc (0 : ℝ) 1)) U a b →
        ∃ c : ℝ → M, C.CausalCurveOn U c 0 1 ∧ c 0 = a ∧ c 1 = b := by
      rintro a b (⟨rfl, ha⟩ | ⟨⟨c, hc⟩, p, q, rfl, rfl, hpq, hsub⟩)
      · exact ⟨fun _ => a, causalCurveOn_const ha, rfl, rfl⟩
      · rcases hpq.eq_or_lt with rfl | hlt
        · exact ⟨fun _ => c p, causalCurveOn_const (hsub (left_mem_Icc.2 le_rfl)), rfl, rfl⟩
        · have hlt' : (p : ℝ) < q := hlt
          -- the curve, as a map on `ℝ`
          let d : ℝ → M := fun t => c (projIcc 0 1 zero_le_one t)
          have hd : ∀ t : Icc (0 : ℝ) 1, d t = c t := fun t => by simp only [d]; rw [projIcc_val]
          have h1 : C.CausalCurveOn ⊤ d 0 1 := (causalMap_lineOn_Icc_iff zero_le_one).1 (by
            have : (fun t : Icc (0 : ℝ) 1 => d t) = c := funext hd
            rw [this]; exact hc)
          have h2 : C.CausalCurveOn U d p q := CurveOn.restrict h1 p.2.1 q.2.2 le_top fun t ht => by
            have htI : t ∈ Icc (0 : ℝ) 1 := ⟨p.2.1.trans ht.1, ht.2.trans q.2.2⟩
            have := hsub (show (⟨t, htI⟩ : Icc (0 : ℝ) 1) ∈ Icc p q from ⟨ht.1, ht.2⟩)
            have e := hd ⟨t, htI⟩
            simp only at e
            rw [e]; exact this
          have h3 : CurveOn C.le U (fun t => d ((q - p : ℝ) * t + p)) 0 1 := by
            refine CurveOn.comp_affine (sub_pos.2 hlt') ?_
            have e0 : (q - p : ℝ) * 0 + p = p := by ring
            have e1 : (q - p : ℝ) * 1 + p = q := by ring
            rw [e0, e1]; exact h2
          refine ⟨_, h3, ?_, ?_⟩
          · simp only [mul_zero, zero_add]; exact hd p
          · simp only [mul_one, sub_add_cancel]; exact hd q
    intro h
    induction h with
    | single h => exact link _ _ h
    | tail _ h ih =>
      obtain ⟨c₁, hc₁, h0, h1⟩ := ih
      obtain ⟨c₂, hc₂, h0', h1'⟩ := link _ _ h
      obtain ⟨c, hc, hc0, hc1⟩ := CurveOn.exists_concat C.isRelFamily_le hc₁ hc₂ (h1.trans h0'.symm)
      exact ⟨c, hc, hc0.trans h0, hc1.trans h1'⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    have h := (causalCurveOn_iff_causalMap zero_le_one).1 hc
    exact .single (.inr ⟨⟨_, h.1⟩, ⟨0, by simp⟩, ⟨1, by simp⟩, rfl, rfl, zero_le_one (α := ℝ), fun t _ => h.2 t t.2⟩)

/-- **A causality is causally arc-connected (on `≤`) if and only if it has the `≤` of the final causality of all its causal curves `[0,1] → M`.** -/
theorem causallyArcConnected_iff_ofCurves : C.forget.CausallyArcConnected ↔ ∀ U x y, C.le U x y ↔ C.ofCurves.le U x y := by
  rw [forget_causallyArcConnected_iff]
  exact forall₃_congr fun U x y => by rw [ofCurves_le_iff]

/-- The same, as an inclusion: the other one always holds. -/
theorem causallyArcConnected_iff_below_ofCurves : C.forget.CausallyArcConnected ↔ C.Below C.ofCurves :=
  causallyArcConnected_iff_ofCurves.trans ⟨fun h U _ _ hxy => (h U _ _).1 hxy, fun h U _ _ => ⟨fun hxy => h U hxy, fun hxy => C.ofCurves_below U hxy⟩⟩

/-- The same, as an equality of causalities with an empty `≪`. -/
theorem causallyArcConnected_iff_eq_ofCurves : C.forget.CausallyArcConnected ↔ C.forget = C.ofCurves :=
  causallyArcConnected_iff_ofCurves.trans
    ⟨fun h => eq_of_le_eq (fun _ _ _ => id) (fun _ _ _ => id) h, fun h U x y => iff_of_eq (congrFun₃ (congrArg (fun C : Causality M => C.le) h) U x y)⟩

/-- **The causal curves determine an arc-connected causality from below**: it is below every causality for which its causal curves are causal. -/
theorem below_of_curves {D : Causality M} (hC : C.forget.CausallyArcConnected)
    (h : ∀ c : Icc (0 : ℝ) 1 → M, CausalMap (lineOn (Icc (0 : ℝ) 1)) C c → CausalMap (lineOn (Icc (0 : ℝ) 1)) D c) : C.Below D :=
  (causallyArcConnected_iff_below_ofCurves.1 hC).trans (final_below _ _ _ fun c => h c.1 c.2)

end Causality

end Causal
