import Causal.GalileoCurveForm
import Causal.RationalJumpPlane
import Causal.RationalLineExtras

/-!
# Rational jumps along the leaves of a causality: causally plain, and not causally arc-connected

No label of `ETT.tex` is certified or marked here. The file is the programme target
`T-abs-minimal-not-arc-connected` (layer 1, `programme/roadmap.toml`), a ladder witness. Every
`Causal.Causality` glues (DEC-167), and the pair causally_plain → causally_arc_connected of
`programme/ladder.toml` was open for causalities that glue. It is **refuted**, by two causalities.

* **`T-abs-minimal-not-arc-connected/1-construction`** — `JumpLeaves`, `JumpLeaves.causality`. The
  data are a causality `C` on `M` and leaves: a coordinate `leaf` that increases strictly along `≪`
  and, for each of its values, a continuous line, such that `≪_U` absorbs a rise along a line inside
  `U`. The new causality keeps `≪`; `p ≤_U q` iff `p ≪_U q`, or `p = q ∈ U`, or `p`, `q` are on one
  line at rational positions `pos p < pos q`, the line between them inside `U` (`causality_le`,
  `step_iff`). It glues (`JumpLeaves.pre_glues`): on a line it is `Causal.rationalLine`.
* **`T-abs-minimal-not-arc-connected/2-general`** — for all such data: push-up, causal, not causally
  compact (`JumpLeaves.causality_pushUp`, `causality_isCausal`, `causality_not_causallyCompact`); a
  causal curve with its two ends on one line is constant (`causality_causalCurveOn_eq`); no
  non-empty open set is causally arc-connected (`causality_not_causallyArcConnectedOn`).
* **`T-abs-minimal-not-arc-connected/3-galileo`** — `galileoJump`, the ladder's construction:
  `Causal.galileoCurve 1` with rational jumps at constant time. `galileoJump_zero_one_separates`:
  `(0, 0) ≤ (0, 1)` and no causal curve joins them. `galileoJump_separates`: the ladder nodes. It
  has no time function (`galileoJump_not_hasTimeFunction`) and is not locally strongly causal.
* **`T-abs-minimal-not-arc-connected/4-null`** — `nullJumpPlane`, on `ℝ^{1+1}`: the chronology of
  `Causal.rationalJumpPlane` (chains of timelike segments) with rational jumps along the null
  direction `(1, 1)`. `nullJumpPlane_zero_one_separates`: `(0, 0) ≤ (1, 1)` and no causal curve
  joins them. `nullJumpPlane_separates`: besides plainness it has a time function and is strongly
  causal in both forms. `not_causallyArcConnected_of_causallyPlain_bare` is the bare refutation.
* Beyond the target, `rationalJumpPlane_separates_futureOneConnected`: `Causal.rationalJumpPlane`,
  whose chronology is the null-jump plane's, is future one-connected, conjoined with the nodes of
  `Causal.rationalJumpPlane_separates`.
* In both, `≪` is realised by chronal curves in every open set
  (`galileoJump_lt_iff_exists_chronalCurveOn`, `nullJumpPlane_lt_iff_exists_chronalCurveOn`): it is
  the causal half of `def:causal_arc_connectedness` that fails.

> Galileo's curve form with rational jumps at constant time, on ℝ × ℝ with coordinates (t, x).
> ≪_U is Causal.galileoCurve 1's […], and p ≤_U q iff p ≪_U q, or
> p = q ∈ U, or p and q have the same t, both x rational, x rising from p to q, and the segment
> between them lies in U. (`programme/ladder.toml` at `78036515`, the note of the entry `[[open]]`
> causally_plain → causally_arc_connected, which this file settles)

## Hypothesis checklist

| the ladder note's claim | here |
|---|---|
| `≤_U` is transitive, by push-up: tilt the jump in time | ✓ proved (`galileoLeaves`, fields `push`, `pull`) |
| it glues, on every open set | ✓ proved (`JumpLeaves.pre_glues`), the field `glues` |
| it is causally plain, on every open `U` and for every `A` | ✓ proved, through push_up ∧ chronal_neighbours ⇒ causally_plain |
| `(0, 0) ≤ (0, 1)`, no causal curve between them | ✓ proved, in every open set and over every segment `[s₀, s₁]` |

## SCOPE (disclosed)

* `galileoJump` is on `ℝ × (Fin 1 → ℝ)`, the carrier of `galileoCurve 1`, not on `ℝ × ℝ`.
* Neither example is globally hyperbolic or causally compact, and by
  `JumpLeaves.causality_not_causallyCompact` none built here is. Whether causally_plain with
  causally_compact, or with globally_hyperbolic, gives causally_arc_connected is not treated.
* Both spaces are Hausdorff and second countable (mathlib instances).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter Relation

universe u

/-! ## Rational jumps along the leaves of a causality -/

/-- **Leaves for rational jumps** in a causality `C` on `M`: real coordinates `leaf` and `pos`, and
for each `c` a continuous line `line c` of points of leaf `c`, parametrised by `pos`. Along `≪` the
leaf increases strictly, and `≪_U` absorbs a rise along a leaf inside `U`, on both sides. -/
structure JumpLeaves {M : Type u} [TopologicalSpace M] (C : Causality M) where
  /-- The leaf of a point. -/
  leaf : M → ℝ
  /-- The position of a point in its leaf. -/
  pos : M → ℝ
  /-- The point of leaf `c` at position `s`. -/
  line : ℝ → ℝ → M
  continuous_pos : Continuous pos
  continuous_line : ∀ c, Continuous (line c)
  line_leaf_pos : ∀ p, line (leaf p) (pos p) = p
  leaf_line : ∀ c s, leaf (line c s) = c
  pos_line : ∀ c s, pos (line c s) = s
  leaf_lt : ∀ {U : Opens M} {p q : M}, C.lt U p q → leaf p < leaf q
  /-- A rise along a leaf in `U`, then `≪_U`: a relation `≪_U`. -/
  push : ∀ {U : Opens M} {c a b : ℝ} {r : M}, a < b → (∀ s ∈ Icc a b, line c s ∈ U) →
    C.lt U (line c b) r → C.lt U (line c a) r
  /-- `≪_U`, then a rise along a leaf in `U`: a relation `≪_U`. -/
  pull : ∀ {U : Opens M} {c a b : ℝ} {r : M}, a < b → (∀ s ∈ Icc a b, line c s ∈ U) →
    C.lt U r (line c a) → C.lt U r (line c b)

namespace JumpLeaves

variable {M : Type u} [TopologicalSpace M] {C : Causality M} (F : JumpLeaves C)
  {U V W : Opens M} {p q r x y : M}

/-- The trace of an open set on the leaf `c`, in the position coordinate. -/
def slice (c : ℝ) (U : Opens M) : Opens ℝ :=
  ⟨F.line c ⁻¹' U, U.isOpen.preimage (F.continuous_line c)⟩

theorem mem_slice {c s : ℝ} : s ∈ F.slice c U ↔ F.line c s ∈ U := Iff.rfl

/-- **A leaf step in `U`**: two points of one leaf, equal and in `U`, or at rational positions
`pos p < pos q` with the leaf between them inside `U` (the relation of `rationalLine` on the
slice). -/
def Step (U : Opens M) (p q : M) : Prop :=
  F.leaf p = F.leaf q ∧ rationalLine.le (F.slice (F.leaf p) U) (F.pos p) (F.pos q)

variable {F}

theorem ext_leaf_pos (h : F.leaf p = F.leaf q) (h' : F.pos p = F.pos q) : p = q := by
  rw [← F.line_leaf_pos p, h, h', F.line_leaf_pos]

/-- A leaf step, unfolded. -/
theorem step_iff : F.Step U p q ↔ (p = q ∧ p ∈ U) ∨ (F.leaf p = F.leaf q ∧ F.pos p < F.pos q ∧
    F.pos p ∈ range ((↑) : ℚ → ℝ) ∧ F.pos q ∈ range ((↑) : ℚ → ℝ) ∧
    ∀ s ∈ Icc (F.pos p) (F.pos q), F.line (F.leaf p) s ∈ U) := by
  constructor
  · rintro ⟨h, h'⟩
    rcases rationalLine_le.1 h' with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · refine Or.inl ⟨ext_leaf_pos h h1, ?_⟩
      rwa [mem_slice, F.line_leaf_pos] at h2
    · exact Or.inr ⟨h, h1, h2, h3, h4⟩
  · rintro (⟨rfl, h⟩ | ⟨h, h1, h2, h3, h4⟩)
    · exact ⟨rfl, rationalLine.le_refl (by rwa [mem_slice, F.line_leaf_pos])⟩
    · exact ⟨h, rationalLine_le.2 (Or.inr ⟨h1, h2, h3, h4⟩)⟩

theorem Step.mem_left (h : F.Step U p q) : p ∈ U := by
  have := rationalLine.le_mem_left h.2
  rwa [mem_slice, F.line_leaf_pos] at this

theorem Step.mem_right (h : F.Step U p q) : q ∈ U := by
  have := rationalLine.le_mem_right h.2
  rwa [mem_slice, h.1, F.line_leaf_pos] at this

theorem Step.trans (h₁ : F.Step U p q) (h₂ : F.Step U q r) : F.Step U p r :=
  ⟨h₁.1.trans h₂.1, rationalLine.le_trans h₁.2 (by rw [h₁.1]; exact h₂.2)⟩

theorem Step.mono (hVU : V ≤ U) (h : F.Step V p q) : F.Step U p q :=
  ⟨h.1, rationalLine.le_mono (fun _ hs => hVU hs) h.2⟩

/-- A leaf step, then `≪_U`: `≪_U`. -/
theorem Step.trans_lt (h₁ : F.Step U p q) (h₂ : C.lt U q r) : C.lt U p r := by
  rcases step_iff.1 h₁ with ⟨rfl, -⟩ | ⟨h, h1, -, -, h4⟩
  · exact h₂
  · have := F.push h1 h4 (r := r) (by rw [h, F.line_leaf_pos]; exact h₂)
    rwa [F.line_leaf_pos] at this

/-- `≪_U`, then a leaf step: `≪_U`. -/
theorem Step.lt_trans (h₂ : F.Step U q r) (h₁ : C.lt U p q) : C.lt U p r := by
  rcases step_iff.1 h₂ with ⟨rfl, -⟩ | ⟨h, h1, -, -, h4⟩
  · exact h₁
  · have := F.pull h1 h4 (r := p) (by rw [F.line_leaf_pos]; exact h₁)
    rwa [h, F.line_leaf_pos] at this

variable (F)

/-- The precausality of the leaf jumps: the chronology of `C`; `p ≤_U q` iff `p ≪_U q` or a leaf
step of `U` goes from `p` to `q`. -/
def pre : Precausality M where
  le U p q := C.lt U p q ∨ F.Step U p q
  lt := C.lt
  le_mem_left h := h.elim C.lt_mem_left Step.mem_left
  le_mem_right h := h.elim C.lt_mem_right Step.mem_right
  lt_mem_left := C.lt_mem_left
  lt_mem_right := C.lt_mem_right
  le_refl hx := Or.inr (step_iff.2 (Or.inl ⟨rfl, hx⟩))
  le_trans h₁ h₂ := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact Or.inl (C.lt_trans h₁ h₂)
    · exact Or.inl (h₂.lt_trans h₁)
    · exact Or.inl (h₁.trans_lt h₂)
    · exact Or.inr (h₁.trans h₂)
  lt_trans := C.lt_trans
  le_mono hVU _ _ h := h.imp (C.lt_mono hVU) (Step.mono hVU)
  lt_mono := C.lt_mono

/-- **The leaf jumps glue**, on every open set and for every cover of it: `≪` glues in `C`, and a
leaf step is cut on its slice, where the rational line glues (`rationalLinePre_glues`). -/
theorem pre_glues : F.pre.Glues := by
  intro W S hS V hV x y
  have hlt : C.lt V x y → TransGen (fun a b => ∃ O ∈ S, C.lt (V ⊓ O) a b) x y :=
    (C.glues W S hS V hV x y).2
  refine ⟨?_, hlt⟩
  rintro (h | ⟨h, h'⟩)
  · exact (hlt h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, Or.inl h⟩
  · have key := (rationalLine.glues (F.slice (F.leaf x) W) (F.slice (F.leaf x) '' S)
      (fun s hs => by
        obtain ⟨O, hO, hsO⟩ := hS _ hs
        exact ⟨_, ⟨O, hO, rfl⟩, hsO⟩)
      (F.slice (F.leaf x) V) (fun _ hs => hV hs) _ _).1 h'
    have := key.lift (p := fun a b => ∃ O ∈ S, F.pre.le (V ⊓ O) a b) (F.line (F.leaf x)) (by
      rintro a b ⟨-, ⟨O, hO, rfl⟩, hab⟩
      refine ⟨O, hO, Or.inr ⟨by rw [F.leaf_line, F.leaf_line], ?_⟩⟩
      rw [F.leaf_line, F.pos_line, F.pos_line]
      exact hab)
    rwa [F.line_leaf_pos, h, F.line_leaf_pos] at this

/-- **The causality of the leaf jumps**: the chronology of `C`, and `p ≤_U q` iff `p ≪_U q`, or
`p = q ∈ U`, or `p`, `q` are on one leaf at rational positions `pos p < pos q` with the leaf between
them inside `U` (`causality_le`, `step_iff`). -/
def causality : Causality M where
  toPrecausality := F.pre
  le_of_lt h := Or.inl h
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left
  glues := F.pre_glues

theorem causality_toPrecausality : F.causality.toPrecausality = F.pre := rfl

theorem causality_lt : F.causality.lt U p q ↔ C.lt U p q := Iff.rfl

theorem causality_le : F.causality.le U p q ↔ C.lt U p q ∨ F.Step U p q := Iff.rfl

variable {F}

/-- The leaf does not decrease along `≤`. -/
theorem leaf_le (h : F.causality.le U p q) : F.leaf p ≤ F.leaf q :=
  h.elim (fun h => (F.leaf_lt h).le) fun h => h.1.le

/-- On one leaf, `≤` is the leaf step. -/
theorem step_of_le (h : F.causality.le U p q) (hl : F.leaf p = F.leaf q) : F.Step U p q :=
  h.resolve_left fun h => (F.leaf_lt h).ne hl

variable (F)

/-- **Push-up**, for any `C` with leaves. -/
theorem causality_pushUp : F.causality.PushUp := by
  rw [Causality.pushUp_iff]
  intro U x y z
  exact ⟨fun h₁ h₂ => h₂.elim (C.lt_trans h₁) fun h₂ => h₂.lt_trans h₁,
    fun h₁ h₂ => h₁.elim (fun h₁ => C.lt_trans h₁ h₂) fun h₁ => h₁.trans_lt h₂⟩

/-- **Causal**, for any `C` with leaves. -/
theorem causality_isCausal : F.causality.IsCausal := by
  intro x y hxy hyx
  have hl := le_antisymm (leaf_le hxy) (leaf_le hyx)
  rcases step_iff.1 (step_of_le hxy hl) with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact h
  · rcases step_iff.1 (step_of_le hyx hl.symm) with ⟨h', -⟩ | ⟨-, h', -⟩
    · exact h'.symm
    · exact absurd (h.trans h') (lt_irrefl _)

variable {F}

theorem causality_chronalNeighbours (h : C.ChronalNeighbours) : F.causality.ChronalNeighbours := h

/-- Future one-connectedness reads the chronology only. -/
theorem causality_futureOneConnected (h : C.FutureOneConnected) :
    F.causality.FutureOneConnected := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  obtain ⟨Γ, hΓ⟩ := h p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  exact ⟨Γ, hΓ.continuousOn, hΓ.chronalCurveOn, hΓ.fix_zero, hΓ.fix_one, hΓ.eqOn_zero,
    hΓ.eqOn_one⟩

/-- **A causal curve with its two ends on one leaf is constant**: it stays on the leaf, where its
position is a causal curve of the rational line (`rationalLine_causalCurveOn_eq`). -/
theorem causality_causalCurveOn_eq {γ : ℝ → M} {s₀ s₁ : ℝ}
    (hγ : F.causality.CausalCurveOn W γ s₀ s₁) (hl : F.leaf (γ s₀) = F.leaf (γ s₁)) {s s' : ℝ}
    (hs : s ∈ Icc s₀ s₁) (hs' : s' ∈ Icc s₀ s₁) : γ s = γ s' := by
  have hconst : ∀ r ∈ Icc s₀ s₁, F.leaf (γ r) = F.leaf (γ s₀) := fun r hr =>
    le_antisymm ((leaf_le (hγ.le_of_le hr.1 hr.2 le_rfl)).trans hl.ge)
      (leaf_le (hγ.le_of_le le_rfl hr.1 hr.2))
  have hpos : rationalLine.CausalCurveOn (F.slice (F.leaf (γ s₀)) W) (fun r => F.pos (γ r))
      s₀ s₁ := by
    refine ⟨fun t ht => ?_, fun t ht N hN htN => ?_⟩
    · rw [mem_slice, ← hconst t ht, F.line_leaf_pos]
      exact hγ.mem t ht
    · let N' : Opens M := W ⊓ ⟨F.pos ⁻¹' N, N.isOpen.preimage F.continuous_pos⟩
      obtain ⟨l, u, hl, hu, hrel⟩ := hγ.rel t ht N' inf_le_left ⟨hγ.mem t ht, htN⟩
      refine ⟨l, u, hl, hu, fun a ha b hb h1 h2 h3 => ?_⟩
      have hst := (step_of_le (hrel a ha b hb h1 h2 h3)
        ((hconst a ha).trans (hconst b hb).symm)).2
      refine rationalLine.le_mono (fun z hz => ?_) hst
      have hz' : F.pos (F.line (F.leaf (γ a)) z) ∈ N := hz.2
      rwa [F.pos_line] at hz'
  exact ext_leaf_pos ((hconst s hs).trans (hconst s' hs').symm)
    (rationalLine_causalCurveOn_eq hpos hs hs')

variable (F)

/-- Two rational positions `a < b` on a leaf, the leaf between them inside `U`, are related
in `U`. -/
theorem causality_le_line {c : ℝ} {a b : ℚ} (hab : (a : ℝ) < b)
    (hU : ∀ s ∈ Icc (a : ℝ) b, F.line c s ∈ U) : F.causality.le U (F.line c a) (F.line c b) := by
  refine Or.inr (step_iff.2 (Or.inr ?_))
  simp only [F.leaf_line, F.pos_line]
  exact ⟨trivial, hab, ⟨a, rfl⟩, ⟨b, rfl⟩, hU⟩

/-- No causal curve joins two distinct points of a leaf, in any open set, over any segment. -/
theorem causality_not_exists_causalCurveOn (W : Opens M) {c a b s₀ s₁ : ℝ} (hab : a ≠ b)
    (h : s₀ ≤ s₁) :
    ¬ ∃ γ : ℝ → M, F.causality.CausalCurveOn W γ s₀ s₁ ∧ γ s₀ = F.line c a ∧
      γ s₁ = F.line c b := by
  rintro ⟨γ, hγ, h0, h1⟩
  have := causality_causalCurveOn_eq hγ (by rw [h0, h1, F.leaf_line, F.leaf_line])
    (left_mem_Icc.2 h) (right_mem_Icc.2 h)
  rw [h0, h1] at this
  exact hab (by rw [← F.pos_line c a, this, F.pos_line])

/-- **No non-empty open set is causally arc-connected as a spacetime.** -/
theorem causality_not_causallyArcConnectedOn (hp : p ∈ W) :
    ¬ F.causality.CausallyArcConnectedOn W := by
  intro h
  have hp' : F.pos p ∈ F.slice (F.leaf p) W := by rwa [mem_slice, F.line_leaf_pos]
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 ((F.slice (F.leaf p) W).isOpen.mem_nhds hp')
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (hl.trans hu)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn ha2
  refine F.causality_not_exists_causalCurveOn W (c := F.leaf p) hb1.ne zero_le_one
    ((h W le_rfl _ _).1.1 (F.causality_le_line hb1 fun s hs => ?_))
  exact hlu ⟨ha1.trans_le hs.1, hs.2.trans_lt hb2⟩

theorem causality_not_causallyArcConnected [Nonempty M] : ¬ F.causality.CausallyArcConnected :=
  fun h => F.causality_not_causallyArcConnectedOn (p := Classical.arbitrary M) (W := ⊤) trivial h

theorem causality_not_locallyCausallyArcConnected [Nonempty M] :
    ¬ F.causality.LocallyCausallyArcConnected := fun h =>
  let ⟨_, hV, _, hV'⟩ := h (Classical.arbitrary M) univ univ_mem
  F.causality_not_causallyArcConnectedOn hV hV'

/-- **Not causally compact**: the positions of the points of `J_M(line 0 0, line 0 1)` are the
rationals of `[0, 1]`, a set which is not closed. -/
theorem causality_not_causallyCompact : ¬ F.causality.CausallyCompact := by
  intro h
  have hcl := ((h (F.line 0 0) (F.line 0 1)).image F.continuous_pos).isClosed
  obtain ⟨v, hv, hv0, hv1⟩ := exists_irrational_btwn (show (0 : ℝ) < 1 by norm_num)
  have hsub : Ioo (0 : ℝ) 1 ∩ range ((↑) : ℚ → ℝ) ⊆
      F.pos '' F.causality.diamond ⊤ (F.line 0 0) (F.line 0 1) := by
    rintro _ ⟨⟨h0, h1⟩, q, rfl⟩
    refine ⟨F.line 0 q, Causality.mem_diamond.2 ⟨?_, ?_⟩, F.pos_line 0 q⟩
    · have := F.causality_le_line (U := ⊤) (c := 0) (a := 0) (b := q) (by simpa using h0)
        fun _ _ => trivial
      simpa using this
    · have := F.causality_le_line (U := ⊤) (c := 0) (a := q) (b := 1) (by simpa using h1)
        fun _ _ => trivial
      simpa using this
  obtain ⟨z, hz, hzv⟩ := hcl.closure_subset_iff.2 hsub
    (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo ⟨hv0, hv1⟩)
  obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
  have hl : F.leaf (F.line 0 0) = F.leaf z := le_antisymm (leaf_le h1)
    ((leaf_le h2).trans (by rw [F.leaf_line, F.leaf_line]))
  rcases step_iff.1 (step_of_le h1 hl) with ⟨h, -⟩ | ⟨-, -, -, hr, -⟩
  · rw [← hzv, ← h, F.pos_line] at hv0
    exact lt_irrefl _ hv0
  · exact hv (hzv ▸ hr)

end JumpLeaves

/-! ## Two instances -/

/-- A segment with one end moved a little stays in an open set, in a normed space
(`Causal.eventually_segment_subset_of_isOpen` is the case of `ℝ × ℝ`). -/
theorem eventually_segment_subset_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} (hO : IsOpen O) {a b : E} (h : segment ℝ a b ⊆ O) :
    ∀ᶠ b' in 𝓝 b, segment ℝ a b' ⊆ O := by
  have hK : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hth⟩ := hK.exists_thickening_subset_open hO h
  filter_upwards [Metric.ball_mem_nhds b hδ] with b' hb'
  rintro w ⟨s, t, hs, ht, hst, rfl⟩
  refine hth (Metric.mem_thickening_iff.2 ⟨s • a + t • b, ⟨s, t, hs, ht, hst, rfl⟩, ?_⟩)
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg ht]
  exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt hb'

/-- Moving a point a little along the time axis: `z + (s, 0)` tends to `z` as `s` tends to `0`. -/
theorem tendsto_add_time {E : Type*} [NormedAddCommGroup E] (z : ℝ × E) :
    Tendsto (fun s : ℝ => z + ((s, 0) : ℝ × E)) (𝓝 0) (𝓝 z) := by
  have : Continuous fun s : ℝ => z + ((s, 0) : ℝ × E) := by fun_prop
  simpa [Prod.mk_zero_zero] using this.tendsto 0

/-! ### Galileo's curve form with rational jumps at constant time -/

/-- The leaves of `galileoCurve 1` at constant time. `≪_U` absorbs a horizontal segment of `U`: its
end is moved a little in time. -/
def galileoLeaves : JumpLeaves (galileoCurve 1) where
  leaf p := p.1
  pos p := p.2 0
  line c s := (c, fun _ => s)
  continuous_pos := by fun_prop
  continuous_line c := by fun_prop
  line_leaf_pos p := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])
  leaf_line _ _ := rfl
  pos_line _ _ := rfl
  leaf_lt h := galileoCurve_lt_fst h
  push {U c a b r} hab hU h := by
    have hseg : segment ℝ ((c, fun _ => a) : ℝ × (Fin 1 → ℝ)) (c, fun _ => b) ⊆ U := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      have e : s • ((c, fun _ => a) : ℝ × (Fin 1 → ℝ)) + t • (c, fun _ => b) =
          (c, fun _ => s • a + t • b) :=
        Prod.ext (by simp [← add_mul, hst]) (by ext; simp)
      rw [e]
      exact hU _ (convex_Icc a b (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
        hs ht hst)
    have h1 := (tendsto_add_time _).eventually (eventually_segment_subset_right U.isOpen hseg)
    have h2 := (tendsto_add_time _).eventually
      (((galileoCurve 1).isOpen_lt_left U r).mem_nhds h)
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hs' : 0 < s := hs
    exact (galileoCurve 1).lt_trans
      (galileoCurve_lt_of_segment_subset (by simpa using hs') h1) h2
  pull {U c a b r} hab hU h := by
    have hseg : segment ℝ ((c, fun _ => b) : ℝ × (Fin 1 → ℝ)) (c, fun _ => a) ⊆ U := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      have e : s • ((c, fun _ => b) : ℝ × (Fin 1 → ℝ)) + t • (c, fun _ => a) =
          (c, fun _ => s • b + t • a) :=
        Prod.ext (by simp [← add_mul, hst]) (by ext; simp)
      rw [e]
      exact hU _ (convex_Icc a b (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le)
        hs ht hst)
    have h1 := (tendsto_add_time _).eventually (eventually_segment_subset_right U.isOpen hseg)
    have h2 := (tendsto_add_time _).eventually
      (((galileoCurve 1).isOpen_lt_right U r).mem_nhds h)
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hs' : s < 0 := hs
    exact (galileoCurve 1).lt_trans h2
      (galileoCurve_lt_of_segment_subset (by simpa using hs') (by rwa [segment_symm]))

/-- **Galileo's curve form with rational jumps** on `ℝ × ℝ¹`, coordinates `(t, x)`: `≪_U` is that of
`galileoCurve 1`; `p ≤_U q` iff `p ≪_U q`, or `p = q ∈ U`, or `p`, `q` have the same time and
rational `x p < x q`, the segment between them inside `U` (`galileoJump_le`). -/
def galileoJump : Causality (ℝ × (Fin 1 → ℝ)) := galileoLeaves.causality

section Galileo

variable {U W : Opens (ℝ × (Fin 1 → ℝ))} {p q : ℝ × (Fin 1 → ℝ)}

theorem galileoJump_lt : galileoJump.lt U p q ↔ galileoCurveLt 1 U p q := Iff.rfl

theorem galileoJump_le : galileoJump.le U p q ↔ galileoCurveLt 1 U p q ∨ (p = q ∧ p ∈ U) ∨
    (p.1 = q.1 ∧ p.2 0 < q.2 0 ∧ p.2 0 ∈ range ((↑) : ℚ → ℝ) ∧ q.2 0 ∈ range ((↑) : ℚ → ℝ) ∧
      ∀ s ∈ Icc (p.2 0) (q.2 0), ((p.1, fun _ => s) : ℝ × (Fin 1 → ℝ)) ∈ U) :=
  or_congr Iff.rfl JumpLeaves.step_iff

/-- The causal relation of `galileoCurve 1` is contained in that of `galileoJump`. -/
theorem galileoCurve_le_imp_galileoJump (h : (galileoCurve 1).le U p q) : galileoJump.le U p q :=
  galileoJump_le.2 (h.imp id Or.inl)

/-- `≪` is realised by chronal curves, in every open set: only the causal half of
`def:causal_arc_connectedness` fails. -/
theorem galileoJump_lt_iff_exists_chronalCurveOn : galileoJump.lt U p q ↔
    ∃ γ : ℝ → ℝ × (Fin 1 → ℝ), galileoJump.ChronalCurveOn U γ 0 1 ∧ γ 0 = p ∧ γ 1 = q :=
  (galileoCurve_causallyArcConnected U le_top p q).2

/-- `(0, 0) ≤_M (0, 1)`, by one rational jump. -/
theorem galileoJump_le_zero_one :
    galileoJump.le ⊤ ((0 : ℝ), fun _ => (0 : ℝ)) ((0 : ℝ), fun _ => (1 : ℝ)) :=
  galileoJump_le.2 (Or.inr (Or.inr ⟨rfl, zero_lt_one, ⟨0, Rat.cast_zero⟩, ⟨1, Rat.cast_one⟩,
    fun _ _ => trivial⟩))

/-- **No time function**: `(0, 0) ≤ (0, 1) ≪ (s, 0)` for every `s > 0`. -/
theorem galileoJump_not_hasTimeFunction : ¬ galileoJump.HasTimeFunction := by
  rintro ⟨T, hT, hmono⟩
  let o : ℝ × (Fin 1 → ℝ) := (0, fun _ => 0)
  let e : ℝ × (Fin 1 → ℝ) := (0, fun _ => 1)
  have h1 : T o < T e := by
    refine hmono _ _ ?_ fun h => ?_
    · exact galileoJump_le_zero_one
    · have := congrFun (congrArg Prod.snd h) 0
      simp [o, e] at this
  have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), T (o + ((s, 0) : ℝ × (Fin 1 → ℝ))) < T e :=
    (tendsto_add_time o).eventually ((isOpen_lt hT continuous_const).mem_nhds h1)
  obtain ⟨s, h2, hs⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs' : 0 < s := hs
  have hlt : galileoJump.lt ⊤ e (o + ((s, 0) : ℝ × (Fin 1 → ℝ))) :=
    galileoCurve_lt_top.2 (by simpa [o, e] using hs')
  refine lt_asymm h2 (hmono _ _ (galileoJump.le_of_lt hlt) fun h => ?_)
  have := congrArg Prod.fst h
  simp [o, e] at this
  exact hs'.ne this

/-- No non-empty open set is strongly causal as a spacetime: its diamonds contain those of
`galileoCurve 1` (`galileoCurve_not_stronglyCausalOn`). -/
theorem galileoJump_not_stronglyCausalOn (hW : (W : Set (ℝ × (Fin 1 → ℝ))).Nonempty) :
    ¬ galileoJump.StronglyCausalOn W := by
  intro h
  refine galileoCurve_not_stronglyCausalOn le_rfl hW fun p hp N hN => ?_
  obtain ⟨V, hV, hVN, hVW, hVc⟩ := h p hp N hN
  refine ⟨V, hV, hVN, hVW, fun a ha b hb z hz => hVc a ha b hb ?_⟩
  obtain ⟨h1, h2⟩ := Causality.mem_diamond.1 hz
  exact Causality.mem_diamond.2
    ⟨galileoCurve_le_imp_galileoJump h1, galileoCurve_le_imp_galileoJump h2⟩

theorem galileoJump_not_locallyStronglyCausal : ¬ galileoJump.LocallyStronglyCausal := fun h =>
  let ⟨_, hW, hW'⟩ := h 0
  galileoJump_not_stronglyCausalOn ⟨0, hW⟩ hW'

/-- **`(0, 0) ≤_M (0, 1)`, and no causal curve joins them**, in any open set, over any segment. -/
theorem galileoJump_zero_one_separates :
    galileoJump.le ⊤ (0, fun _ => 0) (0, fun _ => 1) ∧
      ∀ (W : Opens (ℝ × (Fin 1 → ℝ))) (s₀ s₁ : ℝ), s₀ ≤ s₁ →
        ¬ ∃ γ : ℝ → ℝ × (Fin 1 → ℝ), galileoJump.CausalCurveOn W γ s₀ s₁ ∧
          γ s₀ = (0, fun _ => 0) ∧ γ s₁ = (0, fun _ => 1) := by
  exact ⟨galileoJump_le_zero_one, fun W _ _ h =>
    galileoLeaves.causality_not_exists_causalCurveOn W (c := 0) zero_ne_one h⟩

/-- **Galileo's curve form with rational jumps, conjoined for the ladder.** It has every
causality-sort node but seven: causally arc-connected, a time function, strongly causal (locally,
and in both forms), causally compact, globally hyperbolic. -/
theorem galileoJump_separates :
    galileoJump.CausallyPlain ∧ galileoJump.AbsolutelyMinimal ∧ galileoJump.PushUp ∧
      galileoJump.LocallyPushUp ∧ galileoJump.CausallyOpen ∧ galileoJump.CausallyOpenFuture ∧
      galileoJump.LocallyCausallyOpen ∧ galileoJump.LocallyCausallyOpenFuture ∧
      galileoJump.Tarentin ∧ galileoJump.ChronalNeighbours ∧
      galileoJump.HasChronalNeighbourEverywhere ∧ galileoJump.StronglyTarentinFuture ∧
      galileoJump.IsCausal ∧ galileoJump.FutureOneConnected ∧ galileoJump.CurvesExtend ∧
      ¬ galileoJump.CausallyArcConnected ∧ ¬ galileoJump.LocallyCausallyArcConnected ∧
      ¬ galileoJump.HasTimeFunction ∧ ¬ galileoJump.LocallyStronglyCausal ∧
      ¬ galileoJump.StronglyCausal ∧ ¬ galileoJump.StronglyCausalOpen ∧
      ¬ galileoJump.CausallyCompact ∧ ¬ galileoJump.GloballyHyperbolic := by
  have hPU : galileoJump.PushUp := galileoLeaves.causality_pushUp
  have hCN : galileoJump.ChronalNeighbours :=
    JumpLeaves.causality_chronalNeighbours galileoCurve_chronalNeighbours
  have hCO : galileoJump.CausallyOpen := by causal_ladder
  have hNSC : ¬ galileoJump.StronglyCausal := fun h =>
    galileoJump_not_locallyStronglyCausal (by causal_ladder)
  have hNCC : ¬ galileoJump.CausallyCompact := galileoLeaves.causality_not_causallyCompact
  exact ⟨by causal_ladder, galileoJump.absolutelyMinimal, hPU, by causal_ladder, hCO,
    by causal_ladder, by causal_ladder, by causal_ladder, by causal_ladder, hCN, by causal_ladder,
    by causal_ladder, galileoLeaves.causality_isCausal,
    JumpLeaves.causality_futureOneConnected galileoCurve_futureOneConnected,
    galileoJump.curvesExtend_of_t1_secondCountable,
    galileoLeaves.causality_not_causallyArcConnected,
    galileoLeaves.causality_not_locallyCausallyArcConnected, galileoJump_not_hasTimeFunction,
    galileoJump_not_locallyStronglyCausal, hNSC, fun h => hNSC (by causal_ladder), hNCC,
    fun h => hNCC (by causal_ladder)⟩

end Galileo

/-! ### The plane with rational jumps along one null direction -/

section Null

variable {U W : Opens (ℝ × ℝ)} {p q : ℝ × ℝ}

/-- The leaves of the rational-jump plane's chronology along the null direction `(1, 1)`: `t − x`
constant, position `t`. `≪_U` absorbs a null segment of `U`: its end is moved a little in time. -/
def nullLeaves : JumpLeaves rationalJumpPlane where
  leaf p := p.1 - p.2
  pos p := p.1
  line c s := (s, s - c)
  continuous_pos := by fun_prop
  continuous_line c := by fun_prop
  line_leaf_pos p := Prod.ext rfl (by simp)
  leaf_line _ _ := by simp
  pos_line _ _ := rfl
  leaf_lt h := by linarith [(rationalJumpPlane_lt_imp h).2]
  push {U c a b r} hab hU h := by
    have hseg : segment ℝ ((a, a - c) : ℝ × ℝ) (b, b - c) ⊆ U := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      have e : s • ((a, a - c) : ℝ × ℝ) + t • (b, b - c) =
          (s • a + t • b, s • a + t • b - c) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, true_and]
        linear_combination (-c) * hst
      rw [e]
      exact hU _ (convex_Icc a b (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
        hs ht hst)
    have h1 := (tendsto_add_time _).eventually (eventually_segment_subset_right U.isOpen hseg)
    have h2 := (tendsto_add_time _).eventually
      ((rationalJumpPlane.isOpen_lt_left U r).mem_nhds h)
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have hs' : 0 < s := hs
    refine rationalJumpPlane.lt_trans (TransGen.single ⟨⟨?_, ?_⟩, h1⟩) h2 <;>
      simp only [Prod.mk_add_mk, add_zero] <;> linarith
  pull {U c a b r} hab hU h := by
    have hseg : segment ℝ ((b, b - c) : ℝ × ℝ) (a, a - c) ⊆ U := by
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      have e : s • ((b, b - c) : ℝ × ℝ) + t • (a, a - c) =
          (s • b + t • a, s • b + t • a - c) := by
        simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq, true_and]
        linear_combination (-c) * hst
      rw [e]
      exact hU _ (convex_Icc a b (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le)
        hs ht hst)
    have h1 := (tendsto_add_time _).eventually (eventually_segment_subset_right U.isOpen hseg)
    have h2 := (tendsto_add_time _).eventually
      ((rationalJumpPlane.isOpen_lt_right U r).mem_nhds h)
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have hs' : s < 0 := hs
    refine rationalJumpPlane.lt_trans h2
      (TransGen.single ⟨⟨?_, ?_⟩, by rwa [segment_symm]⟩) <;>
      simp only [Prod.mk_add_mk, add_zero] <;> linarith

/-- **The null-jump plane** on `ℝ^{1+1}`, coordinates `(t, x)`: `≪_U` is the chronology of
`rationalJumpPlane` (chains of timelike segments of `U`); `p ≤_U q` iff `p ≪_U q`, or
`p = q ∈ U`, or `q` is reached from `p` by a segment of `U` along `(1, 1)` between rational times
(`nullJumpPlane_le`). -/
def nullJumpPlane : Causality (ℝ × ℝ) := nullLeaves.causality

theorem nullJumpPlane_lt :
    nullJumpPlane.lt U p q ↔ TransGen (rationalJumpChronalStep U) p q := Iff.rfl

theorem nullJumpPlane_le : nullJumpPlane.le U p q ↔
    TransGen (rationalJumpChronalStep U) p q ∨ (p = q ∧ p ∈ U) ∨
    (p.1 - p.2 = q.1 - q.2 ∧ p.1 < q.1 ∧ p.1 ∈ range ((↑) : ℚ → ℝ) ∧
      q.1 ∈ range ((↑) : ℚ → ℝ) ∧ ∀ s ∈ Icc p.1 q.1, ((s, s - (p.1 - p.2)) : ℝ × ℝ) ∈ U) :=
  or_congr Iff.rfl JumpLeaves.step_iff

/-- Along `≤`: `p = q`, or `t` increases strictly; `t − x` and `t + x` do not decrease. -/
theorem nullJumpPlane_le_imp (h : nullJumpPlane.le U p q) :
    (p = q ∨ p.1 < q.1) ∧ p.1 - p.2 ≤ q.1 - q.2 ∧ p.1 + p.2 ≤ q.1 + q.2 := by
  rcases nullJumpPlane_le.1 h with h | ⟨rfl, -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨h1, h2⟩ := rationalJumpPlane_lt_imp h
    exact ⟨Or.inr (by linarith), by linarith, by linarith⟩
  · exact ⟨Or.inl rfl, le_rfl, le_rfl⟩
  · exact ⟨Or.inr h2, h1.le, by linarith⟩

/-- **A time function**: `t`. -/
theorem nullJumpPlane_hasTimeFunction : nullJumpPlane.HasTimeFunction :=
  ⟨Prod.fst, continuous_fst, fun _ _ h hne => (nullJumpPlane_le_imp h).1.resolve_left hne⟩

/-- **Strongly causal, with open causally convex neighbourhoods**: small open boxes in the
coordinates `t − x` and `t + x`. -/
theorem nullJumpPlane_stronglyCausalOpen : nullJumpPlane.StronglyCausalOpen := by
  intro p N hN
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN
  let B : Set (ℝ × ℝ) := {z | p.1 - p.2 - ρ / 2 < z.1 - z.2} ∩ {z | z.1 - z.2 < p.1 - p.2 + ρ / 2} ∩
    {z | p.1 + p.2 - ρ / 2 < z.1 + z.2} ∩ {z | z.1 + z.2 < p.1 + p.2 + ρ / 2}
  have hB : IsOpen B :=
    (((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
      (isOpen_lt (by fun_prop) (by fun_prop))).inter (isOpen_lt (by fun_prop) (by fun_prop))
  refine ⟨⟨B, hB⟩, ?_, ?_, fun _ _ => trivial, ?_⟩
  · show p ∈ B
    simp only [B, mem_inter_iff, mem_setOf_eq]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
  · rintro z ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    simp only [mem_setOf_eq] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro a ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ b ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ z hz
    obtain ⟨haz, hzb⟩ := Causality.mem_diamond.1 hz
    obtain ⟨-, h1, h2⟩ := nullJumpPlane_le_imp haz
    obtain ⟨-, h3, h4⟩ := nullJumpPlane_le_imp hzb
    simp only [mem_setOf_eq] at a1 a2 a3 a4 b1 b2 b3 b4
    show z ∈ B
    simp only [B, mem_inter_iff, mem_setOf_eq]
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩

/-- A continuous map of `[a, b]` into `W` whose displacements are all future timelike is a chronal
curve of `W` for the chronology of the rational-jump plane. -/
theorem rationalJumpPlane_chronalCurveOn_of_continuousOn {c : ℝ → ℝ × ℝ} {a b : ℝ}
    (hcont : ContinuousOn c (Icc a b)) (hmaps : MapsTo c (Icc a b) W)
    (hm : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s < s' → RationalJumpChronal (c s) (c s')) :
    rationalJumpPlane.ChronalCurveOn W c a b := by
  refine ⟨fun t ht => hmaps ht, fun t ht N hN htN => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 N.isOpen (c t) htN
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.1 (hcont t ht) ε hε
  refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 => ?_⟩
  have hd1 : dist s t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hd2 : dist s' t < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  exact TransGen.single ⟨hm s hs s' hs' h2,
    ((convex_ball (c t) ε).segment_subset (hδc hs hd1) (hδc hs' hd2)).trans hball⟩

/-- `≪` is realised by chronal curves, in every open set: only the causal half of
`def:causal_arc_connectedness` fails. -/
theorem nullJumpPlane_lt_iff_exists_chronalCurveOn : nullJumpPlane.lt U p q ↔
    ∃ γ : ℝ → ℝ × ℝ, nullJumpPlane.ChronalCurveOn U γ 0 1 ∧ γ 0 = p ∧ γ 1 = q := by
  constructor
  · intro h
    refine CurveOn.exists_of_transGen nullJumpPlane.isRelFamily_lt (fun a b hab => ?_)
      (nullJumpPlane_lt.1 h)
    refine ⟨fun s => a + s • (b - a), ?_, by simp, by simp⟩
    refine rationalJumpPlane_chronalCurveOn_of_continuousOn (by fun_prop) (fun s hs => hab.2 ?_)
      fun s _ s' _ hss => hab.1.sub hss
    rw [segment_eq_image']
    exact ⟨s, hs, rfl⟩
  · rintro ⟨γ, hγ, rfl, rfl⟩
    exact hγ.lt_of_lt le_rfl zero_lt_one le_rfl

/-- The chronology of the rational-jump plane is future one-connected: convex combinations of
chronal curves. -/
theorem rationalJumpPlane_futureOneConnected : rationalJumpPlane.FutureOneConnected := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  have c₀ := CurveOn.continuousOn rationalJumpPlane.isRelFamily_lt h₀
  have c₁ := CurveOn.continuousOn rationalJumpPlane.isRelFamily_lt h₁
  refine ⟨fun t s => (1 - t) • γ₀ s + t • γ₁ s, ?_, fun t ht => ?_, fun t _ => ?_, fun t _ => ?_,
    fun s _ => ?_, fun s _ => ?_⟩
  · have hc : ContinuousOn (fun x : ℝ × ℝ => (1 - x.1) • γ₀ x.2 + x.1 • γ₁ x.2)
        (Icc 0 1 ×ˢ Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_fst).smul
        (c₀.comp continuousOn_snd fun x hx => hx.2)).add
        (continuousOn_fst.smul (c₁.comp continuousOn_snd fun x hx => hx.2))
    exact hc
  · refine rationalJumpPlane_chronalCurveOn_of_continuousOn ((continuousOn_const.smul c₀).add
      (continuousOn_const.smul c₁)) (fun _ _ => trivial) fun s hs s' hs' h => ?_
    obtain ⟨a1, a2⟩ := rationalJumpPlane_lt_imp (h₀.lt_of_lt hs.1 h hs'.2)
    obtain ⟨b1, b2⟩ := rationalJumpPlane_lt_imp (h₁.lt_of_lt hs.1 h hs'.2)
    have key : ∀ A B : ℝ, 0 < A → 0 < B → 0 < (1 - t) * A + t * B := fun A B hA hB => by
      rcases ht.2.lt_or_eq with ht1 | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 ht1) hA) (mul_nonneg ht.1 hB.le)
      · simpa using hB
    have k1 := key _ _ (sub_pos.2 a1) (sub_pos.2 b1)
    have k2 := key _ _ (sub_pos.2 a2) (sub_pos.2 b2)
    simp only [RationalJumpChronal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> linarith
  · show (1 - t) • γ₀ 0 + t • γ₁ 0 = γ₀ 0
    rw [hp₁, ← hp₀, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - t) • γ₀ 1 + t • γ₁ 1 = γ₀ 1
    rw [hq₁, ← hq₀, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - 0) • γ₀ s + (0 : ℝ) • γ₁ s = γ₀ s
    simp
  · show (1 - 1) • γ₀ s + (1 : ℝ) • γ₁ s = γ₁ s
    simp

/-- **The rational-jump plane with future one-connectedness, conjoined for the ladder**: the twelve
nodes of `rationalJumpPlane_separates` and `FutureOneConnected` hold, and push-up, local push-up,
causal plainness and causal arc-connectedness fail. -/
theorem rationalJumpPlane_separates_futureOneConnected :
    rationalJumpPlane.FutureOneConnected ∧ rationalJumpPlane.ChronalNeighbours ∧
      rationalJumpPlane.AbsolutelyMinimal ∧ rationalJumpPlane.Tarentin ∧
      rationalJumpPlane.CausallyOpen ∧ rationalJumpPlane.CausallyOpenFuture ∧
      rationalJumpPlane.LocallyCausallyOpen ∧ rationalJumpPlane.LocallyCausallyOpenFuture ∧
      rationalJumpPlane.IsCausal ∧ rationalJumpPlane.StronglyCausalOpen ∧
      rationalJumpPlane.StronglyCausal ∧ rationalJumpPlane.HasTimeFunction ∧
      rationalJumpPlane.CurvesExtend ∧ ¬ rationalJumpPlane.CausallyArcConnected ∧
      ¬ rationalJumpPlane.PushUp ∧ ¬ rationalJumpPlane.LocallyPushUp ∧
      ¬ rationalJumpPlane.CausallyPlain := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -, -⟩ :=
    rationalJumpPlane_separates
  exact ⟨rationalJumpPlane_futureOneConnected, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16⟩

/-- **`(0, 0) ≤_M (1, 1)`, and no causal curve joins them**, in any open set, over any segment. -/
theorem nullJumpPlane_zero_one_separates :
    nullJumpPlane.le ⊤ (0, 0) (1, 1) ∧ ∀ (W : Opens (ℝ × ℝ)) (s₀ s₁ : ℝ), s₀ ≤ s₁ →
      ¬ ∃ γ : ℝ → ℝ × ℝ, nullJumpPlane.CausalCurveOn W γ s₀ s₁ ∧ γ s₀ = (0, 0) ∧
        γ s₁ = (1, 1) := by
  refine ⟨nullJumpPlane_le.2 (Or.inr (Or.inr ⟨by norm_num, zero_lt_one, ⟨0, Rat.cast_zero⟩,
    ⟨1, Rat.cast_one⟩, fun _ _ => trivial⟩)), fun W s₀ s₁ h => ?_⟩
  rintro ⟨γ, hγ, h0, h1⟩
  exact nullLeaves.causality_not_exists_causalCurveOn W (c := 0) (zero_ne_one (α := ℝ)) h
    ⟨γ, hγ, h0.trans (by simp [nullLeaves]), h1.trans (by simp [nullLeaves])⟩

/-- **The null-jump plane, conjoined for the ladder.** It has every causality-sort node but three:
causally arc-connected, causally compact, globally hyperbolic. -/
theorem nullJumpPlane_separates :
    nullJumpPlane.CausallyPlain ∧ nullJumpPlane.AbsolutelyMinimal ∧ nullJumpPlane.PushUp ∧
      nullJumpPlane.LocallyPushUp ∧ nullJumpPlane.CausallyOpen ∧
      nullJumpPlane.CausallyOpenFuture ∧ nullJumpPlane.LocallyCausallyOpen ∧
      nullJumpPlane.LocallyCausallyOpenFuture ∧ nullJumpPlane.Tarentin ∧
      nullJumpPlane.ChronalNeighbours ∧ nullJumpPlane.HasChronalNeighbourEverywhere ∧
      nullJumpPlane.StronglyTarentinFuture ∧ nullJumpPlane.IsCausal ∧
      nullJumpPlane.StronglyCausalOpen ∧ nullJumpPlane.StronglyCausal ∧
      nullJumpPlane.LocallyStronglyCausal ∧ nullJumpPlane.HasTimeFunction ∧
      nullJumpPlane.CurvesExtend ∧ nullJumpPlane.FutureOneConnected ∧
      ¬ nullJumpPlane.CausallyArcConnected ∧ ¬ nullJumpPlane.LocallyCausallyArcConnected ∧
      ¬ nullJumpPlane.CausallyCompact ∧ ¬ nullJumpPlane.GloballyHyperbolic := by
  have hPU : nullJumpPlane.PushUp := nullLeaves.causality_pushUp
  have hCN : nullJumpPlane.ChronalNeighbours :=
    JumpLeaves.causality_chronalNeighbours rationalJumpPlane_chronalNeighbours
  have hTF : nullJumpPlane.HasTimeFunction := nullJumpPlane_hasTimeFunction
  have hSCO : nullJumpPlane.StronglyCausalOpen := nullJumpPlane_stronglyCausalOpen
  have hSC : nullJumpPlane.StronglyCausal := by causal_ladder
  have hCO : nullJumpPlane.CausallyOpen := by causal_ladder
  have hNCC : ¬ nullJumpPlane.CausallyCompact := nullLeaves.causality_not_causallyCompact
  exact ⟨by causal_ladder, nullJumpPlane.absolutelyMinimal, hPU, by causal_ladder, hCO,
    by causal_ladder, by causal_ladder, by causal_ladder, by causal_ladder, hCN, by causal_ladder,
    by causal_ladder, by causal_ladder, hSCO, hSC, by causal_ladder, hTF, by causal_ladder,
    JumpLeaves.causality_futureOneConnected rationalJumpPlane_futureOneConnected,
    nullLeaves.causality_not_causallyArcConnected,
    nullLeaves.causality_not_locallyCausallyArcConnected, hNCC, fun h => hNCC (by causal_ladder)⟩

/-- **Causal plainness does not give causal arc-connectedness**, even with a time function and
strong causality. -/
theorem not_causallyArcConnected_of_causallyPlain_bare :
    ¬ ∀ C : Causality (ℝ × ℝ), C.CausallyPlain → C.StronglyCausalOpen → C.HasTimeFunction →
      C.CausallyArcConnected := fun h =>
  nullLeaves.causality_not_causallyArcConnected
    (h nullJumpPlane nullJumpPlane_separates.1 nullJumpPlane_stronglyCausalOpen
      nullJumpPlane_hasTimeFunction)

end Null

end Causal
