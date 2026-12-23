import Causal.DiamondConfinement
import Causal.CBG.SingularPast
import Causal.CurvesExtendSecondCountable
import Causal.Ers464WithoutArc
import Causal.LadderLocal
import Causal.NestedTransfer
import Causal.TimelikeHomotopy

/-!
# The timelike line without the chronology of one point: globally hyperbolic, gluing, not causally arc-connected

No label of `ETT.tex` is certified here. Programme targets `T-abs-gluing-retype-dens` (its audit) and
`T-abs-minimal-not-arc-connected` (`programme/roadmap.toml`; layer 1). ETT-layer imports only, no
model, no metric notion.

> The ladder's header states the want: one that is causally plain, or has compact diamonds, and is
> not causally arc-connected. (`programme/roadmap.toml`, `T-abs-minimal-not-arc-connected`)

**The witness** (`puncturedChronology`). On `ℝ`, `≤_U` is the timelike line's: `x ≤ y` and
`[x, y] ⊆ U`. And `x ≪_U y` iff `x < y`, `[x, y] ⊆ U`, `x ≠ 0` and `y ≠ 0`. So `0` has no chronology.

* **It glues** (`puncturedChronologyPre_glues`), on every open set. A relation `x ≪_U y` is a chain of
  small ones whose points avoid `0`; the segment from `x` to `y` may cross `0`.
* **Its chronal curves avoid `0`** (`puncturedChronology_chronalCurveOn_iff`): they are the timelike
  line's which do not take the value `0`. So no chronal curve goes from `-1` to `1`, while
  `-1 ≪ 1`, and causal arc-connectedness fails in its chronal half. The causal half holds.
* **`puncturedChronology_separates`** decides the 22 causality-sort nodes of the ladder on it: 15 hold,
  and 7 fail. In a globally hyperbolic, tarentin causality that glues, on a Hausdorff second countable
  space, causal arc-connectedness can fail.

## Hypothesis checklist

| node | here |
|---|---|
| `globally_hyperbolic`, `causally_compact`, `is_causal`, `tarentin`, `strongly_causal`, `strongly_causal_open`, `locally_strongly_causal`, `time_function`, `curves_extend` | ✓ hold |
| `absolutely_minimal`, and `Glues` | ✓ hold |
| `causally_open`, `causally_open_future`, `locally_causally_open`, `locally_causally_open_future` | ✓ hold: they read `≤` only |
| `future_one_connected`, on every open set | ✓ holds |
| `causally_arc_connected`, `causally_plain`, `push_up`, `locally_push_up`, `chronal_neighbours`, `has_chronal_neighbour`, `strongly_tarentin_future` | ✗ fail, all at `0` |

## SCOPE (disclosed)

* **`causally_plain ⇒ causally_arc_connected` is not decided by it**: it is not causally plain
  (`Int J⁺(0) = ]0, +∞[` and `I⁺(0) = ∅`), nor has it push-up. Under gluing that pair stays open.
* It is a causality in the reading of DEC-167. It is no Lorentzian spacetime.
* The precausality `puncturedChronologyPre` and its gluing come first, then the causality.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology
open Relation (TransGen)

/-! ### The precausality and its gluing -/

/-- **The timelike line without the chronology of `0`**, as a precausality. -/
def puncturedChronologyPre : Precausality ℝ where
  le := timelikeLine.le
  lt U x y := timelikeLine.lt U x y ∧ x ≠ 0 ∧ y ≠ 0
  le_mem_left h := timelikeLine.le_mem_left h
  le_mem_right h := timelikeLine.le_mem_right h
  lt_mem_left h := timelikeLine.lt_mem_left h.1
  lt_mem_right h := timelikeLine.lt_mem_right h.1
  le_refl h := timelikeLine.le_refl h
  le_trans h h' := timelikeLine.le_trans h h'
  lt_trans h h' := ⟨timelikeLine.lt_trans h.1 h'.1, h.2.1, h'.2.2⟩
  le_mono h _ _ h' := timelikeLine.le_mono h h'
  lt_mono h _ _ h' := ⟨timelikeLine.lt_mono h h'.1, h'.2⟩

/-- A point other than `0` between two reals. -/
private theorem exists_between_ne_zero {x y : ℝ} (hxy : x < y) : ∃ z, x < z ∧ z < y ∧ z ≠ 0 := by
  by_cases h0 : (x + y) / 2 = 0
  · exact ⟨(x + (x + y) / 2) / 2, by linarith, by linarith, fun h => by linarith⟩
  · exact ⟨(x + y) / 2, by linarith, by linarith, h0⟩

/-- **Chains which avoid `0`**: a transitive relation which holds between the points other than `0`
close to each point of `[a, b]` holds between `a` and `b`, if both are other than `0`. -/
private theorem rel_of_locally_ne_zero {R : ℝ → ℝ → Prop} (hR : ∀ {x y z}, R x y → R y z → R x z)
    {a b : ℝ} (hab : a < b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (h : ∀ t ∈ Icc a b, ∃ l u, l < t ∧ t < u ∧ ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, l < s → s < s' →
      s' < u → s ≠ 0 → s' ≠ 0 → R s s') : R a b := by
  let A : Set ℝ := {t | t ∈ Ioc a b ∧ ∀ s ∈ Ioc a t, s ≠ 0 → R a s}
  obtain ⟨l0, u0, hl0, hu0, h0⟩ := h a ⟨le_rfl, hab.le⟩
  obtain ⟨t1, ht1, ht1', -⟩ := exists_between_ne_zero (lt_min hu0 hab)
  have hA1 : t1 ∈ A := ⟨⟨ht1, (ht1'.trans_le (min_le_right _ _)).le⟩, fun s hs hs0 =>
    h0 a ⟨le_rfl, hab.le⟩ s ⟨hs.1.le, hs.2.trans (ht1'.trans_le (min_le_right _ _)).le⟩ hl0 hs.1
      (hs.2.trans_lt (ht1'.trans_le (min_le_left _ _))) ha0 hs0⟩
  have hbdd : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set c := sSup A
  have hac : a < c := ht1.trans_le (le_csSup hbdd hA1)
  have hcb : c ≤ b := csSup_le ⟨_, hA1⟩ fun t ht => ht.1.2
  obtain ⟨l, u, hl, hu, hrel⟩ := h c ⟨hac.le, hcb⟩
  have below : ∀ s, a < s → s < c → s ≠ 0 → R a s := by
    intro s hs hsc hs0
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨_, hA1⟩ hsc
    exact ht.2 s ⟨hs, hst.le⟩ hs0
  obtain ⟨d, hd1, hd2, hd0⟩ := exists_between_ne_zero (max_lt hac hl)
  have had := (le_max_left a l).trans_lt hd1
  have near : ∀ s, d < s → s < u → s ≤ b → s ≠ 0 → R a s := fun s h1 h2 h3 h4 =>
    hR (below d had hd2 hd0) (hrel d ⟨had.le, hd2.le.trans hcb⟩ s ⟨(had.trans h1).le, h3⟩
      ((le_max_right a l).trans_lt hd1) h1 h2 hd0 h4)
  by_cases hcb' : c = b
  · exact near b (hcb' ▸ hd2) (hcb' ▸ hu) le_rfl hb0
  · exfalso
    obtain ⟨e, he1, he2, -⟩ := exists_between_ne_zero (lt_min hu (lt_of_le_of_ne hcb hcb'))
    have heA : e ∈ A := ⟨⟨hac.trans he1, (he2.trans_le (min_le_right _ _)).le⟩, fun s hs hs0 => by
      rcases le_or_gt s d with h' | h'
      · exact below s hs.1 (h'.trans_lt hd2) hs0
      · exact near s h' (hs.2.trans_lt (he2.trans_le (min_le_left _ _)))
          (hs.2.trans (he2.trans_le (min_le_right _ _)).le) hs0⟩
    exact absurd (le_csSup hbdd heA) (not_le.2 he1)

/-- **The precausality glues**, on every open set. -/
theorem puncturedChronologyPre_glues : puncturedChronologyPre.Glues := by
  intro W S hS V hV x y
  refine ⟨(timelikeLine_absolutelyMinimalOn W S hS V hV x y).1, fun hxy => ?_⟩
  obtain ⟨⟨h1, h2⟩, hx, hy⟩ := hxy
  refine rel_of_locally_ne_zero (fun h h' => h.trans h') h1 hx hy fun t ht => ?_
  obtain ⟨O, hO, htO⟩ := hS t (hV (h2 ht))
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (O.isOpen.mem_nhds htO)
  refine ⟨l, u, hl, hu, fun s hs s' hs' h3 h4 h5 h6 h7 =>
    TransGen.single ⟨O, hO, ⟨h4, fun z hz => ?_⟩, h6, h7⟩⟩
  exact ⟨h2 ⟨hs.1.trans hz.1, hz.2.trans hs'.2⟩, hlu ⟨h3.trans_le hz.1, hz.2.trans_lt h5⟩⟩

/-! ### The causality -/

/-- **The timelike line without the chronology of `0`**: `≤_U` is the timelike line's, and `x ≪_U y`
iff `x < y`, `[x, y] ⊆ U`, `x ≠ 0` and `y ≠ 0`. -/
def puncturedChronology : Causality ℝ where
  toPrecausality := puncturedChronologyPre
  le_of_lt h := timelikeLine.le_of_lt h.1
  isOpen_lt_right U x := by
    have : {y | timelikeLine.lt U x y ∧ x ≠ 0 ∧ y ≠ 0} =
        {y | timelikeLine.lt U x y} ∩ ({_y | x ≠ 0} ∩ {(0 : ℝ)}ᶜ) := rfl
    exact this ▸ (timelikeLine.isOpen_lt_right U x).inter
      (isOpen_const.inter isOpen_compl_singleton)
  isOpen_lt_left U y := by
    have : {x | timelikeLine.lt U x y ∧ x ≠ 0 ∧ y ≠ 0} =
        {x | timelikeLine.lt U x y} ∩ ({(0 : ℝ)}ᶜ ∩ {_x | y ≠ 0}) := rfl
    exact this ▸ (timelikeLine.isOpen_lt_left U y).inter
      (isOpen_compl_singleton.inter isOpen_const)
  glues := puncturedChronologyPre_glues

variable {U W : Opens ℝ} {x y : ℝ}

theorem puncturedChronology_le : puncturedChronology.le U x y ↔ timelikeLine.le U x y := Iff.rfl

theorem puncturedChronology_lt :
    puncturedChronology.lt U x y ↔ timelikeLine.lt U x y ∧ x ≠ 0 ∧ y ≠ 0 := Iff.rfl

theorem puncturedChronology_glues : puncturedChronology.Glues := puncturedChronologyPre_glues

/-- The point `0` has no chronological past or future. -/
theorem puncturedChronology_not_lt_zero : ¬ puncturedChronology.lt U x 0 ∧
    ¬ puncturedChronology.lt U 0 x := ⟨fun h => h.2.2 rfl, fun h => h.2.1 rfl⟩

/-! ### Curves -/

/-- **The chronal curves are the timelike line's which avoid `0`**. -/
theorem puncturedChronology_chronalCurveOn_iff {c : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    puncturedChronology.ChronalCurveOn W c a b ↔
      timelikeLine.ChronalCurveOn W c a b ∧ ∀ t ∈ Icc a b, c t ≠ 0 := by
  constructor
  · intro h
    refine ⟨⟨h.mem, fun t ht N hN htN => ?_⟩, fun t ht => ?_⟩
    · obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht N hN htN
      exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => (hrel s hs s' hs' h1 h2 h3).1⟩
    · rcases ht.2.lt_or_eq with htb | htb
      · exact (h.lt_of_lt ht.1 htb le_rfl).2.1
      · exact (h.lt_of_lt le_rfl (htb ▸ hab) ht.2).2.2
  · rintro ⟨h, h0⟩
    refine ⟨h.mem, fun t ht N hN htN => ?_⟩
    obtain ⟨l, u, hl, hu, hrel⟩ := h.rel t ht N hN htN
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => ⟨hrel s hs s' hs' h1 h2 h3, h0 s hs, h0 s' hs'⟩⟩

/-- **It is not causally arc-connected**: `-1 ≪ 1`, and a chronal curve from `-1` to `1` would take the
value `0`. -/
theorem puncturedChronology_not_causallyArcConnected :
    ¬ puncturedChronology.CausallyArcConnected := by
  intro h
  obtain ⟨c, hc, h0, h1⟩ := ((h ⊤ le_rfl (-1) 1).2).1
    ⟨⟨by norm_num, fun _ _ => trivial⟩, by norm_num, by norm_num⟩
  obtain ⟨hc', hne⟩ := (puncturedChronology_chronalCurveOn_iff zero_lt_one).1 hc
  obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one (timelikeLine_chronalCurveOn_iff.1 hc').2.1
    (show (0 : ℝ) ∈ Icc (c 0) (c 1) by rw [h0, h1]; constructor <;> norm_num)
  exact hne t ht hct

/-- **It is future one-connected on every open set**: two chronal curves with the same ends `p < q` stay
in `[p, q]`, which does not contain `0`, and so does the timelike line's homotopy between them. -/
theorem puncturedChronology_futureOneConnectedOn (W : Opens ℝ) :
    puncturedChronology.FutureOneConnectedOn W := by
  intro p q γ₀ γ₁ h₀ hp₀ hq₀ h₁ hp₁ hq₁
  obtain ⟨h₀', hne⟩ := (puncturedChronology_chronalCurveOn_iff zero_lt_one).1 h₀
  obtain ⟨Γ, hΓ⟩ := timelikeLine_futureOneConnectedOn W p q γ₀ γ₁ h₀' hp₀ hq₀
    ((puncturedChronology_chronalCurveOn_iff zero_lt_one).1 h₁).1 hp₁ hq₁
  -- a chronal curve from `p` to `q` of the timelike line takes the value `0` iff `0 ∈ [p, q]`
  have h0 : (0 : ℝ) ∉ Icc (γ₀ 0) (γ₀ 1) := fun h => by
    obtain ⟨t, ht, hct⟩ := intermediate_value_Icc zero_le_one
      (timelikeLine_chronalCurveOn_iff.1 h₀').2.1 h
    exact hne t ht hct
  refine ⟨Γ, hΓ.continuousOn, fun t ht => (puncturedChronology_chronalCurveOn_iff zero_lt_one).2
    ⟨hΓ.chronalCurveOn t ht, fun s hs hs0 => h0 ?_⟩, hΓ.fix_zero, hΓ.fix_one, hΓ.eqOn_zero,
    hΓ.eqOn_one⟩
  have hm := (timelikeLine_chronalCurveOn_iff.1 (hΓ.chronalCurveOn t ht)).1.monotoneOn
  have h1 := hm ⟨le_rfl, zero_le_one⟩ hs hs.1
  have h2 := hm hs ⟨zero_le_one, le_rfl⟩ hs.2
  rw [hΓ.fix_zero t ht, hs0] at h1
  rw [hΓ.fix_one t ht, hs0] at h2
  exact ⟨h1, h2⟩

/-! ### What fails at `0` -/

/-- Not causally plain: `Int J⁺(0) = ]0, +∞[` and `I⁺(0) = ∅`. -/
theorem puncturedChronology_not_causallyPlain : ¬ puncturedChronology.CausallyPlain := by
  intro h
  have h1 : (1 : ℝ) ∈ interior (puncturedChronology.Jplus ⊤ {0}) :=
    mem_interior.2 ⟨Ioi 0, fun z hz => ⟨0, rfl, le_of_lt hz, fun _ _ => trivial⟩, isOpen_Ioi,
      show (0 : ℝ) < 1 from one_pos⟩
  have h2 := (h ⊤ {0}).1 h1
  have h3 : puncturedChronology.Iplus ⊤ {0} = ∅ :=
    eq_empty_of_forall_notMem (by rintro z ⟨_, rfl, h⟩; exact h.2.1 rfl)
  rw [h3, closure_empty] at h2; exact h2

/-- No push-up near `0`: `-ε ≪ -ε/2 ≤ 0`, and not `-ε ≪ 0`. -/
theorem puncturedChronology_not_locallyPushUp : ¬ puncturedChronology.LocallyPushUp := by
  intro h
  obtain ⟨W, hW, hP⟩ := h 0
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (W.isOpen.mem_nhds hW)
  have h1 : puncturedChronology.lt W (l / 2) (l / 4) :=
    ⟨⟨by linarith, fun z hz => hlu ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩, by linarith, by linarith⟩
  have h2 : puncturedChronology.le W (l / 4) 0 :=
    ⟨by linarith, fun z hz => hlu ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  exact ((hP W le_rfl).1 h1 h2).2.2 rfl

/-- `0` has no chronal neighbour. -/
theorem puncturedChronology_not_hasChronalNeighbourEverywhere :
    ¬ puncturedChronology.HasChronalNeighbourEverywhere := by
  intro h
  rcases h 0 with ⟨z, hz⟩ | ⟨z, hz⟩
  · exact (Precausality.mem_Iplus_singleton.1 hz).2.1 rfl
  · exact (Precausality.mem_Iminus_singleton.1 hz).2.2 rfl

/-! ### The conjoined separation -/

/-- **The timelike line without the chronology of `0`: every causality-sort node of the ladder decided.**
It glues, on every open set, and lives on `ℝ`, Hausdorff and second countable. Positive conjuncts:
* globally hyperbolic, causally compact, causal, tarentin, strongly causal (also with open
  neighbourhoods, and locally), with a time function, curves extend;
* absolutely minimal, on `ℝ` and on every open set (it glues);
* causally open (also in the future, and both locally);
* future one-connected (also on every open set).

Negative conjuncts: not causally arc-connected, not causally plain, no push-up, nor locally, no chronal
neighbours, no chronal neighbour at some point, not strongly tarentin in the future. -/
theorem puncturedChronology_separates :
    puncturedChronology.GloballyHyperbolic ∧ puncturedChronology.CausallyCompact ∧
      puncturedChronology.IsCausal ∧ puncturedChronology.Tarentin ∧
      puncturedChronology.StronglyCausal ∧ puncturedChronology.StronglyCausalOpen ∧
      puncturedChronology.LocallyStronglyCausal ∧ puncturedChronology.HasTimeFunction ∧
      puncturedChronology.CurvesExtend ∧ puncturedChronology.AbsolutelyMinimal ∧
      (∀ W : Opens ℝ, puncturedChronology.AbsolutelyMinimalOn W) ∧
      puncturedChronology.CausallyOpen ∧ puncturedChronology.CausallyOpenFuture ∧
      puncturedChronology.LocallyCausallyOpen ∧ puncturedChronology.LocallyCausallyOpenFuture ∧
      puncturedChronology.FutureOneConnected ∧
      (∀ W : Opens ℝ, puncturedChronology.FutureOneConnectedOn W) ∧
      ¬ puncturedChronology.CausallyArcConnected ∧ ¬ puncturedChronology.CausallyPlain ∧
      ¬ puncturedChronology.PushUp ∧ ¬ puncturedChronology.LocallyPushUp ∧
      ¬ puncturedChronology.ChronalNeighbours ∧
      ¬ puncturedChronology.HasChronalNeighbourEverywhere ∧
      ¬ puncturedChronology.StronglyTarentinFuture := by
  have hGH : puncturedChronology.GloballyHyperbolic := timelikeLine_globallyHyperbolic
  have hSC : puncturedChronology.StronglyCausal := timelikeLine_stronglyCausal
  have hCO : puncturedChronology.CausallyOpen := timelikeLine_causallyOpen_of_chronalNeighbours
  have hLF : puncturedChronology.LocallyCausallyOpenFuture :=
    fun _ => ⟨⊤, trivial, fun U V _ h => hCO.1 U V h⟩
  have hLP : puncturedChronology.dual.LocallyCausallyOpenFuture :=
    fun _ => ⟨⊤, trivial, fun U V _ h => hCO.2 U V h⟩
  refine ⟨hGH, hGH.2, hGH.1, timelikeLine_tarentin, hSC, timelikeLine_stronglyCausalOpen,
    hSC.locallyStronglyCausal, ⟨id, continuous_id, fun _ _ h hne => lt_of_le_of_ne h.1 hne⟩,
    Causality.curvesExtend_of_t1_secondCountable _,
    Precausality.absolutelyMinimal_iff.2 (puncturedChronology_glues ⊤), puncturedChronology_glues,
    hCO, hCO.1, ⟨hLF, hLP⟩, hLF, puncturedChronology_futureOneConnectedOn ⊤,
    puncturedChronology_futureOneConnectedOn, puncturedChronology_not_causallyArcConnected,
    puncturedChronology_not_causallyPlain, fun h => ?_, puncturedChronology_not_locallyPushUp,
    fun h => ?_, puncturedChronology_not_hasChronalNeighbourEverywhere, fun h => ?_⟩
  · exact puncturedChronology_not_locallyPushUp h.locallyPushUp
  · obtain ⟨z, -, hz⟩ := h.2 ⊤ 0 trivial
    exact puncturedChronology_not_lt_zero.2 hz
  · obtain ⟨z, hz, -⟩ := h 0 univ Filter.univ_mem
    exact puncturedChronology_not_lt_zero.2 (Precausality.mem_Iplus_singleton.1 hz)

open ErsNoArcWitness in
/-- **The `…_noArc` forms of `Causal.Ers464WithoutArc` apply where the trade forms do not, for a causality
that glues** (kb/0011). On the data `S = {0}`, `U₁ = ℝ`, `U₂ = ]-1, 1[`, `u₁ = id`, `u₂` the clamp to
`[-1, 1]`: causal arc-connectedness fails, and `ErsNoArcWitness.conclusions` gives the agreement on
`U₁ ∩ U₂`, which is the maximal and the greatest common development, and the agreement on `U₂`. It takes
the place of `densCausality_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc`, whose density
causality does not glue. -/
theorem puncturedChronology_ers_theorem_4_64_of_isCauchySurfaceOn_secondCountable_noArc :
    puncturedChronology.Glues ∧ ¬ puncturedChronology.CausallyArcConnectedOn ⊤ ∧
      clampAgree (⊤ ⊓ ersWitnessIoo) ∧
      puncturedChronology.maxCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo clampAgree =
        ⊤ ⊓ ersWitnessIoo ∧
      IsGreatest {V | puncturedChronology.IsCommonDevelopment ({0} : Set ℝ) ⊤ ersWitnessIoo
        clampAgree V} (⊤ ⊓ ersWitnessIoo) ∧
      clampAgree ersWitnessIoo :=
  ⟨puncturedChronology_glues, puncturedChronology_not_causallyArcConnected,
    conclusions (D := puncturedChronology) (fun h => h.1) fun h => h⟩

end Causal
