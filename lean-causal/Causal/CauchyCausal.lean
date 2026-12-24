import Causal.LineDevelopment
import Causal.DiamondConfinement
import Causal.CExtConnexeCauchy.SubArc
import Causal.CurvesExtendSecondCountable
import Causal.ChronalNeighbourBridge

/-!
# A Cauchy surface makes a spacetime causal, when each causal loop can be met without its point of `S`

Programme target `T-abs-cauchy-causal` (`programme/roadmap.toml`; layer 1: the imports are ETT-layer;
no model; no metric notion in a statement). **No label is marked.** It serves `theo:geroch_mr` —
`ETT.tex:1002`, the step of (ii) ⇒ (i) where causality is not assumed.

> Let $M$ be a Lorentzian manifold. The following are equivalent: (i) $M$ is globally hyperbolic;
> (ii) $M$ admits a Cauchy hypersurface. (`ETT.tex:1002–1006`)

> $M$ is globally hyperbolic if $M$ is causal and if $J_M(p,q)$ is compact for all $p,q\in M$.
> (`def:globally_hyperbolic`, `ETT.tex:995–997`)

## What is proved (no `sorry`)

Everywhere `W` is open and causally arc-connected; `[·]` is the class `{x | s ≤_W x ≤_W s}`.

1. `Causality.exists_inextensible_loop` (T1): `p ≤_U q ≤_U p`, `p ≠ q`, `U ⊆ W`: a causal loop through
   `p` and `q`, repeated over `ℝ` (`CurveOn.comp_fract`), is an inextensible causal curve of `W` in the
   class of `p`: it is periodic and takes two values, so it has no limit.
2. `Causality.IsCauchySurfaceOn.exists_forced_point` (T1, second countable): such a loop gives
   `s ∈ S` in the class of `p`, with a point `q' ≠ s` in `[s]`, such that every inextensible causal
   curve of `W` that meets `[s]` passes through `s`. By acausality of `S`
   (`IsCauchySurfaceOn.eq_of_le_of_t1_secondCountable`): the curve meets `S` at a point comparable
   with `s`.
3. **Avoidance**, `Causality.AvoidsLoopPointsOn W`: each class `[s]` with a point `q ≠ s` is met by
   an inextensible causal curve that avoids `s`. `IsCauchySurface.isCausal_of_avoidsLoopPoints`: with
   a Cauchy surface it gives `C.IsCausal`; it is also necessary
   (`IsCauchySurface.isCausal_iff_avoidsLoopPoints`, `IsCauchySurfaceOn.antisymm_iff_avoidsLoopPointsOn`).
4. **The chronal form**: push-up, non-empty `I^±(x)` (`NonemptyChronalCones`) and, at each `s ≪ s`, a
   chronal detour (`Causality.HasChronalDetourAt`: near `s`, `a ≪ s ≪ b` gives `a ≤ b` off `s`) give
   avoidance, with no Cauchy surface (`avoidsLoopPointsOn_of_chronalDetour`), hence
   `IsCauchySurface.isCausal_of_chronalDetour`. With no `s ≪ s` there is no detour to ask
   (`IsCauchySurface.isCausal_of_not_lt_self`). Otherwise a violation sits at some `s ∈ S` with
   `s ≪ s` and no detour (`IsCauchySurface.exists_lt_self_of_not_isCausal`).

## Hypothesis checklist

| target | here |
|---|---|
| T1, second countable, causally arc-connected | ✓ carried; (1) asks T1 only |
| `S` a Cauchy surface of `M` | ✓ carried (`IsCauchySurface`, DEC-14); on any open `W` too |
| « each such class is met by an inextensible causal curve that avoids `s` » | ✓ `AvoidsLoopPoints`; needed: the timelike circle and the ray glued to a circle, in `Causal.CauchyCausal.Instances` |
| second form: a chronal inextensible curve through each `q ≠ s` of the class | ⚠ weakened: `I^±(q) ≠ ∅`. A chronal curve through `q` extends to an inextensible causal one, whose points before (after) `q` are `≪ q` (`≫ q`) by push-up |
| the detour « near `s`, on a chronal curve through `s`, … related by `≪` in the complement of `s` » | ⚠ weakened: `≤`, not `≪`; asked only where `s ≪ s`. ⚠ a reading: asked of all `a ≪_N s ≪_N b` with `a, b ≠ s` in one `N`, not of the points of one curve |

## SCOPE (disclosed)

* **With a Cauchy surface, avoidance is equivalent to causality** (3): assuming it there is assuming the
  conclusion. The theorem with content is (4), whose hypotheses do not mention the Cauchy surface.
  Without a Cauchy surface avoidance does not give causality: the flat time cylinder of dimension at
  least 2 has it with every two points in one class
  (`timeCylinder_avoids`, `Causal.Model.CauchyCausal`), and so does the plane with all paths
  (`pathRelated_plane_avoids`).
* The detour and the non-empty cones are both needed in (4): the timelike circle
  (`timelikeCircle_cauchy_not_isCausal`), the ray glued to a circle (`rayCircle_cauchy_not_isCausal`).
  Whether push-up is needed is not settled.
* `theo:geroch_mr` is not proved: compact diamonds are not treated.
* « Meets `S` exactly once » is counted on the image of the curve (`IsCauchySurface`, `Causal.Cauchy`),
  as `ETT.tex:1878` counts `#(c ∩ Σ)`. The theorems here need it only in that weak sense. If the
  parameters were counted, a causal loop repeated over `ℝ` (1) would meet `S` infinitely often, so a
  Cauchy surface would exclude loops at once. The dimension-1 example `timelikeCircle` is one for the
  count on the image.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter

universe u

variable {M : Type u} [TopologicalSpace M]

/-! ## 1. A loop repeated over `ℝ` -/

namespace CurveOn

variable {r : Opens M → M → M → Prop} {W : Opens M} {c : ℝ → M}

/-- **A closed curve repeated over `ℝ` is a curve**: if `c` is a curve over `[0, 1]` with
`c 0 = c 1`, then `t ↦ c (fract t)` is a curve over every segment. -/
theorem comp_fract (hr : IsRelFamily r) (hc : CurveOn r W c 0 1) (h01 : c 0 = c 1) (a b : ℝ) :
    CurveOn r W (fun t => c (Int.fract t)) a b where
  mem t _ := hc.mem _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rel t _ N hN htN := by
    have hfr : ∀ (n : ℤ) (s : ℝ), (n : ℝ) ≤ s → s < n + 1 → Int.fract s = s - n :=
      fun n s h1 h2 => Int.fract_eq_iff.2 ⟨by linarith, by linarith, n, by ring⟩
    have hn1 := Int.floor_le t
    have hn2 := Int.lt_floor_add_one t
    set n := ⌊t⌋ with hn
    have hft : Int.fract t = t - n := hfr n t hn1 hn2
    rcases hn1.eq_or_lt with h | h
    · -- at an integer: the end of a turn and the beginning of the next
      have hf0 : Int.fract t = 0 := by rw [hft, h, sub_self]
      have h0N : c 0 ∈ N := by simpa only [hf0] using htN
      obtain ⟨l₁, u₁, hl₁, hu₁, h₁⟩ := hc.rel 0 ⟨le_rfl, zero_le_one⟩ N hN h0N
      obtain ⟨l₂, u₂, hl₂, hu₂, h₂⟩ := hc.rel 1 ⟨zero_le_one, le_rfl⟩ N hN (h01 ▸ h0N)
      refine ⟨max (n - 1) (n - 1 + l₂), min (n + 1) (n + u₁), ?_, ?_,
        fun s _ s' _ hs hss' hs' => ?_⟩
      · rw [← h]; exact max_lt (by linarith) (by linarith)
      · rw [← h]; exact lt_min (by linarith) (by linarith)
      have a1 := (le_max_left _ _).trans_lt hs
      have a2 := (le_max_right _ _).trans_lt hs
      have a3 := hs'.trans_le (min_le_left _ _)
      have a4 := hs'.trans_le (min_le_right _ _)
      have hlow : ∀ x : ℝ, (n : ℝ) - 1 < x → x < n → Int.fract x = x - (n - 1) := fun x h1 h2 => by
        have := hfr (n - 1) x (by push_cast; linarith) (by push_cast; linarith)
        rw [this]; push_cast; ring
      show r N (c (Int.fract s)) (c (Int.fract s'))
      rcases lt_or_ge s n with hsn | hsn
      · rw [hlow s a1 hsn]
        rcases lt_or_ge s' n with hs'n | hs'n
        · rw [hlow s' (a1.trans hss') hs'n]
          exact h₂ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by linarith)
            (by linarith) (by linarith)
        · have hend : r N (c (s - (n - 1))) (c 1) :=
            h₂ _ ⟨by linarith, by linarith⟩ 1 ⟨zero_le_one, le_rfl⟩ (by linarith) (by linarith) hu₂
          rw [hfr n s' hs'n a3]
          rcases hs'n.eq_or_lt with e | e
          · rw [← e, sub_self, h01]; exact hend
          · rw [← h01] at hend
            exact hr.trans hend (h₁ 0 ⟨le_rfl, zero_le_one⟩ _ ⟨by linarith, by linarith⟩ hl₁
              (by linarith) (by linarith))
      · rw [hfr n s hsn (hss'.trans a3), hfr n s' (hsn.trans hss'.le) a3]
        exact h₁ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by linarith)
          (by linarith) (by linarith)
    · -- inside a turn
      have htN' : c (t - n) ∈ N := by simpa only [hft] using htN
      obtain ⟨l, u, hl, hu, h₁⟩ := hc.rel (t - n) ⟨by linarith, by linarith⟩ N hN htN'
      refine ⟨max n (n + l), min (n + 1) (n + u), max_lt h (by linarith),
        lt_min hn2 (by linarith), fun s _ s' _ hs hss' hs' => ?_⟩
      have a1 := (le_max_left _ _).trans_lt hs
      have a2 := (le_max_right _ _).trans_lt hs
      have a3 := hs'.trans_le (min_le_left _ _)
      have a4 := hs'.trans_le (min_le_right _ _)
      show r N (c (Int.fract s)) (c (Int.fract s'))
      rw [hfr n s a1.le (hss'.trans a3), hfr n s' (a1.trans hss').le a3]
      exact h₁ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ (by linarith)
        (by linarith) (by linarith)

end CurveOn

/-- A periodic map which takes two values has no limit at `+∞`, in a T1 space. -/
theorem not_tendsto_atTop_of_periodic [T1Space M] {γ : ℝ → M} (hγ : Function.Periodic γ 1)
    {a b : ℝ} (hab : γ a ≠ γ b) (x : M) : ¬ Tendsto γ atTop (𝓝 x) := by
  intro h
  have key : ∀ s, γ s = x := fun s => by
    have h1 : Tendsto (fun n : ℕ => γ (s + n)) atTop (𝓝 x) :=
      h.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
    have h2 : (fun n : ℕ => γ (s + n)) = fun _ => γ s := funext fun n => by
      simpa using hγ.nat_mul n s
    rw [h2] at h1
    exact tendsto_const_nhds_iff.1 h1
  exact hab ((key a).trans (key b).symm)

/-- The same at `-∞`. -/
theorem not_tendsto_atBot_of_periodic [T1Space M] {γ : ℝ → M} (hγ : Function.Periodic γ 1)
    {a b : ℝ} (hab : γ a ≠ γ b) (x : M) : ¬ Tendsto γ atBot (𝓝 x) := by
  intro h
  have key : ∀ s, γ s = x := fun s => by
    have h1 : Tendsto (fun n : ℕ => γ (s - n)) atTop (𝓝 x) := by
      refine h.comp ?_
      simp only [sub_eq_add_neg]
      exact tendsto_atBot_add_const_left _ _
        (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have h2 : (fun n : ℕ => γ (s - n)) = fun _ => γ s := funext fun n => by
      simpa using hγ.sub_nat_mul_eq (x := s) n
    rw [h2] at h1
    exact tendsto_const_nhds_iff.1 h1
  exact hab ((key a).trans (key b).symm)

namespace Causality

variable {C : Causality M} {U W : Opens M} {S : Set M} {I : Set ℝ} {c : ℝ → M} {p q s : M}

/-- **A causal loop is an inextensible causal curve.** `W` causally arc-connected in a T1 space,
`U ⊆ W` open, `p ≠ q` with `p ≤_U q ≤_U p`: some inextensible causal curve of `W`, over `ℝ`, passes
through `p` and `q`, and all its points `x` have `p ≤_U x ≤_U p` (in particular it stays in `U`). -/
theorem exists_inextensible_loop [T1Space M] (hC : C.CausallyArcConnectedOn W) (hU : U ≤ W)
    (hpq : C.le U p q) (hqp : C.le U q p) (hne : p ≠ q) :
    ∃ γ : ℝ → M, C.Inextensible W univ γ ∧ (∃ t, γ t = p) ∧ (∃ t, γ t = q) ∧
      ∀ t, C.le U p (γ t) ∧ C.le U (γ t) p := by
  obtain ⟨c₁, hc₁, h10, h11⟩ := (hC U hU p q).1.1 hpq
  obtain ⟨c₂, hc₂, h20, h21⟩ := (hC U hU q p).1.1 hqp
  obtain ⟨c, hc, h0, h1, hm⟩ :=
    CurveOn.exists_concat_mid C.isRelFamily_le hc₁ hc₂ (h11.trans h20.symm)
  rw [h10] at h0; rw [h11] at hm; rw [h21] at h1
  have hper : Function.Periodic (fun t => c (Int.fract t)) 1 := fun t => by
    simp only [Int.fract_add_one]
  have hγ0 : (fun t => c (Int.fract t)) 0 = p := by simpa using h0
  have hγm : (fun t => c (Int.fract t)) (1 / 2) = q := by
    have : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    simp only [this, hm]
  have hne' : (fun t => c (Int.fract t)) 0 ≠ (fun t => c (Int.fract t)) (1 / 2) := by
    rw [hγ0, hγm]; exact hne
  refine ⟨fun t => c (Int.fract t), LineDevelopment.inextensible_of_not_tendsto
    ⟨univ_nonempty, ordConnected_univ, fun a _ b _ =>
      (CurveOn.comp_fract C.isRelFamily_le hc (h0.trans h1.symm) a b).mono_opens
        C.isRelFamily_le hU⟩
    (fun x _ => not_tendsto_atTop_of_periodic hper hne' x)
    (fun x _ => not_tendsto_atBot_of_periodic hper hne' x), ⟨0, hγ0⟩, ⟨1 / 2, hγm⟩, fun t => ?_⟩
  have hc' : C.CausalCurveOn U c 0 1 := hc
  have hfr : 0 ≤ Int.fract t ∧ Int.fract t ≤ 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  constructor
  · have := hc'.le_of_le le_rfl hfr.1 hfr.2
    rwa [h0] at this
  · have := hc'.le_of_le hfr.1 hfr.2 le_rfl
    rwa [h1] at this

/-! ## 2. The point of `S` on a causal loop -/

/-- **Every inextensible causal curve that meets the class of a point `s` of a Cauchy surface passes
through `s`**: `S` a Cauchy surface of `W`, `W` causally arc-connected, `M` T1 and second countable.
No loop is asked: with `≤_W` antisymmetric the class is `{s}`. -/
theorem IsCauchySurfaceOn.exists_eq_of_mem_class [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn W S) (hC : C.CausallyArcConnectedOn W) (hs : s ∈ S)
    (hc : C.Inextensible W I c) {t : ℝ} (ht : t ∈ I) (h₁ : C.le W s (c t)) (h₂ : C.le W (c t) s) :
    ∃ t' ∈ I, c t' = s := by
  obtain ⟨_, ⟨⟨u, hu, rfl⟩, huS⟩, -⟩ := hS I c hc
  refine ⟨u, hu, ?_⟩
  rcases le_total u t with h | h
  · exact hS.eq_of_le_of_t1_secondCountable hC huS hs (C.le_trans (hc.1.le_of_le hu ht h) h₂)
  · exact (hS.eq_of_le_of_t1_secondCountable hC hs huS
      (C.le_trans h₁ (hc.1.le_of_le ht hu h))).symm

/-- **A causal loop meets a Cauchy surface at a point through which every inextensible causal curve
that meets the loop's class passes.** `S` a Cauchy surface of `W`, `W` causally arc-connected, `M`
T1 and second countable, `p ≤_W q ≤_W p`, `p ≠ q`: some `s ∈ S` has `p ≤_W s ≤_W p`, there is
`q' ≠ s` with `s ≤_W q' ≤_W s`, and every inextensible causal curve of `W` with a point `x`,
`s ≤_W x ≤_W s`, passes through `s`. -/
theorem IsCauchySurfaceOn.exists_forced_point [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn W S) (hC : C.CausallyArcConnectedOn W) (hpq : C.le W p q)
    (hqp : C.le W q p) (hne : p ≠ q) :
    ∃ s ∈ S, (C.le W p s ∧ C.le W s p) ∧ (∃ q', q' ≠ s ∧ C.le W s q' ∧ C.le W q' s) ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c →
        (∃ t ∈ I, C.le W s (c t) ∧ C.le W (c t) s) → ∃ t ∈ I, c t = s := by
  obtain ⟨γ, hγ, -, -, hcl⟩ := exists_inextensible_loop hC le_rfl hpq hqp hne
  obtain ⟨_, ⟨⟨u, -, rfl⟩, huS⟩, -⟩ := hS univ γ hγ
  obtain ⟨h1, h2⟩ := hcl u
  refine ⟨γ u, huS, ⟨h1, h2⟩, ?_, fun I c hc ⟨t, ht, h₁, h₂⟩ =>
    hS.exists_eq_of_mem_class hC huS hc ht h₁ h₂⟩
  by_cases hp : p = γ u
  · exact ⟨q, fun h => hne (hp.trans h.symm), C.le_trans h2 hpq, C.le_trans hqp h1⟩
  · exact ⟨p, hp, h2, h1⟩

/-! ## 3. Avoidance -/

variable (C) in
/-- **Avoidance**: each class `{x | s ≤_W x ≤_W s}` with more than one point is met by an inextensible
causal curve of `W` that avoids `s`. When `W` has a Cauchy surface this is equivalent to the
antisymmetry of `≤_W` (`IsCauchySurfaceOn.antisymm_iff_avoidsLoopPointsOn`); a condition on the
chronology that gives it is `avoidsLoopPointsOn_of_chronalDetour`. -/
def AvoidsLoopPointsOn (W : Opens M) : Prop :=
  ∀ s q : M, q ≠ s → C.le W s q → C.le W q s →
    ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c ∧
      (∃ t ∈ I, C.le W s (c t) ∧ C.le W (c t) s) ∧ ∀ t ∈ I, c t ≠ s

variable (C) in
/-- Avoidance, for `M`. -/
def AvoidsLoopPoints : Prop := C.AvoidsLoopPointsOn ⊤

/-- With `≤_W` antisymmetric, avoidance holds: there is no class with two points. -/
theorem avoidsLoopPointsOn_of_antisymm (h : ∀ x y, C.le W x y → C.le W y x → x = y) :
    C.AvoidsLoopPointsOn W := fun s q hne h₁ h₂ => absurd (h q s h₂ h₁) hne

/-- **A Cauchy surface of `W` makes `≤_W` antisymmetric exactly under avoidance.** -/
theorem IsCauchySurfaceOn.antisymm_iff_avoidsLoopPointsOn [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn W S) (hC : C.CausallyArcConnectedOn W) :
    (∀ x y, C.le W x y → C.le W y x → x = y) ↔ C.AvoidsLoopPointsOn W := by
  refine ⟨avoidsLoopPointsOn_of_antisymm, fun hA x y hxy hyx => ?_⟩
  by_contra hne
  obtain ⟨s, -, -, ⟨q, hqs, h₁, h₂⟩, hforced⟩ := hS.exists_forced_point hC hxy hyx hne
  obtain ⟨I, c, hc, hmeet, havoid⟩ := hA s q hqs h₁ h₂
  obtain ⟨t, ht, hts⟩ := hforced I c hc hmeet
  exact havoid t ht hts

/-- **A spacetime with a Cauchy surface is causal as soon as it has avoidance** (T1, second
countable, causally arc-connected). There avoidance is equivalent to causality
(`isCausal_iff_avoidsLoopPoints`). -/
theorem IsCauchySurface.isCausal_of_avoidsLoopPoints [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) (hA : C.AvoidsLoopPoints) :
    C.IsCausal := fun x y => (hS.antisymm_iff_avoidsLoopPointsOn hC).2 hA x y

/-- **With a Cauchy surface, causality and avoidance are equivalent** (T1, second countable, causally
arc-connected). -/
theorem IsCauchySurface.isCausal_iff_avoidsLoopPoints [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) :
    C.IsCausal ↔ C.AvoidsLoopPoints :=
  ⟨fun h => avoidsLoopPointsOn_of_antisymm fun x y => @h x y,
    hS.isCausal_of_avoidsLoopPoints hC⟩

/-! ## 4. The chronal form -/

variable (C) in
/-- **A chronal detour at `s` in `W`** (a local hypothesis): in some open `N ∋ s` of `W`, any
`a ≪_N s ≪_N b`, `a, b ≠ s`, are related, `a ≤_V b`, in an open `V ⊆ W` that does not contain `s`. -/
def HasChronalDetourAt (W : Opens M) (s : M) : Prop :=
  ∃ N : Opens M, s ∈ N ∧ N ≤ W ∧ ∀ a b : M, a ≠ s → b ≠ s → C.lt N a s → C.lt N s b →
    ∃ V : Opens M, V ≤ W ∧ s ∉ V ∧ C.le V a b

/-- **Avoidance at a point that is not in its own chronological future**: with push-up, if
`s ≪_W s` fails and `q ≠ s` is in the class of `s`, with non-empty `I^±_W(q)`, some inextensible
causal curve through `q` avoids `s`. -/
theorem exists_inextensible_avoiding_of_not_lt_self [T1Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W) (hne : q ≠ s) (h₁ : C.le W s q)
    (h₂ : C.le W q s) (hfut : (C.Iplus W {q}).Nonempty) (hpast : (C.Iminus W {q}).Nonempty)
    (hs : ¬ C.lt W s s) :
    ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c ∧ (∃ t ∈ I, c t = q) ∧ ∀ t ∈ I, c t ≠ s := by
  obtain ⟨b, hb⟩ := hfut
  obtain ⟨a, ha⟩ := hpast
  rw [Precausality.mem_Iplus_singleton] at hb
  rw [Precausality.mem_Iminus_singleton] at ha
  have hqs : ¬ C.lt W q s := fun h => hs ((hP W le_rfl).2 h₁ h)
  have hsq : ¬ C.lt W s q := fun h => hs ((hP W le_rfl).1 h h₂)
  have hqq : ¬ C.lt W q q := fun h => hqs ((hP W le_rfl).1 h h₂)
  obtain ⟨c₁, hc₁, h10, h11⟩ := (hC W le_rfl a q).2.1 ha
  obtain ⟨c₂, hc₂, h20, h21⟩ := (hC W le_rfl q b).2.1 hb
  obtain ⟨c, hc, h0, h1, hm⟩ :=
    CurveOn.exists_concat_mid C.isRelFamily_lt hc₁ hc₂ (h11.trans h20.symm)
  rw [h10] at h0; rw [h11] at hm; rw [h21] at h1
  have hch : C.ChronalCurveOn W c 0 1 := hc
  have hcI : C.CausalCurveIn W (Icc 0 1) c :=
    ⟨⟨0, by norm_num, by norm_num⟩, ordConnected_Icc, fun x hx y hy =>
      CurveOn.restrict hch.causalCurveOn hx.1 hy.2 le_rfl fun t ht =>
        hch.mem t ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩⟩
  obtain ⟨I₀, hI₀, ρ, -, hoI₀, -, hρm, hρmono, -, hρc, J, γ, ψ, hγ, -, hψ, -, hψm, hψo, hψe⟩ :=
    exists_subArc_of_t1_secondCountable hcI
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have mm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the parameter `1/2` survives the trimming, and so do the two sides
  have hρhalf : ρ (1 / 2) = 1 / 2 := by
    have hv : c (ρ (1 / 2)) = q := (hρc _ mm).trans hm
    have hmem := hI₀ (hρm mm)
    rcases lt_trichotomy (ρ (1 / 2)) (1 / 2) with h | h | h
    · have := hch.lt_of_lt hmem.1 h mm.2
      rw [hv, hm] at this; exact absurd this hqq
    · exact h
    · have := hch.lt_of_lt mm.1 h hmem.2
      rw [hv, hm] at this; exact absurd this hqq
  have hhalf : (1 / 2 : ℝ) ∈ I₀ := hρhalf ▸ hρm mm
  have hρ0 : ρ 0 < 1 / 2 := by
    refine lt_of_le_of_ne (hρhalf ▸ hρmono m0 mm (by norm_num)) fun h => hqq ?_
    have : c (ρ 0) = a := (hρc _ m0).trans h0
    rw [h, hm] at this
    rwa [← this] at ha
  have hρ1 : 1 / 2 < ρ 1 := by
    refine lt_of_le_of_ne (hρhalf ▸ hρmono mm m1 (by norm_num)) fun h => hqq ?_
    have : c (ρ 1) = b := (hρc _ m1).trans h1
    rw [← h, hm] at this
    rwa [← this] at hb
  refine ⟨J, γ, hγ, ⟨ψ (1 / 2), hψm hhalf, (hψe _ hhalf).trans hm⟩, fun u hu hus => ?_⟩
  rcases lt_trichotomy u (ψ (1 / 2)) with h | h | h
  · -- before `q`: `γ u ≪ q`
    refine hsq ?_
    rw [← hus]
    rcases le_total u (ψ (ρ 0)) with h' | h'
    · have hle := hγ.1.le_of_le hu (hψm (hρm m0)) h'
      rw [hψe _ (hρm m0), hρc _ m0, h0] at hle
      exact (hP W le_rfl).2 hle ha
    · obtain ⟨r, hr, rfl⟩ := hψo.out (mem_image_of_mem ψ (hρm m0)) (mem_image_of_mem ψ hhalf)
        ⟨h', h.le⟩
      have hr2 : r < 1 / 2 := (hψ.lt_iff_lt hr hhalf).1 h
      have := hch.lt_of_lt (hI₀ hr).1 hr2 mm.2
      rwa [hm, ← hψe _ hr] at this
  · rw [h, hψe _ hhalf, hm] at hus; exact hne hus
  · -- after `q`: `q ≪ γ u`
    refine hqs ?_
    rw [← hus]
    rcases le_total u (ψ (ρ 1)) with h' | h'
    · obtain ⟨r, hr, rfl⟩ := hψo.out (mem_image_of_mem ψ hhalf) (mem_image_of_mem ψ (hρm m1))
        ⟨h.le, h'⟩
      have hr2 : 1 / 2 < r := (hψ.lt_iff_lt hhalf hr).1 h
      have := hch.lt_of_lt mm.1 hr2 (hI₀ hr).2
      rwa [hm, ← hψe _ hr] at this
    · have hle := hγ.1.le_of_le (hψm (hρm m1)) hu h'
      rw [hψe _ (hρm m1), hρc _ m1, h1] at hle
      exact (hP W le_rfl).1 hb hle

/-- **Avoidance at a point in its own chronological future**: with push-up, if `s ≪_W s` and `s` has
a chronal detour in `W`, and `q ≠ s` is in the class of `s`, some inextensible causal curve through
`q` avoids `s`: a loop through `s` and `q`, cut at its last visit to `s` before `q` and its first
visit after `q`, and closed by the detour. -/
theorem exists_inextensible_avoiding_of_lt_self [T1Space M]
    (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W) (hne : q ≠ s) (h₁ : C.le W s q)
    (h₂ : C.le W q s) (hs : C.lt W s s) (hdet : C.HasChronalDetourAt W s) :
    ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c ∧ (∃ t ∈ I, c t = q) ∧ ∀ t ∈ I, c t ≠ s := by
  obtain ⟨N, hsN, hNW, hN⟩ := hdet
  have hsq : C.lt W s q := (hP W le_rfl).1 hs h₁
  have hqs : C.lt W q s := (hP W le_rfl).2 h₂ hs
  -- the complement of `s` in `W`
  let O : Opens M := W ⊓ ⟨{s}ᶜ, isOpen_compl_singleton⟩
  have hOW : O ≤ W := inf_le_left
  have hsO : ∀ x, x ∈ O → x ≠ s := fun x hx => hx.2
  -- `s ≪_N b ≤_O q` for some `b ≠ s, q`
  obtain ⟨b, hbs, hbq, hsb, hbqO⟩ : ∃ b, b ≠ s ∧ b ≠ q ∧ C.lt N s b ∧ C.le O b q := by
    obtain ⟨c, hc, h0, h1⟩ := (hC W le_rfl s q).2.1 hsq
    have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_lt hc
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' {s}) :=
      isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u, ⟨huI, hus⟩, humax⟩ := hcomp.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩
    have hus' : c u = s := hus
    have hu1 : u < 1 := lt_of_le_of_ne huI.2 fun h => hne (by rw [← h1, ← h]; exact hus')
    obtain ⟨l, v, hl, hv, hrel⟩ := hc.rel u huI N hNW (by rw [hus']; exact hsN)
    -- near `u` the curve is not at `q`
    have hnq : c ⁻¹' {q}ᶜ ∈ 𝓝[Icc 0 1] u :=
      hcont u huI (isOpen_compl_singleton.mem_nhds (by rw [hus']; exact hne.symm))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hnq
    obtain ⟨β, hβ1, hβ2⟩ := exists_between (lt_min (lt_min hv hu1) (by linarith : u < u + δ))
    have b1 := hβ2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have b2 := hβ2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have b3 := hβ2.trans_le (min_le_right _ _)
    have hβI : β ∈ Icc (0 : ℝ) 1 := ⟨huI.1.trans hβ1.le, b2.le⟩
    have hoff : ∀ t ∈ Icc β 1, c t ∈ O := fun t ht =>
      ⟨hc.mem t ⟨hβI.1.trans ht.1, ht.2⟩, fun h => absurd
        (humax ⟨⟨hβI.1.trans ht.1, ht.2⟩, h⟩) (not_le.2 (hβ1.trans_le ht.1))⟩
    refine ⟨c β, hsO _ (hoff β ⟨le_rfl, b2.le⟩), ?_, ?_, ?_⟩
    · exact hball ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hβI⟩
    · have := hrel u huI β hβI hl hβ1 b1
      rwa [hus'] at this
    · have hcO : C.CausalCurveOn O c β 1 :=
        CurveOn.restrict (ChronalCurveOn.causalCurveOn hc) hβI.1 le_rfl hOW hoff
      have := hcO.le_of_le le_rfl b2.le le_rfl
      rwa [h1] at this
  -- `q ≤_O a ≪_N s` for some `a ≠ s`
  obtain ⟨a, has, has', hqaO⟩ : ∃ a, a ≠ s ∧ C.lt N a s ∧ C.le O q a := by
    obtain ⟨c, hc, h0, h1⟩ := (hC W le_rfl q s).2.1 hqs
    have hcont : ContinuousOn c (Icc 0 1) := CurveOn.continuousOn C.isRelFamily_lt hc
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ c ⁻¹' {s}) :=
      isCompact_Icc.of_isClosed_subset
        (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨u, ⟨huI, hus⟩, humin⟩ := hcomp.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
    have hus' : c u = s := hus
    have hu0 : 0 < u := lt_of_le_of_ne huI.1 fun h => hne (by rw [← h0, h]; exact hus')
    obtain ⟨l, v, hl, hv, hrel⟩ := hc.rel u huI N hNW (by rw [hus']; exact hsN)
    obtain ⟨α, hα1, hα2⟩ := exists_between (max_lt hl hu0)
    have a1 := (le_max_left _ _).trans_lt hα1
    have a2 := (le_max_right _ _).trans_lt hα1
    have hαI : α ∈ Icc (0 : ℝ) 1 := ⟨a2.le, hα2.le.trans huI.2⟩
    have hoff : ∀ t ∈ Icc 0 α, c t ∈ O := fun t ht =>
      ⟨hc.mem t ⟨ht.1, ht.2.trans hαI.2⟩, fun h => absurd
        (humin ⟨⟨ht.1, ht.2.trans hαI.2⟩, h⟩) (not_le.2 (ht.2.trans_lt hα2))⟩
    refine ⟨c α, hsO _ (hoff α ⟨a2.le, le_rfl⟩), ?_, ?_⟩
    · have := hrel α hαI u huI a1 hα2 hv
      rwa [hus'] at this
    · have hcO : C.CausalCurveOn O c 0 α :=
        CurveOn.restrict (ChronalCurveOn.causalCurveOn hc) le_rfl hαI.2 hOW hoff
      have := hcO.le_of_le le_rfl a2.le le_rfl
      rwa [h0] at this
  obtain ⟨V, hVW, hsV, hab⟩ := hN a b has hbs has' hsb
  have hVO : V ≤ O := fun x hx => ⟨hVW hx, fun h => hsV (by rw [← show x = s from h]; exact hx)⟩
  obtain ⟨γ, hγ, -, ⟨t, ht⟩, hcl⟩ := exists_inextensible_loop hC hOW hbqO
    (C.le_trans hqaO (C.le_mono hVO hab)) hbq
  exact ⟨univ, γ, hγ, ⟨t, trivial, ht⟩, fun t _ => hsO _ (C.le_mem_right (hcl t).1)⟩

/-- **Avoidance from the chronology**: `W` causally arc-connected, push-up on `W`, non-empty
`I^±_W(x)` for `x ∈ W`, and a chronal detour in `W` at each `s` with `s ≪_W s` (T1, second
countable). No Cauchy surface. -/
theorem avoidsLoopPointsOn_of_chronalDetour [T1Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W)
    (hI : ∀ x ∈ W, (C.Iplus W {x}).Nonempty ∧ (C.Iminus W {x}).Nonempty)
    (hdet : ∀ s, C.lt W s s → C.HasChronalDetourAt W s) : C.AvoidsLoopPointsOn W := by
  intro s q hne h₁ h₂
  have : ∃ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c ∧ (∃ t ∈ I, c t = q) ∧
      ∀ t ∈ I, c t ≠ s := by
    by_cases hs : C.lt W s s
    · exact exists_inextensible_avoiding_of_lt_self hC hP hne h₁ h₂ hs (hdet s hs)
    · obtain ⟨hf, hp⟩ := hI q (C.le_mem_right h₁)
      exact exists_inextensible_avoiding_of_not_lt_self hC hP hne h₁ h₂ hf hp hs
  obtain ⟨I, c, hc, ⟨t, ht, htq⟩, hav⟩ := this
  exact ⟨I, c, hc, ⟨t, ht, by rw [htq]; exact ⟨h₁, h₂⟩⟩, hav⟩

/-- **The chronal form**, on an open set: a Cauchy surface of `W` makes `≤_W` antisymmetric when `W`
is causally arc-connected with push-up, non-empty chronological cones, and a chronal detour at each
`s ≪_W s`. -/
theorem IsCauchySurfaceOn.antisymm_of_chronalDetour [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurfaceOn W S) (hC : C.CausallyArcConnectedOn W) (hP : C.PushUpOn W)
    (hI : ∀ x ∈ W, (C.Iplus W {x}).Nonempty ∧ (C.Iminus W {x}).Nonempty)
    (hdet : ∀ s, C.lt W s s → C.HasChronalDetourAt W s) :
    ∀ x y, C.le W x y → C.le W y x → x = y :=
  (hS.antisymm_iff_avoidsLoopPointsOn hC).2 (avoidsLoopPointsOn_of_chronalDetour hC hP hI hdet)

/-- **The chronal form**: a causally arc-connected spacetime with push-up, non-empty chronological
cones and a chronal detour at each `s ≪ s` is causal as soon as it has a Cauchy surface (T1, second
countable). -/
theorem IsCauchySurface.isCausal_of_chronalDetour [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hI : C.NonemptyChronalCones) (hdet : ∀ s, C.lt ⊤ s s → C.HasChronalDetourAt ⊤ s) :
    C.IsCausal := fun x y =>
  IsCauchySurfaceOn.antisymm_of_chronalDetour hS hC (pushUpOn_top.2 hP) (fun x _ => hI x) hdet x y

/-- **The chronological case, with no detour**: a causally arc-connected spacetime with push-up and
non-empty chronological cones, in which no point is in its own chronological future, is causal as
soon as it has a Cauchy surface (T1, second countable). -/
theorem IsCauchySurface.isCausal_of_not_lt_self [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hI : C.NonemptyChronalCones) (hch : ∀ s, ¬ C.lt ⊤ s s) : C.IsCausal :=
  hS.isCausal_of_chronalDetour hC hP hI fun s hs => absurd hs (hch s)

/-- **A loop in a spacetime with a Cauchy surface gives a point `s ∈ S` with `s ≪ s`** and with no
chronal detour, under the other hypotheses of the chronal form: where a causality violation can
sit. -/
theorem IsCauchySurface.exists_lt_self_of_not_isCausal [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) (hP : C.PushUp)
    (hI : C.NonemptyChronalCones) (h : ¬ C.IsCausal) :
    ∃ s ∈ S, C.lt ⊤ s s ∧ ¬ C.HasChronalDetourAt ⊤ s := by
  simp only [IsCausal, not_forall] at h
  obtain ⟨x, y, hxy, hyx, hne⟩ := h
  obtain ⟨s, hsS, -, ⟨q, hqs, h₁, h₂⟩, hforced⟩ :=
    IsCauchySurfaceOn.exists_forced_point hS hC hxy hyx hne
  have hcl : ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (∃ t ∈ I, c t = q) →
      ¬ ∀ t ∈ I, c t ≠ s := fun I c hc ⟨t, ht, htq⟩ hav => by
    obtain ⟨t', ht', e⟩ := hforced I c hc ⟨t, ht, by rw [htq]; exact ⟨h₁, h₂⟩⟩
    exact hav t' ht' e
  have hP' := pushUpOn_top.2 hP
  have hs : C.lt ⊤ s s := by
    by_contra hs
    obtain ⟨I, c, hc, hq, hav⟩ := exists_inextensible_avoiding_of_not_lt_self hC hP' hqs h₁ h₂
      (hI q).1 (hI q).2 hs
    exact hcl I c hc hq hav
  refine ⟨s, hsS, hs, fun hdet => ?_⟩
  obtain ⟨I, c, hc, hq, hav⟩ := exists_inextensible_avoiding_of_lt_self hC hP' hqs h₁ h₂ hs hdet
  exact hcl I c hc hq hav

end Causality

end Causal
