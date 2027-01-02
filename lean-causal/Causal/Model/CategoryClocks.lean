import Causal.Category.Clocks
import Causal.Minkowski

/-!
# Clocks: two causalities with the same clocks, and a determined causality which is not locally closed

Layer 2: Minkowski space is used. No paper label is certified. Lecture notes `lectures/ett`, chapter « The categorical view ».

1. **« Locally closed » cannot be dropped** from `Causality.determinedByClocks_of_locallyClosed`. `C.chronoOrEq`: `x ≤_U y` iff `x = y` or `x ≪_U y`.
   `isClock_chronoOrEq_iff`: if `C` has push-up and each point of each open `U` is a limit of points of its chronological future in `U`, then `C` and
   `C.chronoOrEq` have the same clocks on every open set. **`minkowski_chronoOrEq`**: on `ℝ^{1,n}`, `n ≥ 1`, this is a causality, causally arc-connected,
   different from Minkowski's, with the same clocks on every open set; it is not determined by its clocks, and its `≤` is not locally closed.
   `minkowski_determinedByClocks`: Minkowski's causality is determined by its clocks.
2. **The converse is false.** `Spiral.causality` on `ℝ³`: the largest causality with the clocks of the flow `(z, h) ↦ (e^{is} z, e^{-s} h)`.
   **`Spiral.determined_not_locallyClosed`**: it is determined by its clocks, and for no open set `U` around `0` is `≤_U` closed. Near `0` there are
   circles `{|z| = ρ, h = 0}` at every scale, and the orbits which spiral down to them.

## Hypothesis checklist

| the notes | here |
|---|---|
| `Mink n`, `n ≥ 1`; paths which are `k`-Lipschitz, `k < 1` | ✓ `minkowski_chronoOrEq` |
| the spiral, on `ℂ × ℝ` | ✓ `Spiral.determined_not_locallyClosed` |

## SCOPE (disclosed)

* `Causality.chronoOrEq` has the same formula as `Causality.reflChrono` of the scaffold module `GerochCauchy`. That module is not imported, because one
  of its theorems is not proved; if it graduates, one of the two must go.
* A time-like curve is the library's: the graph of a `c`-Lipschitz map, `c < 1` (`Causal.Static`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology Filter Relation

universe u

namespace Causal

namespace Causality

variable {M : Type u} [TopologicalSpace M] {C : Causality M} {U : Opens M} {x y : M}

/-! ## The chronology with equality -/

/-- **The chronology with equality**: `x ≤_U y` iff `x = y ∈ U` or `x ≪_U y`. It has the `≪` of `C`. -/
def chronoOrEq (C : Causality M) : Causality M where
  le U x y := (x = y ∧ x ∈ U) ∨ C.lt U x y
  lt := C.lt
  le_mem_left h := h.elim (fun h => h.2) C.lt_mem_left
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) C.lt_mem_right
  lt_mem_left := C.lt_mem_left
  lt_mem_right := C.lt_mem_right
  le_refl h := .inl ⟨rfl, h⟩
  le_trans := by
    rintro U x y z (⟨rfl, -⟩ | h₁) h₂
    · exact h₂
    · rcases h₂ with ⟨rfl, -⟩ | h₂
      · exact .inr h₁
      · exact .inr (C.lt_trans h₁ h₂)
  lt_trans := C.lt_trans
  le_mono hVU _ _ h := h.imp (fun h => ⟨h.1, hVU h.2⟩) (C.lt_mono hVU)
  lt_mono := C.lt_mono
  le_of_lt := .inr
  isOpen_lt_right := C.isOpen_lt_right
  isOpen_lt_left := C.isOpen_lt_left
  glues W S hS V hV x y := by
    refine ⟨?_, (C.glues W S hS V hV x y).2⟩
    rintro (⟨rfl, hx⟩ | h)
    · obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      exact .single ⟨O, hO, .inl ⟨rfl, hx, hxO⟩⟩
    · exact ((C.glues W S hS V hV x y).2 h).mono fun _ _ ⟨O, hO, h⟩ => ⟨O, hO, .inr h⟩

theorem chronoOrEq_le : C.chronoOrEq.le U x y ↔ (x = y ∧ x ∈ U) ∨ C.lt U x y := Iff.rfl

theorem chronoOrEq_below (C : Causality M) : C.chronoOrEq.Below C := by
  rintro U x y (⟨rfl, h⟩ | h)
  · exact C.le_refl h
  · exact C.le_of_lt h

theorem chronoOrEq_causallyArcConnected (hC : C.CausallyArcConnected) : C.chronoOrEq.CausallyArcConnected := by
  rw [CausallyArcConnected, causallyArcConnectedOn_iff]
  intro U hU p q
  refine ⟨?_, (hC U hU p q).2.1⟩
  rintro (⟨rfl, hp⟩ | h)
  · exact ⟨fun _ => p, causalCurveOn_const hp, rfl, rfl⟩
  · obtain ⟨c, hc, h0, h1⟩ := (hC U hU p q).2.1 h
    exact ⟨c, ChronalCurveOn.causalCurveOn (C := C.chronoOrEq) hc, h0, h1⟩

/-- **The same clocks.** With push-up, and if each point of an open `U` is a limit of points of its chronological future in `U`, the clocks of `U` are
the same for `C` and for its chronology with equality. -/
theorem isClock_chronoOrEq_iff (hpu : C.PushUp) (hZ : ∀ (U : Opens M), ∀ x ∈ U, x ∈ closure {y | C.lt U x y}) {f : U → ℝ} :
    C.chronoOrEq.IsClock U f ↔ C.IsClock U f := by
  refine ⟨fun h => ⟨h.continuous, fun x y hxy => ?_⟩, C.chronoOrEq_below.clocksLe U f⟩
  have hy : y ∈ closure {z : U | C.lt U y z} := by
    rw [closure_subtype]
    have : Subtype.val '' {z : U | C.lt U y z} = {z | C.lt U y z} := by
      ext z
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, C.lt_mem_right hz⟩, hz, rfl⟩⟩
    rw [this]; exact hZ U y y.2
  have hcl : IsClosed {z : U | f x ≤ f z} := _root_.isClosed_le continuous_const h.continuous
  refine hcl.closure_subset_iff.2 (fun z hz => ?_) hy
  exact h.mono x z (.inr ((pushUp_iff.1 hpu U).2 hxy hz))

/-- So, as soon as some `x ≤_U y` has `x ≠ y` and not `x ≪_U y`, the chronology with equality is not determined by its clocks. -/
theorem not_determinedByClocks_chronoOrEq (hpu : C.PushUp) (hZ : ∀ (U : Opens M), ∀ x ∈ U, x ∈ closure {y | C.lt U x y})
    (hne : C.le U x y) (hxy : x ≠ y) (hn : ¬ C.lt U x y) : ¬ C.chronoOrEq.DeterminedByClocks := fun h => by
  rcases h C (fun _ _ => (isClock_chronoOrEq_iff hpu hZ).1) U hne with h | h
  · exact hxy h.1
  · exact hn h

end Causality

/-! ## Minkowski space -/

section Minkowski

variable {n : ℕ}

theorem minkowski_mem_closure_lt (U : Opens (Minkowski n)) (x : Minkowski n) (hx : x ∈ U) : x ∈ closure {y | (minkowski n).lt U x y} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  have hδ : 0 < min ε ρ / 2 := by positivity
  refine ⟨(x.1 + min ε ρ / 2, x.2), ?_, ?_⟩
  · refine staticLt_of_ball (p := x) (ρ := ρ) (fun z hz => hball hz) ?_ ?_
    · simp only [dist_self, add_sub_cancel_left]; exact hδ
    · simp only [add_sub_cancel_left]; linarith [min_le_right ε ρ]
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
    rw [show x.1 - (x.1 + min ε ρ / 2) = -(min ε ρ / 2) by ring, abs_neg, abs_of_pos hδ]
    linarith [min_le_left ε ρ]

/-- In a ball of Minkowski space the relation is the cone: the segment from `p` to `q` stays in the ball. -/
theorem minkowski_le_ball_iff {a : Minkowski n} {r : ℝ} {p q : Minkowski n} (hp : p ∈ Metric.ball a r) (hq : q ∈ Metric.ball a r) :
    (minkowski n).le ⟨Metric.ball a r, Metric.isOpen_ball⟩ p q ↔ dist p.2 q.2 ≤ q.1 - p.1 := by
  refine ⟨fun h => staticLe.dist_le h, fun h => ?_⟩
  have h0 : p.1 ≤ q.1 := by linarith [dist_nonneg (x := p.2) (y := q.2)]
  rcases h0.eq_or_lt with he | hlt
  · have : p = q := Prod.ext he (dist_le_zero.1 (by rw [he, sub_self] at h; exact h))
    subst this; exact (minkowski n).le_refl hp
  have hpos : 0 < q.1 - p.1 := sub_pos.2 hlt
  refine ⟨h0, fun τ => AffineMap.lineMap p.2 q.2 ((τ - p.1) / (q.1 - p.1)), by simp, by simp [hpos.ne'], ?_, ?_⟩
  · intro τ _ τ' _
    rw [dist_lineMap_lineMap, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hpos]
    rw [show τ - p.1 - (τ' - p.1) = τ - τ' by ring, div_mul_eq_mul_div, div_le_iff₀ hpos, one_mul]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  · intro τ hτ
    have hmem : (τ - p.1) / (q.1 - p.1) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 hτ.1) hpos.le, (div_le_one hpos).2 (sub_le_sub_right hτ.2 _)⟩
    have h1 := (convex_ball a r).lineMap_mem hp hq hmem
    have e : AffineMap.lineMap p q ((τ - p.1) / (q.1 - p.1)) = ((τ, AffineMap.lineMap p.2 q.2 ((τ - p.1) / (q.1 - p.1))) : Minkowski n) := by
      refine Prod.ext ?_ ?_
      · simp only [AffineMap.lineMap_apply, Prod.fst_add, Prod.smul_fst, vsub_eq_sub, vadd_eq_add, Prod.fst_sub, smul_eq_mul]
        field_simp; ring
      · simp [AffineMap.lineMap_apply]
    rw [e] at h1; exact h1

/-- **The causality of Minkowski space is locally closed.** -/
theorem minkowski_leLocallyClosed : (minkowski n).LeLocallyClosed := by
  intro p N hN
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⟨Metric.ball p r, Metric.isOpen_ball⟩, Metric.mem_ball_self hr, hball, ?_⟩
  have : {z : (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens (Minkowski n)) × (⟨Metric.ball p r, Metric.isOpen_ball⟩ : Opens (Minkowski n)) |
      (minkowski n).le ⟨Metric.ball p r, Metric.isOpen_ball⟩ z.1 z.2} = {z | dist z.1.1.2 z.2.1.2 ≤ z.2.1.1 - z.1.1.1} := by
    ext z; exact minkowski_le_ball_iff z.1.2 z.2.2
  rw [this]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **Minkowski's causality is determined by its clocks.** -/
theorem minkowski_determinedByClocks : (minkowski n).DeterminedByClocks :=
  Causality.determinedByClocks_of_locallyClosed minkowski_leLocallyClosed

/-- **The clocks of Minkowski space are those of its chronology**: for a continuous function on an open set `U`, it is the same to be non-decreasing for
the causal curves of `U` and for its time-like curves. -/
theorem minkowski_isClock_iff {U : Opens (Minkowski n)} {f : U → ℝ} : (minkowski n).chronoOrEq.IsClock U f ↔ (minkowski n).IsClock U f :=
  Causality.isClock_chronoOrEq_iff minkowski_pushUp minkowski_mem_closure_lt

/-- **Two causalities with the same clocks.** On `ℝ^{1,n}`, `n ≥ 1`, the chronology with equality is a causality, causally arc-connected, below
Minkowski's and different from it, with the same clocks on every open set. It is not determined by its clocks, and its `≤` is not locally closed. -/
theorem minkowski_chronoOrEq (hn : 0 < n) :
    (minkowski n).chronoOrEq.CausallyArcConnected ∧ (minkowski n).chronoOrEq.Below (minkowski n) ∧
      ¬ (minkowski n).Below (minkowski n).chronoOrEq ∧
      (∀ (U : Opens (Minkowski n)) (f : U → ℝ), (minkowski n).chronoOrEq.IsClock U f ↔ (minkowski n).IsClock U f) ∧
      ¬ (minkowski n).chronoOrEq.DeterminedByClocks ∧ ¬ (minkowski n).chronoOrEq.LeLocallyClosed := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have h1 : (minkowski n).le ⊤ (0, 0) (1, e) := minkowski_le_top_iff.2 (by simp [he])
  have h2 : ¬ (minkowski n).lt ⊤ (0, 0) (1, e) := fun h => by
    have := minkowski_lt_top_iff.1 h
    simp [he] at this
  have h3 : ((0, 0) : Minkowski n) ≠ (1, e) := fun h => zero_ne_one (congrArg Prod.fst h)
  have hnot : ¬ (minkowski n).chronoOrEq.DeterminedByClocks :=
    Causality.not_determinedByClocks_chronoOrEq minkowski_pushUp minkowski_mem_closure_lt h1 h3 h2
  refine ⟨Causality.chronoOrEq_causallyArcConnected minkowski_causallyArcConnected, Causality.chronoOrEq_below _, fun h => ?_,
    fun _ _ => minkowski_isClock_iff, hnot, fun h => hnot (Causality.determinedByClocks_of_locallyClosed h)⟩
  rcases h ⊤ h1 with h | h
  · exact h3 h.1
  · exact h2 h

end Minkowski

/-! ## A causality determined by its clocks, and not locally closed -/

/-- A continuous function which does not decrease along the relations of the sources is a clock of the final causality. -/
theorem Causality.isClock_final {N : Type u} [TopologicalSpace N] {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {f : ∀ i, X i → N}
    {hf : ∀ i, Continuous (f i)} {C : ∀ i, Causality (X i)} {U : Opens N} {g : N → ℝ} (hg : Continuous g)
    (h : ∀ (i : ι) (p q : X i), (C i).le (preimageOpens (hf i) U) p q → g (f i p) ≤ g (f i q)) :
    (Causality.final f hf C).IsClock U fun x => g x := by
  refine ⟨hg.comp continuous_subtype_val, fun x y hxy => ?_⟩
  have step : ∀ a b, Causality.FinalLink f hf C U a b → g a ≤ g b := by
    rintro a b (⟨rfl, -⟩ | ⟨i, p, q, rfl, rfl, hpq⟩)
    · exact le_rfl
    · exact h i p q hpq
  have key : ∀ b, TransGen (Causality.FinalLink f hf C U) x.1 b → g x ≤ g b := fun b hb => by
    induction hb with
    | single h => exact step _ _ h
    | tail _ h ih => exact ih.trans (step _ _ h)
  exact key y hxy

namespace Spiral

/-- The orbit of `p = (z, h)`: `(e^{is} z, e^{-s} h)`, in real coordinates. -/
noncomputable def orbit (p : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (p.1 * Real.cos s - p.2.1 * Real.sin s, p.1 * Real.sin s + p.2.1 * Real.cos s, p.2.2 * Real.exp (-s))

theorem continuous_orbit (p : ℝ × ℝ × ℝ) : Continuous (orbit p) := by
  unfold orbit; fun_prop

/-- The causality of the orbits: the final causality of the maps `s ↦ orbit p s` from the line. -/
noncomputable def flow : Causality (ℝ × ℝ × ℝ) := Causality.final orbit continuous_orbit fun _ => lightlikeLine

/-- **The example**: the largest causality with the clocks of `flow`. -/
noncomputable def causality : Causality (ℝ × ℝ × ℝ) := flow.clockHull

/-- `|z|²`. -/
def rho (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2

theorem rho_orbit (p : ℝ × ℝ × ℝ) (s : ℝ) : rho (orbit p s) = rho p := by
  simp only [rho, orbit]
  linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.sin_sq_add_cos_sq s

/-- `|z|` is constant along the relations. -/
theorem rho_eq {U : Opens (ℝ × ℝ × ℝ)} {x y : ℝ × ℝ × ℝ} (h : causality.le U x y) : rho x = rho y := by
  have hc : Continuous rho := by unfold rho; fun_prop
  have h1 : causality.IsClock U fun x => rho x := Causality.clocksLe_clockHull _ _ _
    (Causality.isClock_final hc fun i p q _ => by rw [rho_orbit, rho_orbit])
  have h2 : causality.IsClock U fun x => -rho x := Causality.clocksLe_clockHull _ _ _
    (Causality.isClock_final hc.neg fun i p q _ => by rw [rho_orbit, rho_orbit])
  have h3 := h1.mono ⟨x, causality.le_mem_left h⟩ ⟨y, causality.le_mem_right h⟩ h
  have h4 := h2.mono ⟨x, causality.le_mem_left h⟩ ⟨y, causality.le_mem_right h⟩ h
  simp only at h3 h4
  linarith

/-- The box around `q = (z_q, h_q)`, `z_q ≠ 0`: `Re (z / z_q) > 1/2`. -/
def box (q : ℝ × ℝ × ℝ) : Opens (ℝ × ℝ × ℝ) := ⟨{p | rho q / 2 < p.1 * q.1 + p.2.1 * q.2.1}, isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- The clock of the box: `|h| e^{2 Im (z / z_q)}`. -/
noncomputable def clock (q p : ℝ × ℝ × ℝ) : ℝ := |p.2.2| * Real.exp (2 * ((p.2.1 * q.1 - p.1 * q.2.1) / rho q))

theorem isClock_clock {q : ℝ × ℝ × ℝ} (hq : 0 < rho q) : causality.IsClock (box q) fun p => clock q p := by
  refine Causality.clocksLe_clockHull _ _ _ (Causality.isClock_final (by unfold clock; fun_prop) ?_)
  rintro p a b ⟨hab, hsub⟩
  let φ : ℝ → ℝ := fun s => -s + 2 * (((p.1 * Real.sin s + p.2.1 * Real.cos s) * q.1 - (p.1 * Real.cos s - p.2.1 * Real.sin s) * q.2.1) / rho q)
  have hφ : ∀ s, clock q (orbit p s) = |p.2.2| * Real.exp (φ s) := fun s => by
    simp only [clock, orbit, φ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc, ← Real.exp_add]
  have hd : ∀ s, HasDerivAt φ (-1 + 2 * (((p.1 * Real.cos s - p.2.1 * Real.sin s) * q.1 + (p.1 * Real.sin s + p.2.1 * Real.cos s) * q.2.1) / rho q)) s := by
    intro s
    have h1 := ((Real.hasDerivAt_sin s).const_mul p.1).add ((Real.hasDerivAt_cos s).const_mul p.2.1)
    have h2 := ((Real.hasDerivAt_cos s).const_mul p.1).sub ((Real.hasDerivAt_sin s).const_mul p.2.1)
    have h3 := ((((h1.mul_const q.1).sub (h2.mul_const q.2.1)).div_const (rho q)).const_mul 2)
    exact ((hasDerivAt_id s).neg.add h3).congr_deriv (by ring)
  have hmono : MonotoneOn φ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s).deriv]
    have hs' : rho q / 2 < (p.1 * Real.cos s - p.2.1 * Real.sin s) * q.1 + (p.1 * Real.sin s + p.2.1 * Real.cos s) * q.2.1 :=
      hsub (interior_subset hs)
    have : 1 / 2 < ((p.1 * Real.cos s - p.2.1 * Real.sin s) * q.1 + (p.1 * Real.sin s + p.2.1 * Real.cos s) * q.2.1) / rho q := by
      rw [lt_div_iff₀ hq]; linarith
    linarith
  rw [hφ, hφ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (hmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab)) (abs_nonneg _)

/-- **A point with `z ≠ 0` and `h ≠ 0` is not before a point with `h = 0`**, in any open set. -/
theorem ne_zero_of_le {U : Opens (ℝ × ℝ × ℝ)} {x y : ℝ × ℝ × ℝ} (hx : 0 < rho x) (hh : x.2.2 ≠ 0) (h : causality.le U x y) : y.2.2 ≠ 0 := by
  have hc : Continuous rho := by unfold rho; fun_prop
  let Z : Opens (ℝ × ℝ × ℝ) := ⟨{p | rho p < rho x}, isOpen_lt hc continuous_const⟩
  have hchain := (causality.glues U (insert Z (box '' {q | 0 < rho q})) (fun p _ => by
    by_cases hp : rho p < rho x
    · exact ⟨Z, mem_insert _ _, hp⟩
    · have hp' : 0 < rho p := hx.trans_le (not_lt.1 hp)
      refine ⟨box p, mem_insert_of_mem _ ⟨p, hp', rfl⟩, ?_⟩
      show rho p / 2 < p.1 * p.1 + p.2.1 * p.2.1
      have : p.1 * p.1 + p.2.1 * p.2.1 = rho p := by simp only [rho]; ring
      rw [this]; linarith) U le_rfl x y).1 h
  have step : ∀ a b, rho a = rho x → a.2.2 ≠ 0 → (∃ O ∈ insert Z (box '' {q | 0 < rho q}), causality.le (U ⊓ O) a b) → rho b = rho x ∧ b.2.2 ≠ 0 := by
    rintro a b ha ha0 ⟨O, hO, hab⟩
    refine ⟨(rho_eq hab).symm.trans ha, fun hb => ?_⟩
    rcases hO with rfl | ⟨q, hq, rfl⟩
    · exact absurd (causality.le_mem_left hab).2 (not_lt.2 ha.ge)
    · have := (isClock_clock hq).mono ⟨a, (causality.le_mem_left hab).2⟩ ⟨b, (causality.le_mem_right hab).2⟩ (causality.le_mono inf_le_right hab)
      have h0 : clock q b = 0 := by simp [clock, hb]
      have h1 : 0 < clock q a := mul_pos (abs_pos.2 ha0) (Real.exp_pos _)
      simp only [h0] at this
      exact absurd this (not_le.2 h1)
  have : rho y = rho x ∧ y.2.2 ≠ 0 := by
    clear h
    induction hchain with
    | single h => exact step _ _ rfl hh h
    | tail _ h ih => exact step _ _ ih.1 ih.2 h
  exact this.2

/-- **For no open set `U` around `0` is the relation `≤_U` closed.** -/
theorem not_isClosed_le {U : Opens (ℝ × ℝ × ℝ)} (hU : (0 : ℝ × ℝ × ℝ) ∈ U) : ¬ IsClosed {z : U × U | causality.le U z.1 z.2} := by
  intro hcl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 U.isOpen 0 hU
  have hball' : ∀ a b c : ℝ, |a| < r → |b| < r → |c| < r → ((a, b, c) : ℝ × ℝ × ℝ) ∈ U := fun a b c ha hb hc => hball (by
    rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_lt ha (max_lt hb hc))
  let x : ℝ × ℝ × ℝ := (r / 2, 0, r / 2)
  have hr2 : |r / 2| < r := by rw [abs_of_pos (by linarith)]; linarith
  have hr0 : |(0 : ℝ)| < r := by simpa using hr
  have horb : ∀ s, 0 ≤ s → orbit x s ∈ U := fun s hs => by
    have key : ∀ t, |t| ≤ 1 → |r / 2 * t| < r := fun t ht => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans_lt hr2
    simp only [orbit, x, zero_mul, sub_zero, add_zero]
    refine hball' _ _ _ (key _ (Real.abs_cos_le_one s)) (key _ (Real.abs_sin_le_one s)) (key _ ?_)
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; linarith
  have hx0 : orbit x 0 = x := by simp [orbit, x]
  have hle : ∀ s, 0 ≤ s → causality.le U x (orbit x s) := fun s hs => by
    refine Causality.below_clockHull flow U (.single (.inr ⟨x, 0, s, hx0, rfl, hs, fun t ht => horb t ht.1⟩))
  have hxU : x ∈ U := hball' _ _ _ hr2 hr0 hr2
  have hyU : ((r / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ U := hball' _ _ _ hr2 hr0 hr0
  have hpos : ∀ n : ℕ, (0 : ℝ) ≤ n * (2 * Real.pi) := fun n => by positivity
  let w : ℕ → U := fun n => ⟨orbit x (n * (2 * Real.pi)), horb _ (hpos n)⟩
  have hw : Tendsto w atTop (𝓝 ⟨_, hyU⟩) := by
    rw [tendsto_subtype_rng]
    have e : ∀ n : ℕ, orbit x (n * (2 * Real.pi)) = (r / 2, 0, r / 2 * Real.exp (-(n * (2 * Real.pi)))) := fun n => by
      have h1 := Real.cos_nat_mul_two_pi n
      have h2 : Real.sin (n * (2 * Real.pi)) = 0 := by
        have := Real.sin_nat_mul_pi (n * 2)
        rw [← this]; push_cast; ring_nf
      simp [orbit, x, h1, h2]
    simp only [w, e]
    refine tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ?_)
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (r / 2)
    simpa using h2
  have hlim : ((⟨x, hxU⟩, ⟨_, hyU⟩) : U × U) ∈ {z : U × U | causality.le U z.1 z.2} :=
    hcl.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hw) (Eventually.of_forall fun n => hle _ (hpos n))
  refine ne_zero_of_le (x := x) ?_ ?_ hlim rfl
  · simp only [rho, x]; positivity
  · simp only [x]; positivity

/-- **A causality determined by its clocks need not be locally closed**, on a locally compact Hausdorff space. The causality `Spiral.causality` of `ℝ³`
is determined by its clocks, and `≤_U` is closed for no open set `U` around `0`. -/
theorem determined_not_locallyClosed : causality.DeterminedByClocks ∧ ¬ causality.LeLocallyClosed := by
  refine ⟨Causality.determinedByClocks_clockHull _, fun h => ?_⟩
  obtain ⟨U, hU, -, hcl⟩ := h 0 univ univ_mem
  exact not_isClosed_le hU hcl

end Spiral

end Causal
