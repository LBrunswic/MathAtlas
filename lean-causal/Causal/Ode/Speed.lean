import Causal.Ode.Domain
import Causal.Ode.Maximal
import Causal.Static
import Causal.Model.QuasilinearOneSided

/-!
# A bound on the speed

`prop:ode-speed` of `lectures/ett/14-ode.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> Assume that $\|f(t,x)\|\leq L$ for all $(t,x)\in\Omega$. For every open set $U$ of $\Omega$ and all $p,q\in U$, if $p\leq_Uq$ for the causality of the
> equation, then $p\leq_Uq$ for $\mathscr C_L$. If $\Omega=\R\times E$, then $D_a=\Omega$ for every $a$, and the value at the time $a$ of the solution which
> goes through $(t,x)$ is at distance at most $L|t-a|$ from $x$.

* `speedMetric L`: the distance `‖x - y‖ / L` on `E`, with the topology of `E`; `speedCausality L`: the static causality over `E` with
  this distance (`staticCausality`), a causality on `ℝ × E`. `speedCausality_le_iff` gives its relation with `L`-Lipschitz maps;
  `speedCausality_eq_slopeCone`: it is the cone `slopeCone E L` of `Causal.Model.QuasilinearOneSided`.
* `le_static_of_norm_le`: if `‖F‖ ≤ L`, the causality of the equation is contained in it, for every open set of events.
* `maximal_sol`: `(F.life p, F.sol p)` is the maximal solution `Maximal` of `Causal.Ode.Maximal`.
* `life_eq_univ_of_norm_le`, `mem_domain_of_norm_le`: if moreover `Ω = ℝ × E`, every solution is defined at all the times, so `D_a = Ω`, and
  the value at the time `a` is at distance at most `L |t - a|`. `norm_sol_le_of_norm_le`: the initial conditions in the ball of radius `r`
  determine what happens at `(t, x)` if `‖x‖ + L |t - a| ≤ r`.
* `uniformField v`: `x' = v`, an instance (`uniform_domain`).

## Hypothesis checklist

| the notes | here |
|---|---|
| `L > 0` | ✓ for the causality `𝒞_L`; not used in the second assertion |
| `E` a separable Banach space | ⚠ weakened: not separable; complete only in the second assertion |
| the static spacetime over `E` with the distance `‖x - y‖ / L` | ✓ `staticCausality` for `speedMetric L` |

## SCOPE (disclosed)

« Determine what happens », in the text after the proposition, is `norm_sol_le_of_norm_le`: the solution through the event meets `{t = a}` in the ball.
It is not a statement on `Causality.futureDomain` for `𝒞_L`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The static causality of speed `L` -/

section Static

variable (E) in
theorem isEmbedding_smul {L : ℝ} (hL : 0 < L) : IsEmbedding fun x : E => L⁻¹ • x :=
  (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hL.ne')).isEmbedding

variable (E) in
/-- The distance `‖x - y‖ / L`, with the topology of `E`. -/
@[reducible] noncomputable def speedMetric {L : ℝ} (hL : 0 < L) : MetricSpace E := (isEmbedding_smul E hL).comapMetricSpace

theorem speedMetric_dist {L : ℝ} (hL : 0 < L) (x y : E) : (speedMetric E hL).dist x y = ‖x - y‖ / L := by
  show dist (L⁻¹ • x) (L⁻¹ • y) = _
  rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_eq_div]

theorem speedMetric_geodesic {L : ℝ} (hL : 0 < L) : @GeodesicSpace E (speedMetric E hL).toPseudoMetricSpace := by
  refine @GeodesicSpace.mk E (speedMetric E hL).toPseudoMetricSpace fun x y => ?_
  obtain ⟨g, h0, h1, h⟩ := GeodesicSpace.exists_geodesic x y
  refine ⟨g, h0, h1, fun s hs s' hs' => ?_⟩
  have := h s hs s' hs'
  rw [dist_eq_norm, dist_eq_norm] at this
  show (speedMetric E hL).dist _ _ = _ * (speedMetric E hL).dist _ _
  rw [speedMetric_dist, speedMetric_dist, this, mul_div_assoc]

variable (E) in
/-- **The causality `𝒞_L`**: the static spacetime over `E` with the distance `‖x - y‖ / L`. -/
noncomputable def speedCausality {L : ℝ} (hL : 0 < L) : Causality (ℝ × E) :=
  @staticCausality E (speedMetric E hL) (speedMetric_geodesic hL)

theorem speedCausality_le_iff {L : ℝ} (hL : 0 < L) {U : Opens (ℝ × E)} {p q : ℝ × E} : (speedCausality E hL).le U p q ↔
    p.1 ≤ q.1 ∧ ∃ γ : ℝ → E, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧
      (∀ τ ∈ Icc p.1 q.1, ∀ τ' ∈ Icc p.1 q.1, ‖γ τ - γ τ'‖ ≤ L * |τ - τ'|) ∧ ∀ τ ∈ Icc p.1 q.1, (τ, γ τ) ∈ U := by
  have key : ∀ (x y : E) (r : ℝ), (speedMetric E hL).dist x y ≤ 1 * r ↔ ‖x - y‖ ≤ L * r := fun x y r => by
    rw [speedMetric_dist, one_mul, div_le_iff₀ hL, mul_comm]
  constructor
  · rintro ⟨h, γ, h1, h2, h3⟩
    exact ⟨h, γ, h1, h2, fun τ hτ τ' hτ' => (key _ _ _).1 (@StaticCurve.lip E (speedMetric E hL) _ _ _ _ _ h3 τ hτ τ' hτ'),
      @StaticCurve.mem E (speedMetric E hL) _ _ _ _ _ h3⟩
  · rintro ⟨h, γ, h1, h2, h3, h4⟩
    exact ⟨h, γ, h1, h2, @StaticCurve.mk E (speedMetric E hL) _ _ _ _ _ (fun τ hτ τ' hτ' => (key _ _ _).2 (h3 τ hτ τ' hτ')) h4⟩

/-- **`𝒞_L` is the cone `slopeCone` of the library**, defined there by a change of the unit of length. -/
theorem speedCausality_eq_slopeCone {L : ℝ} (hL : 0 < L) : speedCausality E hL = slopeCone E L hL := by
  have key : ∀ (U : Opens (ℝ × E)) (p q : ℝ × E) (k : ℝ),
      (∃ γ : ℝ → E, γ p.1 = p.2 ∧ γ q.1 = q.2 ∧ @StaticCurve E (speedMetric E hL) k U γ p.1 q.1) ↔
      ∃ γ : ℝ → E, γ p.1 = L⁻¹ • p.2 ∧ γ q.1 = L⁻¹ • q.2 ∧
        StaticCurve k ((slopeScale E L hL).symm.opensCongr U : Opens (ℝ × E)) γ p.1 q.1 := by
    intro U p q k
    have hmem : ∀ (t : ℝ) (x : E), (t, L⁻¹ • x) ∈ ((slopeScale E L hL).symm.opensCongr U : Opens (ℝ × E)) ↔ (t, x) ∈ U :=
      fun t x => by rw [← mem_opensCongr (slopeScale E L hL).symm (U := U), slopeScale_symm_apply]
    constructor
    · rintro ⟨γ, h1, h2, h3⟩
      exact ⟨fun t => L⁻¹ • γ t, by simp only [h1], by simp only [h2], @StaticCurve.lip E (speedMetric E hL) _ _ _ _ _ h3,
        fun t ht => (hmem _ _).2 (@StaticCurve.mem E (speedMetric E hL) _ _ _ _ _ h3 t ht)⟩
    · rintro ⟨γ, h1, h2, h3⟩
      have e : ∀ t, L⁻¹ • L • γ t = γ t := fun t => inv_smul_smul₀ hL.ne' _
      refine ⟨fun t => L • γ t, by simp [h1, hL.ne'], by simp [h2, hL.ne'],
        @StaticCurve.mk E (speedMetric E hL) _ _ _ _ _ (fun s hs t ht => ?_) fun t ht => ?_⟩
      · show dist (L⁻¹ • L • γ s) (L⁻¹ • L • γ t) ≤ _
        rw [e, e]; exact h3.lip s hs t ht
      · exact (hmem _ _).1 (by rw [e]; exact h3.mem t ht)
  refine Causality.ext ?_ ?_
  · funext U p q
    exact propext (and_congr Iff.rfl (key U p q 1))
  · funext U p q
    exact propext (and_congr Iff.rfl (exists_congr fun k => and_congr Iff.rfl (key U p q k)))

end Static

variable {F : Field E} {L : ℝ}

theorem norm_sub_le_of_norm_le (hF : ∀ p ∈ F.dom, ‖F p‖ ≤ L) {I : Set ℝ} (hI : I.OrdConnected) {ξ : ℝ → E} (h : F.IsSolution I ξ)
    {s s' : ℝ} (hs : s ∈ I) (hs' : s' ∈ I) : ‖ξ s - ξ s'‖ ≤ L * |s - s'| := by
  have := hI.convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (h t ht).2) (fun t ht => hF _ (h t ht).1) hs' hs
  rwa [Real.norm_eq_abs] at this

/-- `prop:ode-speed`: **if the speed is at most `L`, the causality of the equation is contained in `𝒞_L`**, on every open set. -/
theorem le_static_of_norm_le (hL : 0 < L) (hF : ∀ p ∈ F.dom, ‖F p‖ ≤ L) {U : Opens F.dom} {p q : F.dom} (h : (causality F).le U p q) :
    (speedCausality E hL).le (imageOpens U) p.1 q.1 := by
  obtain ⟨hle, ξ, h1, h2, h3, h4⟩ := h
  exact (speedCausality_le_iff hL).2 ⟨hle, ξ, h1, h2, fun τ hτ τ' hτ' => norm_sub_le_of_norm_le hF ordConnected_Icc h3 hτ hτ', h4⟩

variable [CompleteSpace E]

/-- `(F.life p, F.sol p)` is the maximal solution through `p`. -/
theorem maximal_sol (p : F.dom) : Maximal F p.1.1 p.1.2 (F.life p) (F.sol p) where
  isOpen := isOpen_life p
  ordConnected := ordConnected_life p
  mem := mem_life p
  isSolution := isSolution_sol p
  apply_eq := sol_time p
  maximal _ _ hJ ha h he := ⟨subset_life hJ h ha he, (eqOn_sol hJ h ha he).symm⟩

theorem life_eq_univ_of_norm_le (hdom : F.dom = ⊤) (hF : ∀ p, ‖F p‖ ≤ L) (p : F.dom) : F.life p = univ := by
  have hu : ¬ BddAbove (F.life p) := fun hb => by
    obtain ⟨y, -, hy⟩ := (maximal_sol p).exists_tendsto_of_bounded (isLUB_csSup ⟨_, mem_life p⟩ hb) (K := L) (.of_forall fun _ => hF _)
    exact hy (hdom ▸ trivial)
  have hl : ¬ BddBelow (F.life p) := fun hb => by
    obtain ⟨y, -, hy⟩ := (maximal_sol p).exists_tendsto_of_bounded_past (isGLB_csInf ⟨_, mem_life p⟩ hb) (K := L)
      (.of_forall fun _ => hF _)
    exact hy (hdom ▸ trivial)
  refine eq_univ_of_forall fun s => ?_
  obtain ⟨x, hx, h1⟩ := not_bddBelow_iff.1 hl s
  obtain ⟨y, hy, h2⟩ := not_bddAbove_iff.1 hu s
  exact (ordConnected_life p).out hx hy ⟨h1.le, h2.le⟩

/-- `prop:ode-speed`: **if `Ω = ℝ × E` and the speed is at most `L`, then `D_a = Ω`**, and the value at the time `a` of the solution through
`(t, x)` is at distance at most `L |t - a|` from `x`. -/
theorem mem_domain_of_norm_le (hdom : F.dom = ⊤) (hF : ∀ p, ‖F p‖ ≤ L) (a : ℝ) (p : F.dom) :
    p ∈ F.domain a ∧ ‖F.sol p a - p.1.2‖ ≤ L * |p.1.1 - a| := by
  have h : a ∈ F.life p := by rw [life_eq_univ_of_norm_le hdom hF]; trivial
  refine ⟨h, ?_⟩
  have := norm_sub_le_of_norm_le (fun p _ => hF p) (ordConnected_life p) (isSolution_sol p) h (mem_life p)
  rwa [sol_time, abs_sub_comm] at this

/-- The initial conditions in the ball of radius `r` determine what happens at the events `(t, x)` with `‖x‖ + L |t - a| ≤ r`. -/
theorem norm_sol_le_of_norm_le (hdom : F.dom = ⊤) (hF : ∀ p, ‖F p‖ ≤ L) {a r : ℝ} {p : F.dom} (h : ‖p.1.2‖ + L * |p.1.1 - a| ≤ r) :
    ‖F.sol p a‖ ≤ r := by
  have h1 := (mem_domain_of_norm_le hdom hF a p).2
  have h2 := norm_sub_norm_le (F.sol p a) p.1.2
  linarith

theorem domain_eq_univ_of_norm_le (hdom : F.dom = ⊤) (hF : ∀ p, ‖F p‖ ≤ L) (a : ℝ) : F.domain a = univ :=
  eq_univ_of_forall fun p => (mem_domain_of_norm_le hdom hF a p).1

/-- `x' = v`. -/
def uniformField (v : E) : Field E where
  dom := ⊤
  toFun _ := v
  continuousOn := continuousOn_const
  lipschitz p _ := ⟨univ, Filter.univ_mem, fun _ _ => trivial, 0, fun _ _ _ _ _ => by simp⟩

/-- An instance of `mem_domain_of_norm_le`. -/
theorem uniform_domain (v : E) (a : ℝ) : (uniformField v).domain a = univ :=
  domain_eq_univ_of_norm_le (L := ‖v‖) rfl (fun _ => le_rfl) a

end Causal.Ode
