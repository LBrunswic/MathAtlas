import Causal.Ode.Events
import Causal.DependenceDomain
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The domain which an initial surface determines

`thm:ode-domain` (1) and (2) of `lectures/ett/14-ode.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> Let $D_a$ be the set of the $p\in\Omega$ such that the maximal solution whose graph contains $p$ is defined at the time $a$. (1) $D_a$ is the set of the
> $p\in\Omega$ such that every inextensible causal curve of $\Omega$ through $p$ meets $S_a$. (2) $D_a$ is open, $S_a$ is a Cauchy surface of $D_a$, and
> $\leq$ is closed in $D_a\times D_a$.

* `eventually_sol`, `isOpen_lifeSet`, `continuousAt_sol`: the maximal solution depends continuously on the event and on the time.
* `Field.slice a` is `S_a`, `Field.domain a` is `D_a`: the events whose maximal solution is defined at the time `a`.
* `domain_eq_dependenceDomain`: `D_a` is the domain of dependence of `S_a` in `Ω`, in the sense of the library.
* `isOpen_domain`; `isCauchySurfaceOn_domain`; `isClosed_le_domain`.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E` a separable Banach space | ⚠ weakened: not separable |
| `S_a` not empty | ⚠ weakened: not used |
| « every inextensible causal curve through `p` meets `S_a` » | ✓ `Causality.dependenceDomain ⊤` |

## SCOPE (disclosed)

Assertion (3) of the theorem is `Ode.Clock`. Here `S_a` and `D_a` are sets of events of `Ω`, and « Cauchy surface of `D_a` » is
`IsCauchySurfaceOn`, for the curves of the open set `D_a`; `D_a` as a spacetime of its own is `domainCausality`, in `Ode.Clock`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {F : Field E} {p q : F.dom} {a : ℝ}

omit [CompleteSpace E] in
/-- A solution is of class `C¹`: its derivative is continuous. -/
theorem Field.IsSolution.continuousOn_deriv {I : Set ℝ} {ξ : ℝ → E} (h : F.IsSolution I ξ) : ContinuousOn (fun t => F (t, ξ t)) I :=
  F.continuousOn.comp (continuousOn_id.prodMk h.continuousOn) fun t ht => (h t ht).1

/-! ### Continuity of the maximal solution in all the variables -/

/-- The pairs of an event and of a time of its life. -/
def Field.lifeSet (F : Field E) : Set (F.dom × ℝ) := {z | z.2 ∈ F.life z.1}

theorem eventually_sol {p : F.dom} {s : ℝ} (hs : s ∈ F.life p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : F.dom × ℝ in 𝓝 (p, s), z.2 ∈ F.life z.1 ∧ ‖F.sol z.1 z.2 - F.sol p s‖ < η := by
  obtain ⟨a, c, hpa, hsa, -, hsol⟩ := exists_Icc_life hs
  obtain ⟨δ, hδ, H⟩ := exists_solution_near (Ioo_subset_Icc_self hpa) hsol (half_pos hη)
  obtain ⟨ρ, hρ, K, M, hM, hK⟩ := F.exists_box p.2
  obtain ⟨ε, hε, hερ, P⟩ := exists_solution_of_box hρ hM hK
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have hsc : ∀ᶠ r in 𝓝 s, ‖F.sol p r - F.sol p s‖ < η / 2 := by
    have : ContinuousAt (F.sol p) s := (isSolution_sol p).continuousOn.continuousAt ((isOpen_life p).mem_nhds hs)
    have := this (ball_mem_nhds _ (half_pos hη))
    filter_upwards [this] with r hr
    rwa [mem_preimage, mem_ball, dist_eq_norm] at hr
  have ht : ∀ᶠ q : F.dom in 𝓝 p, |q.1.1 - p.1.1| < min ε (δ / 2 / (M + 1)) := by
    have : Tendsto (fun q : F.dom => |q.1.1 - p.1.1|) (𝓝 p) (𝓝 |p.1.1 - p.1.1|) := by
      apply Continuous.tendsto; fun_prop
    rw [sub_self, abs_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hx : ∀ᶠ q : F.dom in 𝓝 p, ‖q.1.2 - p.1.2‖ < δ / 2 := by
    have : Tendsto (fun q : F.dom => ‖q.1.2 - p.1.2‖) (𝓝 p) (𝓝 ‖p.1.2 - p.1.2‖) := by
      apply Continuous.tendsto; fun_prop
    rw [sub_self, norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  have hac : ∀ᶠ q : F.dom in 𝓝 p, q.1.1 ∈ Ioo a c := continuous_time.continuousAt (Ioo_mem_nhds hpa.1 hpa.2)
  have hb : ∀ᶠ q : F.dom in 𝓝 p, q.1 ∈ closedBall p.1 (ρ / 2) :=
    continuous_subtype_val.continuousAt (closedBall_mem_nhds _ (half_pos hρ))
  rw [nhds_prod_eq]
  filter_upwards [(ht.and (hx.and (hac.and hb))).prod_mk (hsc.and (Ioo_mem_nhds hsa.1 hsa.2))]
  rintro ⟨q, r⟩ ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  obtain ⟨ξ, k1, k2, k3⟩ := P q.1 h4
  have h1' := h1.trans_le (min_le_left _ _)
  have h1'' := h1.trans_le (min_le_right _ _)
  rw [abs_lt] at h1'
  have hpI : p.1.1 ∈ Icc (q.1.1 - ε) (q.1.1 + ε) := ⟨by linarith, by linarith⟩
  have hqI : q.1.1 ∈ Icc (q.1.1 - ε) (q.1.1 + ε) := ⟨by linarith, by linarith⟩
  have hbd : ‖ξ p.1.1 - ξ q.1.1‖ ≤ M * ‖p.1.1 - q.1.1‖ := by
    refine (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t ht => (k2 t ht).2) (fun t ht => ?_) hqI hpI
    exact (hM t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ (k3 t)).2
  have hy : ‖ξ p.1.1 - F.sol p p.1.1‖ < δ := by
    rw [sol_time]
    have e1 : (M : ℝ) * ‖p.1.1 - q.1.1‖ ≤ δ / 2 := by
      rw [Real.norm_eq_abs, abs_sub_comm]
      rw [lt_div_iff₀ hM1] at h1''
      nlinarith [abs_nonneg (q.1.1 - p.1.1), M.2]
    have := norm_sub_le_norm_sub_add_norm_sub (ξ p.1.1) (ξ q.1.1) p.1.2
    rw [k1] at this
    rw [k1] at hbd
    linarith
  obtain ⟨ζ, l1, l2, l3⟩ := H _ hy
  have he : ζ q.1.1 = q.1.2 := by
    rw [← k1]
    exact Solution.eqOn ordConnected_uIcc (l2.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hpa) (Ioo_subset_Icc_self h3)))
      (k2.mono (uIcc_subset_Icc hpI hqI)) left_mem_uIcc l1 right_mem_uIcc
  have hr := Ioo_subset_Icc_self h6
  refine ⟨subset_life ordConnected_Icc l2 (Ioo_subset_Icc_self h3) he hr, ?_⟩
  rw [eqOn_sol ordConnected_Icc l2 (Ioo_subset_Icc_self h3) he hr]
  have := norm_sub_le_norm_sub_add_norm_sub (ζ r) (F.sol p r) (F.sol p s)
  linarith [l3 r hr]

theorem isOpen_lifeSet (F : Field E) : IsOpen F.lifeSet :=
  isOpen_iff_mem_nhds.2 fun _ hz => (eventually_sol (η := 1) hz one_pos).mono fun _ h => h.1

theorem continuousAt_sol {z : F.dom × ℝ} (hz : z ∈ F.lifeSet) : ContinuousAt (fun z : F.dom × ℝ => F.sol z.1 z.2) z := by
  refine Metric.tendsto_nhds.2 fun η hη => (eventually_sol hz hη).mono fun w hw => ?_
  rw [dist_eq_norm]; exact hw.2

/-! ### The slice `S_a` and its domain `D_a` -/

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The initial surface `S_a`: the events of the time `a`. -/
def Field.slice (F : Field E) (a : ℝ) : Set F.dom := {p | p.1.1 = a}

omit [CompleteSpace E] in
/-- `D_a`: the events whose maximal solution is defined at the time `a`. -/
def Field.domain (F : Field E) (a : ℝ) : Set F.dom := {p | a ∈ F.life p}

omit [CompleteSpace E] in
theorem slice_subset_domain : F.slice a ⊆ F.domain a := by
  rintro p rfl
  exact mem_life p

/-- `thm:ode-domain` (2): **`D_a` is open.** -/
theorem isOpen_domain (F : Field E) (a : ℝ) : IsOpen (F.domain a) :=
  (isOpen_lifeSet F).preimage (f := fun p : F.dom => (p, a)) (by fun_prop)

/-- `D_a`, as an open set of events. -/
def Field.domainOpens (F : Field E) (a : ℝ) : Opens F.dom := ⟨F.domain a, isOpen_domain F a⟩

theorem mem_domainOpens : p ∈ F.domainOpens a ↔ a ∈ F.life p := Iff.rfl

/-- `D_a` contains the whole graph of a maximal solution as soon as it contains one point of it. -/
theorem mem_domain_of_mem_orbit (h : q ∈ F.orbit p) (hp : p ∈ F.domain a) : q ∈ F.domain a := by
  rw [Field.domain, mem_setOf_eq, life_eq h]; exact hp

/-- The relations of `D_a` are those of `Ω`. -/
theorem le_domainOpens_iff : (causality F).le (F.domainOpens a) p q ↔ p ∈ F.domain a ∧ (causality F).le ⊤ p q := by
  refine ⟨fun h => ⟨(causality F).le_mem_left h, (causality F).le_mono le_top h⟩, fun ⟨hp, h⟩ => ?_⟩
  have h' := le_top_iff.1 h
  refine le_iff_orbit.2 ⟨h'.1, h'.2, fun s hs => ?_⟩
  have hs' := (ordConnected_life p).out (mem_life p) h'.2.1 hs
  exact ⟨F.at p hs', mem_domain_of_mem_orbit (at_mem_orbit hs') hp, rfl⟩

/-- `thm:ode-domain` (1): **`D_a` is the domain of dependence of `S_a`**: the events such that every inextensible causal curve through
them meets `S_a`. -/
theorem domain_eq_dependenceDomain (F : Field E) (a : ℝ) : F.domain a = (causality F).dependenceDomain ⊤ (F.slice a) := by
  ext p
  constructor
  · refine fun hp => ⟨trivial, ?_⟩
    rintro I c hc ⟨t, ht, rfl⟩
    refine ⟨F.at (c t) hp, ?_, rfl⟩
    rw [image_eq_orbit hc ht]
    exact at_mem_orbit _
  · rintro ⟨-, h⟩
    obtain ⟨q, hq, rfl⟩ := h _ _ (inextensible_sol p) (by rw [image_lift_sol]; exact mem_orbit_self p)
    rw [image_lift_sol] at hq
    exact hq.1

/-- An inextensible curve of `D_a` is an inextensible curve of `Ω`. -/
theorem inextensible_top_of_domain {I : Set ℝ} {c : ℝ → F.dom} (hc : (causality F).Inextensible (F.domainOpens a) I c) :
    (causality F).Inextensible ⊤ I c := by
  refine ⟨⟨hc.1.nonempty, hc.1.ordConnected, fun x hx y hy => (hc.1.curve x hx y hy).mono_opens (causality F).isRelFamily_le le_top⟩, ?_⟩
  rintro ⟨I', c', hc', ⟨φ, h1, h2, h3, h4⟩, hn⟩
  obtain ⟨t, ht⟩ := hc.1.nonempty
  refine hc.2 ⟨I', c', ⟨hc'.nonempty, hc'.ordConnected, fun x hx y hy => ?_⟩, ⟨φ, h1, h2, h3, h4⟩, hn⟩
  refine CurveOn.restrict (hc'.curve x hx y hy) le_rfl le_rfl le_top fun s hs => ?_
  have hs' := hc'.ordConnected.out hx hy hs
  refine mem_domain_of_mem_orbit (image_subset_orbit hc' (h2 ht) (mem_image_of_mem _ hs')) ?_
  rw [h4 t ht]; exact hc.1.mem ht

/-- `thm:ode-domain` (2): **`S_a` is a Cauchy surface of `D_a`.** -/
theorem isCauchySurfaceOn_domain (F : Field E) (a : ℝ) : (causality F).IsCauchySurfaceOn (F.domainOpens a) (F.slice a) := by
  intro I c hc
  obtain ⟨t, ht⟩ := hc.1.nonempty
  have hD : a ∈ F.life (c t) := hc.1.mem ht
  rw [image_eq_orbit (inextensible_top_of_domain hc) ht]
  exact ⟨F.at _ hD, ⟨at_mem_orbit hD, rfl⟩, fun q hq => eq_of_mem_orbit hq.1 (at_mem_orbit hD) hq.2⟩

/-- The point where the solution through `p ∈ D_a` meets `S_a`. -/
noncomputable def Field.foot (F : Field E) (a : ℝ) (p : F.domain a) : F.slice a := ⟨F.at p.1 p.2, rfl⟩

theorem foot_mem_orbit (p : F.domain a) : (F.foot a p).1 ∈ F.orbit p.1 := at_mem_orbit p.2

theorem continuous_foot (F : Field E) (a : ℝ) : Continuous (F.foot a) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_const.prodMk ?_) _) _
  refine continuous_iff_continuousAt.2 fun p => ?_
  exact (continuousAt_sol (z := (p.1, a)) p.2).comp (f := fun p : F.domain a => (p.1, a)) (by fun_prop)

/-- Two events of `D_a` are on one solution if and only if they have the same foot. -/
theorem foot_eq_iff {p q : F.domain a} : F.foot a p = F.foot a q ↔ q.1 ∈ F.orbit p.1 := by
  constructor
  · intro h
    have h1 := orbit_eq (foot_mem_orbit p)
    have h2 := orbit_eq (foot_mem_orbit q)
    rw [← h1, h, h2]
    exact mem_orbit_self _
  · intro h
    refine Subtype.ext (eq_of_mem_orbit (foot_mem_orbit p) ?_ rfl)
    have := foot_mem_orbit q
    rwa [orbit_eq h] at this

theorem le_domain_iff {p q : F.domain a} : (causality F).le (F.domainOpens a) p.1 q.1 ↔ F.foot a p = F.foot a q ∧ p.1.1.1 ≤ q.1.1.1 := by
  rw [le_domainOpens_iff, le_top_iff, foot_eq_iff]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨p.2, h.2, h.1⟩⟩

/-- `thm:ode-domain` (2): **`≤` is closed in `D_a × D_a`**, for the relation of `D_a`, which is that of `Ω` (`le_domainOpens_iff`). -/
theorem isClosed_le_domain (F : Field E) (a : ℝ) :
    IsClosed {z : F.domain a × F.domain a | (causality F).le (F.domainOpens a) z.1.1 z.2.1} := by
  simp only [le_domain_iff, setOf_and]
  have hf := continuous_foot F a
  exact (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).inter (isClosed_le (by fun_prop) (by fun_prop))

end Causal.Ode
