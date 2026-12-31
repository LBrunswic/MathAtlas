import Causal.Determination
import Causal.Ode.Domain
import Mathlib.Topology.Compactness.Compact

/-!
# Transport: the causality of an ordinary differential equation is that of a partial differential equation

`ex:transport` of `lectures/ett/15-determination.tex` (target `T-loc-ode-events`). No label of `ETT.tex` is marked.

> Let $\mathrm{Sol}(U)$ be the set of the continuous functions $u:U\to\R$ which are constant along the solutions of $x'=f(t,x)$ in $U$. If $E=\R^n$ and $u$ is
> of class $C^1$, this is the equation $\partial_tu+f\cdot\nabla_xu=0$. Its solutions are determined by the past, and by the future, for the causality of
> Definition `def:ode-causality`: if $v=u$ near an event $y$ which is just before $p$ on its solution, then $v=u$ near $p$, because the solutions which pass near $p$
> have passed near $y$.

* `transport F`: the equation (`Equation`) on the events whose solutions on `U` are the continuous functions which are constant along the
  solutions of `x' = F (t, x)` in `U`; `mem_transport_iff` is this in words of solutions.
* `mem_transport_iff_fderiv`: for `u` differentiable, this is `∂_t u + F · ∇_x u = 0`, in every Banach space.
* `transport_determinedByPast`, `transport_determinedByFuture`: its solutions are determined by the past, and by the future, for the
  causality of the ordinary differential equation. `transport_eventually` is the last sentence of the text.

## Hypothesis checklist

| the notes | here |
|---|---|
| `E = ℝⁿ` and `u` of class `C¹`, for the partial differential equation | ⚠ weakened: `E` a Banach space, `u` differentiable at each event of `U` |
| determined by the past | ✓ `Causality.DeterminedByPast` (`Causal.Determination`) |

## SCOPE (disclosed)

`U` is any small open neighbourhood in the definition of « determined »; the proof takes the interior of the given one. Nothing is said of the slowest
causality for which the solutions are determined.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal.Ode

open Set TopologicalSpace Topology Metric Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The equation of transport.** -/
def transport (F : Field E) : Equation F.dom ℝ where
  Sol U := {u | Continuous u ∧ ∀ x y : U, (causality F).le U x y → u x = u y}
  restrict h u hu := ⟨hu.1.comp (by fun_prop), fun x y hxy => hu.2 _ _ ((causality F).le_mono h hxy)⟩
  glue := by
    intro U 𝒪 h𝒪 hcov u hu
    constructor
    · refine continuous_iff_continuousAt.2 fun x => ?_
      obtain ⟨O, hO, hx⟩ := hcov x x.2
      have h1 : IsOpenEmbedding fun z : O => (⟨z, h𝒪 O hO z.2⟩ : U) := by
        refine .of_continuous_injective_isOpenMap (by fun_prop) (fun a b h => Subtype.ext (congrArg (fun z : U => z.1) h)) fun V hV => ?_
        refine ⟨Subtype.val '' V, O.isOpen.isOpenMap_subtype_val _ hV, ?_⟩
        ext z
        constructor
        · rintro ⟨w, hw, e⟩; exact ⟨w, hw, Subtype.ext e⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
      exact (h1.continuousAt_iff (f := fun z : O => (⟨z, h𝒪 O hO z.2⟩ : U)) (x := ⟨x, hx⟩)).1 (hu O hO).1.continuousAt
    · intro x y hxy
      have h1 := ((causality F).glues U 𝒪 hcov U le_rfl x y).1 hxy
      have key : ∀ y : F.dom, Relation.TransGen (fun a b => ∃ O ∈ 𝒪, (causality F).le (U ⊓ O) a b) x y → ∀ hy : y ∈ U, u x = u ⟨y, hy⟩ := by
        intro y h
        have step : ∀ a b : F.dom, (∃ O ∈ 𝒪, (causality F).le (U ⊓ O) a b) → ∀ (ha : a ∈ U) (hb : b ∈ U), u ⟨a, ha⟩ = u ⟨b, hb⟩ := by
          rintro a b ⟨O, hO, hab⟩ ha hb
          exact (hu O hO).2 ⟨a, ((causality F).le_mem_left hab).2⟩ ⟨b, ((causality F).le_mem_right hab).2⟩
            ((causality F).le_mono inf_le_right hab)
        induction h with
        | single h => exact step _ _ h x.2
        | @tail b c _ h ih =>
          intro hc
          have hb : b ∈ U := by
            obtain ⟨O, -, h⟩ := h
            exact ((causality F).le_mem_left h).1
          exact (ih hb).trans (step _ _ h hb hc)
      exact key y h1 y.2

variable {F : Field E}

theorem mem_transport {U : Opens F.dom} {u : U → ℝ} : u ∈ (transport F).Sol U ↔
    Continuous u ∧ ∀ x y : U, (causality F).le U x y → u x = u y := Iff.rfl

/-- The solutions of `transport F` on `U` are the continuous functions which are constant along the solutions of `x' = F (t, x)` in `U`. -/
theorem mem_transport_iff {U : Opens F.dom} {u : U → ℝ} : u ∈ (transport F).Sol U ↔ Continuous u ∧
    ∀ (I : Set ℝ) (ξ : ℝ → E), I.OrdConnected → F.IsSolution I ξ → (∀ s ∈ I, ∃ m ∈ U, m.1 = (s, ξ s)) →
      ∀ x y : U, x.1.1.1 ∈ I → y.1.1.1 ∈ I → ξ x.1.1.1 = x.1.1.2 → ξ y.1.1.1 = y.1.1.2 → u x = u y := by
  rw [mem_transport]
  refine and_congr_right fun _ => ⟨fun h I ξ hI hξ hU x y hx hy ex ey => ?_, fun h x y hxy => ?_⟩
  · rcases le_total x.1.1.1 y.1.1.1 with hle | hle
    · exact h x y ⟨hle, ξ, ex, ey, hξ.mono (hI.out hx hy), fun s hs => hU s (hI.out hx hy hs)⟩
    · exact (h y x ⟨hle, ξ, ey, ex, hξ.mono (hI.out hy hx), fun s hs => hU s (hI.out hy hx hs)⟩).symm
  · obtain ⟨hle, ξ, ex, ey, hξ, hU⟩ := hxy
    exact h _ ξ ordConnected_Icc hξ hU x y ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ ex ey

variable [CompleteSpace E]

/-- The solution of `p ∈ U` stays in `U` for a small time. -/
theorem exists_ball_mem {U : Opens F.dom} {p : F.dom} (hp : p ∈ U) :
    ∃ δ > 0, ∀ r ∈ ball p.1.1 δ, r ∈ F.life p ∧ ∃ m ∈ U, m.1 = (r, F.sol p r) := by
  have hl := (isOpen_life p).mem_nhds (mem_life p)
  have hc : ContinuousAt (fun r => (r, F.sol p r)) p.1.1 := continuousAt_id.prodMk ((isSolution_sol p).continuousOn.continuousAt hl)
  have h : (p.1.1, F.sol p p.1.1) ∈ (imageOpens U : Set (ℝ × E)) := ⟨p, hp, Prod.ext rfl (sol_time p).symm⟩
  exact Metric.mem_nhds_iff.1 (Filter.inter_mem hl (hc ((imageOpens U).isOpen.mem_nhds h)))

/-- **Near an event, the solutions go through a neighbourhood of an earlier, or later, event**: if the solution of `p` stays in `U` between
the time of `p` and the time `s`, so do the solutions through the events near `p`. -/
theorem eventually_forall_mem {U : Opens F.dom} {p : F.dom} {s : ℝ} (hs : s ∈ F.life p)
    (h : ∀ r ∈ uIcc p.1.1 s, ∃ m ∈ U, m.1 = (r, F.sol p r)) :
    ∀ᶠ z in 𝓝 p, ∀ r ∈ uIcc z.1.1 s, r ∈ F.life z ∧ ∃ m ∈ U, m.1 = (r, F.sol z r) := by
  -- the pairs of an event and a time at which its solution is in `U`
  set G : Set (F.dom × ℝ) := {z | z.2 ∈ F.life z.1 ∧ (z.2, F.sol z.1 z.2) ∈ (imageOpens U : Set (ℝ × E))} with hG
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun z hz => ?_
    have h1 : ContinuousAt (fun z : F.dom × ℝ => (z.2, F.sol z.1 z.2)) z := continuousAt_snd.prodMk (continuousAt_sol hz.1)
    exact Filter.inter_mem ((isOpen_lifeSet F).mem_nhds hz.1) (h1 ((imageOpens U).isOpen.mem_nhds hz.2))
  have hsub : ({p} : Set F.dom) ×ˢ uIcc p.1.1 s ⊆ G := by
    rintro ⟨z, r⟩ ⟨rfl, hr⟩
    exact ⟨(ordConnected_life z).uIcc_subset (mem_life z) hs hr, h r hr⟩
  obtain ⟨A, B, hA, hB, hpA, hsB, hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_uIcc hGo hsub
  -- a ball around the time of `p` in `B`
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hB p.1.1 (hsB left_mem_uIcc)
  have h2 : ∀ᶠ z : F.dom in 𝓝 p, z.1.1 ∈ ball p.1.1 δ := continuous_time.continuousAt (ball_mem_nhds _ hδ)
  filter_upwards [hA.mem_nhds (hpA rfl), h2] with z hz hz' r hr
  have hrB : r ∈ B := by
    have : uIcc z.1.1 s ⊆ uIcc z.1.1 p.1.1 ∪ uIcc p.1.1 s := uIcc_subset_uIcc_union_uIcc
    rcases this hr with h' | h'
    · refine hball ?_
      rw [Real.ball_eq_Ioo] at hz' ⊢
      exact ordConnected_Ioo.uIcc_subset hz' ⟨by linarith, by linarith⟩ h'
    · exact hsB h'
  exact hAB (show (z, r) ∈ A ×ˢ B from ⟨hz, hrB⟩)

/-- Both directions of time at once: a solution `v` on `U` which is equal to `u` near one event of the solution of `p` in `U` is equal to `u`
near `p`. -/
theorem transport_eventually {u : F.dom → ℝ} (hu : (transport F).IsSolution u) {U : Opens F.dom} {v : U → ℝ} (hv : v ∈ (transport F).Sol U)
    {p : F.dom} {s : ℝ} (hs : s ∈ F.life p) (h : ∀ r ∈ uIcc p.1.1 s, ∃ m ∈ U, m.1 = (r, F.sol p r))
    (he : ∀ᶠ z in 𝓝 (F.at p hs), ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z) : ∀ᶠ z in 𝓝 p, ∀ hz : z ∈ U, v ⟨z, hz⟩ = u z := by
  have h1 : Tendsto (fun z : F.dom => F.lift p (F.sol z) s) (𝓝 p) (𝓝 (F.at p hs)) := by
    rw [tendsto_subtype_rng]
    have h2 : ContinuousAt (fun z : F.dom => (s, F.sol z s)) p :=
      continuousAt_const.prodMk ((continuousAt_sol (z := (p, s)) hs).comp (f := fun z : F.dom => (z, s)) (by fun_prop))
    refine h2.tendsto.congr' ?_
    filter_upwards [(isOpen_domain F s).mem_nhds hs] with z hz
    exact (Field.lift_val (isSolution_sol z s hz).1).symm
  filter_upwards [eventually_forall_mem hs h, h1.eventually he] with z hz hz' hzU
  obtain ⟨hsz, m, hmU, hm⟩ := hz s right_mem_uIcc
  have e : F.lift p (F.sol z) s = m := Subtype.ext ((Field.lift_val (isSolution_sol z s hsz).1).trans hm.symm)
  rw [e] at hz'
  have hmo : m ∈ F.orbit z := mem_orbit_iff.2 ⟨s, hsz, hm⟩
  have hms : m.1.1 = s := by rw [hm]
  have hvm : v ⟨z, hzU⟩ = v ⟨m, hmU⟩ := by
    refine (mem_transport_iff.1 hv).2 _ (F.sol z) ordConnected_uIcc
      ((isSolution_sol z).mono ((ordConnected_life z).uIcc_subset (mem_life z) hsz)) (fun r hr => (hz r hr).2) _ _ left_mem_uIcc ?_
      (sol_time z) hmo.2
    show m.1.1 ∈ _
    rw [hms]; exact right_mem_uIcc
  have hum : u z = u m := by
    rcases mem_orbit_iff_le.1 hmo with h' | h'
    · exact hu.2 ⟨z, trivial⟩ ⟨m, trivial⟩ h'
    · exact (hu.2 ⟨m, trivial⟩ ⟨z, trivial⟩ h').symm
  rw [hvm, hz' hmU, hum]

/-- `ex:transport`: **the solutions of the equation of transport are determined by the past**, for the causality of the ordinary
differential equation. -/
theorem transport_determinedByPast {u : F.dom → ℝ} (hu : (transport F).IsSolution u) : (causality F).DeterminedByPast (transport F) u := by
  intro p N hN
  refine ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv h => ?_⟩
  set U : Opens F.dom := ⟨interior N, isOpen_interior⟩
  obtain ⟨a, ha, hmem⟩ : ∃ a < p.1.1, ∀ r ∈ Icc a p.1.1, r ∈ F.life p ∧ ∃ m ∈ U, m.1 = (r, F.sol p r) := by
    obtain ⟨δ, hδ, hball⟩ := exists_ball_mem (U := U) (p := p) (mem_interior_iff_mem_nhds.2 hN)
    refine ⟨p.1.1 - δ / 2, by linarith, fun r hr => hball r ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hal := (hmem a ⟨le_rfl, ha.le⟩).1
  refine transport_eventually hu hv hal (fun r hr => (hmem r (by rwa [uIcc_of_ge ha.le] at hr)).2) (h _ ?_ ?_)
  · refine le_iff_orbit.2 ⟨ha.le, mem_orbit_symm (at_mem_orbit hal), fun r hr => ?_⟩
    rw [sol_eqOn (at_mem_orbit hal) (hmem r hr).1]
    exact (hmem r hr).2
  · exact fun e => ha.ne (congrArg (fun q : F.dom => q.1.1) e)

/-- The solutions are determined by the future too. -/
theorem transport_determinedByFuture {u : F.dom → ℝ} (hu : (transport F).IsSolution u) :
    (causality F).DeterminedByFuture (transport F) u := by
  intro p N hN
  refine ⟨⟨interior N, isOpen_interior⟩, mem_interior_iff_mem_nhds.2 hN, interior_subset, fun v hv h => ?_⟩
  set U : Opens F.dom := ⟨interior N, isOpen_interior⟩
  obtain ⟨a, ha, hmem⟩ : ∃ a > p.1.1, ∀ r ∈ Icc p.1.1 a, r ∈ F.life p ∧ ∃ m ∈ U, m.1 = (r, F.sol p r) := by
    obtain ⟨δ, hδ, hball⟩ := exists_ball_mem (U := U) (p := p) (mem_interior_iff_mem_nhds.2 hN)
    refine ⟨p.1.1 + δ / 2, by linarith, fun r hr => hball r ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hal := (hmem a ⟨ha.le, le_rfl⟩).1
  refine transport_eventually hu hv hal (fun r hr => (hmem r (by rwa [uIcc_of_le ha.le] at hr)).2) (h _ ?_ ?_)
  · exact le_iff_orbit.2 ⟨ha.le, at_mem_orbit hal, fun r hr => (hmem r hr).2⟩
  · exact fun e => ha.ne' (congrArg (fun q : F.dom => q.1.1) e)

/-- **For a differentiable `u`, the equation is `∂_t u + F · ∇_x u = 0`**: the derivative of `u` along `(1, F)` is `0`. -/
theorem mem_transport_iff_fderiv {U : Opens F.dom} {u : ℝ × E → ℝ} (hu : ∀ p ∈ U, DifferentiableAt ℝ u p.1) :
    (fun x : U => u x.1.1) ∈ (transport F).Sol U ↔ ∀ p ∈ U, fderiv ℝ u p.1 (1, F p.1) = 0 := by
  -- the derivative of `u` along a solution
  have hd : ∀ {I : Set ℝ} {ξ : ℝ → E}, F.IsSolution I ξ → ∀ s ∈ I, ∀ m ∈ U, m.1 = (s, ξ s) →
      HasDerivWithinAt (fun r => u (r, ξ r)) (fderiv ℝ u m.1 (1, F m.1)) I s := by
    intro I ξ h s hs m hm e
    have h1 : HasFDerivAt u (fderiv ℝ u m.1) (s, ξ s) := by rw [← e]; exact (hu m hm).hasFDerivAt
    rw [e] at h1 ⊢
    exact h1.comp_hasDerivWithinAt s ((hasDerivWithinAt_id s I).prodMk (h s hs).2)
  constructor
  · intro h p hp
    have hp' : (p.1.1, F.sol p p.1.1) = p.1 := Prod.ext rfl (sol_time p)
    have h1 : HasDerivAt (fun r => u (r, F.sol p r)) (fderiv ℝ u p.1 (1, F p.1)) p.1.1 :=
      (hd (isSolution_sol p) _ (mem_life p) p hp hp'.symm).hasDerivAt ((isOpen_life p).mem_nhds (mem_life p))
    obtain ⟨δ, hδ, hball⟩ := exists_ball_mem hp
    have h3 : (fun r => u (r, F.sol p r)) =ᶠ[𝓝 p.1.1] fun _ => u p.1 := by
      filter_upwards [ball_mem_nhds _ hδ] with r hr
      obtain ⟨m, hmU, hm⟩ := (hball r hr).2
      have hm1 : m.1.1 = r := by rw [hm]
      have := (mem_transport_iff.1 h).2 (ball p.1.1 δ) (F.sol p) (by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo)
        ((isSolution_sol p).mono fun r hr => (hball r hr).1) (fun r hr => (hball r hr).2) ⟨m, hmU⟩ ⟨p, hp⟩
        (by show m.1.1 ∈ _; rwa [hm1]) (mem_ball_self hδ) (by show F.sol p m.1.1 = m.1.2; rw [hm]) (sol_time p)
      rw [← hm]; exact this
    exact h1.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq h3)
  · intro h
    refine ⟨continuous_iff_continuousAt.2 fun x => (hu x.1 x.2).continuousAt.comp (f := fun x : U => x.1.1) (by fun_prop), fun x y hxy => ?_⟩
    obtain ⟨hle, ξ, ex, ey, hξ, hU⟩ := hxy
    have h1 : ∀ s ∈ Icc x.1.1.1 y.1.1.1, HasDerivWithinAt (fun r => u (r, ξ r)) 0 (Icc x.1.1.1 y.1.1.1) s := fun s hs => by
      obtain ⟨m, hmU, hm⟩ := hU s hs
      rw [← h m hmU]
      exact hd hξ s hs m hmU hm
    have h2 := (convex_Icc x.1.1.1 y.1.1.1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) h1 (fun _ _ => by simp)
      ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, ex, ey] at h2
    exact h2.symm

end Causal.Ode
