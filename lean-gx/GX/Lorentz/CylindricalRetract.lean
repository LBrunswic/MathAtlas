import GX.Lorentz.CylindricalBasis
import GX.BBS.CauchyPrinted
import GX.BBS.ClassisingPrinted

/-!
# BBS § 7.2: small cylindrical neighbourhoods of a point of a slice, and the slab between their slices as a deformation retract, for particle structures; the same with other singular lines away from the slice

Target `T-bbs-s7-cylindrical-general` (`roadmap/roadmap.toml`, paper `bbs`; `papers/bbs/NOTES-3+1.md`
N69 §§ 1–2; DEC-291, DEC-292). The row `bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex`
l.3031–3040) is marked in `GX/Lorentz/SmoothSlices.lean`, with `S₋`, `S₊` of class `C^∞` off the lines, for particle
structures (DEC-389); here `S₋`, `S₊` are of record, `C¹`. **0 `sorry`**, standard axioms.

> Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. (l.3020)
>
> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family of
> neighborhoods. There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. (l.3035–3038)

## Main declarations

* **`GX.CylindricalRetract.itemize_spacelike_slice_through`**: `A` a Hausdorff **particle structure** at
  κ = −1, `S₀ ≃ₜ T` a Cauchy surface of record with countably many components, `p ∈ S₀`. Both bullets, the
  second in the form of DEC-291: every neighbourhood of `p` contains a cylindrical `U` whose slices `S₋`,
  `S₊` bound an open `M' ⊇ U`, `M' ≃ₜ T × ℝ`, of frontier `S₋ ∪ S₊`; `closure M'` is a strong deformation
  retract of `M`, `M'` a weak one. The clauses on `U`, `M'`, `S₋`, `S₊` are `IsSlabFor`.
* **Beyond particle structures** (`A` any singular structure at κ = −1; `M` T3, second countable; the
  points *of `S₀`* regular or on particles, `IsRegularOrParticle`; `I^±` those of the whole of `M`):
  `nhds_hasBasis_isCylindrical_of_regularOrParticle`, the first bullet and `IsSlabFor`, with no hypothesis
  on the other singular points; `itemize_spacelike_slice_through_of_isPushable`, both bullets when `C` is
  pushable (`IsPushable`: every point is moved strictly to its future by a continuous map of `M` to itself
  with causal tracks, and to its past by another).
* What excludes the other cases: `isInteraction_false` (no interaction, on `S₀` or off it, unless isolated
  in `M`); `no_nhds_hasBasis_of_eq_empty` (the first bullet fails at a `p` with `I⁺(p) = ∅` or `I⁻(p) = ∅`);
  `IsPushable.nonempty` (then `C` is not pushable).
* Tools. `slab_retracts`: retraction along the tracks of two clocks (`IsClock`) of `S₀`, each stopped at a
  surface; the hitting time is not continuous, the stopped track is (`continuous_stop`). `exists_clocks`:
  clocks from countably many pushes each of which returns for ever; no homeomorphism, no smallness.
  `exists_isCylSlab`: `S₀` acausal, not assumed Cauchy. `isSided_of_local`, `isSided_extend`: sides
  (`GX.SlicePushOff.IsSided`) in an open `W ⊇ S₀` give sides in `M`, without the push-up property of `M`.
  `nonempty_of_le`: for any structure at κ = −1, `x ≤ y` and `I⁻(x) ≠ ∅` give `I⁻(y) ≠ ∅`.
* Instances: `itemize_spacelike_slice_through_instance` (`ℝ × HypPlaneCone θ`, `{t = 0}` not compact, `p` on
  the particle), `itemize_spacelike_slice_through_instance_compact` (a cone sphere with three particles).

## Hypothesis checklist

| the paper, in the statement of record DEC-291, DEC-292 | here |
|---|---|
| `M` a singular spacetime | ⚠ read (DEC-389 (c)): a Hausdorff particle structure at κ = −1, any cone angles; ⚠ weakened in the two general theorems |
| `M` homeomorphic to `S × ℝ` | ⚠ read: `S₀ ≃ₜ T`, `T` being the printed `S`; `M ≃ₜ T × ℝ` is neither assumed nor claimed |
| a space-like slice through `p` | ✓ `IsCauchySurfaceFor C S₀`, `p ∈ S₀` (DEC-292) |
| (not printed) | `Countable (ConnectedComponents S₀)`; in the general theorems `T3Space M`, `SecondCountableTopology M` instead. All hold when `S` is a second countable surface and `M ≃ₜ S × ℝ` |
| « form a fundamental family of neighborhoods » | ✓ `(𝓝 p).HasBasis (A.IsCylindrical C T p) id` |
| « an open retract `M'` of `M` whose boundary is `S₋ ∪ S₊` » | DEC-291: open slab of that frontier, its closure a strong deformation retract, itself a weak one |
| which `U`, `S₋`, `S₊` the second bullet speaks of | ⚠ read: arbitrarily small `U`, each with its `S₋`, `S₊`, see SCOPE (b) |

## SCOPE (disclosed)

* **(a) The class** of the row is that of particle structures (DEC-389 (c)). No compiled instance of the two general theorems is off the
  class of particle structures: a Causality of record on a spacetime with another line is not built here.
* **(b) The quantifier of the second bullet.** « For each cylindrical `U` and each pair `S₋`, `S₊` as in the
  definition » is false (by hand, N69 § 2); « for each `U` there are such `S₋`, `S₊` » is not claimed.
* **(c) By hand only.** The second bullet is false for some `M` with a BTZ-like line off `S₀`, a line without
  future: `−dτ² + sin²τ dφ² + cos²τ ds²`, `φ` modulo 1, `−π/2 < τ ≤ 0`, with the line `τ = 0`;
  `S₀ = {τ = −π/4}` is `S¹ × ℝ` and `M` is contractible, so `M` is not `T × ℝ`. With `M ≃ₜ T × ℝ` (l.3020) it
  is false for some `T` of genus 2 with infinitely many ends (AUDIT-1 of this target). For some other `M`
  with such a line it holds. Particles, and light-like and space-like lines of degree 2, have pushes.
* **(d) `S₀` through a line which is not a particle** is not treated. A light-like line meets every Cauchy
  surface (by hand), so the lines off `S₀` are space-like.
* **(e) `S₋` and `S₊`** are space-like surfaces of record, as `IsCylindrical` asks; that they are Cauchy
  surfaces is not claimed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace

namespace GX.CylindricalRetract

open GX.SlicePushOff GX.SingularChartStructure

/-! ## 1. Retraction along tracks -/

section Retraction

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F : Set M} {Ψ : ℝ → M → M}

/-- **A clock for `S`**: tracks `s ↦ Ψ s z`, `s ≥ 0`, one from each point `z`, jointly continuous and
causal to the future for `C`, each of which reaches `F`, the future side of `S`. -/
structure IsClock (C : Causal.Causality M) (S F : Set M) (Ψ : ℝ → M → M) : Prop where
  cont : Continuous fun p : ℝ × M => Ψ p.1 p.2
  zero : ∀ z, Ψ 0 z = z
  mono : ∀ z s s', 0 ≤ s → s ≤ s' → C.le ⊤ (Ψ s z) (Ψ s' z)
  reach : ∀ z, ∃ s, 0 ≤ s ∧ Ψ s z ∈ F

/-- The time at which the track of `z` meets `S ∪ F`. -/
def hit (S F : Set M) (Ψ : ℝ → M → M) (z : M) : ℝ := sInf {s | 0 ≤ s ∧ Ψ s z ∈ S ∪ F}

/-- On or above `S` is not below it. -/
theorem compl_eq (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) : (S ∪ F) = Pᶜ := by
  ext z
  constructor
  · rintro (h | h) hP
    · exact disjoint_left.1 hs.disjoint_past hP h
    · exact disjoint_left.1 hs.disjoint hP h
  · intro h
    have : z ∈ P ∪ S ∪ F := hu ▸ mem_univ z
    rcases this with (h1 | h1) | h1
    exacts [absurd h1 h, Or.inl h1, Or.inr h1]

/-- On or below `S` is not above it. -/
theorem compl_eq' (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) : (P ∪ S) = Fᶜ := by
  have := compl_eq hs.dual (by rw [← hu]; ext; simp only [mem_union]; tauto)
  rw [← this, union_comm]

variable (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hΨ : IsClock C S F Ψ)
include hs hu hΨ

/-- The hitting time is reached. -/
theorem hit_spec (z : M) : 0 ≤ hit S F Ψ z ∧ Ψ (hit S F Ψ z) z ∈ S ∪ F := by
  have hc : IsClosed {s | 0 ≤ s ∧ Ψ s z ∈ S ∪ F} := by
    rw [compl_eq hs hu]
    exact isClosed_Ici.inter (hs.isOpen_past.isClosed_compl.preimage
      (hΨ.cont.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨s, h0, h1⟩ := hΨ.reach z
  exact hc.csInf_mem ⟨s, h0, Or.inr h1⟩ ⟨0, fun _ h => h.1⟩

omit [TopologicalSpace M] hs hu hΨ in
theorem hit_le {z : M} {s : ℝ} (h0 : 0 ≤ s) (h : Ψ s z ∈ S ∪ F) : hit S F Ψ z ≤ s :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩

omit hΨ in
theorem mem_below {z : M} {s : ℝ} (h0 : 0 ≤ s) (h : s < hit S F Ψ z) : Ψ s z ∈ P := by
  by_contra hn
  exact absurd (hit_le h0 (by rw [compl_eq hs hu]; exact hn)) (not_le.2 h)

/-- On or above `S` the hitting time is `0`. -/
theorem hit_eq_zero {z : M} (h : z ∈ S ∪ F) : hit S F Ψ z = 0 :=
  le_antisymm (hit_le le_rfl (by rwa [hΨ.zero])) (hit_spec hs hu hΨ z).1

/-- After the hitting time and before entering `F` the track does not move. -/
theorem eq_hit {z : M} {a : ℝ} (h : hit S F Ψ z ≤ a) (ha : Ψ a z ∉ F) : Ψ a z = Ψ (hit S F Ψ z) z := by
  obtain ⟨h0, h1⟩ := hit_spec hs hu hΨ z
  exact (hs.future _ _ (hΨ.mono z _ _ h0 h) h1).resolve_right ha

/-- The time run at the parameter `u ∈ [0, 1]`: `u / (1 − u)`, stopped at the hitting time. -/
def time (S F : Set M) (Ψ : ℝ → M → M) (u : ℝ) (z : M) : ℝ :=
  if u < 1 then min (u / (1 - u)) (hit S F Ψ z) else hit S F Ψ z

/-- The time run is between `0` and the hitting time. -/
theorem time_mem {u : ℝ} (h0 : 0 ≤ u) (z : M) : 0 ≤ time S F Ψ u z ∧ time S F Ψ u z ≤ hit S F Ψ z := by
  have := (hit_spec hs hu hΨ z).1
  unfold time; split_ifs with h
  · exact ⟨le_min (div_nonneg h0 (by linarith)) this, min_le_right _ _⟩
  · exact ⟨this, le_rfl⟩

/-- Up to the hitting time a track that starts off `F` is not in `F`. -/
theorem notMem_future {z : M} (hz : z ∉ F) {s : ℝ} (h0 : 0 ≤ s) (h : s ≤ hit S F Ψ z) : Ψ s z ∉ F := by
  intro hF
  have hc : Continuous fun t : ℝ => Ψ t z := hΨ.cont.comp (continuous_id.prodMk continuous_const)
  rcases h0.eq_or_lt with rfl | h0
  · rw [hΨ.zero] at hF; exact hz hF
  have hev : ∀ᶠ t in 𝓝[<] s, Ψ t z ∈ F :=
    (hc.continuousAt.mono_left nhdsWithin_le_nhds).eventually (hs.isOpen_future.mem_nhds hF)
  obtain ⟨t, ht, ht'⟩ := (hev.and (Ioo_mem_nhdsLT h0)).exists
  exact disjoint_left.1 hs.disjoint (mem_below hs hu ht'.1.le (ht'.2.trans_le h)) ht

/-- **The stopped tracks are jointly continuous**, although the hitting time is not: after it and
before `F` the track is at rest. -/
theorem continuous_stop :
    Continuous fun p : unitInterval × M => Ψ (time S F Ψ p.1 p.2) p.2 := by
  rw [continuous_iff_ultrafilter]
  rintro ⟨u, z⟩ g hg
  have hu0 : ∀ v : unitInterval, (0 : ℝ) ≤ v := fun v => v.2.1
  have hgu : Tendsto (fun p : unitInterval × M => (p.1 : ℝ)) g (𝓝 u) :=
    (continuous_subtype_val.comp continuous_fst).continuousAt.mono_left hg
  have hgz : Tendsto (fun p : unitInterval × M => p.2) g (𝓝 z) :=
    continuous_snd.continuousAt.mono_left hg
  obtain ⟨B, hB0, hB⟩ := hΨ.reach z
  have hBe : ∀ᶠ p : unitInterval × M in g, hit S F Ψ p.2 ≤ B := by
    have : Tendsto (fun p : unitInterval × M => Ψ B p.2) g (𝓝 (Ψ B z)) :=
      ((hΨ.cont.comp (continuous_const.prodMk continuous_id)).continuousAt (x := z)).tendsto.comp hgz
    filter_upwards [this.eventually (hs.isOpen_future.mem_nhds hB)] with p hp
    exact hit_le hB0 (Or.inr hp)
  -- the times converge
  have hmem : ∀ᶠ p : unitInterval × M in g, time S F Ψ p.1 p.2 ∈ Icc 0 B := by
    filter_upwards [hBe] with p hp
    have := time_mem hs hu hΨ (hu0 p.1) p.2
    exact ⟨this.1, this.2.trans hp⟩
  obtain ⟨a, ha, hga⟩ := isCompact_Icc.ultrafilter_le_nhds
    (g.map fun p : unitInterval × M => time S F Ψ p.1 p.2)
    (by rw [Ultrafilter.coe_map, le_principal_iff]; exact hmem)
  have hga : Tendsto (fun p : unitInterval × M => time S F Ψ p.1 p.2) g (𝓝 a) := hga
  have hlim : Tendsto (fun p : unitInterval × M => Ψ (time S F Ψ p.1 p.2) p.2) g (𝓝 (Ψ a z)) :=
    (hΨ.cont.continuousAt (x := (a, z))).tendsto.comp (hga.prodMk_nhds hgz)
  suffices h : Ψ a z = Ψ (time S F Ψ u z) z by rw [← h]; exact hlim
  -- past the hitting time the limit does not move
  have key : hit S F Ψ z ≤ a → Ψ a z = Ψ (hit S F Ψ z) z := by
    intro hle
    rcases hle.eq_or_lt with h | h
    · rw [h]
    refine eq_hit hs hu hΨ hle fun hF => ?_
    have ha0 : 0 < a := (hit_spec hs hu hΨ z).1.trans_lt h
    obtain ⟨p, h1, h2⟩ := ((hlim.eventually (hs.isOpen_future.mem_nhds hF)).and
      (hga.eventually (lt_mem_nhds ha0))).exists
    obtain ⟨h3, h4⟩ := time_mem hs hu hΨ (hu0 p.1) p.2
    refine notMem_future hs hu hΨ (fun hpF => ?_) h3 h4 h1
    rw [hit_eq_zero hs hu hΨ (Or.inr hpF)] at h4
    linarith
  rcases Ultrafilter.eventually_or.1 (show ∀ᶠ p : unitInterval × M in g,
      ((p.1 : ℝ) < 1 ∧ time S F Ψ p.1 p.2 = p.1 / (1 - p.1)) ∨
        (time S F Ψ p.1 p.2 = hit S F Ψ p.2 ∧ ((p.1 : ℝ) < 1 → hit S F Ψ p.2 ≤ p.1 / (1 - p.1))) from
      Eventually.of_forall fun p => by
        unfold time; split_ifs with h
        · rcases le_total ((p.1 : ℝ) / (1 - p.1)) (hit S F Ψ p.2) with h' | h'
          · exact Or.inl ⟨h, min_eq_left h'⟩
          · exact Or.inr ⟨min_eq_right h', fun _ => h'⟩
        · exact Or.inr ⟨rfl, fun h' => absurd h' h⟩) with hc | hc
  · -- the time is `u / (1 - u)`
    have hprod : a * (1 - u) = u := by
      refine tendsto_nhds_unique (f := fun p : unitInterval × M => time S F Ψ p.1 p.2 * (1 - p.1))
        (l := (g : Filter _)) (hga.mul (tendsto_const_nhds.sub hgu)) (hgu.congr' ?_)
      filter_upwards [hc] with p hp
      rw [hp.2, div_mul_cancel₀ _ (by linarith [hp.1])]
    have hu1 : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 fun h => by rw [h] at hprod; simp at hprod
    have hau : a = u / (1 - u) := by rw [eq_div_iff (by linarith)]; exact hprod
    rw [time, if_pos hu1, ← hau]
    rcases le_total a (hit S F Ψ z) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact key h
  · have hSF : Ψ a z ∈ S ∪ F := by
      have hcl : IsClosed (S ∪ F) := by rw [compl_eq hs hu]; exact hs.isOpen_past.isClosed_compl
      refine hcl.mem_of_tendsto hlim ?_
      filter_upwards [hc] with p hp
      rw [hp.1]; exact (hit_spec hs hu hΨ p.2).2
    have hle := hit_le (Ψ := Ψ) ha.1 hSF
    rw [key hle, time]
    split_ifs with hu1
    · have hau : a ≤ u / (1 - u) := by
        rw [le_div_iff₀ (by linarith)]
        refine le_of_tendsto_of_tendsto (hga.mul (tendsto_const_nhds.sub hgu)) hgu ?_
        filter_upwards [hc, hgu.eventually (gt_mem_nhds hu1)] with p hp hp1
        rw [hp.1]; exact (le_div_iff₀ (by linarith)).1 (hp.2 hp1)
      rw [min_eq_right (hle.trans hau)]
    · rfl

/-- **One side**: `M` retracts on what is on or above `S`, along the tracks. -/
theorem exists_retraction : ∃ K : unitInterval × M → M, Continuous K ∧ (∀ z, K (0, z) = z) ∧
    (∀ z, K (1, z) ∈ S ∪ F) ∧ (∀ u, ∀ z ∈ S ∪ F, K (u, z) = z) ∧ (∀ u z, C.le ⊤ z (K (u, z))) ∧
    ∀ u, ∀ z ∈ P ∪ S, K (u, z) ∈ P ∪ S := by
  refine ⟨_, continuous_stop hs hu hΨ, fun z => ?_, fun z => ?_, fun u z hz => ?_, fun u z => ?_,
    fun u z hz => ?_⟩
  · have := (hit_spec hs hu hΨ z).1
    simp [time, this, hΨ.zero]
  · have e : time S F Ψ ((1 : unitInterval) : ℝ) z = hit S F Ψ z := by simp [time]
    simp only [e]
    exact (hit_spec hs hu hΨ z).2
  · have h := time_mem hs hu hΨ u.2.1 z
    rw [hit_eq_zero hs hu hΨ hz] at h
    simp only; rw [le_antisymm h.2 h.1, hΨ.zero]
  · have := hΨ.mono z _ _ le_rfl (time_mem hs hu hΨ u.2.1 z).1
    rwa [hΨ.zero] at this
  · obtain ⟨h0, h1⟩ := time_mem hs hu hΨ u.2.1 z
    rw [compl_eq' hs hu] at hz ⊢
    exact notMem_future hs hu hΨ hz h0 h1

omit hs hu hΨ
/-- **The second bullet for given surfaces, from clocks.** `S₋`, `S₀`, `S₊` with sides that fill `M`,
`S₀` and what is above it being above `S₋`, `S₀` and what is below it being below `S₊`; a clock for
`S₀` to the future and one to the past. The slab `F₋ ∩ P₊` has frontier `S₋ ∪ S₊`, its closure is a
strong deformation retract of `M`, and the slab itself a weak one. That `S₋`, `S₊` are met by every
inextensible curve is not used. -/
theorem slab_retracts {S₀ P₀ F₀ Sm Pm Fm Sp Pp Fp : Set M} (h0 : IsSided C S₀ P₀ F₀)
    (hm : IsSided C Sm Pm Fm) (hp : IsSided C Sp Pp Fp) (u0 : P₀ ∪ S₀ ∪ F₀ = univ)
    (um : Pm ∪ Sm ∪ Fm = univ) (up : Pp ∪ Sp ∪ Fp = univ) (h1 : S₀ ∪ F₀ ⊆ Fm) (h2 : P₀ ∪ S₀ ⊆ Pp)
    {Ψ Φ : ℝ → M → M} (k0 : IsClock C S₀ F₀ Ψ) (k0' : IsClock C.dual S₀ P₀ Φ) :
    closure (Fm ∩ Pp) = (Sm ∪ Fm) ∩ (Sp ∪ Pp) ∧ frontier (Fm ∩ Pp) = Sm ∪ Sp ∧
    IsStrongDeformationRetract (closure (Fm ∩ Pp)) ∧ IsWeakDeformationRetract (Fm ∩ Pp) := by
  have km : IsClock C Sm Fm Ψ := ⟨k0.cont, k0.zero, k0.mono, fun z =>
    (k0.reach z).imp fun s h => ⟨h.1, h1 (Or.inr h.2)⟩⟩
  have kp : IsClock C.dual Sp Pp Φ := ⟨k0'.cont, k0'.zero, k0'.mono, fun z =>
    (k0'.reach z).imp fun s h => ⟨h.1, h2 (Or.inl h.2)⟩⟩
  have sw : ∀ {A B D : Set M}, A ∪ B ∪ D = univ → D ∪ B ∪ A = univ := fun h => by
    rw [← h]; ext; simp only [mem_union]; tauto
  -- the order of the surfaces
  have o1 : Sp ∪ Fp ⊆ Fm := fun z hz => h1 (by
    rw [compl_eq h0 u0]; intro hP
    rw [compl_eq hp up] at hz; exact hz (h2 (Or.inl hP)))
  have o2 : Pm ∪ Sm ⊆ Pp := fun z hz => h2 (by
    rw [compl_eq' h0 u0]; intro hF
    rw [compl_eq' hm um] at hz; exact hz (h1 (Or.inr hF)))
  have hcl : closure (Fm ∩ Pp) = (Sm ∪ Fm) ∩ (Sp ∪ Pp) := by
    apply Subset.antisymm
    · refine closure_minimal (inter_subset_inter subset_union_right subset_union_right) ?_
      rw [compl_eq hm um, union_comm Sp, compl_eq' hp up]
      exact hm.isOpen_past.isClosed_compl.inter hp.isOpen_future.isClosed_compl
    · rintro z ⟨h3 | h3, h4 | h4⟩
      · exact absurd h3 fun h => disjoint_left.1 hp.disjoint_past (o2 (Or.inr h)) h4
      · exact inter_comm Pp Fm ▸ hp.isOpen_past.inter_closure ⟨h4, hm.subset_closure_future h3⟩
      · exact hm.isOpen_future.inter_closure ⟨h3, hp.subset_closure_past h4⟩
      · exact subset_closure ⟨h3, h4⟩
  have hfr : frontier (Fm ∩ Pp) = Sm ∪ Sp := by
    rw [(hm.isOpen_future.inter hp.isOpen_past).frontier_eq, hcl]
    ext z
    constructor
    · rintro ⟨⟨h3 | h3, h4 | h4⟩, h5⟩
      exacts [Or.inl h3, Or.inl h3, Or.inr h4, absurd ⟨h3, h4⟩ h5]
    · rintro (h | h)
      · exact ⟨⟨Or.inl h, Or.inr (o2 (Or.inr h))⟩, fun h' => disjoint_left.1 hm.disjoint_future h h'.1⟩
      · exact ⟨⟨Or.inr (o1 (Or.inl h)), Or.inl h⟩, fun h' => disjoint_left.1 hp.disjoint_past h'.2 h⟩
  refine ⟨hcl, hfr, ?_, ?_⟩
  · rw [hcl]
    obtain ⟨K, cK, K0, K1, Kf, -, -⟩ := exists_retraction hm um km
    obtain ⟨L, cL, L0, L1, Lf, -, Ls⟩ := exists_retraction hp.dual (sw up) kp
    refine ⟨fun q => L (q.1, K q), cL.comp (continuous_fst.prodMk cK), fun z => by
      simp only [K0, L0], fun z => ⟨?_, L1 _⟩, fun u z hz => by
      simp only [Kf u z hz.1, Lf u z hz.2]⟩
    by_cases h : K (1, z) ∈ Sp ∪ Pp
    · simp only [Lf 1 _ h]; exact K1 z
    · have : K (1, z) ∈ Fp ∪ Sp := by
        rw [union_comm, compl_eq hp up]; exact fun h' => h (Or.inr h')
      have := Ls 1 _ this
      exact Or.inr (o1 (by rwa [union_comm] at this))
  · obtain ⟨K, cK, K0, K1, Kf, Kl, Ks⟩ := exists_retraction h0 u0 k0
    obtain ⟨L, cL, L0, L1, Lf, Ll, Ls⟩ := exists_retraction h0.dual (sw u0) k0'
    have pK : ∀ u, ∀ z ∈ Fm ∩ Pp, K (u, z) ∈ Fm ∩ Pp := fun u z hz => by
      by_cases h : z ∈ S₀ ∪ F₀
      · rwa [Kf u z h]
      · have h' : z ∈ P₀ ∪ S₀ := by
          rw [compl_eq' h0 u0]; exact fun h' => h (Or.inr h')
        exact ⟨(hm.future _ _ (Kl u z) (Or.inr hz.1)).elim (fun e => e.symm ▸ hz.1) id, h2 (Ks u z h')⟩
    have pL : ∀ u, ∀ z ∈ Fm ∩ Pp, L (u, z) ∈ Fm ∩ Pp := fun u z hz => by
      by_cases h : z ∈ S₀ ∪ P₀
      · rwa [Lf u z h]
      · have h' : z ∈ F₀ ∪ S₀ := by
          rw [union_comm, compl_eq h0 u0]; exact fun h' => h (Or.inr h')
        have h3 := h1 (by have := Ls u z h'; rwa [union_comm] at this)
        exact ⟨h3, (hp.past _ _ (Ll u z) (Or.inr hz.2)).elim (fun e => e.symm ▸ hz.2) id⟩
    refine ⟨fun q => L (q.1, K q), cL.comp (continuous_fst.prodMk cK), fun z => by
      simp only [K0, L0], fun z => ?_, fun u z hz => pL u _ (pK u z hz)⟩
    have h3 : L (1, K (1, z)) ∈ S₀ := by
      by_cases h : K (1, z) ∈ S₀ ∪ P₀
      · simp only [Lf 1 _ h]
        exact h0.mem_inter (K1 z) h
      · have h' : K (1, z) ∈ F₀ ∪ S₀ := by
          rw [union_comm]; exact K1 z
        have := Ls 1 _ h'
        exact h0.mem_inter (by rwa [union_comm] at this) (L1 _)
    exact ⟨h1 (Or.inl h3), h2 (Or.inr h3)⟩

/-- **Instance**: the vertical tracks of a static spacetime. -/
theorem isClock_static {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] :
    IsClock (Causal.staticCausality X) {q : ℝ × X | q.1 = 0}
      ((Causal.staticCausality X).Iplus ⊤ {q | q.1 = 0}) fun s q => (q.1 + s, q.2) := by
  refine ⟨by fun_prop, fun z => by simp, fun z s s' _ h => ?_, fun z => ⟨|z.1| + 1, by positivity, ?_⟩⟩
  · rcases h.eq_or_lt with rfl | h
    · exact (Causal.staticCausality X).le_refl trivial
    · exact (Causal.staticCausality X).le_of_lt (Causal.staticCausality.lt_top_iff.2 (by simpa using h))
  · exact ⟨(0, z.2), rfl, Causal.staticCausality.lt_top_iff.2 (by
      simp only [dist_self]; linarith [neg_abs_le z.1])⟩

end Retraction

/-! ## 2. Pushes, and tracks without limit -/

section Clocks

variable {M : Type*} [TopologicalSpace M]

/-- **A static chart at every point**: a chart in some `ℝ × X`, `X` a locally compact geodesic space,
where `C` is the static Causality. -/
def LocStatic (C : Causal.Causality M) : Prop :=
  ∀ x : M, ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
    (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      Causal.ChartIso C (Causal.staticCausality X) e

/-- The reversed Causality has static charts too. -/
theorem LocStatic.dual {C : Causal.Causality M} (h : LocStatic C) : LocStatic C.dual := fun x => by
  obtain ⟨X, i1, i2, i3, e, hx, he⟩ := h x
  exact ⟨X, i1, i2, i3, GX.CylindricalCaps.flipChart e,
    by rwa [GX.CylindricalCaps.flipChart_source], GX.CylindricalCaps.chartIso_flipChart he⟩

/-- A particle structure at κ = −1 has a static chart at every point. -/
theorem locStatic_of_particle {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure)
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) : LocStatic C := fun x => by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, e, hxe, -, hc, -⟩ := GX.SlicePush.exists_isStaticChart_singular hA hx
    exact ⟨_, inferInstance, inferInstance, SphHemiCone.locallyCompactSpace, e, hxe, hc.iso C hC⟩
  · obtain ⟨e, ν, w₀, hxe, hc, -⟩ := GX.SlicePush.exists_isStaticChart_regular hx
    exact ⟨_, inferInstance, inferInstance, inferInstance, e, hxe, hc.iso C hC⟩

/-- The clamp to `[0, 1]`. -/
def cl (u : ℝ) : ℝ := max 0 (min 1 u)
theorem cl_nonneg (u : ℝ) : 0 ≤ cl u := le_max_left _ _
theorem cl_le_one (u : ℝ) : cl u ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem cl_mono {u v : ℝ} (h : u ≤ v) : cl u ≤ cl v := max_le_max le_rfl (min_le_min le_rfl h)
theorem cl_of_nonpos {u : ℝ} (h : u ≤ 0) : cl u = 0 := max_eq_left ((min_le_right _ _).trans h)
theorem cl_of_one_le {u : ℝ} (h : 1 ≤ u) : cl u = 1 := by
  rw [cl, min_eq_left h]; exact max_eq_right zero_le_one
theorem continuous_cl : Continuous cl := by unfold cl; fun_prop

/-- **A push of `M` with nucleus `V`**: continuous maps `g u` of `M` to itself (not asked to be
homeomorphisms), the identity for `u ≤ 0`, constant for `u ≥ 1`, whose tracks are causal, and such that
`g 1` moves each point of `V` strictly, to its chronological future. -/
structure IsPush (C : Causal.Causality M) (V : Set M) (g : ℝ → M → M) : Prop where
  cont : Continuous fun p : ℝ × M => g p.1 p.2
  zero : ∀ u ≤ 0, ∀ z, g u z = z
  one : ∀ u, 1 ≤ u → ∀ z, g u z = g 1 z
  curve : ∀ z a b, C.CausalCurveOn ⊤ (fun u => g u z) a b
  lt : ∀ z ∈ V, C.lt ⊤ z (g 1 z)
  moves : ∀ z ∈ V, g 1 z ≠ z

/-- **`x` has a push**: some push has `x` in its nucleus. -/
def HasPush (C : Causal.Causality M) (x : M) : Prop := ∃ V g, IsOpen V ∧ x ∈ V ∧ IsPush C V g

/-- **`C` is pushable**: every point has a push to the future and one to the past. True when each
point has a static chart (`LocStatic.isPushable`). It fails at a point `x` with `I⁺(x) = ∅` or
`I⁻(x) = ∅` (`IsPushable.nonempty`). -/
def IsPushable (C : Causal.Causality M) : Prop := ∀ x, HasPush C x ∧ HasPush C.dual x

/-- Pushable is symmetric in time. -/
theorem IsPushable.dual {C : Causal.Causality M} (h : IsPushable C) : IsPushable C.dual :=
  fun x => ⟨(h x).2, (h x).1⟩

/-- **Pushable excludes the points without future or without past.** -/
theorem IsPushable.nonempty {C : Causal.Causality M} (h : IsPushable C) (x : M) :
    (C.Iplus ⊤ {x}).Nonempty ∧ (C.Iminus ⊤ {x}).Nonempty := by
  obtain ⟨⟨V, g, -, hx, hg⟩, V', g', -, hx', hg'⟩ := h x
  exact ⟨⟨_, x, rfl, hg.lt x hx⟩, ⟨_, x, rfl, hg'.lt x hx'⟩⟩

/-- **A push in a static chart**: `(t, y) ↦ (t + λ(u) max(0, ρ − d((t, y), e x)), y)`, `λ` the clamp to
`[0, 1]`, the identity off the chart. -/
theorem LocStatic.hasPush [T2Space M] {C : Causal.Causality M} (h : LocStatic C) (x : M) :
    HasPush C x := by
  obtain ⟨X, _, _, _, e, hx, he⟩ := h x
  obtain ⟨r₁, h₁, hsub⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  obtain ⟨r₂, h₂, hcpt⟩ := Metric.exists_isCompact_closedBall (e x)
  set ρ := min (r₁ / 2) r₂ with hρ
  have hρ0 : 0 < ρ := lt_min (by linarith) h₂
  have hK : IsCompact (closedBall (e x) ρ) :=
    hcpt.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (min_le_right _ _))
  have hKt : closedBall (e x) ρ ⊆ e.target := fun q hq => hsub (by
    have := mem_closedBall.1 hq
    exact mem_ball.2 (by linarith [min_le_left (r₁ / 2) r₂]))
  let ψ : ℝ × X → ℝ := fun q => max 0 (ρ - dist q (e x))
  have hψ0 : ∀ q, 0 ≤ ψ q := fun q => le_max_left _ _
  have hψc : Continuous ψ := by fun_prop
  let F : ℝ → ℝ × X → ℝ × X := fun u q => (q.1 + cl u * ψ q, q.2)
  have hFc : Continuous fun p : ℝ × (ℝ × X) => F p.1 p.2 := by
    have := continuous_cl
    fun_prop
  have hid : ∀ u, ∀ q ∉ closedBall (e x) ρ, F u q = q := fun u q hq => by
    have : ψ q = 0 := max_eq_left (by rw [mem_closedBall, not_le] at hq; linarith)
    show (q.1 + cl u * ψ q, q.2) = q
    rw [this, mul_zero, add_zero]
  have hm : ∀ u, ∀ q ∈ closedBall (e x) ρ, F u q ∈ closedBall (e x) ρ := fun u q hq => by
    rw [mem_closedBall] at hq ⊢
    have h1 : ψ q = ρ - dist q (e x) := max_eq_right (by linarith)
    have h2 : dist (F u q) q ≤ ψ q := by
      show dist (q.1 + cl u * ψ q, q.2) q ≤ ψ q
      rw [Prod.dist_eq]
      simp only [dist_self, Real.dist_eq, add_sub_cancel_left]
      refine max_le ?_ (hψ0 q)
      rw [abs_of_nonneg (mul_nonneg (cl_nonneg u) (hψ0 q))]
      exact mul_le_of_le_one_left (hψ0 q) (cl_le_one u)
    linarith [dist_triangle (F u q) q (e x)]
  have hFt : ∀ u, ∀ q ∈ e.target, F u q ∈ e.target := fun u q hq => by
    by_cases h : q ∈ closedBall (e x) ρ
    · exact hKt (hm u q h)
    · rwa [hid u q h]
  refine ⟨e.source ∩ e ⁻¹' ball (e x) ρ, fun u => GX.SlicePush.conjFun e (F u),
    e.isOpen_inter_preimage isOpen_ball, ⟨hx, mem_ball_self hρ0⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact GX.SlicePush.continuous_conjFun hFc hK hKt hid hm
  · intro u hu z
    by_cases hz : z ∈ e.source
    · rw [GX.SlicePush.conjFun_of_mem hz]
      have : F u (e z) = e z := by
        show ((e z).1 + cl u * ψ (e z), (e z).2) = e z
        rw [cl_of_nonpos hu, zero_mul, add_zero]
      rw [this, e.left_inv hz]
    · exact GX.SlicePush.conjFun_of_notMem hz
  · intro u hu z
    have : F u = F 1 := by
      funext q
      show (q.1 + cl u * ψ q, q.2) = (q.1 + cl 1 * ψ q, q.2)
      rw [cl_of_one_le hu, cl_of_one_le le_rfl]
    simp only [this]
  · intro z a b
    refine ⟨fun _ _ => trivial, fun t _ N _ hN => ?_⟩
    have hgc : Continuous fun u => GX.SlicePush.conjFun e (F u) z :=
      (GX.SlicePush.continuous_conjFun hFc hK hKt hid hm).comp (continuous_id.prodMk continuous_const)
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
      (hgc.continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds hN))
    refine ⟨l, u, hl, hu, fun s _ s' _ h1 h2 h3 => ?_⟩
    have hmem : ∀ v ∈ Icc s s', GX.SlicePush.conjFun e (F v) z ∈ N := fun v hv =>
      hlu ⟨h1.trans_le hv.1, hv.2.trans_lt h3⟩
    by_cases hz : z ∈ e.source
    swap
    · simp only [GX.SlicePush.conjFun_of_notMem hz] at hmem ⊢
      exact C.le_refl (hmem s ⟨le_rfl, h2.le⟩)
    simp only [GX.SlicePush.conjFun_of_mem hz] at hmem ⊢
    set τ : ℝ → ℝ := fun v => (e z).1 + cl v * ψ (e z) with hτ
    have hτc : Continuous τ := by have := continuous_cl; fun_prop
    have hle : τ s ≤ τ s' := by
      have := mul_le_mul_of_nonneg_right (cl_mono h2.le) (hψ0 (e z))
      simp only [hτ]; linarith
    have hFτ : ∀ v, F v (e z) = (τ v, (e z).2) := fun _ => rfl
    rcases hle.eq_or_lt with h | h
    · rw [hFτ s', ← h, ← hFτ s]
      exact C.le_refl (hmem s ⟨le_rfl, h2.le⟩)
    · have hseg : ∀ y ∈ Icc (τ s) (τ s'), (y, (e z).2) ∈ e.target ∧ e.symm (y, (e z).2) ∈ N := by
        intro y hy
        obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc h2.le hτc.continuousOn hy
        exact ⟨hFt v _ (e.map_source hz), hmem v hv⟩
      set N' : Opens M := N ⊓ Causal.chartSource e with hN'
      have mN : ∀ y ∈ Icc (τ s) (τ s'), e.symm (y, (e z).2) ∈ N' := fun y hy =>
        ⟨(hseg y hy).2, e.map_target (hseg y hy).1⟩
      have m0 : τ s ∈ Icc (τ s) (τ s') := ⟨le_rfl, h.le⟩
      have m1 : τ s' ∈ Icc (τ s) (τ s') := ⟨h.le, le_rfl⟩
      refine C.le_mono (inf_le_left : N' ≤ N)
        (C.le_of_lt ((he N' inf_le_right _ (mN _ m0) _ (mN _ m1)).2.2 ?_))
      show (Causal.staticCausality X).lt _ (e (e.symm (F s (e z)))) (e (e.symm (F s' (e z))))
      rw [hFτ, hFτ, e.right_inv (hseg _ m0).1, e.right_inv (hseg _ m1).1, Causal.staticCausality.lt_iff]
      refine ⟨h, 0, one_pos, fun _ => (e z).2, rfl, rfl, ⟨fun _ _ _ _ => by simp, fun y hy => ?_⟩⟩
      exact ⟨e.symm (y, (e z).2), ⟨(mN y hy).2, mN y hy⟩, e.right_inv (hseg y hy).1⟩
  · rintro z ⟨hz, hzb⟩
    have h3 : ψ (e z) = ρ - dist (e z) (e x) := max_eq_right (by linarith [mem_ball.1 hzb])
    have hpos : 0 < ψ (e z) := by rw [h3]; linarith [mem_ball.1 hzb]
    have hlt : (e z).1 < (e z).1 + cl 1 * ψ (e z) := by
      rw [cl_of_one_le le_rfl]; linarith
    have := GX.CylindricalCaps.lt_vertical he (e z).2 hlt fun τ hτ => by
      have hc : ContinuousOn (fun v => (e z).1 + cl v * ψ (e z)) (Icc 0 1) := by
        have := continuous_cl; fun_prop
      obtain ⟨v, -, rfl⟩ := intermediate_value_Icc zero_le_one hc
        (show τ ∈ Icc ((e z).1 + cl 0 * ψ (e z)) _ by
          rw [cl_of_nonpos le_rfl, zero_mul, add_zero]; exact hτ)
      exact hFt v _ (e.map_source hz)
    rw [show ((e z).1, (e z).2) = e z from rfl, e.left_inv hz] at this
    rw [GX.SlicePush.conjFun_of_mem hz]
    exact this
  · rintro z ⟨hz, hzb⟩ heq
    rw [GX.SlicePush.conjFun_of_mem hz] at heq
    have h1 : F 1 (e z) = e z := by
      rw [← e.right_inv (hFt 1 _ (e.map_source hz)), heq]
    have h2 := congrArg Prod.fst h1
    have h3 : ψ (e z) = ρ - dist (e z) (e x) := max_eq_right (by linarith [mem_ball.1 hzb])
    have h4 : (e z).1 + cl 1 * ψ (e z) = (e z).1 := h2
    rw [cl_of_one_le le_rfl, h3] at h4
    linarith [mem_ball.1 hzb]

/-- Static charts give pushes, to the future and to the past. -/
theorem LocStatic.isPushable [T2Space M] {C : Causal.Causality M} (h : LocStatic C) : IsPushable C :=
  fun x => ⟨h.hasPush x, h.dual.hasPush x⟩

/-- The first `n` pushes, the `k`-th during `[k, k + 1]`. -/
def run (g : ℕ → ℝ → M → M) : ℕ → ℝ → M → M
  | 0, _, z => z
  | n + 1, s, z => g n (s - n) (run g n s z)

section Run
variable {C : Causal.Causality M} {V : ℕ → Set M} {g : ℕ → ℝ → M → M} (hg : ∀ n, IsPush C (V n) (g n))
include hg

/-- Finitely many pushes are jointly continuous. -/
theorem continuous_run (n : ℕ) : Continuous fun p : ℝ × M => run g n p.1 p.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih => exact (hg n).cont.comp ((continuous_fst.sub continuous_const).prodMk ih)

/-- A push does nothing before its time. -/
theorem run_eq {n m : ℕ} (hnm : n ≤ m) {s : ℝ} (hs : s ≤ n) (z : M) : run g m s z = run g n s z := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have : (n : ℝ) ≤ m := by exact_mod_cast hm
    rw [run, (hg m).zero _ (by linarith), ih]

/-- After its time a push stays at its end. -/
theorem run_const {n : ℕ} {s s' : ℝ} (hs : (n : ℝ) ≤ s) (hs' : (n : ℝ) ≤ s') (z : M) :
    run g n s z = run g n s' z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    push_cast at hs hs'
    rw [run, run, ih (by linarith) (by linarith), (hg n).one _ (by linarith),
      (hg n).one (s' - n) (by linarith)]

/-- The motion made of all the pushes, one after the other. -/
def flow (g : ℕ → ℝ → M → M) (s : ℝ) (z : M) : M := run g ⌈s⌉₊ s z

theorem flow_eq {n : ℕ} {s : ℝ} (hs : s ≤ n) (z : M) : flow g s z = run g n s z :=
  (run_eq hg (Nat.ceil_le.2 hs) (Nat.le_ceil s) z).symm

theorem continuous_flow : Continuous fun p : ℝ × M => flow g p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt p.1
  refine (continuous_run hg n).continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds hn)] with q hq
  exact (flow_eq hg (le_of_lt hq) q.2).symm

theorem flow_of_nonpos {s : ℝ} (hs : s ≤ 0) (z : M) : flow g s z = z :=
  flow_eq hg (n := 0) (by simpa using hs) z

theorem flow_step {n : ℕ} {s : ℝ} (h0 : (n : ℝ) ≤ s) (h1 : s ≤ n + 1) (z : M) :
    flow g s z = g n (s - n) (flow g n z) := by
  rw [flow_eq hg (n := n + 1) (by push_cast; exact h1), run, flow_eq hg (n := n) le_rfl,
    run_const hg h0 le_rfl]

theorem curve_step (z : M) (n : ℕ) : C.CausalCurveOn ⊤ (fun s => flow g s z) n (n + 1) := by
  have h := (hg n).curve (flow g n z) ((n : ℝ) - n) (n + 1 - n)
  have h2 := h.comp_strictMonoOn (ψ := fun s : ℝ => s - n) (fun a _ b _ hab => by simpa using hab)
    (by fun_prop)
  exact h2.congr fun s hs => (flow_step hg hs.1 hs.2 z).symm

/-- The tracks are causal curves. -/
theorem curve_nat (z : M) (n : ℕ) : C.CausalCurveOn ⊤ (fun s => flow g s z) 0 n := by
  induction n with
  | zero =>
    exact_mod_cast (Causal.CurveOn.congr (Causal.Causality.causalCurveOn_const (a := 0) (b := 0)
      (show z ∈ (⊤ : Opens M) from trivial)) fun s hs => (flow_of_nonpos hg hs.2 z).symm)
  | succ n ih =>
    have := ih.concat C.isRelFamily_le (curve_step hg z n) (by positivity) (by linarith) rfl
    simp only [ite_self] at this
    exact_mod_cast this

theorem flow_mono (z : M) {s s' : ℝ} (h0 : 0 ≤ s) (h : s ≤ s') : C.le ⊤ (flow g s z) (flow g s' z) := by
  obtain ⟨n, hn⟩ := exists_nat_ge s'
  exact (curve_nat hg z n).le_of_le h0 h hn

/-- **No track has a limit** when each push comes back for ever and the nuclei cover. -/
theorem flow_no_limit [T2Space M] (hcov : ∀ w, ∃ᶠ n in atTop, w ∈ V n ∧
    ∃ᶠ m in atTop, g m = g n) (z w : M) : ¬ Tendsto (fun s => flow g s z) atTop (𝓝 w) := by
  intro h
  obtain ⟨n, hwn, hfr⟩ := (hcov w).exists
  refine (hg n).moves w hwn ?_
  have h1 : Tendsto (fun m : ℕ => flow g m z) atTop (𝓝 w) := h.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun m : ℕ => flow g (m + 1 : ℕ) z) atTop (𝓝 w) :=
    h1.comp (tendsto_add_atTop_nat 1)
  obtain ⟨φ, hφ, hφg⟩ := extraction_of_frequently_atTop hfr
  have hc : Continuous (g n 1) := (hg n).cont.comp (continuous_const.prodMk continuous_id)
  have h3 := (hc.tendsto w).comp (h1.comp hφ.tendsto_atTop)
  have h4 := h2.comp hφ.tendsto_atTop
  refine tendsto_nhds_unique h3 (h4.congr fun k => ?_)
  show flow g (φ k + 1 : ℕ) z = g n 1 (flow g (φ k) z)
  rw [flow_step hg (n := φ k) (by push_cast; linarith) (by push_cast; exact le_rfl), hφg]
  congr 1; push_cast; ring

end Run

/-- **Tracks without limit**, for every Causality with a push at each point, `M` Hausdorff and second
countable: countably many pushes, each of which returns for ever. -/
theorem exists_flow [T2Space M] [SecondCountableTopology M] {C : Causal.Causality M}
    (h : ∀ x, HasPush C x) : ∃ Ψ : ℝ → M → M, (Continuous fun p : ℝ × M => Ψ p.1 p.2) ∧
      (∀ s ≤ 0, ∀ z, Ψ s z = z) ∧ (∀ z n, C.CausalCurveOn ⊤ (fun s => Ψ s z) 0 (n : ℕ)) ∧
      ∀ z w, ¬ Tendsto (fun s => Ψ s z) atTop (𝓝 w) := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ z => z, continuous_snd, fun _ _ _ => rfl, fun z => hM.elim z, fun z => hM.elim z⟩
  choose V g hV hx hg using h
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  have hu : ⋃ i ∈ T, V i = univ := hTu.trans (eq_univ_of_forall fun x => mem_iUnion.2 ⟨x, hx x⟩)
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := hM
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hu.symm ▸ mem_univ x)
    exact ⟨i, hi⟩
  obtain ⟨b, hb⟩ := hT.exists_eq_range hTne
  let c : ℕ → M := fun n => b (Nat.unpair n).1
  have hinf : ∀ i, ∃ᶠ m in atTop, c m = b i := fun i => by
    refine frequently_atTop.2 fun N => ⟨Nat.pair i N, Nat.right_le_pair i N, ?_⟩
    simp [c]
  have hc : ∀ n, IsPush C (V (c n)) (g (c n)) := fun n => hg _
  refine ⟨flow fun n => g (c n), continuous_flow hc, fun s hs z => flow_of_nonpos hc hs z,
    curve_nat hc, flow_no_limit hc fun w => ?_⟩
  obtain ⟨i, hi, hw⟩ := mem_iUnion₂.1 (hu.symm ▸ mem_univ w)
  rw [hb] at hi
  obtain ⟨j, rfl⟩ := hi
  refine (hinf j).mono fun m hm => ⟨by rw [hm]; exact hw, (hinf j).mono fun k hk => by rw [hk, hm]⟩

/-- **Every track reaches the future side** of a surface with two sides that every inextensible causal
curve meets. -/
theorem reach [T2Space M] {C : Causal.Causality M} {S P F : Set M} (hs : IsSided C S P F)
    (hS : C.IsCauchySurface S) {Ψ Φ : ℝ → M → M}
    (z0 : ∀ s ≤ 0, ∀ z, Ψ s z = z) (hc : ∀ z n, C.CausalCurveOn ⊤ (fun s => Ψ s z) 0 (n : ℕ))
    (hl : ∀ z w, ¬ Tendsto (fun s => Ψ s z) atTop (𝓝 w))
    (z0' : ∀ s ≤ 0, ∀ z, Φ s z = z) (hc' : ∀ z n, C.dual.CausalCurveOn ⊤ (fun s => Φ s z) 0 (n : ℕ))
    (hl' : ∀ z w, ¬ Tendsto (fun s => Φ s z) atTop (𝓝 w)) (z : M) : ∃ s, 0 ≤ s ∧ Ψ s z ∈ F := by
  have hmono : ∀ s s', 0 ≤ s → s ≤ s' → C.le ⊤ (Ψ s z) (Ψ s' z) := fun s s' h0 h => by
    obtain ⟨n, hn⟩ := exists_nat_ge s'
    exact (hc z n).le_of_le h0 h hn
  have hmono' : ∀ s s', 0 ≤ s → s ≤ s' → C.le ⊤ (Φ s' z) (Φ s z) := fun s s' h0 h => by
    obtain ⟨n, hn⟩ := exists_nat_ge s'
    exact (hc' z n).le_of_le h0 h hn
  -- the curve that joins the two tracks
  let c : ℝ → M := fun s => if s ≤ 0 then Φ (-s) z else Ψ s z
  have hcc : ∀ n : ℕ, C.CausalCurveOn ⊤ c (-n) n := fun n => by
    have h1 : C.CausalCurveOn ⊤ (fun s => Φ (-s) z) (-(n : ℝ)) 0 := by
      have := Causal.CurveOn.neg (r := C.dual.le) (W := ⊤) (c := fun s => Φ s z) (a := -(n : ℝ)) (b := 0)
        (by rw [neg_neg, neg_zero]; exact hc' z n)
      exact this
    exact h1.concat C.isRelFamily_le (hc z n) (by simp) (by positivity) (by
      show Φ (-0) z = Ψ 0 z
      rw [neg_zero, z0 0 le_rfl, z0' 0 le_rfl])
  have hin : C.CausalCurveIn ⊤ univ c := ⟨⟨0, trivial⟩, ordConnected_univ, fun a _ b _ => by
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-a) b)
    exact (hcc n).restrict (by linarith [le_max_left (-a) b]) ((le_max_right _ _).trans hn) le_rfl
      fun _ _ => trivial⟩
  have hinex : C.Inextensible ⊤ univ c := by
    refine Causal.LineDevelopment.inextensible_of_not_tendsto hin (fun w _ h => hl z w ?_)
      (fun w _ h => hl' z w ?_)
    · refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      exact if_neg (not_le.2 hs)
    · refine (h.comp tendsto_neg_atTop_atBot).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with s hs
      show (if -s ≤ 0 then Φ (- -s) z else Ψ (-s) z) = _
      rw [if_pos (by linarith), neg_neg]
  obtain ⟨x, ⟨⟨s, -, rfl⟩, hsS⟩, -⟩ := hS univ c hinex
  -- a time at which the track is on or above `S`
  obtain ⟨t, ht0, ht⟩ : ∃ t, 0 ≤ t ∧ Ψ t z ∈ S ∪ F := by
    by_cases h : s ≤ 0
    · refine ⟨0, le_rfl, ?_⟩
      have e : c s = Φ (-s) z := if_pos h
      rw [e] at hsS
      have := hmono' 0 (-s) le_rfl (by linarith)
      rw [z0' 0 le_rfl] at this
      rw [z0 0 le_rfl]
      exact hs.le_mem this (Or.inl hsS)
    · refine ⟨s, (not_le.1 h).le, Or.inl ?_⟩
      have e : c s = Ψ s z := if_neg h
      rwa [e] at hsS
  by_contra hno
  push Not at hno
  refine hl z (Ψ t z) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop t] with s' hs'
  exact ((hs.future _ _ (hmono t s' ht0 hs') ht).resolve_right (hno s' (ht0.trans hs'))).symm

/-- **The two clocks of a Cauchy surface**, for every pushable Causality on a Hausdorff, second
countable space: `S` with two sides `P`, `F`, met by every inextensible causal curve. -/
theorem exists_clocks [T2Space M] [SecondCountableTopology M] {C : Causal.Causality M}
    (h : IsPushable C) {S P F : Set M} (hs : IsSided C S P F) (hS : C.IsCauchySurface S) :
    (∃ Ψ, IsClock C S F Ψ) ∧ ∃ Φ, IsClock C.dual S P Φ := by
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := exists_flow fun x => (h x).1
  obtain ⟨Φ, b1, b2, b3, b4⟩ := exists_flow fun x => (h x).2
  refine ⟨⟨Ψ, a1, a2 0 le_rfl, fun z s s' h0 h => ?_, reach hs hS a2 a3 a4 b2 b3 b4⟩,
    Φ, b1, b2 0 le_rfl, fun z s s' h0 h => ?_, reach hs.dual ?_ b2 b3 b4 a2 a3 a4⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge s'
    exact (a3 z n).le_of_le h0 h hn
  · obtain ⟨n, hn⟩ := exists_nat_ge s'
    exact (b3 z n).le_of_le h0 h hn
  · exact Causal.Causality.dual_isCauchySurfaceOn.2 hS

end Clocks

/-! ## 3. In a particle structure: the slab about an acausal surface -/

section Local

open GX.SlicePush GX.SlicePushOffSeq GX.CylindricalCaps GX.CylindricalBasis

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {p : M}

/-- **What `exists_isCylindrical_slab` gives, as one predicate**, with two clauses more: `U` is in the
slab, and `S₋ ⊆ I⁻(S₀)`, `S₊ ⊆ I⁺(S₀)`. -/
structure IsCylSlab (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (S₀ O N : Set M) (p : M) (U Sm Sp : Set M) : Prop where
  subset : U ⊆ N
  cyl : A.IsCylindrical C T p U
  subset_slab : U ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp
  spacelike_past : A.IsSpacelikeSurface Sm
  spacelike_future : A.IsSpacelikeSurface Sp
  disjoint : Disjoint Sm Sp
  homeo_past : Nonempty (Sm ≃ₜ T)
  homeo_future : Nonempty (Sp ≃ₜ T)
  lt : Sm ⊆ C.Iminus ⊤ Sp
  cap_future : C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p}
  cap_past : C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}
  sided_past : IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm)
  sided_future : IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp)
  union_past : C.Iminus ⊤ Sm ∪ Sm ∪ C.Iplus ⊤ Sm = C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀
  union_future : C.Iminus ⊤ Sp ∪ Sp ∪ C.Iplus ⊤ Sp = C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀
  past_subset : Sm ⊆ C.Iminus ⊤ S₀
  future_subset : Sp ⊆ C.Iplus ⊤ S₀
  mid_subset : S₀ ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp
  closure_subset : closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O
  frontier_eq : frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp
  homeo_slab : Nonempty (S₀ × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M))

/-- **The slab and a cylindrical neighbourhood in it, with no Cauchy hypothesis**: `M` Hausdorff and
second countable, `A` a particle structure at κ = −1, `S₀` a space-like surface of record, acausal and
achronal, `p ∈ S₀`. -/
theorem exists_isCylSlab [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) {S₀ : Set M} (hSs : A.IsSpacelikeSurface S₀)
    (hac : C.IsAcausal S₀) (hach : C.IsAchronal S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀)
    {O N : Set M} (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp : Set M, IsCylSlab A C T S₀ (O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀)) N p U Sm Sp := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S₀ ∪ S₀ ∪ C.Iplus ⊤ S₀) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S₀ ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs hp (hO'o.mem_nhds (hSO' hp))
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOffSeq hA hC hSs hac hach hO'o
    hSO' inter_subset_right b₀ hp hpV hSK
  have H := b₀.isPushBox
  have hpe := H.core_subset (H.nhd_subset hpV).1
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, -, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe hp hg hN
  obtain ⟨hsz, hsub⟩ := hsize _ (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨s, s', J, J', -, -, -, hP, hgr⟩ := hall _ (lt_min hε₀ hε₁) (min_le_left _ _) (fun _ => 1)
    fun _ => one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ (min ε₀ ε₁) (J' '' S₀) (J '' S₀) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP hgr
  have hiso := H.isStaticChart.iso C hC
  obtain ⟨h1, h2, h3⟩ := isCylindrical_chartTube (causallyArcConnected hC)
    hiso hpe hpol hp hs hg hSS hsz
  obtain ⟨⟨Ψ, -⟩, -, hfr⟩ := hP.slab hA hC
  obtain ⟨t1, t2, t3⟩ := hP.sided_top hA hC
  obtain ⟨u1, u2, u3⟩ := hP.sided_bot hA hC
  have t4 := hP.future.image_union
  have u4 := hP.past.image_union
  rw [t2, t3] at t4
  rw [u2, u3] at u4
  refine ⟨_, _, _, hsub, h1, ?_, hSS.spacelike_past, hSS.spacelike_future, hSS.disjoint,
    hSS.homeo_past, hSS.homeo_future, hSS.past_subset, h2.1.trans h2.2.symm, h3.1.trans h3.2.symm,
    u1, t1, by ext z; have := Set.ext_iff.1 u4 z; simp only [mem_union] at this ⊢; tauto, t4,
    hP.bot_subset_Iminus, hP.top_subset_Iplus,
    fun z hz => ⟨hP.subset_Iplus_bot hz, hP.subset_Iminus_top hz⟩,
    hP.closure_slab_subset hA hC hSO', hfr, ⟨Ψ⟩⟩
  -- the tube is between the two graphs
  rintro z ⟨hz, hzt⟩
  set ε := min ε₀ ε₁
  have hε : 0 < ε := hsz.pos'
  have hsub' := closedTube_subset_ball' hg hpe hp hsz.pos hε.le (by linarith [hsz.room])
  have m : ∀ t : ℝ, |t - f (b₀.e z).2| ≤ ε → (t, (b₀.e z).2) ∈ ball (b₀.e p) ρ := fun t ht =>
    hsub' ⟨hzt.1.le, ht⟩
  have hzb := abs_lt.1 hzt.2
  have e0 : b₀.e.symm ((b₀.e z).1, (b₀.e z).2) = z := b₀.e.left_inv hz
  constructor
  · refine ⟨b₀.e.symm (f (b₀.e z).2 - ε, (b₀.e z).2),
      (hgr _ (m _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]))).2.2 rfl, ?_⟩
    have := lt_vertical hiso (b₀.e z).2 (t₀ := f (b₀.e z).2 - ε) (t₁ := (b₀.e z).1)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this
  · refine ⟨b₀.e.symm (f (b₀.e z).2 + ε, (b₀.e z).2),
      (hgr _ (m _ (by rw [add_sub_cancel_left, abs_of_pos hε]))).1.2 rfl, ?_⟩
    have := lt_vertical hiso (b₀.e z).2 (t₀ := (b₀.e z).1) (t₁ := f (b₀.e z).2 + ε)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this

end Local

/-! ## 4. From an open set to the whole spacetime -/

section Extend

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M}

/-- The Causality of the open set `W`, on the type `W`. -/
abbrev sub (C : Causal.Causality M) (W : Opens M) : Causal.Causality W := (C.restrict W).toSubtype

theorem sub_le_iff {x y : W} : (sub C W).le ⊤ x y ↔ C.le W x y := by
  change C.le (Causal.imageOpens (⊤ : Opens W)) x y ↔ _
  rw [Causal.imageOpens_top]

theorem sub_lt_iff {x y : W} : (sub C W).lt ⊤ x y ↔ C.lt W x y := by
  change C.lt (Causal.imageOpens (⊤ : Opens W)) x y ↔ _
  rw [Causal.imageOpens_top]

theorem sub_dual : sub C.dual W = (sub C W).dual := rfl

/-- **The sides of a surface of the open set `W` become sides in `M`.** `S₀` has sides `P₀`, `F₀` in
`M` that fill `M`; `S ⊆ W` has sides `P`, `F` in `W`, and lies above `S₀`: `S₀ ⊆ P`, `S ⊆ F₀`, `F ⊆ F₀`;
what is on or below `S` and on or above `S₀` is closed in `M`. Then `P₀ ∪ P` and `F₀ ∖ (S ∪ P)` are
sides of `S` in `M`: a causal curve of `M` that goes from `S` to `P` would enter `P` last through
`S`, by an arc in `W`. -/
theorem isSided_extend [T2Space M] (hC : C.CausallyArcConnected) {S₀ P₀ F₀ : Set M}
    (h0 : IsSided C S₀ P₀ F₀) (u0 : P₀ ∪ S₀ ∪ F₀ = univ) {S P F : Set W}
    (h : IsSided (sub C W) S P F) (h1 : S₀ ⊆ Subtype.val '' P) (h2 : Subtype.val '' S ⊆ F₀)
    (h3 : Subtype.val '' F ⊆ F₀) (hcl : IsClosed (Subtype.val '' (S ∪ P) ∩ (S₀ ∪ F₀))) :
    IsSided C (Subtype.val '' S) (P₀ ∪ Subtype.val '' P) (F₀ \ Subtype.val '' (S ∪ P)) := by
  set V : W → M := Subtype.val with hV
  have hVi : Function.Injective V := Subtype.val_injective
  have hVo : IsOpenMap V := W.isOpen.isOpenMap_subtype_val
  have hVc : Continuous V := continuous_subtype_val
  have dPS : ∀ z, z ∈ V '' P → z ∈ V '' S → False := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    rw [hVi e] at hy; exact disjoint_left.1 h.disjoint_past hx hy
  have hcov : ∀ z, z ∉ V '' S → z ∉ P₀ ∪ V '' P → z ∈ F₀ \ V '' (S ∪ P) := fun z hS hP => by
    have hz : z ∈ P₀ ∪ S₀ ∪ F₀ := u0 ▸ mem_univ z
    refine ⟨?_, ?_⟩
    · rcases hz with (hz | hz) | hz
      · exact absurd (Or.inl hz) hP
      · exact absurd (Or.inr (h1 hz)) hP
      · exact hz
    · rw [image_union]; exact fun h => h.elim hS fun h => hP (Or.inr h)
  have hFo : IsOpen (F₀ \ V '' (S ∪ P)) := by
    have : F₀ \ V '' (S ∪ P) = F₀ ∩ (V '' (S ∪ P) ∩ (S₀ ∪ F₀))ᶜ := by
      ext z; simp only [Set.mem_sdiff, mem_inter_iff, mem_compl_iff, mem_union]; tauto
    rw [this]; exact h0.isOpen_future.inter hcl.isOpen_compl
  -- a causal curve does not go from `S ∪ F` to `P`
  have key : ∀ a b, C.le ⊤ a b → a ∈ V '' S ∪ F₀ \ V '' (S ∪ P) → b ∉ V '' P := by
    intro a b hab ha hb
    have haF : a ∈ S₀ ∪ F₀ := Or.inr (ha.elim (fun h => h2 h) fun h => h.1)
    have haP : a ∉ V '' P := ha.elim (fun h h' => dPS a h' h)
      fun h h' => h.2 (image_mono subset_union_right h')
    obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl a b).1.1 hab
    have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
    have hF : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ S₀ ∪ F₀ := fun t ht =>
      h0.le_mem (hc0 ▸ hc.le_of_le le_rfl ht.1 ht.2) haF
    have hPo : IsOpen (V '' P) := hVo _ h.isOpen_past
    set B : Set ℝ := Icc 0 1 ∩ c ⁻¹' (V '' P)ᶜ with hB
    have hBc : IsCompact B := isCompact_Icc.of_isClosed_subset
      (hcc.preimage_isClosed_of_isClosed isClosed_Icc hPo.isClosed_compl) inter_subset_left
    obtain ⟨s, hs, hmax⟩ := hBc.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, by
      rw [mem_preimage, hc0]; exact haP⟩
    have hs1 : s < 1 := hs.1.2.lt_of_ne fun e => hs.2 (by rw [e, hc1]; exact hb)
    have hin : ∀ t ∈ Ioc s 1, c t ∈ V '' P := fun t ht => by
      by_contra hn
      exact not_le.2 ht.1 (hmax ⟨⟨hs.1.1.trans ht.1.le, ht.2⟩, hn⟩)
    have hsK : c s ∈ V '' (S ∪ P) ∩ (S₀ ∪ F₀) := by
      have : ContinuousWithinAt c (Ioc s 1) s := (hcc s hs.1).mono fun t ht =>
        ⟨hs.1.1.trans ht.1.le, ht.2⟩
      refine hcl.closure_eq ▸ this.mem_closure (by
        rw [closure_Ioc hs1.ne]; exact ⟨le_rfl, hs1.le⟩) fun t ht => ?_
      exact ⟨image_mono subset_union_right (hin t ht), hF t ⟨hs.1.1.trans ht.1.le, ht.2⟩⟩
    obtain ⟨x, hx, hxs⟩ := hsK.1
    have hxS : x ∈ S := hx.resolve_right fun hP => hs.2 ⟨x, hP, hxs⟩
    obtain ⟨y, hy, hyb⟩ := hb
    have hle : (sub C W).le ⊤ x y := by
      rw [sub_le_iff]
      have hr : C.CausalCurveOn W c s 1 := hc.restrict hs.1.1 le_rfl le_top fun t ht => by
        rcases ht.1.eq_or_lt with e | e
        · rw [← e, ← hxs]; exact x.2
        · obtain ⟨w, -, hw⟩ := hin t ⟨e, ht.2⟩
          rw [← hw]; exact w.2
      have := hr.le_of_le le_rfl hs1.le le_rfl
      rwa [← hxs, hc1, ← hyb] at this
    rcases h.future x y hle (Or.inl hxS) with e | e
    · exact disjoint_left.1 h.disjoint_past hy (e ▸ hxS)
    · exact disjoint_left.1 h.disjoint hy e
  -- nor from `S ∪ F` to another point of `S`
  have key' : ∀ a b, C.le ⊤ a b → a ∈ V '' S ∪ F₀ \ V '' (S ∪ P) → b ∈ V '' S → b = a := by
    intro a b hab ha hb
    by_contra hne
    obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl a b).1.1 hab
    have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
    have hnP : ∀ t ∈ Icc (0 : ℝ) 1, c t ∉ V '' P := fun t ht =>
      key a _ (hc0 ▸ hc.le_of_le le_rfl ht.1 ht.2) ha
    obtain ⟨y, hy, hyb⟩ := hb
    -- the times from which the curve is at `b`
    set B : Set ℝ := Icc 0 1 ∩ c ⁻¹' {b}ᶜ with hB
    have h0B : (0 : ℝ) ∈ B := ⟨⟨le_rfl, zero_le_one⟩, by
      rw [mem_preimage, hc0]; exact fun e => hne (mem_singleton_iff.1 e).symm⟩
    set s := sSup B with hs
    have hbdd : BddAbove B := ⟨1, fun t ht => ht.1.2⟩
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨le_csSup hbdd h0B, csSup_le ⟨0, h0B⟩ fun t ht => ht.1.2⟩
    have hsb : c s = b := by
      rcases hs01.2.eq_or_lt with e | e
      · rw [e, hc1]
      by_contra hn
      obtain ⟨t, ht, ht'⟩ : ∃ t, c t ∈ ({b}ᶜ : Set M) ∧ t ∈ Ioc s 1 := by
        have h1 : ContinuousWithinAt c (Ioc s 1) s := (hcc s hs01).mono fun t ht =>
          ⟨hs01.1.trans ht.1.le, ht.2⟩
        haveI : (𝓝[Ioc s 1] s).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc e.ne]; exact ⟨le_rfl, e.le⟩
        exact ((h1.eventually (isOpen_compl_singleton.mem_nhds hn)).and self_mem_nhdsWithin).exists
      exact not_le.2 ht'.1 (le_csSup hbdd ⟨⟨hs01.1.trans ht'.1.le, ht'.2⟩, ht⟩)
    -- just before, the curve is in `W`
    have hWn : c ⁻¹' (W : Set M) ∈ 𝓝[Icc 0 1] s :=
      hcc s hs01 (W.isOpen.mem_nhds (by rw [hsb, ← hyb]; exact y.2))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hWn
    obtain ⟨t, htB, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0B⟩ (show s - δ < s by linarith)
    have htle : t ≤ s := le_csSup hbdd htB
    have hmem : ∀ u ∈ Icc t s, c u ∈ (W : Set M) := fun u hu =>
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2],
        htB.1.1.trans hu.1, hu.2.trans hs01.2⟩
    have hle : (sub C W).le ⊤ ⟨c t, hmem t ⟨le_rfl, htle⟩⟩ y := by
      rw [sub_le_iff]
      have hr : C.CausalCurveOn W c t s := hc.restrict htB.1.1 hs01.2 le_top hmem
      have := hr.le_of_le le_rfl htle le_rfl
      rwa [hsb, ← hyb] at this
    rcases h.past _ _ hle (Or.inl hy) with e | e
    · exact htB.2 (by rw [← hyb, ← e]; rfl)
    · exact hnP t htB.1 ⟨_, e, rfl⟩
  have hfut : ∀ a b, C.le ⊤ a b → a ∈ V '' S ∪ F₀ \ V '' (S ∪ P) →
      b = a ∨ b ∈ F₀ \ V '' (S ∪ P) := fun a b hab ha => by
    by_cases hbS : b ∈ V '' S
    · exact Or.inl (key' a b hab ha hbS)
    · refine Or.inr (hcov b hbS fun hbP => hbP.elim (fun hb0 => ?_) (key a b hab ha))
      have haF : a ∈ S₀ ∪ F₀ := Or.inr (ha.elim (fun h => h2 h) fun h => h.1)
      exact (h0.le_mem hab haF).elim (disjoint_left.1 h0.disjoint_past hb0)
        (disjoint_left.1 h0.disjoint hb0)
  refine ⟨h0.isOpen_past.union (hVo _ h.isOpen_past), hFo, ?_, ?_, ?_, ?_, ?_, ?_, hfut, ?_⟩
  · convert isOpen_univ
    refine eq_univ_of_forall fun z => ?_
    by_cases hS : z ∈ V '' S
    · exact Or.inl (Or.inr hS)
    by_cases hP : z ∈ P₀ ∪ V '' P
    · exact Or.inl (Or.inl hP)
    · exact Or.inr (hcov z hS hP)
  · refine disjoint_left.2 ?_
    rintro z (hz | hz) hS
    · exact disjoint_left.1 h0.disjoint hz (h2 hS)
    · exact dPS z hz hS
  · exact disjoint_left.2 fun z hz hF => hF.2 (image_mono subset_union_left hz)
  · refine disjoint_left.2 ?_
    rintro z (hz | hz) hF
    · exact disjoint_left.1 h0.disjoint hz hF.1
    · exact hF.2 (image_mono subset_union_right hz)
  · rintro _ ⟨x, hx, rfl⟩
    exact closure_mono subset_union_right
      (image_closure_subset_closure_image hVc ⟨x, h.subset_closure_past hx, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hVc ⟨x, h.subset_closure_future hx, rfl⟩)
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨h3 ⟨w, hw, rfl⟩, ?_⟩
    rintro ⟨w', hw', e⟩
    rw [hVi e] at hw'
    exact hw'.elim (fun h' => disjoint_left.1 h.disjoint_future h' hw)
      fun h' => disjoint_left.1 h.disjoint h' hw
  · intro a b hab hb
    by_contra hn
    push Not at hn
    have ha : a ∈ V '' S ∪ F₀ \ V '' (S ∪ P) := by
      by_cases hS : a ∈ V '' S
      · exact Or.inl hS
      · exact Or.inr (hcov a hS hn.2)
    rcases hfut a b hab ha with e | e
    · exact hn.1 e.symm
    · rcases hb with hb | hb | hb
      · exact e.2 (image_mono subset_union_left hb)
      · exact disjoint_left.1 h0.disjoint hb e.1
      · exact e.2 (image_mono subset_union_right hb)

end Extend

section FromLocal

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M} {S₀ : Set M}

/-- **A causal curve that leaves a point of `S₀` goes first to the chronological future of `S₀`**, when
`S₀` has sides in an open `W ⊇ S₀`. -/
theorem exists_leave [T1Space M] (hC : C.CausallyArcConnected) (hSW : S₀ ⊆ W) {P F : Set W}
    (hs : IsSided (sub C W) (Subtype.val ⁻¹' S₀) P F) (hF : ∀ x ∈ F, ∃ s ∈ S₀, C.lt ⊤ s x) {s z : M}
    (hsS : s ∈ S₀) (hsz : C.le ⊤ s z) (hne : z ≠ s) : ∃ b, C.le ⊤ b z ∧ ∃ s' ∈ S₀, C.lt ⊤ s' b := by
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl s z).1.1 hsz
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hc
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hcc.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := s)))
    inter_subset_left).exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, hc0⟩
  have hts : c t = s := ht.2
  have ht1 : t < 1 := ht.1.2.lt_of_ne fun e => hne (by rw [← hc1, ← e, hts])
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (hcc t ht.1 (W.isOpen.mem_nhds (by rw [hts]; exact hSW hsS)))
  set u := min (t + δ / 2) 1 with hu
  have htu : t < u := lt_min (by linarith) ht1
  have hu1 : u ≤ 1 := min_le_right _ _
  have huδ : u ≤ t + δ / 2 := min_le_left _ _
  have hmem : ∀ v ∈ Icc t u, c v ∈ (W : Set M) := fun v hv =>
    hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2],
      ht.1.1.trans hv.1, hv.2.trans hu1⟩
  have hr : C.CausalCurveOn W c t u := hc.restrict ht.1.1 hu1 le_top hmem
  have hle : (sub C W).le ⊤ ⟨c t, hmem t ⟨le_rfl, htu.le⟩⟩ ⟨c u, hmem u ⟨htu.le, le_rfl⟩⟩ :=
    sub_le_iff.2 (hr.le_of_le le_rfl htu.le le_rfl)
  refine ⟨c u, hc1 ▸ hc.le_of_le (ht.1.1.trans htu.le) hu1 le_rfl, ?_⟩
  rcases hs.future _ _ hle (Or.inl (by show c t ∈ S₀; rw [hts]; exact hsS)) with e | e
  · have : c u = s := (congrArg Subtype.val e).trans hts
    exact absurd (hmax ⟨⟨ht.1.1.trans htu.le, hu1⟩, this⟩) (not_le.2 htu)
  · exact hF _ e

/-- **A causal loop repeated for ever**: `c` a causal curve of `M` over `[0, 1]` with `c 0 = c 1`; then
`t ↦ c (fract t)` is one over `ℝ`. -/
theorem causalCurveIn_fract {c : ℝ → M} (hc : C.CausalCurveOn ⊤ c 0 1) (h : c 0 = c 1) :
    C.CausalCurveIn ⊤ univ fun t => c (Int.fract t) := by
  have h1 : ∀ m : ℤ, C.CausalCurveOn ⊤ (fun t => c (Int.fract t)) m (m + 1) := fun m => by
    have h2 : C.CausalCurveOn ⊤ c ((m : ℝ) - m) (m + 1 - m) := by
      rwa [sub_self, add_sub_cancel_left]
    refine (h2.comp_strictMonoOn (ψ := fun t : ℝ => t - m) (fun a _ b _ hab => by simpa using hab)
      (by fun_prop)).congr fun t ht => ?_
    rcases ht.2.eq_or_lt with e | e
    · rw [e]; simp [h]
    · have : Int.fract t = t - m := by
        rw [Int.fract, Int.floor_eq_iff.2 ⟨ht.1, e⟩]
      simp only [Function.comp, this]
  have h2 : ∀ (m : ℤ) (n : ℕ), C.CausalCurveOn ⊤ (fun t => c (Int.fract t)) m (m + n) := by
    intro m n
    induction n with
    | zero =>
      have := (h1 m).restrict (a' := m) (b' := m + (0 : ℕ)) le_rfl (by simp) le_rfl
        fun _ _ => trivial
      exact this
    | succ n ih =>
      have h3 := h1 (m + n)
      push_cast at h3
      have := ih.concat C.isRelFamily_le h3 (by simp) (by linarith) rfl
      simp only [ite_self] at this
      push_cast
      rwa [← add_assoc]
  refine ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (b - ⌊a⌋)
  exact (h2 ⌊a⌋ n).restrict (Int.floor_le a) (by linarith) le_rfl fun _ _ => trivial

/-- **A spacetime with a Cauchy surface has no causal loop, if none passes through the surface.** The
loop repeated for ever is inextensible, so it meets `S₀`. (lean-causal has the loop
in any open set, `Causal.Causality.exists_inextensible_loop`.) -/
theorem isCausal_of_isCauchySurface [T2Space M] (hC : C.CausallyArcConnected)
    (hS : C.IsCauchySurface S₀) (h : ∀ s ∈ S₀, ∀ z, C.le ⊤ s z → C.le ⊤ z s → z = s) :
    C.IsCausal := by
  intro x y hxy hyx
  by_contra hne
  obtain ⟨c₁, hc₁, h10, h11⟩ := (hC ⊤ le_rfl x y).1.1 hxy
  obtain ⟨c₂, hc₂, h20, h21⟩ := (hC ⊤ le_rfl y x).1.1 hyx
  -- the loop, over `[0, 2]`, then over `[0, 1]`
  have h2 : C.CausalCurveOn ⊤ (fun t => c₂ (t - 1)) 1 2 := by
    have h3 : C.CausalCurveOn ⊤ c₂ ((1 : ℝ) - 1) (2 - 1) := by
      rw [sub_self]; convert hc₂ using 1; norm_num
    exact h3.comp_strictMonoOn (ψ := fun t : ℝ => t - 1) (fun a _ b _ hab => by simpa using hab)
      (by fun_prop)
  have h3 := hc₁.concat C.isRelFamily_le h2 zero_le_one one_le_two (by simp [h11, h20])
  set d : ℝ → M := fun t => if t ≤ 1 then c₁ t else c₂ (t - 1) with hd
  have h4 : C.CausalCurveOn ⊤ (fun t => d (2 * t)) 0 1 := by
    have h5 : C.CausalCurveOn ⊤ d (2 * (0 : ℝ)) (2 * 1) := by rw [mul_zero, mul_one]; exact h3
    exact h5.comp_strictMonoOn (ψ := fun t : ℝ => 2 * t) (fun a _ b _ hab => by simpa using hab)
      (by fun_prop)
  have d0 : d (2 * 0) = x := by simp [hd, h10]
  have d1 : d (2 * 1) = x := by
    rw [mul_one, hd]; simp only
    rw [if_neg (by norm_num), show (2 : ℝ) - 1 = 1 by norm_num, h21]
  have dm : d (2 * (1 / 2)) = y := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, hd]; simp [h11]
  have hin := causalCurveIn_fract h4 (d0.trans d1.symm)
  set γ : ℝ → M := fun t => d (2 * Int.fract t) with hγ
  have hn : ∀ n : ℤ, γ n = x := fun n => by simp only [hγ, Int.fract_intCast]; exact d0
  have hh : ∀ n : ℤ, γ (n + 1 / 2) = y := fun n => by
    have : Int.fract ((n : ℝ) + 1 / 2) = 1 / 2 := by
      rw [Int.fract_intCast_add]; exact Int.fract_eq_self.2 ⟨by norm_num, by norm_num⟩
    simp only [hγ, this]; exact dm
  have hlim : ∀ (l : Filter ℝ) (φ : ℕ → ℤ), Tendsto (fun n => (φ n : ℝ)) atTop l →
      Tendsto (fun n => (φ n : ℝ) + 1 / 2) atTop l → ∀ w, ¬ Tendsto γ l (𝓝 w) := by
    intro l φ h1 h2 w hw
    have e1 := hw.comp h1
    have e2 := hw.comp h2
    simp only [Function.comp_def, hn, hh] at e1 e2
    exact hne ((tendsto_const_nhds_iff.1 e1).trans (tendsto_const_nhds_iff.1 e2).symm)
  have hinex : C.Inextensible ⊤ univ γ := by
    refine Causal.LineDevelopment.inextensible_of_not_tendsto hin
      (fun w _ => hlim _ (fun n => n) ?_ ?_ w) (fun w _ => hlim _ (fun n => -n) ?_ ?_ w)
    · simpa using tendsto_natCast_atTop_atTop (R := ℝ)
    · simpa using tendsto_atTop_add_const_right _ (1 / 2 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    · exact (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ))).congr
        fun n => by simp
    · exact (tendsto_atBot_add_const_right _ (1 / 2 : ℝ)
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).congr fun n => by simp
  obtain ⟨_, ⟨⟨t, -, rfl⟩, htS⟩, -⟩ := hS univ γ hinex
  -- every point of the loop is before and after every other
  have hall : ∀ u v, C.le ⊤ (γ u) (γ v) := fun u v => by
    obtain ⟨n, hn'⟩ := exists_nat_ge (u - v)
    have := hin.le_of_le (s := u) (s' := v + n) trivial trivial (by linarith)
    rwa [show γ (v + n) = γ v by simp only [hγ, Int.fract_add_natCast]] at this
  have e1 := h _ htS _ (hall t ((0 : ℤ) : ℝ)) (hall _ t)
  have e2 := h _ htS _ (hall t ((0 : ℤ) + 1 / 2)) (hall _ t)
  rw [hn] at e1
  rw [hh] at e2
  exact hne (e1.trans e2.symm)

/-- **A Cauchy surface that has sides near itself has sides in `M`**, for any Causality. `M` Hausdorff,
second countable, `C` causally arc-connected; `S₀` a Cauchy surface, acausal and achronal, without
isolated points, with sides in an open `W ⊇ S₀`; no point of `J⁺(S₀) ∖ S₀` has an empty past, none of
`J⁻(S₀) ∖ S₀` an empty future. Then `M` is causal, and `J⁻(S₀) ∖ S₀`, `J⁺(S₀) ∖ S₀` are sides of `S₀` that
fill `M`. No push-up property in `M`. -/
theorem isSided_of_local [T2Space M] [SecondCountableTopology M] (hC : C.CausallyArcConnected)
    (hS : C.IsCauchySurface S₀) (hac : C.IsAcausal S₀) (hach : C.IsAchronal S₀) (hSW : S₀ ⊆ W)
    {P F : Set W} (hs : IsSided (sub C W) (Subtype.val ⁻¹' S₀) P F)
    (hF : ∀ x ∈ F, ∃ s ∈ S₀, C.lt ⊤ s x) (hP : ∀ x ∈ P, ∃ s ∈ S₀, C.lt ⊤ x s)
    (hiso : ∀ s ∈ S₀, ∀ U : Set M, IsOpen U → s ∈ U → ∃ s' ∈ S₀, s' ∈ U ∧ s' ≠ s)
    (hI : ∀ x ∈ C.Jplus ⊤ S₀ \ S₀, (C.Iminus ⊤ {x}).Nonempty)
    (hI' : ∀ x ∈ C.Jminus ⊤ S₀ \ S₀, (C.Iplus ⊤ {x}).Nonempty) :
    C.IsCausal ∧ IsSided C S₀ (C.Jminus ⊤ S₀ \ S₀) (C.Jplus ⊤ S₀ \ S₀) ∧
      (C.Jminus ⊤ S₀ \ S₀) ∪ S₀ ∪ (C.Jplus ⊤ S₀ \ S₀) = univ := by
  have hC' := Causal.Causality.dual_causallyArcConnectedOn.2 hC
  -- no causal curve comes back to `S₀`
  have hback : ∀ s ∈ S₀, ∀ s' ∈ S₀, ∀ z ∉ S₀, C.le ⊤ s z → C.le ⊤ z s' → False := by
    intro s hsS s' hsS' z hz h1 h2
    obtain ⟨b, hbz, s₁, hs₁, hs₁b⟩ := exists_leave hC hSW hs hF hsS h1 fun e => hz (e ▸ hsS)
    obtain ⟨a, hza, s₂, hs₂, has₂⟩ := exists_leave (C := C.dual) hC' hSW hs.dual hP hsS' h2
      fun e => hz (e ▸ hsS')
    have h12 : ∀ s₃ ∈ S₀, C.lt ⊤ s₃ b → s₃ = s₂ := fun s₃ hs₃ h =>
      hac s₃ hs₃ s₂ hs₂ (C.le_trans (C.le_of_lt h) (C.le_trans hbz (C.le_trans hza (C.le_of_lt has₂))))
    obtain ⟨s₃, hs₃, h3, hne⟩ := hiso s₁ hs₁ _ (C.isOpen_lt_left ⊤ b) hs₁b
    exact hne ((h12 s₃ hs₃ h3).trans (h12 s₁ hs₁ hs₁b).symm)
  have hcaus : C.IsCausal := isCausal_of_isCauchySurface hC hS fun s hsS z h1 h2 => by
    by_cases hz : z ∈ S₀
    · exact (hac s hsS z hz h1).symm
    · exact (hback s hsS s hsS z hz h1 h2).elim
  have hchr : ∀ x ∈ S₀, ¬ C.lt ⊤ x x := fun x hx => hach x hx x hx
  have o1 := hS.isOpen_Jplus_diff_of_Iminus_nonempty hcaus hC hchr hI
  have o2 : IsOpen (C.Jminus ⊤ S₀ \ S₀) :=
    Causal.Causality.IsCauchySurface.isOpen_Jplus_diff_of_Iminus_nonempty (C := C.dual)
      (Causal.Causality.dual_isCauchySurfaceOn.2 hS) (Causal.Causality.dual_isCausal.2 hcaus) hC'
      hchr hI'
  have hu : (C.Jminus ⊤ S₀ \ S₀) ∪ S₀ ∪ (C.Jplus ⊤ S₀ \ S₀) = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ S₀
    · exact Or.inl (Or.inr hz)
    · exact (hS.cover_of_t1_secondCountable z).elim (fun h => Or.inr ⟨h, hz⟩)
        fun h => Or.inl (Or.inl ⟨h, hz⟩)
  refine ⟨hcaus, ⟨o2, o1, hu ▸ isOpen_univ, disjoint_left.2 fun z h => h.2,
    disjoint_left.2 fun z h h' => h'.2 h, disjoint_left.2 ?_, fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩, hu⟩
  · rintro z ⟨⟨s', hs', h2⟩, hz⟩ ⟨⟨s, hs, h1⟩, -⟩
    exact hback s hs s' hs' z hz h1 h2
  · have := image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x, hSW hx⟩, hs.subset_closure_past hx, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hsS, h⟩ := hP w hw
    exact ⟨⟨s, hsS, C.le_of_lt h⟩, fun hwS => hach _ hwS s hsS h⟩
  · have := image_closure_subset_closure_image continuous_subtype_val
      ⟨⟨x, hSW hx⟩, hs.subset_closure_future hx, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hsS, h⟩ := hF w hw
    exact ⟨⟨s, hsS, C.le_of_lt h⟩, fun hwS => hach s hsS _ hwS h⟩
  · intro a b hab ha
    obtain ⟨s, hsS, hsa⟩ : a ∈ C.Jplus ⊤ S₀ :=
      ha.elim (fun h => ⟨a, h, C.le_refl trivial⟩) fun h => h.1
    by_cases hb : b ∈ S₀
    · have e := hac s hsS b hb (C.le_trans hsa hab)
      exact Or.inl (hcaus (e ▸ hsa) hab)
    · exact Or.inr ⟨⟨s, hsS, C.le_trans hsa hab⟩, hb⟩
  · intro a b hab hb
    obtain ⟨s, hsS, hbs⟩ : b ∈ C.Jminus ⊤ S₀ :=
      hb.elim (fun h => ⟨b, h, C.le_refl trivial⟩) fun h => h.1
    by_cases ha : a ∈ S₀
    · have e := hac a ha s hsS (C.le_trans hab hbs)
      exact Or.inl (hcaus hab (e ▸ hbs))
    · exact Or.inr ⟨⟨s, hsS, C.le_trans hab hbs⟩, ha⟩

end FromLocal

section Transport

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M} {S₀ P₀ F₀ : Set M}

/-- A closed set of `W` that stays in an `O` with closure in `W` is closed in `M`. -/
theorem isClosed_image_val {O : Set M} (hO : closure O ⊆ W) {B : Set W} (hB : IsClosed B)
    (hBO : B ⊆ Subtype.val ⁻¹' O) : IsClosed ((Subtype.val : W → M) '' B) := by
  refine isClosed_of_closure_subset fun z hz => ?_
  have hzW : z ∈ (W : Set M) := hO (closure_mono (image_subset_iff.2 hBO) hz)
  refine ⟨⟨z, hzW⟩, ?_, rfl⟩
  rw [← hB.closure_eq, Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  exact hz

/-- **The sides in `M` of the upper surface of a slab of `W`.** `S₀ ⊆ W` has sides `P₀`, `F₀` that fill
`M` and contain its past and future in `W`; in `W`, `S₋` and `S₊` bound a slab about `S₀` whose closure is
closed in `M`. -/
theorem isSided_top [T2Space M] (hC : C.CausallyArcConnected) (hSW : S₀ ⊆ W)
    (h0 : IsSided C S₀ P₀ F₀) (u0 : P₀ ∪ S₀ ∪ F₀ = univ)
    (hP : Subtype.val '' (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ⊆ P₀)
    (hF : Subtype.val '' (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) ⊆ F₀) {Sm Sp : Set W}
    (h : IsSided (sub C W) Sp ((sub C W).Iminus ⊤ Sp) ((sub C W).Iplus ⊤ Sp))
    (hu : (sub C W).Iminus ⊤ Sp ∪ Sp ∪ (sub C W).Iplus ⊤ Sp =
      (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪
        (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀))
    (hup : Sp ⊆ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀))
    (hmid : Subtype.val ⁻¹' S₀ ⊆ (sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp)
    (hcl : IsClosed ((Subtype.val : W → M) '' closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp)))
    (hΩ : closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) ⊆
      (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪
        (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀))
    (hfr : Sp ⊆ closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp)) :
    IsSided C (Subtype.val '' Sp) (P₀ ∪ Subtype.val '' (sub C W).Iminus ⊤ Sp)
      (F₀ \ Subtype.val '' (Sp ∪ (sub C W).Iminus ⊤ Sp)) := by
  set D := sub C W with hD
  set S' : Set W := Subtype.val ⁻¹' S₀ with hS'
  refine isSided_extend hC h0 u0 h (fun z hz => ⟨⟨z, hSW hz⟩, (hmid hz).2, rfl⟩)
    ((image_mono hup).trans hF) ((image_mono ?_).trans hF) ?_
  · rintro z ⟨y, hy, hyz⟩
    obtain ⟨s, hs, hsy⟩ := hup hy
    exact ⟨s, hs, D.lt_trans hsy hyz⟩
  · convert hcl.inter h0.isOpen_past.isClosed_compl using 1
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, hz⟩
      have hnP : (w : M) ∉ P₀ := fun h => hz.elim (disjoint_left.1 h0.disjoint_past h)
        (disjoint_left.1 h0.disjoint h)
      refine ⟨⟨w, ?_, rfl⟩, hnP⟩
      rcases hw with hw | hw
      · exact hfr hw
      · have hwΩ : w ∈ D.Iminus ⊤ S' ∪ S' ∪ D.Iplus ⊤ S' := hu ▸ Or.inl (Or.inl hw)
        refine subset_closure ⟨?_, hw⟩
        rcases hwΩ with (h' | h') | ⟨s, hs, hsw⟩
        · exact absurd (hP ⟨w, h', rfl⟩) hnP
        · exact (hmid h').1
        · obtain ⟨m, hm, hms⟩ := (hmid hs).1
          exact ⟨m, hm, D.lt_trans hms hsw⟩
    · rintro ⟨⟨w, hw, rfl⟩, hnP⟩
      refine ⟨⟨w, ?_, rfl⟩, ?_⟩
      · have h1 : w ∉ D.Iplus ⊤ Sp := fun hF' => by
          obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hw _ h.isOpen_future hF'
          exact disjoint_left.1 h.disjoint hy'.2 hy
        exact (h.mem_iff_notMem_future (hu ▸ hΩ hw)).2 h1
      · have : (w : M) ∈ P₀ ∪ S₀ ∪ F₀ := u0 ▸ mem_univ _
        exact this.elim (fun h => h.elim (fun h => absurd h hnP) Or.inl) Or.inr

/-- **A chronological relation of `M` from a point of `S₀` to a point on or below `S₊` holds in `W`**. -/
theorem lt_of_lt_top (hC : C.CausallyArcConnected) (h0 : IsSided C S₀ P₀ F₀) {Sp P : Set W}
    {F : Set M} (hs : IsSided C (Subtype.val '' Sp) (P₀ ∪ Subtype.val '' P) F) {x y : W}
    (hx : (x : M) ∈ S₀) (hy : y ∈ Sp ∪ P) (hxy : C.lt ⊤ x y) : (sub C W).lt ⊤ x y := by
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl (x : M) y).2.1 hxy
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ W := fun t ht => by
    have h1 : c t ∈ S₀ ∪ F₀ := h0.le_mem (hc0 ▸ hc.causalCurveOn.le_of_le le_rfl ht.1 ht.2) (Or.inl hx)
    have h2 := hs.le_mem_past (hc1 ▸ hc.causalCurveOn.le_of_le ht.1 ht.2 le_rfl)
      (hy.elim (fun h => Or.inl ⟨y, h, rfl⟩) fun h => Or.inr (Or.inr ⟨y, h, rfl⟩))
    rcases h2 with ⟨w, -, hw⟩ | h2 | ⟨w, -, hw⟩
    · rw [← hw]; exact w.2
    · exact (h1.elim (disjoint_left.1 h0.disjoint_past h2) (disjoint_left.1 h0.disjoint h2)).elim
    · rw [← hw]; exact w.2
  have hr : C.ChronalCurveOn W c 0 1 := hc.restrict le_rfl le_rfl le_top hmem
  have := hr.lt_of_lt le_rfl zero_lt_one le_rfl
  rw [hc0, hc1] at this
  exact sub_lt_iff.2 this

/-- **The cap in `M` is the cap in `W`**: `U ⊆ W` with closure on or below `S₊`. -/
theorem image_cap (hC : C.CausallyArcConnected) (h0 : IsSided C S₀ P₀ F₀) {Sp P : Set W}
    {F : Set M} (hs : IsSided C (Subtype.val '' Sp) (P₀ ∪ Subtype.val '' P) F) {U : Set W}
    (hU : closure U ⊆ Sp ∪ P) (hUc : IsClosed ((Subtype.val : W → M) '' closure U)) (hUo : IsOpen U)
    {p : W} (hp : (p : M) ∈ S₀)
    (hcap : (sub C W).Iplus ⊤ {p} ∩ Sp = frontier U ∩ (sub C W).Iplus ⊤ {p}) :
    C.Iplus ⊤ {(p : M)} ∩ Subtype.val '' Sp =
        frontier (Subtype.val '' U) ∩ C.Iplus ⊤ {(p : M)} ∧
      frontier (Subtype.val '' U) ∩ C.Iplus ⊤ {(p : M)} =
        Subtype.val '' (frontier U ∩ (sub C W).Iplus ⊤ {p}) := by
  have hcl : closure (Subtype.val '' U) = (Subtype.val : W → M) '' closure U :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) hUc)
      (image_closure_subset_closure_image continuous_subtype_val)
  have hfr : frontier (Subtype.val '' U) = (Subtype.val : W → M) '' frontier U := by
    have ho : IsOpen ((Subtype.val : W → M) '' U) := W.isOpen.isOpenMap_subtype_val _ hUo
    rw [ho.frontier_eq, hcl, hUo.frontier_eq,
      image_sdiff Subtype.val_injective]
  have hlt : ∀ w ∈ Sp ∪ P, ((w : M) ∈ C.Iplus ⊤ {(p : M)} ↔ w ∈ (sub C W).Iplus ⊤ {p}) := fun w hw => by
    constructor
    · rintro ⟨_, rfl, h⟩
      exact ⟨p, rfl, lt_of_lt_top hC h0 hs hp hw h⟩
    · rintro ⟨_, rfl, h⟩
      exact ⟨_, rfl, C.lt_mono le_top (sub_lt_iff.1 h)⟩
  have e1 : C.Iplus ⊤ {(p : M)} ∩ Subtype.val '' Sp = Subtype.val '' ((sub C W).Iplus ⊤ {p} ∩ Sp) := by
    ext z
    constructor
    · rintro ⟨h, w, hw, rfl⟩
      exact ⟨w, ⟨(hlt w (Or.inl hw)).1 h, hw⟩, rfl⟩
    · rintro ⟨w, ⟨h, hw⟩, rfl⟩
      exact ⟨(hlt w (Or.inl hw)).2 h, w, hw, rfl⟩
  have e2 : frontier (Subtype.val '' U) ∩ C.Iplus ⊤ {(p : M)} =
      Subtype.val '' (frontier U ∩ (sub C W).Iplus ⊤ {p}) := by
    rw [hfr]
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, h⟩
      exact ⟨w, ⟨hw, (hlt w (hU (frontier_subset_closure hw))).1 h⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, (hlt w (hU (frontier_subset_closure hw))).2 h⟩
  exact ⟨by rw [e1, e2, hcap], e2⟩

/-- A subset of `W` is homeomorphic to its image in `M`. -/
def imageHomeo (B : Set W) : B ≃ₜ ((Subtype.val : W → M) '' B : Set M) :=
  Topology.IsEmbedding.subtypeVal.homeomorphImage B

end Transport

/-! ## 5. Lines without past or future, at κ = −1 -/

section Past

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}

/-- A link without time-like past (`b = false`) or future (`b = true`) directions has no causal ones but
its two poles. -/
theorem causPart_subset_poles {b : Bool} (h : Δ.hypPart b = ∅) :
    Δ.causPart b ⊆ BiSusp.poles L := by
  intro σ hσ
  by_contra hp
  have hs : σ ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hp
  obtain ⟨χ, hχ, hσχ⟩ := mem_support.1 hs
  have h1 := (Δ.mem_causPart_iff_chart hχ hσχ b).1 hσ
  have h2 : χ σ ∈ closure (HS.piece 2 (hypPiece b)) := by
    cases b
    · show χ σ ∈ closure (HS.piece 2 .hypMinus)
      rw [HS.closure_hypMinus]; exact h1
    · show χ σ ∈ closure (HS.piece 2 .hypPlus)
      rw [HS.closure_hypPlus]; exact h1
  obtain ⟨τ, hτ, hτ'⟩ := mem_closure_iff.1 h2 _ χ.open_target (χ.map_source hσχ)
  have : χ.symm τ ∈ Δ.hypPart b := by
    rw [Δ.mem_hypPart_iff_chart hχ (χ.map_target hτ) b, χ.right_inv hτ]; exact hτ'
  rw [h] at this; exact this

/-- At such a point nothing comes from the past, or goes to the future, for time-like curves. -/
theorem chron_eq_empty {x : M} (hx : A.IsSingLinePointVia x Δ) :
    (Δ.hypPart true = ∅ → A.chronFuture x = ∅) ∧ (Δ.hypPart false = ∅ → A.chronPast x = ∅) := by
  obtain ⟨φ, hxφ, hO, hφ⟩ := hx
  obtain ⟨ε, hε, hb, h⟩ := A.futIn_ball_eq_all hxφ hO hφ
  obtain ⟨h1, h2⟩ := h ε hε le_rfl
  have hN : φ.source ∩ φ ⁻¹' Susp.ball ε ∈ 𝓝 x := (φ.isOpen_inter_preimage
    (Susp.isOpen_ball ε)).mem_nhds ⟨hxφ, by
      show (φ x).r < ε
      rw [show (φ x).r = 0 from hO]; exact hε⟩
  constructor <;> intro he
  · refine (A.hasNoFuture_iff_chronFuture x).1.1 ⟨_, hN, ?_⟩
    rw [h1, he]; simp [suspCone]
  · refine (A.hasNoFuture_iff_chronFuture x).2.1.1 ⟨_, hN, ?_⟩
    rw [h2, he]; simp [suspCone]

/-- **A causal curve to a point `x` of a line without past comes along the line**, and one from a point
of a line without future goes along it, near `x`. -/
theorem mem_sing_of_causal {x y : M} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ) :
    (Δ.hypPart true = ∅ → y ∈ A.FutIn (KLe (-1)) φ.source x → y ∈ A.sing) ∧
      (Δ.hypPart false = ∅ → y ∈ A.PastIn (KLe (-1)) φ.source x → y ∈ A.sing) := by
  obtain ⟨hF, hP⟩ := hφ.image_futIn_model_all (isKInvariant_kle (-1)) subset_rfl hx
  have key : ∀ b, Δ.hypPart b = ∅ → y ∈ φ.source → φ y ∈ insert (φ x) (suspCone (Δ.causPart b)) →
      y ∈ A.sing := by
    intro b hb hy h
    refine (hφ.1 y hy).1 ?_
    rcases h with h | ⟨⟨σ, r⟩, ⟨hσ, -⟩, hr⟩
    · rw [h]; exact Or.inl hO
    · rw [← hr]
      exact Or.inr ⟨(σ, r), ⟨causPart_subset_poles hb hσ, trivial⟩, rfl⟩
  constructor
  · intro hb hy
    refine key true hb ?_ ?_
    · obtain ⟨γ, -, hγU, -, rfl⟩ := hy; exact hγU 1 ⟨zero_le_one, le_rfl⟩
    · have h1 : φ y ∈ Δ.FutIn (-1) (KLe (-1)) (φ '' φ.source) (φ x) := hF ▸ mem_image_of_mem _ hy
      obtain ⟨γ, hγ, -, h0, h1⟩ := h1
      rw [← Δ.causalFuture_vertex hO]
      exact ⟨γ, hγ, h0, h1⟩
  · intro hb hy
    refine key false hb ?_ ?_
    · obtain ⟨γ, -, hγU, rfl, -⟩ := hy; exact hγU 0 ⟨le_rfl, zero_le_one⟩
    · have h1 : φ y ∈ Δ.PastIn (-1) (KLe (-1)) (φ '' φ.source) (φ x) := hP ▸ mem_image_of_mem _ hy
      obtain ⟨γ, hγ, -, h0, h1⟩ := h1
      rw [← Δ.causalPast_vertex hO]
      exact ⟨γ, hγ, h0, h1⟩

/-- `I^±(x) = ∅` for the Causality is `I^±(x) = ∅` for the time-like curves of record. -/
theorem iplus_iminus_eq_empty_iff (hC : C.toPrecausality = A.precausality) (x : M) :
    (C.Iplus ⊤ {x} = ∅ ↔ A.chronFuture x = ∅) ∧ (C.Iminus ⊤ {x} = ∅ ↔ A.chronPast x = ∅) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine eq_empty_iff_forall_notMem.2 fun y ⟨γ, h1, h2, h3⟩ => eq_empty_iff_forall_notMem.1 h y ?_
    exact ⟨x, rfl, (lt_iff_of_toPrecausality hC ⊤ x y).2
      (Relation.TransGen.single ⟨γ, h1, fun _ _ => trivial, h2, h3⟩)⟩
  · refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨_, rfl, hxy⟩ := hy
    obtain ⟨w, ⟨γ, h1, -, h2, h3⟩, -⟩ :=
      Relation.TransGen.head'_iff.1 ((lt_iff_of_toPrecausality hC ⊤ _ y).1 hxy)
    exact eq_empty_iff_forall_notMem.1 h w ⟨γ, h1, h2, h3⟩
  · refine eq_empty_iff_forall_notMem.2 fun y ⟨γ, h1, h2, h3⟩ => eq_empty_iff_forall_notMem.1 h y ?_
    exact ⟨x, rfl, (lt_iff_of_toPrecausality hC ⊤ y x).2
      (Relation.TransGen.single ⟨γ, h1, fun _ _ => trivial, h2, h3⟩)⟩
  · refine eq_empty_iff_forall_notMem.2 fun y hy => ?_
    obtain ⟨_, rfl, hxy⟩ := hy
    obtain ⟨w, -, ⟨γ, h1, -, h2, h3⟩⟩ :=
      Relation.TransGen.tail'_iff.1 ((lt_iff_of_toPrecausality hC ⊤ y _).1 hxy)
    exact eq_empty_iff_forall_notMem.1 h w ⟨γ, h1, h2, h3⟩

/-- **A point with empty past or future is on a singular line without past or future** (κ = −1): it is
not regular, and at an interaction the constant curve is time-like. -/
theorem exists_reading_of_eq_empty (hC : C.toPrecausality = A.precausality) (x : M) :
    (C.Iplus ⊤ {x} = ∅ → ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L)
      (Δ : Γ.DevData), A.IsSingLinePointVia x Δ ∧ Δ.hypPart true = ∅) ∧
    (C.Iminus ⊤ {x} = ∅ → ∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L)
      (Δ : Γ.DevData), A.IsSingLinePointVia x Δ ∧ Δ.hypPart false = ∅) := by
  have hint : A.IsInteraction x → C.lt ⊤ x x := fun hi => (lt_iff_of_toPrecausality hC ⊤ x x).2
    (Relation.TransGen.single ⟨fun _ => x, GX.CauchyPrinted.isCurve_klt_const_iff.2 hi,
      fun _ _ => trivial, rfl, rfl⟩)
  constructor <;> intro h
  · have hs : x ∈ A.sing := by
      by_contra hs
      obtain ⟨y, hy, -⟩ := mem_Zplus_of_notMem_sing hC hs univ univ_mem
      rw [h] at hy; exact hy
    by_cases hl : A.IsSingLinePoint x
    · obtain ⟨-, L, tL, Γ, Δ, hx⟩ := hl
      refine ⟨L, tL, Γ, Δ, hx, not_nonempty_iff_eq_empty.1 fun hn => ?_⟩
      obtain ⟨y, hy, -⟩ := hx.mem_Zplus hC hn univ univ_mem
      rw [h] at hy; exact hy
    · exact (eq_empty_iff_forall_notMem.1 h x ⟨x, rfl, hint (isInteraction_iff.2 ⟨hs, hl⟩)⟩).elim
  · have hs : x ∈ A.sing := by
      by_contra hs
      obtain ⟨y, hy, -⟩ := mem_Zminus_of_notMem_sing hC hs univ univ_mem
      rw [h] at hy; exact hy
    by_cases hl : A.IsSingLinePoint x
    · obtain ⟨-, L, tL, Γ, Δ, hx⟩ := hl
      refine ⟨L, tL, Γ, Δ, hx, not_nonempty_iff_eq_empty.1 fun hn => ?_⟩
      obtain ⟨y, hy, -⟩ := hx.mem_Zminus hC hn univ univ_mem
      rw [h] at hy; exact hy
    · exact (eq_empty_iff_forall_notMem.1 h x ⟨x, rfl, hint (isInteraction_iff.2 ⟨hs, hl⟩)⟩).elim

/-- Near a parameter where a causal curve is at a point without past, the points of the curve just before
have no past; and dually. -/
theorem exists_eq_empty_near (hC : C.toPrecausality = A.precausality) {γ : ℝ → M}
    (hγ : A.IsCurve (KLe (-1)) γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (C.Iminus ⊤ {γ s} = ∅ → ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, u < s → s - δ < u →
      C.Iminus ⊤ {γ u} = ∅) ∧
    (C.Iplus ⊤ {γ s} = ∅ → ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) 1, s < u → u < s + δ →
      C.Iplus ⊤ {γ u} = ∅) := by
  constructor <;> intro h
  · obtain ⟨L, tL, Γ, Δ, hx, he⟩ := (exists_reading_of_eq_empty hC _).2 h
    have hev := hx.eventually
    obtain ⟨φ, hxφ, hO, hφ⟩ := hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hγ.1 s hs (inter_mem (φ.open_source.mem_nhds hxφ) hev))
    have hin : ∀ v ∈ Icc (0 : ℝ) 1, v ≤ s → s - δ < v → γ v ∈ φ.source ∧
        (γ v ∈ A.sing → A.IsSingLinePointVia (γ v) Δ) := fun v hv h1 h2 =>
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hv⟩
    refine ⟨δ, hδ, fun u hu hus hu' => ?_⟩
    have hy : γ u ∈ A.PastIn (KLe (-1)) φ.source (γ s) :=
      ⟨_, hγ.comp_affine hu.1 hus hs.2, fun v hv => (hin _ (affine_mem_Icc hu.1 hus hs.2 hv)
        (by nlinarith [hv.2]) (by nlinarith [hv.1])).1, by simp, by simp⟩
    exact (iplus_iminus_eq_empty_iff hC _).2.2 ((chron_eq_empty ((hin u hu hus.le hu').2
      ((mem_sing_of_causal hxφ hO hφ).2 he hy))).2 he)
  · obtain ⟨L, tL, Γ, Δ, hx, he⟩ := (exists_reading_of_eq_empty hC _).1 h
    have hev := hx.eventually
    obtain ⟨φ, hxφ, hO, hφ⟩ := hx
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1
      (hγ.1 s hs (inter_mem (φ.open_source.mem_nhds hxφ) hev))
    have hin : ∀ v ∈ Icc (0 : ℝ) 1, s ≤ v → v < s + δ → γ v ∈ φ.source ∧
        (γ v ∈ A.sing → A.IsSingLinePointVia (γ v) Δ) := fun v hv h1 h2 =>
      hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hv⟩
    refine ⟨δ, hδ, fun u hu hus hu' => ?_⟩
    have hy : γ u ∈ A.FutIn (KLe (-1)) φ.source (γ s) :=
      ⟨_, hγ.comp_affine hs.1 hus hu.2, fun v hv => (hin _ (affine_mem_Icc hs.1 hus hu.2 hv)
        (by nlinarith [hv.1]) (by nlinarith [hv.2])).1, by simp, by simp⟩
    exact (iplus_iminus_eq_empty_iff hC _).1.2 ((chron_eq_empty ((hin u hu hus.le hu').2
      ((mem_sing_of_causal hxφ hO hφ).1 he hy))).1 he)

/-- **The past does not become empty along a causal curve, nor the future backwards** (κ = −1, any
singular structure, any Causality of record): if `x ≤ y` and `I⁻(x) ≠ ∅` then `I⁻(y) ≠ ∅`; if `x ≤ y` and
`I⁺(y) ≠ ∅` then `I⁺(x) ≠ ∅`. At the first point of the curve with empty past the curve would come along
a line without past. -/
theorem nonempty_of_le (hC : C.toPrecausality = A.precausality) {x y : M} (hxy : C.le ⊤ x y) :
    ((C.Iminus ⊤ {x}).Nonempty → (C.Iminus ⊤ {y}).Nonempty) ∧
      ((C.Iplus ⊤ {y}).Nonempty → (C.Iplus ⊤ {x}).Nonempty) := by
  have hc1 : IsClosed {z | C.Iminus ⊤ {z} = ∅} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨q, _, rfl, hq⟩ := nonempty_iff_ne_empty.2 hz
    exact mem_of_superset ((C.isOpen_lt_right ⊤ q).mem_nhds hq) fun w hw =>
      nonempty_iff_ne_empty.1 ⟨q, w, rfl, hw⟩
  have hc2 : IsClosed {z | C.Iplus ⊤ {z} = ∅} := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    obtain ⟨q, _, rfl, hq⟩ := nonempty_iff_ne_empty.2 hz
    exact mem_of_superset ((C.isOpen_lt_left ⊤ q).mem_nhds hq) fun w hw =>
      nonempty_iff_ne_empty.1 ⟨q, w, rfl, hw⟩
  -- one curve of record
  have key : ∀ a b, CurveJoin (A.IsCurve (KLe (-1))) ((⊤ : Opens M) : Set M) a b →
      ((C.Iminus ⊤ {a}).Nonempty → (C.Iminus ⊤ {b}).Nonempty) ∧
        ((C.Iplus ⊤ {b}).Nonempty → (C.Iplus ⊤ {a}).Nonempty) := by
    rintro a b ⟨γ, hγ, -, rfl, rfl⟩
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨⟨le_rfl, zero_le_one⟩, zero_le_one, le_rfl⟩
    constructor <;> intro h <;> by_contra hn <;> rw [not_nonempty_iff_eq_empty] at hn
    · obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.of_isClosed_subset
        (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hc1) inter_subset_left).exists_isLeast
        ⟨1, h01.2, hn⟩
      have ht0 : 0 < t := ht.1.1.lt_of_ne fun e => h.ne_empty (by
        have := ht.2; rwa [← e] at this)
      obtain ⟨δ, hδ, hd⟩ := (exists_eq_empty_near hC hγ ht.1).1 ht.2
      have hu : max 0 (t - δ / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.1.2])⟩
      have hlt : max 0 (t - δ / 2) < t := max_lt ht0 (by linarith)
      exact not_le.2 hlt (hmin ⟨hu, hd _ hu hlt (by linarith [le_max_right 0 (t - δ / 2)])⟩)
    · obtain ⟨t, ht, hmax⟩ := (isCompact_Icc.of_isClosed_subset
        (hγ.1.preimage_isClosed_of_isClosed isClosed_Icc hc2) inter_subset_left).exists_isGreatest
        ⟨0, h01.1, hn⟩
      have ht1 : t < 1 := ht.1.2.lt_of_ne fun e => h.ne_empty (by
        have := ht.2; rwa [e] at this)
      obtain ⟨δ, hδ, hd⟩ := (exists_eq_empty_near hC hγ ht.1).2 ht.2
      have hu : min 1 (t + δ / 2) ∈ Icc (0 : ℝ) 1 :=
        ⟨le_min zero_le_one (by linarith [ht.1.1]), min_le_left _ _⟩
      have hlt : t < min 1 (t + δ / 2) := lt_min ht1 (by linarith)
      exact not_le.2 hlt (hmax ⟨hu, hd _ hu hlt (by linarith [min_le_right 1 (t + δ / 2)])⟩)
  rw [le_iff_of_toPrecausality hC] at hxy
  induction hxy with
  | single h => exact key _ _ h
  | tail _ h ih => exact ⟨fun h' => (key _ _ h).1 (ih.1 h'), fun h' => ih.2 ((key _ _ h).2 h')⟩

end Past

/-! ## 6. The two bullets -/

section Main

open GX.SlicePush GX.CylindricalCaps

local notation "𝕄" => Causal.Minkowski 2

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {p : M} {S₀ : Set M}

/-- **`x` is regular or on a particle**: if singular, it is read at the vertex of a time-like local
model, the clause of `IsParticleStructure` at `x`. -/
def IsRegularOrParticle (A : SingularKStructure (-1) M) (x : M) : Prop :=
  x ∈ A.sing → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0

/-- A particle structure is one all of whose points are regular or on particles. -/
theorem isParticleStructure_iff_forall : A.IsParticleStructure ↔ ∀ x, IsRegularOrParticle A x :=
  Iff.rfl

/-- A regular point, or a point on a particle, has a chronological future and past. -/
theorem IsRegularOrParticle.nonempty (hC : C.toPrecausality = A.precausality) {x : M}
    (h : IsRegularOrParticle A x) : (C.Iplus ⊤ {x}).Nonempty ∧ (C.Iminus ⊤ {x}).Nonempty := by
  have key : x ∈ C.Zplus ∧ x ∈ C.Zminus := by
    by_cases hx : x ∈ A.sing
    · obtain ⟨L, _, D, Δ, hv, hp⟩ := h hx
      exact ⟨hv.mem_Zplus hC (Δ.hypPart_nonempty_of_timelike hp true),
        hv.mem_Zminus hC (Δ.hypPart_nonempty_of_timelike hp false)⟩
    · exact ⟨mem_Zplus_of_notMem_sing hC hx, mem_Zminus_of_notMem_sing hC hx⟩
  exact ⟨(key.1 univ univ_mem).mono inter_subset_left, (key.2 univ univ_mem).mono inter_subset_left⟩

/-- **The particle locus**: the points that are regular or on a particle, read in an open subset of the
local model, hence an open set. -/
def particleLocus (A : SingularKStructure (-1) M) : Opens M where
  carrier := {x | x ∈ A.sing → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L)
    (Δ : C.DevData) (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), x ∈ φ.source ∧
      A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0}
  is_open' := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    by_cases hs : x ∈ A.sing
    · obtain ⟨L, tL, D, Δ, φ, hxφ, hφ, hp⟩ := hx hs
      exact mem_of_superset (φ.open_source.mem_nhds hxφ) fun y hy _ => ⟨L, tL, D, Δ, φ, hy, hφ, hp⟩
    · exact mem_of_superset (A.isClosed_sing.isOpen_compl.mem_nhds hs) fun y hy h => absurd h hy

/-- The points regular or on a particle are in the particle locus. -/
theorem IsRegularOrParticle.mem {x : M} (h : IsRegularOrParticle A x) : x ∈ particleLocus A :=
  fun hs => by
    obtain ⟨L, tL, D, Δ, ⟨φ, hxφ, -, hφ⟩, hp⟩ := h hs
    exact ⟨L, tL, D, Δ, φ, hxφ, hφ, hp⟩

/-- **The structure on the particle locus is a particle structure.** -/
theorem isParticleStructure_particleLocus :
    (A.restrictOpens (particleLocus A)).IsParticleStructure := by
  rw [isParticleStructure_iff_hasTimelikeLines]
  intro x hx
  obtain ⟨L, tL, D, Δ, φ, hxφ, hφ, hp⟩ := x.2 hx
  have hne : Nonempty (particleLocus A) := ⟨x⟩
  refine ⟨L, tL, D, Δ, ((particleLocus A).openPartialHomeomorphSubtypeCoe hne).trans φ, ?_,
    (A.isIso_restrictOpens_incl _ hne).trans hφ, hp⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
  show (particleLocus A).openPartialHomeomorphSubtypeCoe hne x ∈ φ.source
  rw [Opens.openPartialHomeomorphSubtypeCoe_coe]; exact hxφ

/-- **A space-like surface of record has no isolated point**, `A` a particle structure. -/
theorem exists_ne_mem [T2Space M] (hA : A.IsParticleStructure) (hS : A.IsSpacelikeSurface S₀)
    (hp : p ∈ S₀) {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) : ∃ s ∈ S₀, s ∈ U ∧ s ≠ p := by
  obtain ⟨b, hpV, -, H, H0, -⟩ := exists_pushBox_isPolarAt hA hS hp univ_mem
  have hb := b.isPushBox
  have hpe := hb.core_subset (hb.nhd_subset hpV).1
  obtain ⟨f, ρ, hg⟩ := hb.graph S₀ hS p hp hpe
  set a := (b.e p).2 with ha
  have hfa : (b.e p).1 = f a := fst_eq hg hpe hp
  haveI : (𝓝[≠] a).NeBot := by
    have h1 : (𝓝[≠] (H a)).NeBot := inferInstance
    rw [← mem_closure_iff_nhdsWithin_neBot] at h1 ⊢
    have : H ⁻¹' {H a}ᶜ = {a}ᶜ := by ext y; simp
    rw [← this, ← H.preimage_closure]; exact h1
  have hf : ContinuousAt f a := (isStrictOn_of_isGraphAt hg).continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self hg.1))
  have hq : Tendsto (fun y : b.X => (f y, y)) (𝓝 a) (𝓝 (b.e p)) := by
    rw [show b.e p = (f a, a) from Prod.ext hfa rfl]
    exact hf.prodMk continuousAt_id
  have h1 : ∀ᶠ y in 𝓝 a, (f y, y) ∈ ball (b.e p) ρ :=
    hq.eventually (isOpen_ball.mem_nhds (mem_ball_self hg.1))
  have h2 : ∀ᶠ y in 𝓝 a, b.e.symm (f y, y) ∈ U := by
    have hs := b.e.continuousAt_symm (b.e.map_source hpe)
    rw [ContinuousAt, b.e.left_inv hpe] at hs
    exact (hs.comp hq).eventually (hU.mem_nhds hpU)
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := a) (s := {a}ᶜ))).exists
  refine ⟨_, (hg.2.2.1 _ hy1).2 rfl, hy2, fun e => hy ?_⟩
  have := congrArg (fun z => (b.e z).2) e
  simp only [b.e.right_inv (hg.2.1 hy1)] at this
  exact this

/-- **The clauses of record for a cylindrical neighbourhood `U` of `p` with its slices `S₋`, `S₊` and the
slab `M'` between them** (DEC-291 (a), without the retraction): those of
`GX.SingularChartStructure.IsCylindrical`, for the named `S₋`, `S₊`, and `M' ⊇ U` open, homeomorphic to
`T × ℝ`, of frontier `S₋ ∪ S₊`; `∂±C ⊆ S₋ ∪ S₊` follows from `cap_past`, `cap_future`. -/
structure IsSlabFor (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (p : M) (U M' Sm Sp : Set M) : Prop where
  cyl : A.IsCylindrical C T p U
  spacelike_past : A.IsSpacelikeSurface Sm
  spacelike_future : A.IsSpacelikeSurface Sp
  disjoint : Disjoint Sm Sp
  homeo_past : Nonempty (Sm ≃ₜ T)
  homeo_future : Nonempty (Sp ≃ₜ T)
  lt : Sm ⊆ C.Iminus ⊤ Sp
  cap_future : C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p}
  cap_past : C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}
  subset : U ⊆ M'
  isOpen : IsOpen M'
  homeo : Nonempty (M' ≃ₜ T × ℝ)
  frontier_eq : frontier M' = Sm ∪ Sp

/-- A space-like surface of record inside an open `W` is one of the restriction. -/
theorem isSpacelikeSurface_restrict {W : Opens M} (hSW : S₀ ⊆ W) (hS : A.IsSpacelikeSurface S₀)
    (hne : Nonempty W) : (A.restrictOpens W).IsSpacelikeSurface (Subtype.val ⁻¹' S₀) := by
  set ψ := W.openPartialHomeomorphSubtypeCoe hne
  have htgt : ψ.symm.source = W := W.openPartialHomeomorphSubtypeCoe_target hne
  have hψ : A.IsIso (A.restrictOpens W) ψ.symm := (A.isIso_restrictOpens_incl W hne).symm
  have himg : ψ.symm '' S₀ = Subtype.val ⁻¹' S₀ := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      show (ψ (ψ.symm q) : M) ∈ S₀
      rw [ψ.right_inv (show q ∈ ψ.symm.source by rw [htgt]; exact hSW hq)]; exact hq
    · intro hz
      refine ⟨z, hz, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
  have := hψ.isSpacelikeSurface_image (T := S₀) (by rw [htgt]; exact hSW) hS
    (by rw [himg]; exact hS.1.preimage continuous_subtype_val)
  rwa [himg] at this

/-- A space-like surface of record of the restriction to `W`, closed in `M`, is one of `M`. -/
theorem isSpacelikeSurface_image_val {W : Opens M} {S : Set W}
    (hS : (A.restrictOpens W).IsSpacelikeSurface S) (hcl : IsClosed ((Subtype.val : W → M) '' S))
    (hne : Nonempty W) : A.IsSpacelikeSurface (Subtype.val '' S) :=
  (A.isIso_restrictOpens_incl W hne).isSpacelikeSurface_image (T := S)
    (by rw [W.openPartialHomeomorphSubtypeCoe_source]; exact subset_univ _) hS hcl

/-- **The sides of a Cauchy surface of record whose points are regular or on particles**: `M` causal,
`J⁻(S₀) ∖ S₀` and `J⁺(S₀) ∖ S₀` are sides of `S₀` (`IsSided`) that fill `M`, whatever the other singular
points of `M` are. -/
theorem isSided_of_regularOrParticle [T2Space M] [SecondCountableTopology M]
    (hS : A.IsCauchySurfaceFor C S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) :
    C.IsCausal ∧ IsSided C S₀ (C.Jminus ⊤ S₀ \ S₀) (C.Jplus ⊤ S₀ \ S₀) ∧
      (C.Jminus ⊤ S₀ \ S₀) ∪ S₀ ∪ (C.Jplus ⊤ S₀ \ S₀) = univ := by
  obtain ⟨hC, hSs, -, hac, hach, hCS⟩ := hS
  have hSW : S₀ ⊆ particleLocus A := fun x hx => (hreg x hx).mem
  have hA' := isParticleStructure_particleLocus (A := A)
  have hC' := toPrecausality_restrict_toSubtype (A := A) (U := particleLocus A) hC
  rcases S₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have : IsEmpty M := ⟨fun z => by
      obtain ⟨s, hs, -⟩ | ⟨s, hs, -⟩ := hCS.cover_of_t1_secondCountable z <;> exact hs⟩
    have e : ∀ X Y : Set M, X = Y := fun X Y => by ext z; exact this.elim z
    have o : ∀ X : Set M, IsOpen X := fun X => by rw [e X univ]; exact isOpen_univ
    exact ⟨fun z => this.elim z, ⟨o _, o _, o _,
      disjoint_left.2 fun z => this.elim z, disjoint_left.2 fun z => this.elim z,
      disjoint_left.2 fun z => this.elim z, fun z => this.elim z, fun z => this.elim z,
      fun z => this.elim z, fun z => this.elim z⟩, e _ _⟩
  have hne : Nonempty (particleLocus A) := ⟨⟨x₀, hSW hx₀⟩⟩
  have hSs' := isSpacelikeSurface_restrict hSW hSs hne
  have hs := isSided_of_isAcausal hA' hC' hSs'
    (fun x hx y hy h => Subtype.ext (hac x hx y hy (C.le_mono le_top (sub_le_iff.1 h))))
    (fun x hx y hy h => hach x hx y hy (C.lt_mono le_top (sub_lt_iff.1 h)))
  refine isSided_of_local (causallyArcConnected hC) hCS hac hach hSW hs ?_ ?_ ?_ ?_ ?_
  · rintro x ⟨s, hs, h⟩; exact ⟨s, hs, C.lt_mono le_top (sub_lt_iff.1 h)⟩
  · rintro x ⟨s, hs, h⟩; exact ⟨s, hs, C.lt_mono le_top (sub_lt_iff.1 h)⟩
  · intro s hsS U hU hsU
    obtain ⟨s', h1, h2, h3⟩ := exists_ne_mem hA' hSs' (p := ⟨s, hSW hsS⟩) hsS
      (hU.preimage continuous_subtype_val) hsU
    exact ⟨s', h1, h2, fun e => h3 (Subtype.ext e)⟩
  · rintro x ⟨⟨s, hs, h⟩, -⟩
    exact (nonempty_of_le hC h).1 ((hreg s hs).nonempty hC).2
  · rintro x ⟨⟨s, hs, h⟩, -⟩
    exact (nonempty_of_le hC h).2 ((hreg s hs).nonempty hC).1

/-- **The slab and the cylindrical neighbourhoods, for a surface with sides in `M`.** `M` regular
Hausdorff, second countable, `A` any singular structure at κ = −1; `S₀` a closed space-like surface of
record, acausal and achronal, whose points are regular or on particles, with sides `P₀`, `F₀` that fill
`M`. The clauses `IsSlabFor`, and sides in `M` for `S₋`, `S₊`. That `S₀` is Cauchy is not used. -/
theorem exists_isSlabFor [T3Space M] [SecondCountableTopology M]
    (hC : C.toPrecausality = A.precausality) (hSs : A.IsSpacelikeSurface S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) {P₀ F₀ : Set M} (h0 : IsSided C S₀ P₀ F₀)
    (u0 : P₀ ∪ S₀ ∪ F₀ = univ) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp Pm Fm Pp Fp : Set M, U ⊆ N ∧ IsSlabFor A C T p U (Fm ∩ Pp) Sm Sp ∧
      IsSided C Sm Pm Fm ∧ IsSided C Sp Pp Fp ∧ Pm ∪ Sm ∪ Fm = univ ∧ Pp ∪ Sp ∪ Fp = univ ∧
      S₀ ∪ F₀ ⊆ Fm ∧ P₀ ∪ S₀ ⊆ Pp := by
  have harc := causallyArcConnected hC
  set W := particleLocus A with hW
  have hSW : S₀ ⊆ W := fun x hx => (hreg x hx).mem
  have hne : Nonempty W := ⟨⟨p, hSW hp⟩⟩
  have hA' : (A.restrictOpens W).IsParticleStructure := isParticleStructure_particleLocus
  have hC' : (sub C W).toPrecausality = (A.restrictOpens W).precausality :=
    toPrecausality_restrict_toSubtype hC
  obtain ⟨O, hO, hSO, hOW⟩ := normal_exists_closure_subset hSs.1 W.isOpen hSW
  set S' : Set W := Subtype.val ⁻¹' S₀ with hS'
  have hSs' : (A.restrictOpens W).IsSpacelikeSurface S' := isSpacelikeSurface_restrict hSW hSs hne
  have hac := h0.isAcausal
  have hach := h0.isAchronal
  have hS'T : Nonempty (S' ≃ₜ T) := by
    obtain ⟨t⟩ := hT
    refine ⟨((imageHomeo S').trans (Homeomorph.setCongr ?_)).trans t⟩
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, hSW hz⟩, hz, rfl⟩⟩
  obtain ⟨U, Sm, Sp, H⟩ := exists_isCylSlab (C := sub C W) (p := ⟨p, hSW hp⟩) (T := T) hA' hC' hSs'
    (fun x hx y hy h => Subtype.ext (hac x hx y hy (C.le_mono le_top (sub_le_iff.1 h))))
    (fun x hx y hy h => hach x hx y hy (C.lt_mono le_top (sub_lt_iff.1 h))) hS'T hp
    (hO.preimage continuous_subtype_val) (fun z hz => hSO hz)
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN))
  set Q := (sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp with hQ
  have hclos : ∀ B : Set W, IsClosed B → B ⊆ closure Q → IsClosed ((Subtype.val : W → M) '' B) :=
    fun B hB hBQ => isClosed_image_val hOW hB fun z hz => (H.closure_subset (hBQ hz)).1
  have hQc := hclos _ isClosed_closure subset_rfl
  have hfQ : Sm ∪ Sp ⊆ closure Q := H.frontier_eq ▸ frontier_subset_closure
  have hP : Subtype.val '' (sub C W).Iminus ⊤ S' ⊆ P₀ := by
    rintro _ ⟨x, ⟨s, hs, h⟩, rfl⟩
    exact h0.mem_past_of_lt (C.lt_mono le_top (sub_lt_iff.1 h)) (Or.inl hs)
  have hF : Subtype.val '' (sub C W).Iplus ⊤ S' ⊆ F₀ := by
    rintro _ ⟨x, ⟨s, hs, h⟩, rfl⟩
    exact h0.mem_future_of_lt (C.lt_mono le_top (sub_lt_iff.1 h)) (Or.inl hs)
  have hΩ : closure Q ⊆ (sub C W).Iminus ⊤ S' ∪ S' ∪ (sub C W).Iplus ⊤ S' := fun z hz =>
    (H.closure_subset hz).2
  -- the sides in `M`
  have sp := isSided_top harc hSW h0 u0 hP hF H.sided_future H.union_future H.future_subset
    H.mid_subset hQc hΩ (subset_union_right.trans hfQ)
  have sw : ∀ X Y Z : Set M, X ∪ Y ∪ Z = Z ∪ Y ∪ X := fun X Y Z => by
    ext; simp only [mem_union]; tauto
  have sw' : ∀ X Y Z : Set W, X ∪ Y ∪ Z = Z ∪ Y ∪ X := fun X Y Z => by
    ext; simp only [mem_union]; tauto
  have hQd : (sub C W).dual.Iplus ⊤ Sp ∩ (sub C W).dual.Iminus ⊤ Sm = Q := inter_comm _ _
  have sm : IsSided C.dual (Subtype.val '' Sm) (F₀ ∪ Subtype.val '' (sub C W).Iplus ⊤ Sm)
      (P₀ \ Subtype.val '' (Sm ∪ (sub C W).Iplus ⊤ Sm)) :=
    isSided_top (C := C.dual) (W := W) (Sm := Sp) (Sp := Sm)
      (Causal.Causality.dual_causallyArcConnectedOn.2 harc) hSW h0.dual ((sw _ _ _).trans u0) hF hP
      H.sided_past.dual (((sw' _ _ _).trans H.union_past).trans (sw' _ _ _)) H.past_subset
      (fun z hz => (H.mid_subset hz).symm)
      (by rw [sub_dual, hQd]; exact hQc) (by rw [sub_dual, hQd]; exact hΩ.trans (sw' _ _ _).subset)
      (by rw [sub_dual, hQd]; exact subset_union_left.trans hfQ)
  have hun : ∀ (X Y : Set M) (S P : Set W), X ∪ S₀ ∪ Y = univ → S₀ ⊆ Subtype.val '' P →
      (X ∪ Subtype.val '' P) ∪ Subtype.val '' S ∪ (Y \ Subtype.val '' (S ∪ P)) = univ := by
    intro X Y S P h1 h2
    refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ X ∪ S₀ ∪ Y := h1 ▸ mem_univ z
    by_cases h : z ∈ (Subtype.val : W → M) '' (S ∪ P)
    · obtain ⟨w, hw | hw, rfl⟩ := h
      · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨w, hw, rfl⟩))
    · rcases hz with (hz | hz) | hz
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inl (Or.inl (Or.inr (h2 hz)))
      · exact Or.inr ⟨hz, h⟩
  have hSm : S₀ ⊆ Subtype.val '' (sub C W).Iplus ⊤ Sm := fun z hz =>
    ⟨⟨z, hSW hz⟩, (H.mid_subset hz).1, rfl⟩
  have hSp : S₀ ⊆ Subtype.val '' (sub C W).Iminus ⊤ Sp := fun z hz =>
    ⟨⟨z, hSW hz⟩, (H.mid_subset hz).2, rfl⟩
  -- the slab in `M` is the slab in `W`
  have hM : (F₀ ∪ Subtype.val '' (sub C W).Iplus ⊤ Sm) ∩ (P₀ ∪ Subtype.val '' (sub C W).Iminus ⊤ Sp) =
      Subtype.val '' Q := by
    have h1 : ∀ w : W, (w : M) ∈ F₀ → w ∈ (sub C W).Iminus ⊤ Sp → w ∈ Q := fun w hw hw' => by
      have : w ∈ (sub C W).Iminus ⊤ S' ∪ S' ∪ (sub C W).Iplus ⊤ S' :=
        H.union_future ▸ Or.inl (Or.inl hw')
      rcases this with (h | h) | ⟨s, hs, h⟩
      · exact (disjoint_left.1 h0.disjoint (hP ⟨w, h, rfl⟩) hw).elim
      · exact (disjoint_left.1 h0.disjoint_future h hw).elim
      · obtain ⟨m, hm, hms⟩ := (H.mid_subset hs).1
        exact ⟨⟨m, hm, (sub C W).lt_trans hms h⟩, hw'⟩
    have h2 : ∀ w : W, (w : M) ∈ P₀ → w ∈ (sub C W).Iplus ⊤ Sm → w ∈ Q := fun w hw hw' => by
      have : w ∈ (sub C W).Iminus ⊤ S' ∪ S' ∪ (sub C W).Iplus ⊤ S' := H.union_past ▸ Or.inr hw'
      rcases this with (⟨s, hs, h⟩ | h) | h
      · obtain ⟨m, hm, hms⟩ := (H.mid_subset hs).2
        exact ⟨hw', ⟨m, hm, (sub C W).lt_trans h hms⟩⟩
      · exact (disjoint_left.1 h0.disjoint_past hw h).elim
      · exact (disjoint_left.1 h0.disjoint hw (hF ⟨w, h, rfl⟩)).elim
    ext z
    constructor
    · rintro ⟨h3 | ⟨w, hw, rfl⟩, h4 | ⟨w', hw', e⟩⟩
      · exact (disjoint_left.1 h0.disjoint h4 h3).elim
      · exact ⟨w', h1 w' (e ▸ h3) hw', e⟩
      · exact ⟨w, h2 w h4 hw, rfl⟩
      · exact ⟨w, ⟨hw, Subtype.val_injective e ▸ hw'⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨Or.inr ⟨w, hw.1, rfl⟩, Or.inr ⟨w, hw.2, rfl⟩⟩
  -- the caps
  have hUQ : closure U ⊆ closure Q := closure_mono H.subset_slab
  have hUo : IsOpen U := H.cyl.1
  have hUc := hclos _ isClosed_closure hUQ
  have hbelow : closure Q ⊆ Sp ∪ (sub C W).Iminus ⊤ Sp := fun w hw =>
    (H.sided_future.mem_iff_notMem_future (H.union_future ▸ hΩ hw)).2 fun hF' => by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hw _ H.sided_future.isOpen_future hF'
      exact disjoint_left.1 H.sided_future.disjoint hy'.2 hy
  have habove : closure Q ⊆ Sm ∪ (sub C W).Iplus ⊤ Sm := fun w hw =>
    (H.sided_past.mem_iff_notMem_past (H.union_past ▸ hΩ hw)).2 fun hF' => by
      obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hw _ H.sided_past.isOpen_past hF'
      exact disjoint_left.1 H.sided_past.disjoint hy hy'.1
  obtain ⟨f1, f2⟩ := image_cap harc h0 sp (hUQ.trans hbelow) hUc hUo hp H.cap_future
  obtain ⟨g1, g2⟩ := image_cap (C := C.dual) (W := W)
    (Causal.Causality.dual_causallyArcConnectedOn.2 harc) h0.dual sm (hUQ.trans habove) hUc hUo hp
    H.cap_past
  obtain ⟨-, hpU, ⟨u⟩, ⟨d1⟩, ⟨d2⟩, -⟩ := H.cyl
  have ss : A.IsSpacelikeSurface (Subtype.val '' Sm) ∧ A.IsSpacelikeSurface (Subtype.val '' Sp) :=
    ⟨isSpacelikeSurface_image_val H.spacelike_past
      (hclos _ H.spacelike_past.1 (subset_union_left.trans hfQ)) hne,
    isSpacelikeSurface_image_val H.spacelike_future
      (hclos _ H.spacelike_future.1 (subset_union_right.trans hfQ)) hne⟩
  have hdis : Disjoint ((Subtype.val : W → M) '' Sm) (Subtype.val '' Sp) :=
    (disjoint_image_iff Subtype.val_injective).2 H.disjoint
  have hhm : Nonempty ((Subtype.val : W → M) '' Sm ≃ₜ T) := H.homeo_past.map (imageHomeo Sm).symm.trans
  have hhp : Nonempty ((Subtype.val : W → M) '' Sp ≃ₜ T) :=
    H.homeo_future.map (imageHomeo Sp).symm.trans
  have hlt : (Subtype.val : W → M) '' Sm ⊆ C.Iminus ⊤ (Subtype.val '' Sp) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hs, h⟩ := H.lt hw
    exact ⟨s, ⟨s, hs, rfl⟩, C.lt_mono le_top (sub_lt_iff.1 h)⟩
  have hQo : IsOpen ((Subtype.val : W → M) '' Q) := W.isOpen.isOpenMap_subtype_val _
    (H.sided_past.isOpen_future.inter H.sided_future.isOpen_past)
  refine ⟨Subtype.val '' U, Subtype.val '' Sm, Subtype.val '' Sp, _, _, _, _,
    image_subset_iff.2 H.subset, ⟨⟨W.isOpen.isOpenMap_subtype_val _ hUo, ⟨_, hpU, rfl⟩,
      ⟨(imageHomeo U).symm.trans u⟩,
      ⟨((Homeomorph.setCongr f2).trans (imageHomeo _).symm).trans d1⟩,
      ⟨((Homeomorph.setCongr g2).trans (imageHomeo _).symm).trans d2⟩,
      _, _, ss.1, ss.2, hdis, hhm, hhp, hlt, f1, g1⟩, ss.1, ss.2, hdis, hhm, hhp, hlt, f1, g1,
      ?_, ?_, ?_, ?_⟩,
    sm.dual, sp, ?_, ?_, ?_, ?_⟩
  · rw [hM]; exact image_mono H.subset_slab
  · rw [hM]; exact hQo
  · rw [hM]
    obtain ⟨Ψ⟩ := H.homeo_slab
    obtain ⟨t⟩ := hS'T
    exact ⟨((imageHomeo Q).symm.trans Ψ.symm).trans (t.prodCongr (Homeomorph.refl ℝ))⟩
  · have hcl : closure (Subtype.val '' Q) = (Subtype.val : W → M) '' closure Q :=
      Subset.antisymm (closure_minimal (image_mono subset_closure) hQc)
        (image_closure_subset_closure_image continuous_subtype_val)
    have hQo' : IsOpen Q := H.sided_past.isOpen_future.inter H.sided_future.isOpen_past
    rw [hM, hQo.frontier_eq, hcl, ← image_sdiff Subtype.val_injective, ← hQo'.frontier_eq,
      H.frontier_eq, image_union]
  · rw [sw]; exact hun F₀ P₀ Sm _ ((sw _ _ _).trans u0) hSm
  · exact hun P₀ F₀ Sp _ u0 hSp
  · exact union_subset (hSm.trans subset_union_right) subset_union_left
  · exact union_subset subset_union_left (hSp.trans subset_union_right)

/-- **First bullet and slab, for any singular structure away from the slice** (BBS § 7.2, l.3035–3036).
`M` regular Hausdorff and second countable, `A` any singular structure at κ = −1 with Causality of record
`C`, `S₀ ≃ₜ T` a Cauchy surface of record whose points are regular or on particles; nothing is asked of
the singular points off `S₀`. At `p ∈ S₀` the cylindrical neighbourhoods, `I^±(p)` taken in the whole of
`M`, form a fundamental family, and arbitrarily small ones come with the slab of `IsSlabFor`. -/
theorem nhds_hasBasis_isCylindrical_of_regularOrParticle [T3Space M] [SecondCountableTopology M]
    (hS : A.IsCauchySurfaceFor C S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x)
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp := by
  obtain ⟨-, h0, u0⟩ := isSided_of_regularOrParticle hS hreg
  have key : ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp := fun N hN => by
    obtain ⟨U, Sm, Sp, _, _, _, _, h1, h2, -⟩ := exists_isSlabFor hS.1 hS.2.1 hreg h0 u0 hT hp hN
    exact ⟨U, _, Sm, Sp, h1, h2⟩
  refine ⟨⟨fun N => ⟨fun hN => ?_, fun ⟨U, hU, hUN⟩ => mem_of_superset hU.mem_nhds hUN⟩⟩, key⟩
  obtain ⟨U, _, _, _, h1, h2⟩ := key N hN
  exact ⟨U, h2.cyl, h1⟩

/-- **Both bullets, when every point has pushes** (BBS § 7.2, l.3035–3038, in the form of DEC-291). As
`nhds_hasBasis_isCylindrical_of_regularOrParticle`, with `C` pushable (`IsPushable`): every neighbourhood
of `p` contains a cylindrical `U` with slices `S₋`, `S₊` and an open slab `M'` of frontier `S₋ ∪ S₊`,
homeomorphic to `T × ℝ`, whose closure is a strong deformation retract of `M` and which is itself a weak
one. -/
theorem itemize_spacelike_slice_through_of_isPushable [T3Space M] [SecondCountableTopology M]
    (hS : A.IsCauchySurfaceFor C S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x)
    (hpush : IsPushable C) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  refine ⟨(nhds_hasBasis_isCylindrical_of_regularOrParticle hS hreg hT hp).1, fun N hN => ?_⟩
  obtain ⟨-, h0, u0⟩ := isSided_of_regularOrParticle hS hreg
  obtain ⟨U, Sm, Sp, Pm, Fm, Pp, Fp, h1, h2, sm, sp, um, up, h3, h4⟩ :=
    exists_isSlabFor hS.1 hS.2.1 hreg h0 u0 hT hp hN
  obtain ⟨⟨Ψ, k⟩, Φ, k'⟩ := exists_clocks hpush h0 hS.2.2.2.2.2
  obtain ⟨-, -, r1, r2⟩ := slab_retracts h0 sm sp u0 um up h3 h4 k k'
  exact ⟨U, _, Sm, Sp, h1, h2, r1, r2⟩

/-- **Both bullets for particle structures** (BBS § 7.2, l.3031–3040, in the form of DEC-291, DEC-292).
`M` Hausdorff, `A` a particle structure at κ = −1 (every singular point on a time-like line, of any cone
angle), `C` its Causality of record, `S₀ ≃ₜ T` a Cauchy surface of record with countably many components,
`p ∈ S₀`, regular or on a particle. (1) The cylindrical neighbourhoods of `p` form a fundamental family.
(2) Every neighbourhood of `p` contains a cylindrical `U` with slices `S₋`, `S₊` and an open slab
`M' ⊇ U` of frontier `S₋ ∪ S₊`, homeomorphic to `T × ℝ`, whose closure is a strong deformation retract of
`M` and which is itself a weak one. -/
theorem itemize_spacelike_slice_through [T2Space M] (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)]
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (A.IsCylindrical C T p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  haveI := GX.SlicePushOffSeq.secondCountableTopology_of_isCauchySurfaceFor hA hS
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact itemize_spacelike_slice_through_of_isPushable hS (fun x _ => hA x)
    (locStatic_of_particle hA hS.1).isPushable hT hp

end Main

/-! ## 7. What is excluded -/

section Limits

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {p : M} {S₀ : Set M}

/-- **A point without future, or without past, has no cylindrical neighbourhood**: the cap `∂₊C` is a
disc, hence not empty. -/
theorem isCylindrical_nonempty {U : Set M} (h : A.IsCylindrical C T p U) :
    (C.Iplus ⊤ {p}).Nonempty ∧ (C.Iminus ⊤ {p}).Nonempty := by
  obtain ⟨-, -, -, ⟨a⟩, ⟨b⟩, -⟩ := h
  exact ⟨⟨_, (a.symm 0).2.2⟩, ⟨_, (b.symm 0).2.2⟩⟩

/-- **The first bullet fails at a point of the slice that has no future or no past**, whatever `S₀`. -/
theorem no_nhds_hasBasis_of_eq_empty (h : C.Iplus ⊤ {p} = ∅ ∨ C.Iminus ⊤ {p} = ∅) :
    ¬ (𝓝 p).HasBasis (A.IsCylindrical C T p) id := fun hb => by
  obtain ⟨U, hU, -⟩ := hb.mem_iff.1 (univ_mem : univ ∈ 𝓝 p)
  obtain ⟨h1, h2⟩ := isCylindrical_nonempty hU
  exact h.elim h1.ne_empty h2.ne_empty

/-- **No interaction anywhere in `M`**, not only off `S₀`: if a singular structure at κ = −1 has a Cauchy
surface of record whose points are regular or on particles, no point `x`, unless isolated in `M`, is an
interaction. At an interaction the constant curve is time-like (`isCurve_klt_const_iff`), so `x ≪ x`, and
`I⁺(x) ∩ I⁻(x)` is a neighbourhood of `x`; but `M` is causal. -/
theorem isInteraction_false [T2Space M] [SecondCountableTopology M] (hS : A.IsCauchySurfaceFor C S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) {x : M} [(𝓝[≠] x).NeBot] (hx : A.IsInteraction x) :
    False := by
  obtain ⟨hcaus, -⟩ := isSided_of_regularOrParticle hS hreg
  have hxx : C.lt ⊤ x x := (lt_iff_of_toPrecausality hS.1 ⊤ x x).2
    (Relation.TransGen.single ⟨fun _ => x, GX.CauchyPrinted.isCurve_klt_const_iff.2 hx,
      fun _ _ => trivial, rfl, rfl⟩)
  have hN : {z | C.lt ⊤ x z} ∩ {z | C.lt ⊤ z x} ∩ {x}ᶜ ∈ 𝓝[≠] x := inter_mem
    (mem_nhdsWithin_of_mem_nhds (((C.isOpen_lt_right ⊤ x).inter (C.isOpen_lt_left ⊤ x)).mem_nhds
      ⟨hxx, hxx⟩)) self_mem_nhdsWithin
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := Filter.nonempty_of_mem hN
  exact h3 (hcaus (C.le_of_lt h2) (C.le_of_lt h1))

end Limits

/-! ## 8. Instances -/

section Instances

/-- **Instance, the slice not compact, `p` on a particle**: `ℝ × HypPlaneCone θ`, any `θ > 0`,
`S₀ = {t = 0}`, `p = (0, apex)`: the hypotheses of `itemize_spacelike_slice_through` and its conclusion. -/
theorem itemize_spacelike_slice_through_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (HypPlaneCone.selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    (T2Space (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧ A.IsCauchySurfaceFor C S₀ ∧
      Countable (ConnectedComponents S₀) ∧ ¬ IsCompact S₀ ∧ p ∈ S₀ ∧ p ∈ A.sing) ∧
    (𝓝 p).HasBasis (A.IsCylindrical C S₀ p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set (ℝ × HypPlaneCone θ), U ⊆ N ∧ IsSlabFor A C S₀ p U M' Sm Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  obtain ⟨h1, h2, h3, -, h4, h5, h6, h7⟩ :=
    GX.SlicePushOffSeq.exists_slicePushOff_of_countable_components_instance θ
  haveI := h1
  haveI := h4
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩,
    itemize_spacelike_slice_through h2 h3 ⟨Homeomorph.refl _⟩ h6⟩

/-- **Instance, the slice compact**: the Fuchsian spacetime `ℝ × S` of the hyperbolic cone sphere `S` with
three cone points of angle `π/2`, its level `S₀ = {0} × S`, and at a point `p` of `S₀` on a particle and a
regular point `q` of `S₀` the conclusion of `itemize_spacelike_slice_through`. -/
theorem itemize_spacelike_slice_through_instance_compact :
    ∃ (S : Type) (_ : TopologicalSpace S) (A : SingularKStructure (-1) (ℝ × S))
      (C : Causal.Causality (ℝ × S)) (S₀ : Set (ℝ × S)) (p q : ℝ × S),
      (T2Space (ℝ × S) ∧ A.IsParticleStructure ∧ A.IsCauchySurfaceFor C S₀ ∧ IsCompact S₀ ∧
        Nonempty (S₀ ≃ₜ S)) ∧
      (p ∈ S₀ ∧ p ∈ A.sing ∧ q ∈ S₀ ∧ q ∉ A.sing) ∧ ∀ x ∈ ({p, q} : Set (ℝ × S)),
        (𝓝 x).HasBasis (A.IsCylindrical C S x) id ∧
          ∀ N ∈ 𝓝 x, ∃ U M' Sm Sp : Set (ℝ × S), U ⊆ N ∧ IsSlabFor A C S x U M' Sm Sp ∧
            IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  obtain ⟨t, -⟩ := exists_hypTriangle (fun _ => Real.pi / 4) (fun _ => by positivity)
    (by linarith [Real.pi_pos])
  obtain ⟨-, -, -, hsing, -, -, -, hC⟩ := t.fuchsK_cauchyClass
  have hrec := t.coneStructure.toPrecausality_staticCausality t.isConeMetric
  have hCS := ((hC _ hrec).2.2.2.1 0).1
  let E : {x : ℝ × t.HypDouble | x.1 = 0} ≃ₜ t.HypDouble := levelHomeomorph 0
  haveI : ConnectedSpace {x : ℝ × t.HypDouble | x.1 = 0} :=
    E.symm.surjective.connectedSpace E.symm.continuous
  have hp : ((0 : ℝ), t.vertex 0) ∈ t.coneStructure.fuchsK.sing := by
    rw [hsing]; exact ⟨trivial, 0, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : t.HypDouble, y ∉ range t.vertex := by
    obtain ⟨R₀, hR₀, hB⟩ := t.coneStructure.toUnorientedHypConeStructure.exists_ball_homeomorph_complex
      t.isConeMetric (x := t.vertex 0) hp.2
    obtain ⟨w⟩ := hB R₀ hR₀ le_rfl
    haveI : Infinite (ball (t.vertex 0) R₀) := w.toEquiv.infinite_iff.2 inferInstance
    obtain ⟨y, -, hy⟩ := (infinite_coe_iff.1 this).exists_notMem_finite (finite_range t.vertex)
    exact ⟨y, hy⟩
  have key : ∀ x : ℝ × t.HypDouble, x.1 = 0 → _ := fun x hx =>
    itemize_spacelike_slice_through (T := t.HypDouble) (p := x) t.fuchsK_isParticleStructure hCS ⟨E⟩ hx
  refine ⟨t.HypDouble, inferInstance, t.coneStructure.fuchsK, Causal.staticCausality t.HypDouble,
    {x | x.1 = 0}, (0, t.vertex 0), (0, y), ⟨inferInstance, t.fuchsK_isParticleStructure, hCS,
      t.isCompact_level 0, ⟨E⟩⟩, ⟨rfl, hp, rfl, by rw [hsing]; exact fun h => hy h.2⟩, ?_⟩
  rintro x (rfl | rfl)
  · exact key _ rfl
  · exact key _ rfl

end Instances

end GX.CylindricalRetract
