import GX.BBS.SurgerySlice
import GX.Lorentz.HSTriangle

/-!
# The surgery backwards (BBS § 7.2) with cylindrical neighbourhoods: `C₀` cylindrical about the vertex of `e(Σ)`, `C` about a point of the line of `𝒫_θ`

Research target `T-bbs-s7-local-cylindrical` (`roadmap/roadmap.toml`), a step towards `bbsprop:example` (`papers/bbs/legacy/labeled/colI_v1.tex` l.3062–3071, proof l.3073–3089). No label is marked here: `bbsprop:example` is marked in `GX/BBS/SurgeryEvery.lean`, under DEC-353, with the slab of l.3053–3059 and a small `M'`; this file has a large `M'` without the slab. `l.` is a line of that file. 0 `sorry`, standard axioms only.

> There is a cylindrical neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the interaction point $p_0$ in $e(\Sigma)$ such that $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. (l.3047–3049)
>
> Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. (l.3069–3070)
>
> In particular there is a small cylindrical neighborhood $C_0$ around $p_0$. According to Lemma~\ref{surgery-key}, for a suitable cylindrical neighborhood $C$ of a singular point $p$ in $\mathcal P_\theta$ we have $C\setminus (I^+(p)\cup I^-(p))\cong C_0\setminus(I^+(p_0)\cup I^-(p_0))$. Taking the retract $M'$ of $\hat M$ such that $\partial_\pm C_0$ is in the boundary of $M'$ […] (l.3076–3085)

`GX.SurgeryExample.example_surgery` has the surgery for open sets `C₀`, `C`; here both are cylindrical, in the sense of l.3019–3029.

## Main declarations

* **`example_surgery_cylindrical_both`**, the theorem, for `M̂`, `p₀`, `φ`, `Σ`, `θ` as in `example_surgery` and nothing more: every neighbourhood `N` of `p₀` contains an open `C₀ ∋ p₀`, and `M̂` has an open `M' ⊇ C₀` that contains `M̂ ∖ N` and has the closed caps of `C₀` in its frontier, such that `M'` is obtained from an `M⁰` without interaction by the surgery that replaces `C` by `C₀`, with `C`, `C₀` cylindrical (`IsCylindricalSurgery`). One `Φ` serves all `N`; `t₀`, that is the point `p` of the line, is arbitrary.
* **`IsCylindricalSurgery`**: `GX.SurgeryExample.IsSurgery`, and for its own `C`, `C₀`, `Φ`, `Ψ`, `ψ(C)` is cylindrical at `p = (t₀, c)` in `𝒫_θ`, `φ(C₀)` at the vertex in `e(Σ)`. `IsCylindricalSurgery.isSurgeryPair`: the isometry of l.3080 between them, off the futures and pasts of record. `IsCylindricalSurgery.balls`: `C` and `C₀` are balls in `M⁰` and `M'`.
* **`exists_cylindrical_surgery`**, more precise: `C` is any tube `{|t − t₀| < δ, σ < R}`, `0 < δ < R ≤ r₀`; `C₀` is chosen before `M'`, and every open `M' ⊇ C₀` in which the closed cones of `p₀` in `C₀` are closed (`ConesClosed`) is obtained by the surgery; `M̂` less the closed caps of `C₀` is one. `caps_disc`: the caps of `C₀` in `M̂` are discs.
* `tube_cylindrical`: the tubes of `𝒫_θ`. For `C₀`: `GX.SurgerySlice.exists_matched`.
* **`frontier_inter_eq_empty`, `isCylindrical_false`**: in `M⁰` itself `C` is never cylindrical, its caps there being empty; see SCOPE (b).
* **Instance** `instance_triangle`: all the hypotheses and the conclusion, for every `θ ∈ ]0, 2π[`, on `e(Σ)`, `Σ` the double of the triangle of l.2844–2848: two particles that collide and produce one.

## Hypothesis checklist

| BBS | here |
|---|---|
| `M̂`, « only one interaction », `Σ`, « isometric » (l.3064–3069) | ✓ as in `GX.SurgeryExample.example_surgery` |
| « homeomorphic to `S × ℝ` » (l.3064–3065) | ⚠ weakened: not asked, not used |
| « `C₀` cylindrical », « small » (l.3048, l.3077) | ✓ in `e(Σ)`, in every neighbourhood of `p₀`; the clauses of l.3019–3029 for the own time-like curves (DEC-331), `S = ℂ` |
| « `C` cylindrical … of a singular point `p` in `𝒫_θ` » (l.3078–3079) | ✓ the definition of record, for the Causality of record of `𝒫_θ` (`GX.ParticleChart.eq_staticCausality_iff`), `S = ℂ`; any point `p` of the line |
| « `C ∖ … ≅ C₀ ∖ …` » (l.3080) | ✓ by `Φ`, light cones included (DEC-335 (a)) |
| « `∂±C₀` is in the boundary of `M'` » (l.3084–3085) | ✓ closed caps |
| « a spacetime without interaction » (l.3070) | ✓ |
| « the retract `M'` » (l.3084), `M'`, `M⁰` slabs (l.3053–3059) | ⚠ missing, SCOPE (a) |

## SCOPE (disclosed)

* **(a) The slab is missing**: `M'` and `M⁰` are not said to be `S × ℝ`, nor `M'` a retract of `M̂`, nor its frontier to be a union of space-like slices. By hand, the `M'` of the theorem, `M̂` less two closed discs, is not a surface `× ℝ` if `M̂` is one. With a space-like slice through `p₀`: `GX.SurgerySlab.example_slab`.
* **(b) Cylindrical where?** In `𝒫_θ` and `e(Σ)`, as at l.3048 and l.3078–3079. In `M⁰` it would be false for `C`: the caps are not in `M⁰`, as they are not in the `M'` of l.3053–3057, on which the gluing is made. There `M'` is a part of a larger `M`, in which `C` is cylindrical (l.3047, l.3053); no such spacetime around `M⁰` is given here. For smaller tubes in `M⁰`, a slice being given: `GX.SurgerySlice.example_slice`. In `M̂`, `C₀` is a ball and its caps are discs, but no slices `S₋`, `S₊` of `M̂` are given; some `M̂` have no slice through `p₀` (by hand).
* **(c) « Slices »** (l.3025) are closed space-like surfaces, as in the definition of record, here `C^∞` off the lines; they are not said to be acausal, in `e(Σ)` or in `𝒫_θ`. That « cylindrical » at the vertex, which has no Causality of record, is read with the own curves is the reading of `GX.SurgeryCorollary`, SCOPE (b).
* **(d)** (b), (d) and (e) of the SCOPE of `GX/BBS/SurgeryExample.lean` hold here: the cones of `p₀` and `p` are read in `C₀` and `C`; `M⁰` may have other singular lines (l.3087 says « only one »); at `p₀` the isometry is a topological embedding.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the strict imports (DEC-33). The proof of `exists_cylindrical_surgery` starts from the source compiled in `campaign/T-bbs-oq211-texts/READ-2.json`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped NNReal
open GX.SingularChartStructure GX.SurgeryKey GX.AnnulusIso GX.SphHemiCone GX.EndsProjective GX.SurgeryExample
open GX.ParticleChart GX.SliceFlat GX.SmoothGraph GX.CylindricalRetract GX.AcausalSlice GX.SurgerySlice

namespace GX.SurgeryCylindrical

universe u v

/-! ## 1. `C`: the static tubes of `𝒫_θ` are cylindrical -/

/-- **The tube `{|t − t₀| < δ, σ < r}` of `𝒫_θ` is cylindrical at `p = (t₀, c)`**, a point of the singular line (l.3019–3029, l.3078–3079), for `S = ℂ` and all `0 < δ < r` small. The Causality is the one of record of `𝒫_θ` (`GX.ParticleChart.eq_staticCausality_iff`); the slices are `C^∞` off the line, so the tube is cylindrical in the definition of record (`GX.SmoothSlices.IsSmoothCylindrical.isCylindrical`). -/
theorem tube_cylindrical {θ : ℝ} [Fact (0 < θ)] (t₀ : ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ →
      SmoothSlices.IsSmoothCylindrical (particleStructure θ) (Causal.staticCausality (SphHemiCone θ)) ℂ (t₀, apex) {w | |w.1 - t₀| < δ ∧ rad w.2 < r} := by
  have hC := (eq_staticCausality_iff (θ := θ)).2 rfl
  obtain ⟨h1, h2⟩ := level_facts (θ := θ) t₀
  have hT : ({w | w.1 = t₀} : Set (ParticleSpace θ)) ≃ₜ SphHemiCone θ :=
      { toFun := fun w => w.1.2, invFun := fun y => ⟨(t₀, y), rfl⟩, left_inv := fun w => Subtype.ext (Prod.ext (show t₀ = w.1.1 from w.2.symm) rfl), right_inv := fun _ => rfl,
        continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  obtain ⟨r₀, k0, k⟩ := exists_flat_isSlabFor (N := ParticleSpace θ) isParticleStructure_particle hC (particleStructure θ).isIso_refl (ψ := OpenPartialHomeomorph.refl _) (S₀ := {w : ParticleSpace θ | w.1 = t₀})
    (isClosed_eq continuous_fst continuous_const) h2 (isAcausal_of_record hC h1) ⟨hT.trans SphHemiCone.polarHomeo⟩ (p := (t₀, apex)) rfl trivial rfl isOpen_univ (Set.subset_univ _) Filter.univ_mem
  refine ⟨r₀, k0, fun δ r a b c => ?_⟩
  obtain ⟨-, N₀, Sm, Sp, m1, m2, m3, -⟩ := k δ r a b c
  have e : SliceFlat.particleTube (OpenPartialHomeomorph.refl (ParticleSpace θ)) t₀ δ r = {w | |w.1 - t₀| < δ ∧ rad w.2 < r} := by
    ext w; exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  rw [← e]
  exact SmoothSlices.isSmoothCylindrical_of_isSlabFor m1 m2 m3

/-! ## 2. The surgery with cylindrical neighbourhoods -/

section Surgery

variable {S : Type v} [TopologicalSpace S] {θ : ℝ} [hθ0 : Fact (0 < θ)] {N M' : Type u} [TopologicalSpace N] [TopologicalSpace M']

/-- **`(M', A')` is obtained from `(N, A₀)` by the surgery that replaces `C` by `C₀`, `C` and `C₀` being cylindrical** (l.3047–3048, l.3053–3059, l.3077–3079). It is `GX.SurgeryExample.IsSurgery`, and for the same `C = ψ.source`, `C₀ = φ.source`, `Φ`, `Ψ`: `ψ(C)` is a cylindrical neighbourhood of `p = (t₀, c)` in `𝒫_θ`, for its Causality of record, and `φ(C₀)` one of the vertex `x` in `e(Σ)`, for its own time-like curves (DEC-331); in both, the `S` of l.3020 is `ℂ` and `S₋`, `S₊` are `C^∞` off the lines. That `C` is cylindrical in `N`, or `C₀` in `M'`, is not said, and is false: `frontier_inter_eq_empty`, `isCylindrical_false`. -/
structure IsCylindricalSurgery (A₀ : SingularKStructure (-1) N) (ψ : OpenPartialHomeomorph N (ParticleSpace θ)) (A' : SingularKStructure (-1) M') (φ : OpenPartialHomeomorph M' (Susp S))
    (B : LiftedSingularHSStructure S) (x : Susp S) (t₀ : ℝ) (Φ : offFutures B x → ParticleSpace θ) (Ψ : offCones B x φ → N) : Prop where
  surgery : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ
  cylindrical : SmoothSlices.IsSmoothCylindrical (particleStructure θ) (Causal.staticCausality (SphHemiCone θ)) ℂ (t₀, apex) ψ.target
  cylindrical_vertex : IsSmoothCylindricalFor (B.kSuspStructure (-1)) (SurgeryCorollary.ownLt B) ℂ x φ.target

variable {A₀ : SingularKStructure (-1) N} {ψ : OpenPartialHomeomorph N (ParticleSpace θ)} {A' : SingularKStructure (-1) M'} {φ : OpenPartialHomeomorph M' (Susp S)}
  {B : LiftedSingularHSStructure S} {x : Susp S} {t₀ : ℝ} {Φ : offFutures B x → ParticleSpace θ} {Ψ : offCones B x φ → N}

/-- In the relation `IsSurgery`, `φ(C₀)` and `ψ(C)` correspond by `Φ`. -/
theorem target_iff (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) (z : offFutures B x) : Φ z ∈ ψ.target ↔ (z : Susp S) ∈ φ.target := by
  constructor
  · intro hz
    have h1 : ψ.symm (Φ z) ∈ range Ψ := by
      rw [h.range]
      rintro ⟨-, h2⟩
      rw [mem_preimage, ψ.right_inv hz] at h2
      exact (h.key.range ▸ mem_range_self z : Φ z ∈ (particleCones θ t₀)ᶜ) h2
    obtain ⟨y, hy⟩ := h1
    have h3 : (y : M') ∈ φ.source := (h.source_iff y).1 (hy ▸ ψ.map_target hz)
    obtain ⟨h4, h5⟩ := h.reads y h3
    rw [hy, ψ.right_inv hz] at h5
    rw [h.key.emb.embedding.injective h5]
    exact φ.map_source h3
  · intro hz
    have h1 : φ.symm (z : Susp S) ∈ φ.source := φ.map_target hz
    have h2 : φ.symm (z : Susp S) ∈ offCones B x φ := fun h3 => h3.2 (by rw [φ.right_inv hz]; exact z.2)
    obtain ⟨h4, h5⟩ := h.reads ⟨_, h2⟩ h1
    have h6 : (⟨φ (φ.symm (z : Susp S)), h4⟩ : offFutures B x) = z := Subtype.ext (φ.right_inv hz)
    rw [h6] at h5
    rw [← h5]
    exact ψ.map_source ((h.source_iff _).2 h1)

/-- **`C ∖ (I⁺(p) ∪ I⁻(p)) ≅ C₀ ∖ (I⁺(p₀) ∪ I⁻(p₀))`** (l.3047–3049, l.3078–3081), `C` and `C₀` read in `𝒫_θ` and `e(Σ)`: they are a pair as in the conclusion of `bbscor:hs_sphere_lemma_surgery_key_spacetime` (`GX.SurgeryCorollary.IsSurgeryPair`), for `M = 𝒫_θ`. The futures and pasts are those of record of `𝒫_θ`, and the own ones of `e(Σ)`. -/
theorem IsCylindricalSurgery.isSurgeryPair (hB : IsLiftedSingularHSSurface S B) (hx : x ∈ (Susp.O : Set (Susp S))) (h : IsCylindricalSurgery A₀ ψ A' φ B x t₀ Φ Ψ) :
    SurgeryCorollary.IsSurgeryPair (IsSmoothSpacelikeSurface (particleStructure θ)) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) (particleStructure θ) (Causal.staticCausality (SphHemiCone θ)) ℂ (t₀, apex) B x ψ.target φ.target := by
  have hs := h.surgery
  have hK : φ.target \ (B.ownChronFuture (-1) x ∪ B.ownChronPast (-1) x) ⊆ offFutures B x := fun z hz => hz.2
  have himg : (OpenPartialHomeomorph.refl (ParticleSpace θ)) '' (ψ.target \ ((Causal.staticCausality (SphHemiCone θ)).Iplus ⊤ {(t₀, apex)} ∪ (Causal.staticCausality (SphHemiCone θ)).Iminus ⊤ {(t₀, apex)})) =
      range fun z => Φ (inclusion hK z) := by
    ext w
    have hw : w ∈ range Φ ↔ w ∉ (Causal.staticCausality (SphHemiCone θ)).Iplus ⊤ {(t₀, apex)} ∪ (Causal.staticCausality (SphHemiCone θ)).Iminus ⊤ {(t₀, apex)} := by
      rw [← mem_compl_iff, ← static_offFutures, hs.key.range]
      show ¬ rad w.2 < |w.1 - t₀| ↔ |w.1 - t₀| ≤ rad w.2
      exact not_lt
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      obtain ⟨z, rfl⟩ := hw.2 h2
      exact ⟨⟨z, (target_iff hs z).1 h1, z.2⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, ⟨(target_iff hs _).2 z.2.1, hw.1 (mem_range_self _)⟩, rfl⟩
  obtain ⟨Θ, f1, f2, f3⟩ := exists_homeo_of_embedding_of_isIso (AnnulusCollar.isEmbeddingOn_mono hs.key.emb hK) (particleStructure θ).isIso_refl (fun _ _ => trivial) himg
  exact ⟨isSmoothCylindricalFor_lt_iff.2 h.cylindrical, h.cylindrical_vertex, Θ, f2, f3, ⟨hs.mem', vertex_mem_offFutures hB hx⟩, (f1 _).trans (hs.key.vertex _ rfl)⟩

/-- `C` and `C₀` are balls, in `N` and in `M'`. -/
theorem IsCylindricalSurgery.balls (h : IsCylindricalSurgery A₀ ψ A' φ B x t₀ Φ Ψ) : Nonempty (ψ.source ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧ Nonempty (φ.source ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  obtain ⟨-, -, ⟨e⟩, -⟩ := h.cylindrical
  obtain ⟨-, -, ⟨e'⟩, -⟩ := h.cylindrical_vertex
  exact ⟨⟨ψ.toHomeomorphSourceTarget.trans e⟩, ⟨φ.toHomeomorphSourceTarget.trans e'⟩⟩

/-- **In `N` the caps of `C` are missing.** Whenever `IsSurgery` holds, no point of `∂C` is in `I^±(p)`, the future and the past of record of `p = ψ⁻¹(t₀, c)` in `N`: the closed cones of `p` in `C` are closed in `N`, and a causal curve does not leave them. -/
theorem frontier_inter_eq_empty (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) {C : Causal.Causality N} (hC : C.toPrecausality = A₀.precausality) :
    frontier ψ.source ∩ C.Iplus ⊤ {ψ.symm (t₀, apex)} = ∅ ∧ frontier ψ.source ∩ C.Iminus ⊤ {ψ.symm (t₀, apex)} = ∅ := by
  obtain ⟨cF, cP⟩ := isClosed_half h
  have hpt := h.mem
  have hr : rad (apex : SphHemiCone θ) = 0 := dist_self _
  have pF : ψ.symm (t₀, apex) ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := ⟨ψ.map_target hpt, by rw [mem_preimage, ψ.right_inv hpt]; show rad _ ≤ _; rw [hr, sub_self]⟩
  have pP : ψ.symm (t₀, apex) ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := ⟨ψ.map_target hpt, by rw [mem_preimage, ψ.right_inv hpt]; show rad _ ≤ _; rw [hr, sub_self]⟩
  constructor
  · refine eq_empty_of_forall_notMem fun y ⟨h1, h2⟩ => ?_
    have h3 : C.lt ⊤ (ψ.symm (t₀, apex)) y := by simpa [Causal.Precausality.Iplus] using h2
    have h4 : y ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := by
      have step : ∀ a b : N, CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N) a b → a ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} → b ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := by
        rintro a b ⟨γ, hγ, -, rfl, rfl⟩ ha
        exact future_trap h.iso cF (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl ha
      have up : ∀ z, Relation.TransGen (CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N)) (ψ.symm (t₀, apex)) z → z ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ w.1 - t₀} := fun z k => by
        induction k with
        | single k => exact step _ _ k pF
        | tail _ k ih => exact step _ _ k ih
      exact up y ((lt_iff_of_toPrecausality hC ⊤ _ _).1 h3)
    rw [ψ.open_source.frontier_eq] at h1
    exact h1.2 h4.1
  · refine eq_empty_of_forall_notMem fun y ⟨h1, h2⟩ => ?_
    have h3 : C.lt ⊤ y (ψ.symm (t₀, apex)) := by simpa [Causal.Precausality.Iminus] using h2
    have h4 : y ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := by
      have step : ∀ a b : N, CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N) a b → b ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} → a ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := by
        rintro a b ⟨γ, hγ, -, rfl, rfl⟩ hb
        exact past_trap h.iso cP (hγ.mono fun _ _ => KLt.kle) le_rfl zero_le_one le_rfl hb
      have dn : ∀ z, Relation.TransGen (CurveJoin (A₀.IsCurve (KLt (-1))) (⊤ : Opens N)) z (ψ.symm (t₀, apex)) → z ∈ ψ.source ∩ ψ ⁻¹' {w | rad w.2 ≤ t₀ - w.1} := fun z k => by
        induction k using Relation.TransGen.head_induction_on with
        | single k => exact step _ _ k pP
        | head k _ ih => exact step _ _ k ih
      exact dn y ((lt_iff_of_toPrecausality hC ⊤ _ _).1 h3)
    rw [ψ.open_source.frontier_eq] at h1
    exact h1.2 h4.1

/-- **`C` is not cylindrical in `N`**, for any surface `T`: its caps there are empty, not discs. The text does not say that it is: l.3047 has `C` in a spacetime `M` of which the `M'` of l.3053 is a part, l.3078–3079 have it in `𝒫_θ`. -/
theorem isCylindrical_false (h : IsSurgery A₀ ψ A' φ B x t₀ Φ Ψ) {C : Causal.Causality N} (hC : C.toPrecausality = A₀.precausality) (T : Type*) [TopologicalSpace T] :
    ¬ A₀.IsCylindrical C T (ψ.symm (t₀, apex)) ψ.source := by
  rintro ⟨-, -, -, ⟨e⟩, -⟩
  rw [(frontier_inter_eq_empty h hC).1] at e
  exact (e.symm 0).2

end Surgery

/-! ## 3. `bbsprop:example` with the cylindrical neighbourhoods -/

section Statement

variable {M : Type u} [TopologicalSpace M] {S : Type v} [TopologicalSpace S] {𝓐 : SingularKStructure (-1) M} {p₀ : M} {B : LiftedSingularHSStructure S} {φ : OpenPartialHomeomorph M (Susp S)} {θ : ℝ}

/-- `C₀` read in `M'` by `localChart` is `φ(C₀)`. -/
theorem localChart_target {C₀ M' : Opens M} (hC : (C₀ : Set M) ⊆ φ.source) (hCM : C₀ ≤ M') (p : M') : (localChart φ C₀ M' p).target = φ '' C₀ := by
  ext z; exact mem_localChart_target hC hCM

/-- **In `M̂` the caps of `C₀` are discs**: the parts of its frontier that `φ` sends in the own future and past of the vertex. What is missing for « cylindrical in `M̂` » is a pair of slices `S₋`, `S₊` of `M̂`. -/
theorem caps_disc {C₀ : Opens M} (hcl : closure (C₀ : Set M) ⊆ φ.source) (hf : φ '' frontier (C₀ : Set M) = frontier (φ '' C₀)) {P : Set (Susp S) → Prop} (h : IsCylindricalWith P (SurgeryCorollary.ownLt B) ℂ (φ p₀) (φ '' C₀)) :
    Nonempty (↥(frontier (C₀ : Set M) ∩ φ ⁻¹' B.ownChronFuture (-1) (φ p₀)) ≃ₜ ℂ) ∧ Nonempty (↥(frontier (C₀ : Set M) ∩ φ ⁻¹' B.ownChronPast (-1) (φ p₀)) ≃ₜ ℂ) := by
  obtain ⟨-, -, -, ⟨e₁⟩, ⟨e₂⟩, -⟩ := h
  have hs : ∀ K : Set (Susp S), frontier (C₀ : Set M) ∩ φ ⁻¹' K ⊆ φ.source := fun K => inter_subset_left.trans (frontier_subset_closure.trans hcl)
  exact ⟨⟨(φ.homeomorphOfImageSubsetSource (hs _) (by rw [image_inter_preimage, hf]; rfl)).trans e₁⟩,
    ⟨(φ.homeomorphOfImageSubsetSource (hs _) (by rw [image_inter_preimage, hf]; rfl)).trans e₂⟩⟩

/-- **The conclusion for one pair `C₀ ⊆ M'`** of open sets of `M̂`: `M'` is obtained by a surgery (l.3062–3071), with `C` and `C₀` cylindrical, from a singular AdS spacetime of record `M⁰`, a particle structure, without interaction; `C` is read in `𝒫_θ` as `V`. -/
def IsFromCylindricalSurgery [Fact (0 < θ)] (𝓐 : SingularKStructure (-1) M) (φ : OpenPartialHomeomorph M (Susp S)) (B : LiftedSingularHSStructure S) (p₀ : M) (t₀ : ℝ) (Φ : offFutures B (φ p₀) → ParticleSpace θ) (V : Set (ParticleSpace θ)) (C₀ M' : Opens M) (hp : p₀ ∈ M') : Prop :=
  ∃ (Y : Type u) (_ : TopologicalSpace Y) (A₀ : SingularKStructure (-1) Y), IsSingularAdSSpacetime Y A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧
    ∃ (ψ : OpenPartialHomeomorph Y (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hp⟩) → Y), ψ.target = V ∧
      IsCylindricalSurgery A₀ ψ (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hp⟩) B (φ p₀) t₀ Φ Ψ

/-- **`C₀` cylindrical, as small as one likes, for every size `0 < δ < R ≤ r₀` of the tube `C`.** For the hypotheses of `GX.SurgeryExample.example_surgery` and one `Φ`: in every neighbourhood `N` of `p₀` there is an open `C₀ ∋ p₀`, with its closure in `N` and in the source of `φ`, such that `φ` sends the frontier of `C₀` to that of `φ(C₀)`, `φ(C₀)` is cylindrical about the vertex in `e(Σ)`, and
(1) every open `M' ⊇ C₀` of `M̂` in which the closed cones of `p₀` in `C₀` are closed is obtained by the surgery that replaces the tube `C` by `C₀`, both cylindrical;
(2) `M̂` less the closed caps of `C₀` is such an `M'`, and its frontier contains them (l.3084–3085). -/
theorem exists_cylindrical_surgery (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) :
    ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧ ∀ N ∈ 𝓝 p₀, ∃ r₀, 0 < r₀ ∧ ∀ δ R, 0 < δ → δ < R → R ≤ r₀ →
        ∃ (C₀ : Opens M) (hp : p₀ ∈ C₀), closure (C₀ : Set M) ⊆ N ∧ closure (C₀ : Set M) ⊆ φ.source ∧ φ '' frontier (C₀ : Set M) = frontier (φ '' C₀) ∧ IsSmoothCylindricalFor (B.kSuspStructure (-1)) (SurgeryCorollary.ownLt B) ℂ (φ p₀) (φ '' C₀) ∧
          (∀ (M' : Opens M) (hCM : C₀ ≤ M'), ConesClosed φ B C₀ M' → IsFromCylindricalSurgery 𝓐 φ B p₀ t₀ Φ {w | |w.1 - t₀| < δ ∧ rad w.2 < R} C₀ M' (hCM hp)) ∧
          ∃ M' : Opens M, C₀ ≤ M' ∧ ConesClosed φ B C₀ M' ∧ (M' : Set M)ᶜ = frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ∧ (M' : Set M)ᶜ ⊆ frontier (M' : Set M) := by
  have hA := hS.regular
  haveI : CompactSpace S := hA.sphere.some.symm.compactSpace
  haveI := h.spacetime.1.t2Space
  haveI : T2Space S := hA.sphere.some.symm.t2Space
  obtain ⟨hx, h0, h1⟩ := example_surgery h hB hS hφ hp₀
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨h0, fun t₀ => ?_⟩
  obtain ⟨Φ, key, hm⟩ := exists_matched hB hS hx t₀
  obtain ⟨r₁, hr₁, htube⟩ := tube_cylindrical (θ := θ) t₀
  refine ⟨Φ, key, fun N hN => ?_⟩
  have hG : φ '' (interior N ∩ φ.source) ∈ 𝓝 (φ p₀) :=
    (φ.isOpen_image_of_subset_source (isOpen_interior.inter φ.open_source) inter_subset_right).mem_nhds ⟨p₀, ⟨mem_interior_iff_mem_nhds.2 hN, hp₀⟩, rfl⟩
  obtain ⟨ε, hε, hball⟩ := exists_closedBall hx hG
  have hsymm : ∀ z : Susp S, z.r ≤ ε → z ∈ φ.target ∧ φ.symm z ∈ interior N ∧ φ.symm z ∈ φ.source ∧ φ (φ.symm z) = z := fun z hz => by
    obtain ⟨y, ⟨h1, h2⟩, rfl⟩ := hball z hz
    rw [φ.left_inv h2]; exact ⟨φ.map_source h2, h1, h2, rfl⟩
  have hO : {z : Susp S | z.r < ε} ∈ 𝓝 (φ p₀) :=
    (isOpen_lt Susp.continuous_r continuous_const).mem_nhds (by show (φ p₀).r < ε; rw [show (φ p₀).r = 0 from hx]; exact hε)
  obtain ⟨r₀, hr₀, hall⟩ := hm _ hO
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun δ R hδ hδR hR' => ?_⟩
  have hR := hR'.trans (min_le_left _ _)
  obtain ⟨D, hcyl, hDcl, hD⟩ := hall δ R hδ hδR hR
  have hDo : IsOpen D := hcyl.1
  have hDε : ∀ z ∈ D, z.r ≤ ε := fun z hz => le_of_lt (hDcl (subset_closure hz))
  let C₀ : Opens M := ⟨φ.source ∩ φ ⁻¹' D, φ.isOpen_inter_preimage hDo⟩
  have hCφ : (C₀ : Set M) ⊆ φ.source := inter_subset_left
  have hK : IsCompact (φ.symm '' {z : Susp S | z.r ≤ ε}) := by
    have h1 : {z : Susp S | z.r ≤ ε} = Susp.mk '' (univ ×ˢ Icc 0 ε) := by
      ext z
      constructor
      · intro hz; exact ⟨(z.dir, z.r), ⟨trivial, bot_le, hz⟩, Susp.mk_dir_r z⟩
      · rintro ⟨q, ⟨-, -, h⟩, rfl⟩; exact h
    refine IsCompact.image_of_continuousOn ?_ (φ.continuousOn_symm.mono fun z hz => (hsymm z hz).1)
    rw [h1]; exact (isCompact_univ.prod isCompact_Icc).image Susp.continuous_mk
  have hclC : closure (C₀ : Set M) ⊆ φ.symm '' {z : Susp S | z.r ≤ ε} :=
    closure_minimal (fun y hy => ⟨φ y, hDε _ hy.2, φ.left_inv hy.1⟩) hK.isClosed
  have hclφ : closure (C₀ : Set M) ⊆ φ.source := hclC.trans (by rintro _ ⟨z, hz, rfl⟩; exact (hsymm z hz).2.2.1)
  have hclN : closure (C₀ : Set M) ⊆ N := hclC.trans (by rintro _ ⟨z, hz, rfl⟩; exact interior_subset (hsymm z hz).2.1)
  have hcaps : IsClosed (frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B) :=
    (φ.continuousOn.mono (frontier_subset_closure.trans hclφ)).preimage_isClosed_of_isClosed isClosed_frontier (isClosed_closedCones hA)
  let M' : Opens M := ⟨(frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B)ᶜ, hcaps.isOpen_compl⟩
  have hCM : C₀ ≤ M' := fun y hy h2 => by
    have := h2.1; rw [C₀.isOpen.frontier_eq] at this; exact this.2 hy
  have hfr : frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M) := fun y hy => by
    rw [M'.isOpen.frontier_eq]
    exact ⟨closure_mono hCM (frontier_subset_closure hy.1), fun h => h hy⟩
  have hp : p₀ ∈ C₀ := ⟨hp₀, hcyl.2.1⟩
  have him : φ '' C₀ = D := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hz
      have h2 := hsymm z (hDε z hz)
      exact ⟨φ.symm z, ⟨h2.2.2.1, by rw [mem_preimage, h2.2.2.2]; exact hz⟩, h2.2.2.2⟩
  let V : Opens (ParticleSpace θ) := ⟨{w | |w.1 - t₀| < δ ∧ rad w.2 < R},
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_rad.comp continuous_snd) continuous_const)⟩
  have himF : φ '' frontier (C₀ : Set M) = frontier (φ '' C₀) := by
    have h2 : φ '' closure (C₀ : Set M) = closure (φ '' C₀) := by
      have hc : IsCompact (closure (C₀ : Set M)) := hK.of_isClosed_subset isClosed_closure hclC
      exact Subset.antisymm (φ.continuousOn.mono hclφ).image_closure
        (closure_minimal (image_mono subset_closure) (hc.image_of_continuousOn (φ.continuousOn.mono hclφ)).isClosed)
    rw [C₀.isOpen.frontier_eq, (him ▸ hDo : IsOpen (φ '' (C₀ : Set M))).frontier_eq, ← h2, (φ.injOn.mono hclφ).image_sdiff_subset subset_closure]
  refine ⟨C₀, hp, hclN, hclφ, himF, him ▸ hcyl, fun M₁ hCM₁ hcl => ?_, M', hCM, conesClosed_of_caps hA hclφ hfr, compl_compl _, (compl_compl _).subset.trans hfr⟩
  obtain ⟨Y, tY, A₀, k1, k2, k3, ψ, Ψ, k4, k5⟩ := (((h1 t₀).2 Φ key).1 C₀ M₁ hp hCM₁ hCφ hcl).2 V fun z => by rw [him]; exact hD z
  have ht : (localChart φ C₀ M₁ ⟨p₀, hCM₁ hp⟩).target = D := by
    rw [localChart_target hCφ hCM₁, him]
  exact ⟨Y, tY, A₀, k1, k2, k3, ψ, Ψ, k4, k5, k4 ▸ htube δ R hδ hδR (hR'.trans (min_le_right _ _)), ht ▸ hcyl⟩

/-- **`bbsprop:example` with both neighbourhoods cylindrical**, for the relation `IsSurgery` (the slab `S × ℝ` of l.3053–3059 is not in the conclusion). `M̂`, `p₀`, `φ`, `Σ` as in `GX.SurgeryExample.example_surgery`. Then `θ > 0`, and for every `t₀` there is an embedding `Φ` as in the key lemma such that every neighbourhood `N` of `p₀` contains an open `C₀ ∋ p₀`, and `M̂` has an open `M' ⊇ C₀` that contains `M̂ ∖ N`, with: the closed caps of `C₀` are in the frontier of `M'` (l.3084–3085); `M'` is obtained from a singular AdS spacetime `M⁰` without interaction by the surgery that replaces `C` by `C₀`, **`C` being cylindrical about `p = (t₀, c)` in `𝒫_θ` and `C₀` about the vertex in `e(Σ)`** (l.3047–3048, l.3077–3079). -/
theorem example_surgery_cylindrical_both (h : IsOneInteractionSpacetime 𝓐 p₀) (hB : IsLiftedSingularHSSurface S B) (hS : IsKeySphere B.toSingular θ) (hφ : 𝓐.IsIso (B.kSuspStructure (-1)) φ) (hp₀ : p₀ ∈ φ.source) :
    ∃ h0 : 0 < θ, haveI : Fact (0 < θ) := ⟨h0⟩
      ∀ t₀ : ℝ, ∃ Φ : offFutures B (φ p₀) → ParticleSpace θ, IsKeyEmbedding B (φ p₀) t₀ Φ ∧ ∀ N ∈ 𝓝 p₀,
        ∃ (C₀ M' : Opens M) (hp : p₀ ∈ C₀) (hCM : C₀ ≤ M'), closure (C₀ : Set M) ⊆ N ∧ closure (C₀ : Set M) ⊆ φ.source ∧ Nᶜ ⊆ (M' : Set M) ∧ frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B ⊆ frontier (M' : Set M) ∧
          ∃ (Y : Type u) (_ : TopologicalSpace Y) (A₀ : SingularKStructure (-1) Y), IsSingularAdSSpacetime Y A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧
            ∃ (ψ : OpenPartialHomeomorph Y (ParticleSpace θ)) (Ψ : offCones B (φ p₀) (localChart φ C₀ M' ⟨p₀, hCM hp⟩) → Y),
              IsCylindricalSurgery A₀ ψ (𝓐.restrictOpens M') (localChart φ C₀ M' ⟨p₀, hCM hp⟩) B (φ p₀) t₀ Φ Ψ := by
  obtain ⟨h0, k⟩ := exists_cylindrical_surgery h hB hS hφ hp₀
  haveI : Fact (0 < θ) := ⟨h0⟩
  refine ⟨h0, fun t₀ => ?_⟩
  obtain ⟨Φ, key, m⟩ := k t₀
  refine ⟨Φ, key, fun N hN => ?_⟩
  obtain ⟨r₀, a1, a2⟩ := m N hN
  obtain ⟨C₀, hp, b1, b2, -, -, b3, M', b4, b5, b6, b7⟩ := a2 (r₀ / 2) r₀ (half_pos a1) (half_lt_self a1) le_rfl
  obtain ⟨Y, tY, A₀, c1, c2, c3, ψ, Ψ, -, c5⟩ := b3 M' b4 b5
  refine ⟨C₀, M', hp, b4, b1, b2, fun y hy => ?_, b6 ▸ b7, Y, tY, A₀, c1, c2, c3, ψ, Ψ, c5⟩
  by_contra hy'
  exact hy (b1 (frontier_subset_closure (b6 ▸ hy' : y ∈ frontier (C₀ : Set M) ∩ φ ⁻¹' closedCones B).1))

end Statement

/-! ## 4. Instance: the collision of two particles in one -/

/-- **The theorem on a true interaction**: for every `θ ∈ ]0, 2π[`, `M̂ = e(Σ) ≃ₜ ℂ × ℝ`, `Σ` the double of a triangle of `HS²` with one future vertex, of angle `θ/2`, and two past ones (l.2844–2848), `p₀` the vertex, where two particles collide producing one (l.2934), and `φ` the identity. All the hypotheses of `example_surgery_cylindrical_both` hold, and so does its conclusion. -/
theorem instance_triangle {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2 * Real.pi) : haveI : Fact (0 < θ) := ⟨h0⟩
    ∃ (T : HSTri.HSTriangle) (B : LiftedSingularHSStructure HSTri.Dbl) (x : Susp HSTri.Dbl), 2 * T.angle 0 = θ ∧ B.toSingular = T.double ∧ x ∈ (Susp.O : Set (Susp HSTri.Dbl)) ∧ Nonempty (Susp HSTri.Dbl ≃ₜ ℂ × ℝ) ∧
      (IsOneInteractionSpacetime (B.kSuspStructure (-1)) x ∧ IsLiftedSingularHSSurface HSTri.Dbl B ∧ IsKeySphere B.toSingular θ ∧
        (B.kSuspStructure (-1)).IsIso (B.kSuspStructure (-1)) (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)) ∧ x ∈ (OpenPartialHomeomorph.refl (Susp HSTri.Dbl)).source) ∧
      ∀ t₀ : ℝ, ∃ Φ : offFutures B x → ParticleSpace θ, IsKeyEmbedding B x t₀ Φ ∧ ∀ N ∈ 𝓝 x,
        ∃ (C₀ M' : Opens (Susp HSTri.Dbl)) (hp : x ∈ C₀) (hCM : C₀ ≤ M'), closure (C₀ : Set (Susp HSTri.Dbl)) ⊆ N ∧ Nᶜ ⊆ (M' : Set (Susp HSTri.Dbl)) ∧ frontier (C₀ : Set (Susp HSTri.Dbl)) ∩ closedCones B ⊆ frontier (M' : Set (Susp HSTri.Dbl)) ∧
          ∃ (Y : Type) (_ : TopologicalSpace Y) (A₀ : SingularKStructure (-1) Y), IsSingularAdSSpacetime Y A₀ ∧ A₀.IsParticleStructure ∧ (∀ z, ¬ A₀.IsInteraction z) ∧
            ∃ (ψ : OpenPartialHomeomorph Y (ParticleSpace θ)) (Ψ : offCones B x (localChart (OpenPartialHomeomorph.refl _) C₀ M' ⟨x, hCM hp⟩) → Y),
              IsCylindricalSurgery A₀ ψ ((B.kSuspStructure (-1)).restrictOpens M') (localChart (OpenPartialHomeomorph.refl _) C₀ M' ⟨x, hCM hp⟩) B x t₀ Φ Ψ := by
  obtain ⟨T, B, x, -, a1, a2, a3, a4, a5, -, a6, a7, a8, -, -, a9⟩ := HSTri.instance_slice_triangle h0 h2
  refine ⟨T, B, x, a1, a2, a4, a9, ⟨a6, a3, a5, a7, a8⟩, fun t₀ => ?_⟩
  obtain ⟨_, k⟩ := example_surgery_cylindrical_both a6 a3 a5 a7 a8
  obtain ⟨Φ, key, m⟩ := k t₀
  refine ⟨Φ, key, fun N hN => ?_⟩
  obtain ⟨C₀, M', hp, hCM, b1, -, b2, b3, b4⟩ := m N hN
  exact ⟨C₀, M', hp, hCM, b1, b2, b3, b4⟩

end GX.SurgeryCylindrical
