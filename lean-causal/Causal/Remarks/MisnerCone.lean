import Causal.Remarks.MisnerCone.Variants

/-!
# The Misner singularity of the thesis, its causality, and that it is not tarentin

Programme target `T-loc-misner-cone` (layer 3, the singular flat models).
**`cexemple:misner_tarentin`** — `ETT.tex:1368`, by `Misner.thesis_misner`
(`Causal.Remarks.MisnerCone.Structure`). Cited, unmarked: `rem:tarentin_exemples` — `ETT.tex:688`, its last
sentence.

> Consider a singular $\mass{}$-manifold $M$ containing a Misner singularity, as constructed in
> \cite{thesis}. The causality extends to all of $M$, but every causal curve issued from a
> singular point is future directed, so a singular point has no past. Hence $M$ is not tarentin.
> (`ETT.tex:1369–1371`)

> The hypothesis is nevertheless not innocent: a singular flat spacetime containing a Misner
> singularity fails it (Counter-example \ref{cexemple:misner_tarentin}). (`ETT.tex:690–691`)

> Considérons de nouveau $M$ la $\mass{}$-variété singulière contenant une singularité de Misner
> décrite dans le contre exemple \ref{cexemple:misner}. On peut aisément prolonger la causalité à $M$
> tout entier, les courbes causales issues d'un point singulier sont toutes futures et donc un point
> singulier n'a pas de passé. $M$ n'est donc pas tarentin. (`these.tex:5185–5188`)

## The text, sentence by sentence

| text | Lean |
|---|---|
| « as constructed in the thesis »: the gluing of the convex hull of `Π` and `γΠ` by `γ` (these.tex:4571–4576) | `Misner.thesis_misner`, for every such `Π` and `γ`: `polytope`, `Glued` (quotient topology), its unique flat structure `IsGluedStructure`, singular locus `Δ`; not an `E_{≥0}`-manifold (`IsMisnerPoint.not_isAEChart`) |
| « a singular `𝔼`-manifold `M` containing a Misner singularity » | `Misner.IsMisnerPoint`; `Misner.misner_tarentin` for every Hausdorff `M` with singular points of type `E_κ`, `κ ≥ 0`, or Misner |
| « The causality extends to all of `M` » | a causality with every flat chart and every model chart an isomorphism exists, and is the only one with an isomorphic chart at every point (`thesis_misner`, `misner_tarentin`) |
| « every causal curve issued from a singular point is future directed » | a past causal curve issued from it is constant; a future causal curve through it is constant before it. Curves which are not constant issue from it: `IsMisnerPoint.exists_lt` |
| « so a singular point has no past » | `J⁻(x) = {x}` |
| (DEC-170; a consequence of the line above, the singular points forming a line) | `J⁺(x)` is not a neighbourhood of `x` |
| « Hence `M` is not tarentin » | `¬ C.Tarentin`; the inference: `Causality.not_tarentin_of_no_past_accumulating` |

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `Π` a half-plane of type `(1,1)`, `Δ` spacelike | ✓ carried: `halfPlane p₀ v u`, `v` spacelike, `u` timelike; every one is of that form (`halfPlane_of_type_one_one`) |
| `γ` a hyperbolic isometry fixing `Δ` pointwise | ⚠ weakened: `γ ∈ SO₀(1,2) ⋉ ℝ³`, `γ ≠ id`, fixing `Δ` pointwise |
| `Π` in the future of `Δ` | ✓ fixed by « every causal curve issued from a singular point is future directed » (`ETT.tex:1370`); with `Π` in the past of `Δ` the singular points have no future instead of no past (`thesis_misner_past`, `dual_not_tarentin`), and the cone is still not tarentin |
| `M` Hausdorff, second countable | ✓ proved for the gluing; `misner_tarentin` assumes Hausdorff only |

## SCOPE (disclosed)

* **The causality.** « Extends » is read as DEC-25 and DEC-167 read the causality of a singular
  `𝔼`-manifold: every chart of the maximal a.e. `(G,X)`-atlas is an isomorphism, and every chart into a
  model is one. The model at a Misner singularity is `Misner.causality β`, defined by curves; it is
  determined by the regular part, `Misner.le_iff_fromLine`: a causal curve from a point of the line is a
  continuous curve which is afterwards causal in the regular part. The causality of the regular part
  alone does not determine the extension (`Misner.slideCausality_tarentin`).
* **A singular `𝔼`-manifold** is read as DEC-25 does. In `misner_tarentin` the other singular points are
  of type `E_κ`; for the theorem without existence, `Misner.not_tarentin_of_chartIso`, nothing is
  asked of the rest of `M`. « A singular point » is then a Misner singularity: a point of an `E_κ`
  has a past.
* **The chronology.** The text speaks of the causal relation; `≪` is part of a causality and is
  extended by chronological curves in the same way (`Misner.lt_iff_fromLine`).
* « L'holonomie autour de la droite singulière `Δ` est hyperbolique » (these.tex:4576): the holonomy is
  `boost β` (`Misner.sectorChart_eventually_eq_zpow_smul`, `Misner.isLoxodromic_boost`); that `P/∼` is
  not an `E_{≥0}`-manifold is proved by causality instead. « une singularité de Misner au sens de
  `\cite{Particules_1}` » (these.tex:4579) is not compared here.
* No strong causality, push-up or global hyperbolicity of the Misner cone is stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Filter Topology TopologicalSpace

namespace Misner

variable {M : Type*} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]

/-- **The Misner sentence of `rem:tarentin_exemples`** (`ETT.tex:690–691`): a singular `𝔼`-manifold
containing a Misner singularity is not tarentin, for every causality for which the charts into the
Misner cones are isomorphisms. Nothing is asked of the other singular points. -/
theorem IsMisnerPoint.not_tarentin [T1Space M] {C : Causality M}
    (hC : ∀ (β : {β : ℝ // 0 < β}) (e : OpenPartialHomeomorph M (Model (.inr β))),
      IsAEChart (Flat.isom 2) (Minkowski 2) e → ChartIso C (modelCausality (.inr β)) e)
    {x : M} (hx : IsMisnerPoint x) : ¬ C.Tarentin := by
  obtain ⟨β, e, he, hxe, hxa⟩ := hx
  haveI : Fact (0 < β.1) := ⟨β.2⟩
  exact not_tarentin_of_chartIso (β := β.1) (hC β e he) hxe hxa

/-- In every open set containing it, a point of the Misner cone, on the line or not, has a
chronological future: the curves issued from the line are not all constant. -/
theorem exists_lt_mem {β : ℝ} [Fact (0 < β)] {p : MisnerCone β} {V : Opens (MisnerCone β)}
    (hp : p ∈ V) : ∃ q, (causality β).lt V p q := by
  obtain ⟨q, -, hq⟩ := (exists_lt_near (β := β) p univ_mem).1
  obtain ⟨c, hc, h0, -⟩ := exists_curveOn_clt (β := β) (lt_top_iff.2 hq)
  obtain ⟨l, u, hl, hu, h⟩ := hc.rel 0 ⟨le_rfl, zero_le_one⟩ V le_top (by rw [h0]; exact hp)
  have hm : 0 < min u 1 := lt_min hu one_pos
  refine ⟨c (min u 1 / 2), ?_⟩
  rw [← h0]
  exact h 0 ⟨le_rfl, zero_le_one⟩ _ ⟨by linarith, by linarith [min_le_right u 1]⟩ hl
    (by linarith) (by linarith [min_le_left u 1])

/-- **Curves do issue from a Misner singularity**: every neighbourhood of it contains a point of its
chronological future. So « every causal curve issued from a singular point is future directed »
(`ETT.tex:1370`) is not a statement about constant curves only. -/
theorem IsMisnerPoint.exists_lt {C : Causality M}
    (hC : ∀ (β : {β : ℝ // 0 < β}) (e : OpenPartialHomeomorph M (Model (.inr β))),
      IsAEChart (Flat.isom 2) (Minkowski 2) e → ChartIso C (modelCausality (.inr β)) e)
    {x : M} (hx : IsMisnerPoint x) {N : Set M} (hN : N ∈ 𝓝 x) : ∃ y ∈ N, C.lt ⊤ x y := by
  obtain ⟨β, e, he, hxe, -⟩ := hx
  haveI : Fact (0 < β.1) := ⟨β.2⟩
  let U : Opens M := ⟨e.source ∩ interior N, e.open_source.inter isOpen_interior⟩
  have hxU : x ∈ U := ⟨hxe, mem_interior_iff_mem_nhds.2 hN⟩
  obtain ⟨q, hq⟩ := exists_lt_mem (β := β.1) (mem_chartImage_of_mem hxe hxU)
  obtain ⟨y, ⟨-, hyU⟩, rfl⟩ := (causality β.1).lt_mem_right hq
  exact ⟨y, interior_subset hyU.2,
    C.lt_mono le_top (((hC β e he U (fun _ h => h.1) x hxU y hyU).2).2 hq)⟩

/-- **An instance of the data of the thesis**: `Π = {x₁ = 0, t ≥ 0}`, `Δ = {t = x₁ = 0}` and the boost
of rapidity `1`; the hypotheses of `thesis_misner` hold. -/
theorem thesis_misner_instance :
    0 < Flat.minkQ (vec 0 0 1) ∧ Flat.minkQ (vec 1 0 0) < 0 ∧ 0 < (vec 1 0 0).1 ∧
      (∀ m ∈ edge 0 (vec 0 0 1), boost 1 • m = m) ∧ boost 1 ≠ 1 := by
  refine ⟨by rw [minkQ_coord]; simp, by rw [minkQ_coord]; simp, by simp, ?_, fun h => ?_⟩
  · rintro _ ⟨s, rfl⟩
    have h1 : (0 : Minkowski 2) + s • vec 0 0 1 = E0.nullToMink (0, 0, s) := by
      rw [nullToMink_eq_vec]
      exact mink_ext (by simp) (by simp) (by simp)
    rw [h1, boost_smul_nullToMink]
    simp
  · exact boost_smul_ne one_ne_zero (by rw [h, one_smul])

end Misner

end Causal
