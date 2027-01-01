import Causal.CBG.Corresponding
import Causal.CauchySliceCausal

/-!
# `GermGeometry`: a geometry with the germ extensions A3 and the slices A4, and the restart they give

Programme target `T-abs-cbg-restart-field` (`programme/roadmap.toml`; layer 1: no model is imported). **No label
is marked.** Until this target `Causal.CBG.Geometry` asked four facts at a boundary point of a common Cauchy
sub-development: a germ extending the morphism (A3, `germExt_future`, `germExt_past`; Sbierski, arXiv 1309.7591,
Lemma 3.8, `papers/sbierski-mghd/legacy/orig/Maximal_GHD2.tex:586–611`) and an enlargement of the open set near the
point (A4, `slice_future`, `slice_past`; the end of the proof of Thm 3.6, `:662–702`). It now asks the restart only
(`restart_future`, `restart_past`: Thm 3.6 at one point with (3.10)).

> If there are corresponding boundary points of `U` in `M` and `M'`, then there exists a strictly larger extension
> of `U` that is also a CGHD of `M` and `M'`. (Thm 3.6)

## What is proved (no `sorry`)

* `PreGeometry.restart_future_of_germExt_of_slice`, `…_past_…`: **A3 and A4 give the restart** (the former proof of
  `CGHDData.exists_extension`), from the laws of morphisms alone.
* `GermGeometry`: `KGeometry` with the four old fields; the restarts have default values, so an instance written for the
  old `Geometry` compiles with this name, without its field `timeFunction`, which is now a theorem. `CBG/FromModel` builds one from a local model, `Flat/CBG` the flat one.
* `Geometry.germExt_future`, `Geometry.germExt_past`: **conversely A3, verbatim, holds in every `Geometry`**
  (`CGHDData.exists_germ`).
* `KGeometry.slice_future_of_sing_zero_eq_empty`, `…_past_…` (also in the namespace `Geometry`): A4, verbatim, on every structure with `sing₀ = ∅`, from the fields of a `KGeometry`
  (`Causal.CauchySliceCausal`).
* `KGeometry.toGermGeometry`: a `KGeometry` with `sing₀ = ∅` everywhere is a `GermGeometry`.

## SCOPE (disclosed)

* **The restart is not weaker than A3, and not weaker than A3 and A4 without BTZ points.** What the change of fields
  gives is an order of proof: a model proves the restart by local uniqueness on a slice
  (`campaign/T-abs-cbg-restart-field/Probe.lean`), without a germ at every corresponding point, which for the vacuum
  equations Sbierski's paper gives only through Thm 2.7.
* A4 holds on every spacetime of a `Geometry`, BTZ points included, from A2 and with no restart:
  `Geometry.slice_future`, `Geometry.slice_past`, and `KGeometry.germGeometry`, `toGermGeometry` without its hypothesis
  (`Causal.CBG.SliceOrder`, by `Causal.CauchySliceOrder`). The forms with `sing₀ = ∅` below are special cases, kept.
* The converses may not be used to prove the restart of a model.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

namespace CBG

/-! ### The restart from the germ extension A3 and the slice A4 -/

/-- **A3 and A4 give the restart, future side** (Sbierski, end of the proof of Thm 3.6): `ψ` on `U`, the germ
`φ` of A3 off `U`, on the enlargement `U' ⊆ U ∪ O` that A4 gives inside the domain `O` of `φ`. Stated on a
`PreGeometry` with the laws it uses, so that a model can fill the field `Geometry.restart_future`. -/
theorem PreGeometry.restart_future_of_germExt_of_slice (𝔊 : PreGeometry.{u})
    (hmono : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W W' : Opens M} {f : M → N}, 𝔊.IsMor s t W f → W' ≤ W → 𝔊.IsMor s t W' f)
    (hloc : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ 𝔊.IsMor s t V f) → 𝔊.IsMor s t W f)
    (hcongr : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f g : M → N}, 𝔊.IsMor s t W f → EqOn f g W → 𝔊.IsMor s t W g)
    (hE : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f : M → N}, 𝔊.IsMor s t W f →
      IsEMorphismOn (𝔊.causality s) (𝔊.causality t) W f)
    (hA3 : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
      [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
      [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
      (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
      (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U →
      (𝔊.causality t).GloballyHyperbolicOn ((hE h).imageOpens U le_rfl) →
      S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
      (𝔊.causality t).IsCauchySurface (ψ '' S) →
      (𝔊.causality t).IsCauchySurfaceOn ((hE h).imageOpens U le_rfl) (ψ '' S) →
      ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (𝔊.causality s).Jplus ⊤ S →
        MapClusterPt q (𝓝[(U : Set M)] p) ψ →
        ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ 𝔊.IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M))
    (hA4 : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
      (𝔊.causality s).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
      (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
      p ∈ (𝔊.causality s).Jplus ⊤ S →
      (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
      ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S) :
    ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
    (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U →
    (𝔊.causality t).GloballyHyperbolicOn ((hE h).imageOpens U le_rfl) →
    S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
    (𝔊.causality t).IsCauchySurface (ψ '' S) →
    (𝔊.causality t).IsCauchySurfaceOn ((hE h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  intro M N _ _ _ _ _ _ _ _ s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp e hq
  have hpS : p ∈ (𝔊.causality s).Jplus ⊤ S := (e.symm.subset (mem_singleton p)).2
  obtain ⟨O, φ, hpO, hφ, -, heq⟩ :=
    hA3 s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp hpS hq
  obtain ⟨U', hUU', hsub, hgh, hcy⟩ := hA4 s U S hG hGU hSU hS hSU' p hp hpS e O hpO
  exact ⟨U', (U : Set M).piecewise ψ φ, hUU',
    𝔊.isMor_piecewise hmono hloc hcongr h hφ heq hsub,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, hgh, hcy⟩

/-- **A3 and A4 give the restart, past side** (no time reversal: the past facts are given). -/
theorem PreGeometry.restart_past_of_germExt_of_slice (𝔊 : PreGeometry.{u})
    (hmono : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W W' : Opens M} {f : M → N}, 𝔊.IsMor s t W f → W' ≤ W → 𝔊.IsMor s t W' f)
    (hloc : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ 𝔊.IsMor s t V f) → 𝔊.IsMor s t W f)
    (hcongr : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f g : M → N}, 𝔊.IsMor s t W f → EqOn f g W → 𝔊.IsMor s t W g)
    (hE : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {s : 𝔊.Str M} {t : 𝔊.Str N}
      {W : Opens M} {f : M → N}, 𝔊.IsMor s t W f →
      IsEMorphismOn (𝔊.causality s) (𝔊.causality t) W f)
    (hA3 : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
      [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
      [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
      (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
      (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U →
      (𝔊.causality t).GloballyHyperbolicOn ((hE h).imageOpens U le_rfl) →
      S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
      (𝔊.causality t).IsCauchySurface (ψ '' S) →
      (𝔊.causality t).IsCauchySurfaceOn ((hE h).imageOpens U le_rfl) (ψ '' S) →
      ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (𝔊.causality s).Jminus ⊤ S →
        MapClusterPt q (𝓝[(U : Set M)] p) ψ →
        ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ 𝔊.IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M))
    (hA4 : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
      (𝔊.causality s).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
      (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
      p ∈ (𝔊.causality s).Jminus ⊤ S →
      (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
      ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S) :
    ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
    (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U →
    (𝔊.causality t).GloballyHyperbolicOn ((hE h).imageOpens U le_rfl) →
    S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
    (𝔊.causality t).IsCauchySurface (ψ '' S) →
    (𝔊.causality t).IsCauchySurfaceOn ((hE h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) →
      (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  intro M N _ _ _ _ _ _ _ _ s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp e hq
  have hpS : p ∈ (𝔊.causality s).Jminus ⊤ S := (e.symm.subset (mem_singleton p)).2
  obtain ⟨O, φ, hpO, hφ, -, heq⟩ :=
    hA3 s t U ψ S h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV p q hp hpS hq
  obtain ⟨U', hUU', hsub, hgh, hcy⟩ := hA4 s U S hG hGU hSU hS hSU' p hp hpS e O hpO
  exact ⟨U', (U : Set M).piecewise ψ φ, hUU',
    𝔊.isMor_piecewise hmono hloc hcongr h hφ heq hsub,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, hgh, hcy⟩

/-- **A geometry with germ extensions and local slices**: a `KGeometry` with the four facts A3 (`germExt_*`)
and A4 (`slice_*`) that `Geometry` asked before T-abs-cbg-restart-field. The two restarts have default values,
derived from the four (`PreGeometry.restart_future_of_germExt_of_slice`, `…_past_…`): an instance that proved
the old fields is written as before, with this name in place of `Geometry`. No theorem of the CBG
development is stated over it; this structure records what an analytic model proves.
A3 follows from the restart (`Geometry.germExt_future`, `Geometry.germExt_past`), and so does A4 where
`sing₀ = ∅` (`KGeometry.toGermGeometry`), and in general from A2 (`Geometry.slice_future`, `Geometry.slice_past`, `Causal.CBG.SliceOrder`):
every `KGeometry` is a `GermGeometry` (`KGeometry.germGeometry`). -/
structure GermGeometry extends KGeometry.{u} where
  /-- **A3, germ extension at a corresponding boundary point in the future of `Σ`** (Sbierski
  Lemma 3.8; `cor:ext_continue`; the `K⁻` side at BTZ points). `U ⊆ M` is a common Cauchy
  sub-development with injective morphism `ψ`, `q` corresponds to `p ∈ ∂U`. `M`, `N` second
  countable (interface round 3: every B3 fact the derivation uses assumes it). §3.4. -/
  germExt_future : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : Str M) (t : Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : IsMor s t U ψ), InjOn ψ U →
    (causality s).GloballyHyperbolic → (causality t).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U →
    (causality t).GloballyHyperbolicOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (causality s).IsCauchySurface S → (causality s).IsCauchySurfaceOn U S →
    (causality t).IsCauchySurface (ψ '' S) →
    (causality t).IsCauchySurfaceOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (causality s).Jplus ⊤ S →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M)
  /-- **A3** in the past of `Σ` (the `K⁺` side; no time reversal). §3.4. -/
  germExt_past : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : Str M) (t : Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : IsMor s t U ψ), InjOn ψ U →
    (causality s).GloballyHyperbolic → (causality t).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U →
    (causality t).GloballyHyperbolicOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (causality s).IsCauchySurface S → (causality s).IsCauchySurfaceOn U S →
    (causality t).IsCauchySurface (ψ '' S) →
    (causality t).IsCauchySurfaceOn ((isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (causality s).Jminus ⊤ S →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M)
  /-- **A4, a slice through a future boundary point** (Sbierski Thm 3.6: `τ_q`, Lemma 3.11):
  if `J⁻(p) ∩ ∂U ∩ J⁺(Σ) = {p}` (Lemma 3.9), `U` enlarges inside any neighbourhood of `p` with
  `Σ` still Cauchy. `M` second countable (interface round 3). §3.4 (Thm 3.6). -/
  slice_future : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M) (U : Opens M) (S : Set M),
    (causality s).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U → S ⊆ U → (causality s).IsCauchySurface S →
    (causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (causality s).Jplus ⊤ S →
    (causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (causality s).Jplus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (causality s).GloballyHyperbolicOn U' ∧ (causality s).IsCauchySurfaceOn U' S
  /-- **A4** through a past boundary point (no time reversal). §3.4. -/
  slice_past : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : Str M) (U : Opens M) (S : Set M),
    (causality s).GloballyHyperbolic →
    (causality s).GloballyHyperbolicOn U → S ⊆ U → (causality s).IsCauchySurface S →
    (causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (causality s).Jminus ⊤ S →
    (causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (causality s).Jminus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (causality s).GloballyHyperbolicOn U' ∧ (causality s).IsCauchySurfaceOn U' S
  restart_future := PreGeometry.restart_future_of_germExt_of_slice ⟨Str, causality, IsMor⟩
    isMor_mono isMor_of_locally
    isMor_congr isEMorphismOn_of_isMor germExt_future slice_future
  restart_past := PreGeometry.restart_past_of_germExt_of_slice ⟨Str, causality, IsMor⟩
    isMor_mono isMor_of_locally
    isMor_congr isEMorphismOn_of_isMor germExt_past slice_past

/-! ### Conversely: A3 from the restart, and A4 where `sing₀ = ∅` -/

namespace Geometry

variable (𝔊 : Geometry.{u})

/-- **The former field A3, future side, is a theorem over every `Geometry`** (its statement verbatim),
from the restart: `CGHDData.exists_germ`, which needs no hypothesis on the time side of `p`. Not usable to
prove the restart in a model. -/
theorem germExt_future : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
    (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U →
    (𝔊.causality t).GloballyHyperbolicOn ((𝔊.isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
    (𝔊.causality t).IsCauchySurface (ψ '' S) →
    (𝔊.causality t).IsCauchySurfaceOn ((𝔊.isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (𝔊.causality s).Jplus ⊤ S →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ 𝔊.IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M) :=
  fun _ _ _ _ _ h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV _ _ hp _ hq =>
    CGHDData.exists_germ ⟨h, hinj, hG, hG', hGU, hGV, hSU, hS, hSU', hS', hSV⟩ hp
      (corresponds_iff_mapClusterPt.2 hq)

/-- **The former field A3, past side, is a theorem over every `Geometry`** (its statement verbatim),
from the restart: `CGHDData.exists_germ`, which needs no hypothesis on the time side of `p`. Not usable to
prove the restart in a model. -/
theorem germExt_past : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [ConnectedSpace M] [SecondCountableTopology M] [T2Space N] [ConnectedSpace N]
    [SecondCountableTopology N] (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M)
    (ψ : M → N) (S : Set M) (h : 𝔊.IsMor s t U ψ), InjOn ψ U →
    (𝔊.causality s).GloballyHyperbolic → (𝔊.causality t).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U →
    (𝔊.causality t).GloballyHyperbolicOn ((𝔊.isEMorphismOn_of_isMor h).imageOpens U le_rfl) →
    S ⊆ U → (𝔊.causality s).IsCauchySurface S → (𝔊.causality s).IsCauchySurfaceOn U S →
    (𝔊.causality t).IsCauchySurface (ψ '' S) →
    (𝔊.causality t).IsCauchySurfaceOn ((𝔊.isEMorphismOn_of_isMor h).imageOpens U le_rfl) (ψ '' S) →
    ∀ p : M, ∀ q : N, p ∈ frontier (U : Set M) → p ∈ (𝔊.causality s).Jminus ⊤ S →
      MapClusterPt q (𝓝[(U : Set M)] p) ψ →
      ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ 𝔊.IsMor s t O φ ∧ φ p = q ∧ EqOn φ ψ (O ⊓ U : Opens M) :=
  fun _ _ _ _ _ h hinj hG hG' hGU hGV hSU hS hSU' hS' hSV _ _ hp _ hq =>
    CGHDData.exists_germ ⟨h, hinj, hG, hG', hGU, hGV, hSU, hS, hSU', hS', hSV⟩ hp
      (corresponds_iff_mapClusterPt.2 hq)

end Geometry

namespace KGeometry

variable (𝔊 : KGeometry.{u})

/-- **The former field A4, future side, where `sing₀ = ∅`** (its statement verbatim, with that hypothesis on
`s`): `Causality.exists_cauchy_slice_future_of_stronglyTarentin` with the fields of a `KGeometry`. No restart is used. -/
theorem slice_future_of_sing_zero_eq_empty : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅ → ∀ (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jplus ⊤ S →
    (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s h0 U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_future_of_stronglyTarentin hG
    (𝔊.causallyArcConnected s hG) (𝔊.pushUp s hG) (𝔊.stronglyTarentinFuture s hG)
    (fun x => 𝔊.stronglyTarentinPast s hG x (h0 ▸ notMem_empty x)) hSU hS hSU'
    (𝔊.isCompact_Jplus_inter_Jminus s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

/-- **The former field A4, past side, where `sing₀ = ∅`** (its statement verbatim, with that hypothesis on
`s`): `Causality.exists_cauchy_slice_past_of_stronglyTarentin` with the fields of a `KGeometry`. No restart is used. -/
theorem slice_past_of_sing_zero_eq_empty : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅ → ∀ (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jminus ⊤ S →
    (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s h0 U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_past_of_stronglyTarentin hG
    (𝔊.causallyArcConnected s hG) (𝔊.pushUp s hG) (𝔊.stronglyTarentinFuture s hG)
    (fun x => 𝔊.stronglyTarentinPast s hG x (h0 ▸ notMem_empty x)) hSU hS hSU'
    (𝔊.isCompact_Jminus_inter_Jplus s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

/-- **Without BTZ points the restart is equivalent to the four old facts**: a `KGeometry` whose structures have
`sing₀ = ∅` is a `GermGeometry`. So the two fields are not weaker there; what they change is what a model must
prove, and in which order. -/
def toGermGeometry (h0 : ∀ {M : Type u} [TopologicalSpace M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅) :
    GermGeometry.{u} where
  toKGeometry := 𝔊
  germExt_future := 𝔊.toGeometry.germExt_future
  germExt_past := 𝔊.toGeometry.germExt_past
  slice_future s := 𝔊.slice_future_of_sing_zero_eq_empty s (h0 s)
  slice_past s := 𝔊.slice_past_of_sing_zero_eq_empty s (h0 s)

@[simp] theorem toGermGeometry_toKGeometry
    (h0 : ∀ {M : Type u} [TopologicalSpace M] (s : 𝔊.Str M), 𝔊.sing s 0 = ∅) :
    (𝔊.toGermGeometry h0).toKGeometry = 𝔊 := rfl

end KGeometry

/-- The former name of `KGeometry.slice_future_of_sing_zero_eq_empty`. -/
alias Geometry.slice_future_of_sing_zero_eq_empty := KGeometry.slice_future_of_sing_zero_eq_empty

/-- The former name of `KGeometry.slice_past_of_sing_zero_eq_empty`. -/
alias Geometry.slice_past_of_sing_zero_eq_empty := KGeometry.slice_past_of_sing_zero_eq_empty

end CBG

end Causal
