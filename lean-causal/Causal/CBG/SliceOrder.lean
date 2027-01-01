import Causal.CauchySliceOrder
import Causal.CBG.GermGeometry

/-!
# The slices A4 of the Choquet-Bruhat–Geroch theorem are free, BTZ points included

ETT programme, layer 1 (T-abs-cauchy-slice-order). **No label is marked.** `Causal.CauchySliceOrder` in the exact form of
the fields of `Causal.CBG`.

* `PreGeometry.slice_future_of_facts`, `PreGeometry.slice_past_of_facts`: the statements `hA4` of
  `PreGeometry.restart_future_of_germExt_of_slice` and `…_past_…`, word for word, from four facts A2 on globally
  hyperbolic spacetimes: causal arc-connectedness, tarentin, the two compact slabs. A model that is not yet a `Geometry`
  fills A4 with them.
* `PreGeometry.exists_restart_future_of_germ`, `PreGeometry.exists_restart_past_of_germ`: the conclusion of the fields
  `restart_future`, `restart_past` at one boundary point `p`, from **one** morphism `φ` near `p` which agrees with `ψ` on
  `O ∩ U` *above* `S` (below `S` in the past form). No germ is asked at the other boundary points, nor that `φ p = q`.
* `Geometry.slice_future`, `Geometry.slice_past`: A4, verbatim, in every `Geometry`. `KGeometry.germGeometry`: **every
  `KGeometry` is a `GermGeometry`**, with no hypothesis on `sing₀`; it settles the SCOPE of `Causal.CBG.GermGeometry`.
* For local models: `Causal.CBG.LocalModelSlice`, a module apart because `Causal.CBG.FromModel` imports
  `Causal.SingularFlat`, which is not of the ETT layer.

## SCOPE (disclosed)

* The A2 facts used are causal arc-connectedness, tarentin and the two compact slabs. Nothing is said of a `PreGeometry` without them.
* `exists_restart_*_of_germ` does not produce the germ `φ`: that is the model's part. The sheaf laws are those of the two structures.
* Nothing here uses the facts on `≪` and `K^±`, which are fields of `KGeometry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter Function TopologicalSpace

universe u

namespace CBG

namespace PreGeometry

variable (𝔊 : PreGeometry.{u})

/-- **A4 from the facts A2, future side**, for a `PreGeometry`. -/
theorem slice_future_of_facts
    (hC : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).CausallyArcConnected)
    (hT : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).Tarentin)
    (hK : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M, (𝔊.causality s).IsCauchySurface S →
      ∀ p : M, IsCompact ((𝔊.causality s).Jplus ⊤ S ∩ (𝔊.causality s).Jminus ⊤ {p}))
    (hK' : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M, (𝔊.causality s).IsCauchySurface S →
      ∀ p : M, IsCompact ((𝔊.causality s).Jminus ⊤ S ∩ (𝔊.causality s).Jplus ⊤ {p})) :
    ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
      (𝔊.causality s).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
      (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
      p ∈ (𝔊.causality s).Jplus ⊤ S →
      (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
      ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_future_of_tarentin hG (hT s hG) (hC s hG)
    hSU hS hSU' (hK s hG S hS) (hK' s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

/-- **A4 from the facts A2, past side**, for a `PreGeometry`. -/
theorem slice_past_of_facts
    (hC : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).CausallyArcConnected)
    (hT : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → (𝔊.causality s).Tarentin)
    (hK : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M, (𝔊.causality s).IsCauchySurface S →
      ∀ p : M, IsCompact ((𝔊.causality s).Jplus ⊤ S ∩ (𝔊.causality s).Jminus ⊤ {p}))
    (hK' : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
      (s : 𝔊.Str M), (𝔊.causality s).GloballyHyperbolic → ∀ S : Set M, (𝔊.causality s).IsCauchySurface S →
      ∀ p : M, IsCompact ((𝔊.causality s).Jminus ⊤ S ∩ (𝔊.causality s).Jplus ⊤ {p})) :
    ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
      [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
      (𝔊.causality s).GloballyHyperbolic →
      (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
      (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
      p ∈ (𝔊.causality s).Jminus ⊤ S →
      (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
      ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  intro M _ _ _ _ s U S hG _ hSU hS hSU' p hp hpS h310 O hO
  obtain ⟨U', -, h1, h2, -, h3, h4⟩ := Causality.exists_cauchy_slice_past_of_tarentin hG (hT s hG) (hC s hG)
    hSU hS hSU' (hK s hG S hS) (hK' s hG S hS) hp hpS h310.subset (O.isOpen.mem_nhds hO)
  exact ⟨U', h1, h2, h3, h4⟩

/-- **The restart at one future boundary point, from one germ** `φ` which agrees with `ψ` on the part of `O ∩ U` in
`J⁺(S) ∖ S`: the sheaf laws are asked for `s`, `t` only, the facts A2 for `s` only. -/
theorem exists_restart_future_of_germ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [SecondCountableTopology M] {s : 𝔊.Str M} {t : 𝔊.Str N}
    (hmono : ∀ {W W' : Opens M} {f : M → N}, 𝔊.IsMor s t W f → W' ≤ W → 𝔊.IsMor s t W' f)
    (hloc : ∀ {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ 𝔊.IsMor s t V f) → 𝔊.IsMor s t W f)
    (hcongr : ∀ {W : Opens M} {f g : M → N}, 𝔊.IsMor s t W f → EqOn f g W → 𝔊.IsMor s t W g)
    (hG : (𝔊.causality s).GloballyHyperbolic) (hT : (𝔊.causality s).Tarentin)
    (hC : (𝔊.causality s).CausallyArcConnected) {U : Opens M} {ψ : M → N} {S : Set M}
    (hψ : 𝔊.IsMor s t U ψ) (hSU : S ⊆ U) (hS : (𝔊.causality s).IsCauchySurface S)
    (hSU' : (𝔊.causality s).IsCauchySurfaceOn U S)
    (hK : ∀ x, IsCompact ((𝔊.causality s).Jplus ⊤ S ∩ (𝔊.causality s).Jminus ⊤ {x}))
    (hK' : ∀ x, IsCompact ((𝔊.causality s).Jminus ⊤ S ∩ (𝔊.causality s).Jplus ⊤ {x})) {p : M}
    (hp : p ∈ frontier (U : Set M))
    (h310 : (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p})
    {O : Opens M} {φ : M → N} (hpO : p ∈ O) (hφ : 𝔊.IsMor s t O φ)
    (heq : EqOn φ ψ (O ∩ U ∩ ((𝔊.causality s).Jplus ⊤ S \ S))) :
    ∃ (U' : Opens M) (ψ' : M → N), p ∈ U' ∧ U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  have hpS : p ∈ (𝔊.causality s).Jplus ⊤ S := (h310.symm.subset (mem_singleton p)).2
  have hpU : p ∉ U := by rw [U.isOpen.frontier_eq] at hp; exact hp.2
  have hac := hS.isAcausal_of_t1_secondCountable hC
  have hpS' : p ∉ (𝔊.causality s).Jminus ⊤ S := by
    rintro ⟨σ', hσ', hpσ'⟩
    obtain ⟨σ, hσ, hσp⟩ := hpS
    have e : σ = σ' := hac σ hσ σ' hσ' ((𝔊.causality s).le_trans hσp hpσ')
    subst e
    exact hpU (hSU (hG.1 hσp hpσ' ▸ hσ))
  have hcl : IsClosed ((𝔊.causality s).Jminus ⊤ S) :=
    Causality.isClosed_Jminus_of_isCompact_slabs hT hK'
  let O' : Opens M := O ⊓ ⟨((𝔊.causality s).Jminus ⊤ S)ᶜ, hcl.isOpen_compl⟩
  obtain ⟨U', hpU', hlt, hsub, -, hgh, hcy⟩ := Causality.exists_cauchy_slice_future_of_tarentin hG hT hC hSU hS hSU'
    hK hK' hp hpS h310.subset (O'.isOpen.mem_nhds ⟨hpO, hpS'⟩)
  have heq' : EqOn φ ψ (O' ⊓ U : Opens M) := fun y hy => by
    obtain ⟨σ, hσ, hyσ⟩ := (hS.cover_of_t1_secondCountable y).resolve_right hy.1.2
    exact heq ⟨⟨hy.1.1, hy.2⟩, ⟨σ, hσ, hyσ⟩, fun h => hy.1.2 ⟨y, h, (𝔊.causality s).le_refl trivial⟩⟩
  exact ⟨U', (U : Set M).piecewise ψ φ, hpU', hlt,
    𝔊.isMor_piecewise hmono hloc hcongr hψ (hmono hφ inf_le_left) heq' hsub,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, hgh, hcy⟩

/-- **The restart at one past boundary point, from one germ** `φ` which agrees with `ψ` on the part of `O ∩ U` in
`J⁻(S) ∖ S`: the sheaf laws are asked for `s`, `t` only, the facts A2 for `s` only. -/
theorem exists_restart_past_of_germ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] [T2Space M]
    [SecondCountableTopology M] {s : 𝔊.Str M} {t : 𝔊.Str N}
    (hmono : ∀ {W W' : Opens M} {f : M → N}, 𝔊.IsMor s t W f → W' ≤ W → 𝔊.IsMor s t W' f)
    (hloc : ∀ {W : Opens M} {f : M → N},
      (∀ x ∈ W, ∃ V : Opens M, V ≤ W ∧ x ∈ V ∧ 𝔊.IsMor s t V f) → 𝔊.IsMor s t W f)
    (hcongr : ∀ {W : Opens M} {f g : M → N}, 𝔊.IsMor s t W f → EqOn f g W → 𝔊.IsMor s t W g)
    (hG : (𝔊.causality s).GloballyHyperbolic) (hT : (𝔊.causality s).Tarentin)
    (hC : (𝔊.causality s).CausallyArcConnected) {U : Opens M} {ψ : M → N} {S : Set M}
    (hψ : 𝔊.IsMor s t U ψ) (hSU : S ⊆ U) (hS : (𝔊.causality s).IsCauchySurface S)
    (hSU' : (𝔊.causality s).IsCauchySurfaceOn U S)
    (hK : ∀ x, IsCompact ((𝔊.causality s).Jplus ⊤ S ∩ (𝔊.causality s).Jminus ⊤ {x}))
    (hK' : ∀ x, IsCompact ((𝔊.causality s).Jminus ⊤ S ∩ (𝔊.causality s).Jplus ⊤ {x})) {p : M}
    (hp : p ∈ frontier (U : Set M))
    (h310 : (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p})
    {O : Opens M} {φ : M → N} (hpO : p ∈ O) (hφ : 𝔊.IsMor s t O φ)
    (heq : EqOn φ ψ (O ∩ U ∩ ((𝔊.causality s).Jminus ⊤ S \ S))) :
    ∃ (U' : Opens M) (ψ' : M → N), p ∈ U' ∧ U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  have hpS : p ∈ (𝔊.causality s).Jminus ⊤ S := (h310.symm.subset (mem_singleton p)).2
  have hpU : p ∉ U := by rw [U.isOpen.frontier_eq] at hp; exact hp.2
  have hac := hS.isAcausal_of_t1_secondCountable hC
  have hpS' : p ∉ (𝔊.causality s).Jplus ⊤ S := by
    rintro ⟨σ', hσ', hpσ'⟩
    obtain ⟨σ, hσ, hσp⟩ := hpS
    have e : σ' = σ := hac σ' hσ' σ hσ ((𝔊.causality s).le_trans hpσ' hσp)
    subst e
    exact hpU (hSU (hG.1 hpσ' hσp ▸ hσ'))
  have hcl : IsClosed ((𝔊.causality s).Jplus ⊤ S) :=
    Causality.isClosed_Jminus_of_isCompact_slabs (C := (𝔊.causality s).dual) (Causality.dual_tarentin.2 hT) hK
  let O' : Opens M := O ⊓ ⟨((𝔊.causality s).Jplus ⊤ S)ᶜ, hcl.isOpen_compl⟩
  obtain ⟨U', hpU', hlt, hsub, -, hgh, hcy⟩ := Causality.exists_cauchy_slice_past_of_tarentin hG hT hC hSU hS hSU'
    hK hK' hp hpS h310.subset (O'.isOpen.mem_nhds ⟨hpO, hpS'⟩)
  have heq' : EqOn φ ψ (O' ⊓ U : Opens M) := fun y hy => by
    obtain ⟨σ, hσ, hyσ⟩ := (hS.cover_of_t1_secondCountable y).resolve_left hy.1.2
    exact heq ⟨⟨hy.1.1, hy.2⟩, ⟨σ, hσ, hyσ⟩, fun h => hy.1.2 ⟨y, h, (𝔊.causality s).le_refl trivial⟩⟩
  exact ⟨U', (U : Set M).piecewise ψ φ, hpU', hlt,
    𝔊.isMor_piecewise hmono hloc hcongr hψ (hmono hφ inf_le_left) heq' hsub,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, hgh, hcy⟩

end PreGeometry

namespace Geometry

variable (𝔊 : Geometry.{u})

/-- **The field A4, future side, is a theorem over every `Geometry`**, from A2; no restart, no hypothesis on `sing₀`. -/
theorem slice_future : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jplus ⊤ S →
    (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S :=
  𝔊.toPreGeometry.slice_future_of_facts 𝔊.causallyArcConnected 𝔊.tarentin 𝔊.isCompact_Jplus_inter_Jminus
    𝔊.isCompact_Jminus_inter_Jplus

/-- **The field A4, past side, is a theorem over every `Geometry`.** -/
theorem slice_past : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [SecondCountableTopology M] (s : 𝔊.Str M) (U : Opens M) (S : Set M),
    (𝔊.causality s).GloballyHyperbolic →
    (𝔊.causality s).GloballyHyperbolicOn U → S ⊆ U → (𝔊.causality s).IsCauchySurface S →
    (𝔊.causality s).IsCauchySurfaceOn U S → ∀ p : M, p ∈ frontier (U : Set M) →
    p ∈ (𝔊.causality s).Jminus ⊤ S →
    (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p} →
    ∀ O : Opens M, p ∈ O → ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S :=
  𝔊.toPreGeometry.slice_past_of_facts 𝔊.causallyArcConnected 𝔊.tarentin 𝔊.isCompact_Jplus_inter_Jminus
    𝔊.isCompact_Jminus_inter_Jplus

end Geometry

namespace KGeometry

variable (𝔊 : KGeometry.{u})

/-- **Every `KGeometry` is a `GermGeometry`**: `toGermGeometry` without its hypothesis `sing₀ = ∅`. The four facts hold over every
`Geometry` (`Geometry.germExt_future`, `Geometry.germExt_past`, `Geometry.slice_future`, `Geometry.slice_past`). -/
def germGeometry : GermGeometry.{u} where
  toKGeometry := 𝔊
  germExt_future := 𝔊.toGeometry.germExt_future
  germExt_past := 𝔊.toGeometry.germExt_past
  slice_future := 𝔊.toGeometry.slice_future
  slice_past := 𝔊.toGeometry.slice_past

@[simp] theorem germGeometry_toKGeometry : 𝔊.germGeometry.toKGeometry = 𝔊 := rfl

end KGeometry

/-- The former name of `KGeometry.germGeometry`. -/
alias Geometry.germGeometry := KGeometry.germGeometry

end CBG

end Causal
