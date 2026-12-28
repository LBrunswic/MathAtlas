import Causal.Cone.Enlarge.Sequence

/-!
# One enlargement from a sequence of them: patching over an exhaustion

Target `T-cone-enlargements`, the lemma used by the stability of hyperbolicity (`T-cone-hyperbolic-stable`; Bernard–Suhr,
arXiv 1512.08410, Corollary 1.7). No label of ETT is certified.

`Ω j` are open cone fields around `C`, `K j` sets such that the complements of their interiors are locally finite, as for a compact exhaustion. The
patched field has at `x` the cone `Ω 0 ∩ ⋂ {Ω j : x not interior to K j}`.

* `OpenConeField.patch`: it is an open cone field. `subset_patch`, `patch_subset_zero`, `patch_subset`.
* **`ClosedConeField.exists_patched_enlargement`**: there is an open cone field `Ω'` with `C ⊆ Ω'`, `hull Ω' ⊆ Ω 0`, and, off the interior
  of `K j`, `hull Ω' ⊆ Ω j`, for every `j`. If no cone of `C` is full, no cone of `hull Ω'` is. The `Ω j` need not decrease.
* `IsLipCurve.of_patched`: a causal curve of `hull Ω'` over `[a, b]` which avoids the interior of `K j` is a causal curve of `hull (Ω j)`.
* `CompactExhaustion.locallyFinite_compl_interior`: a compact exhaustion will do for the `K j`.

## Why `Ω 0` is there everywhere

Without it the patched cone is the full tangent space at the interior points of `K 0`, all conditions being void: `hull Ω'` would
be singular there, and would have closed curves. The other way is to ask `K 0 = ∅`.

## SCOPE (disclosed)

* The stability of hyperbolicity is proved from this in `Causal.Cone.Stable`. In short: let `K` be a compact exhaustion, and let the curves of `hull (Ω j)` in `K (j+2)` include no closed one and, with both ends in `K j`, stay in
  the interior of `K (j+1)`. Then a curve of `hull Ω'` with both ends in `K i` stays in the interior of `K (i+1)`: else take the last `j > i` such that it leaves the interior of `K j`; a piece of it off the interior
  of `K (j-1)`, with both ends in `K (j-1)`, is in `K (j+1)`, and is a curve of `hull (Ω (j-1))` (`IsLipCurve.of_patched`), so it stays in the interior of `K j`.
* `Ω'` may have empty cones where `C` has; it has none if `C` has none.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set Topology Bundle Filter TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace Causal

universe u v

/-- Off the interiors of increasing sets whose interiors cover, the complements are locally finite. -/
theorem locallyFinite_compl_interior {X : Type*} [TopologicalSpace X] {K : ℕ → Set X} (hK : Monotone K)
    (hcov : ⋃ j, interior (K j) = univ) : LocallyFinite fun j ↦ (interior (K j))ᶜ := by
  intro x
  obtain ⟨m, hm⟩ := iUnion_eq_univ_iff.1 hcov x
  refine ⟨interior (K m), isOpen_interior.mem_nhds hm, (finite_lt_nat m).subset fun j hj ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hj
  by_contra hc
  exact hz1 (interior_mono (hK (not_lt.1 hc)) hz2)

theorem _root_.CompactExhaustion.locallyFinite_compl_interior {X : Type*} [TopologicalSpace X] (K : CompactExhaustion X) :
    LocallyFinite fun j ↦ (interior (K j))ᶜ :=
  Causal.locallyFinite_compl_interior (fun _ _ h ↦ K.subset h)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨K.find x + 1, K.subset_interior_succ _ (K.mem_find x)⟩)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

/-- `Ω` at the points of a closed set `F`, the full cone elsewhere. -/
def OpenConeField.fullOff (Ω : OpenConeField E M) {F : Set M} (hF : IsClosed F) : OpenConeField E M where
  carrier := {p | p.1 ∈ F → p ∈ Ω.carrier}
  isCone x := ⟨fun _ _ hk hv hx ↦ (Ω.isCone x).smul hk (hv hx), fun _ _ hv hw hx ↦ (Ω.isCone x).add (hv hx) (hw hx)⟩
  isOpen := by
    have : {p : TangentBundle 𝓘(ℝ, E) M | p.1 ∈ F → p ∈ Ω.carrier} = TotalSpace.proj ⁻¹' Fᶜ ∪ Ω.carrier := by
      ext p; exact imp_iff_not_or
    rw [this]
    exact (hF.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).union Ω.isOpen

/-- **The patched field**: at `x`, the intersection of `Ω 0` and of the `Ω j` with `x` not interior to `K j`. -/
def OpenConeField.patch (Ω : ℕ → OpenConeField E M) (K : ℕ → Set M) (hK : LocallyFinite fun j ↦ (interior (K j))ᶜ) :
    OpenConeField E M :=
  (Ω 0).inf (.iInterOn (fun j ↦ (Ω j).fullOff (isOpen_interior (s := K j)).isClosed_compl) _ hK fun _ _ hp h ↦ absurd h hp)

variable {Ω : ℕ → OpenConeField E M} {K : ℕ → Set M} {hK : LocallyFinite fun j ↦ (interior (K j))ᶜ}

theorem OpenConeField.mem_patch {p : TangentBundle 𝓘(ℝ, E) M} : p ∈ (OpenConeField.patch Ω K hK).carrier ↔
    p ∈ (Ω 0).carrier ∧ ∀ j, p.1 ∉ interior (K j) → p ∈ (Ω j).carrier := Iff.rfl

theorem OpenConeField.subset_patch {S : Set (TangentBundle 𝓘(ℝ, E) M)} (h : ∀ j, S ⊆ (Ω j).carrier) :
    S ⊆ (OpenConeField.patch Ω K hK).carrier := fun _ hp ↦ ⟨h 0 hp, fun j _ ↦ h j hp⟩

theorem OpenConeField.patch_subset_zero : (OpenConeField.patch Ω K hK).carrier ⊆ (Ω 0).carrier := fun _ hp ↦ hp.1

theorem OpenConeField.patch_subset {p : TangentBundle 𝓘(ℝ, E) M} (hp : p ∈ (OpenConeField.patch Ω K hK).carrier) {j : ℕ}
    (hj : p.1 ∉ interior (K j)) : p ∈ (Ω j).carrier := hp.2 j hj

/-- **One enlargement which is `Ω j` or narrower off the interior of `K j`**, for all `j`, with its hull. -/
theorem ClosedConeField.exists_patched_enlargement [FiniteDimensional ℝ E] [T2Space M] [ParacompactSpace M]
    (C : ClosedConeField E M) (Ω : ℕ → OpenConeField E M) (hC : ∀ j, C.carrier ⊆ (Ω j).carrier) (K : ℕ → Set M)
    (hK : LocallyFinite fun j ↦ (interior (K j))ᶜ) : ∃ Ω' : OpenConeField E M, C.carrier ⊆ Ω'.carrier ∧
      (ClosedConeField.hull Ω'.carrier).carrier ⊆ (Ω 0).carrier ∧
      (∀ j, ∀ p ∈ (ClosedConeField.hull Ω'.carrier).carrier, p.1 ∉ interior (K j) → p ∈ (Ω j).carrier) ∧
      ((∀ x, IsRegularCone (coneAt C.carrier x)) →
        ∀ x, IsRegularCone (coneAt (ClosedConeField.hull Ω'.carrier).carrier x)) := by
  obtain ⟨Ω', h1, h2, h3⟩ := C.exists_open_between (.patch Ω K hK) (OpenConeField.subset_patch hC)
  exact ⟨Ω', h1, h2.trans OpenConeField.patch_subset_zero, fun j p hp hj ↦ OpenConeField.patch_subset (h2 hp) hj, h3⟩

omit [IsManifold 𝓘(ℝ, E) 1 M] in
/-- A curve with velocities in `S` whose points avoid `F` is a curve of `T`, when the vectors of `S` off `F` are in `T`. -/
theorem IsLipCurve.mono_of_avoid {S T : Set (TangentBundle 𝓘(ℝ, E) M)} {U F : Set M} {γ : ℝ → M} {a b : ℝ}
    (h : IsLipCurve S U γ a b) (hF : ∀ t ∈ Icc a b, γ t ∉ F) (hST : ∀ p ∈ S, p.1 ∉ F → p ∈ T) : IsLipCurve T U γ a b :=
  ⟨h.le, h.mem, h.lip, h.vel_mem.mono fun t h' ht ↦ ⟨(h' ht).1, hST _ (h' ht).2 (hF t (Ioo_subset_Icc_self ht))⟩⟩

/-- **A causal curve of the patched hull which avoids the interior of `K j` is a causal curve of `hull (Ω j)`.** -/
theorem IsLipCurve.of_patched {Ω' : OpenConeField E M} {j : ℕ}
    (hΩ' : ∀ p ∈ (ClosedConeField.hull Ω'.carrier).carrier, p.1 ∉ interior (K j) → p ∈ (Ω j).carrier)
    {U : Set M} {γ : ℝ → M} {a b : ℝ} (h : IsLipCurve (ClosedConeField.hull Ω'.carrier).withZero U γ a b)
    (hγ : ∀ t ∈ Icc a b, γ t ∉ interior (K j)) : IsLipCurve (ClosedConeField.hull (Ω j).carrier).withZero U γ a b :=
  h.mono_of_avoid hγ fun p hp hj ↦ hp.imp (fun hp ↦ ClosedConeField.subset_hull _ (hΩ' p hp hj)) id

end Causal
