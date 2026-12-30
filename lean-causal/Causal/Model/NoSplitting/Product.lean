import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# When a space is not a product with the line

Topology only: no causality. Target `T-abs-no-splitting`.

* **`subsingleton_of_cut`**: if `f : S × ℝ → ℝ` is continuous, `S` preconnected, and `f` takes the value `f p` at `p` only, then `S` is a
  subsingleton as soon as `f` takes a smaller and a larger value: a point does not cut `S × ℝ` if `S` has two points.
* **`not_injective_of_loop`**: a space in which two paths join the same two points, one through `m` and injective, the other avoiding
  `m`, has no continuous injection into `ℝ`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

namespace NoSplitting

open Set Topology

/-- **A point does not cut `S × ℝ`** if `S` is preconnected with at least two points. -/
theorem subsingleton_of_cut {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {f : S × ℝ → ℝ} (hf : Continuous f) {p : S × ℝ}
    (hp : ∀ x, f x = f p → x = p) (hlt : ∃ x, f x < f p) (hgt : ∃ x, f p < f x) : Subsingleton S := by
  by_contra hS
  rw [not_subsingleton_iff_nontrivial] at hS
  obtain ⟨s₁, hs₁⟩ := exists_ne p.1
  -- the vertical line over `s` and the horizontal slice at `r`
  have hV : ∀ s : S, IsPreconnected (range fun r : ℝ => (s, r)) := fun s => isPreconnected_range (by fun_prop)
  have hH : ∀ r : ℝ, IsPreconnected (range fun s : S => (s, r)) := fun r => isPreconnected_range (by fun_prop)
  have hconn : IsPreconnected ({p}ᶜ : Set (S × ℝ)) := by
    refine isPreconnected_of_forall (s₁, p.2 + 1) fun x hx => ?_
    by_cases h : x.2 = p.2
    · have hx1 : x.1 ≠ p.1 := fun h' => hx (Prod.ext h' h)
      refine ⟨(range fun r : ℝ => (x.1, r)) ∪ range fun s : S => (s, p.2 + 1), ?_, Or.inr ⟨s₁, rfl⟩, Or.inl ⟨x.2, rfl⟩, ?_⟩
      · rintro _ (⟨r, rfl⟩ | ⟨s, rfl⟩) h'
        · exact hx1 (by rw [← show (x.1, r) = p from h'])
        · have := congrArg Prod.snd (show (s, p.2 + 1) = p from h'); simp at this
      · exact (hV x.1).union (x.1, p.2 + 1) ⟨_, rfl⟩ ⟨_, rfl⟩ (hH _)
    · refine ⟨(range fun r : ℝ => (s₁, r)) ∪ range fun s : S => (s, x.2), ?_, Or.inl ⟨_, rfl⟩, Or.inr ⟨x.1, rfl⟩, ?_⟩
      · rintro _ (⟨r, rfl⟩ | ⟨s, rfl⟩) h'
        · exact hs₁ (congrArg Prod.fst (show (s₁, r) = p from h'))
        · exact h (by rw [← show (s, x.2) = p from h'])
      · exact (hV s₁).union (s₁, x.2) ⟨_, rfl⟩ ⟨_, rfl⟩ (hH _)
  obtain ⟨a, ha⟩ := hlt
  obtain ⟨b, hb⟩ := hgt
  obtain ⟨x, hx, hxp⟩ := hconn.intermediate_value (fun h => ha.ne (congrArg f h)) (fun h => hb.ne' (congrArg f h)) hf.continuousOn ⟨ha.le, hb.le⟩
  exact hx (hp x hxp)

/-- **A space with a loop has no continuous injection into the line.** -/
theorem not_injective_of_loop {M : Type*} [TopologicalSpace M] {g : M → ℝ} (hg : Continuous g) {α β : ℝ → M} (hα : ContinuousOn α (Icc 0 1))
    (hβ : ContinuousOn β (Icc 0 1)) (hinj : InjOn α (Icc 0 1)) (h0 : β 0 = α 0) (h1 : β 1 = α 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hav : ∀ u ∈ Icc (0 : ℝ) 1, β u ≠ α t) : ¬ Function.Injective g := by
  intro hgi
  have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hαg : ContinuousOn (g ∘ α) (Icc 0 1) := hg.comp_continuousOn hα
  have hβg : ContinuousOn (g ∘ β) (Icc 0 1) := hg.comp_continuousOn hβ
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key : g (α t) ∈ uIcc ((g ∘ β) 0) ((g ∘ β) 1) := by
    simp only [Function.comp, h0, h1]
    rcases hαg.strictMonoOn_of_injOn_Icc' zero_le_one (hgi.comp_injOn hinj) with h | h
    · exact Icc_subset_uIcc ⟨(h h01 ht' ht.1).le, (h ht' h11 ht.2).le⟩
    · exact Icc_subset_uIcc' ⟨(h ht' h11 ht.2).le, (h h01 ht' ht.1).le⟩
  have hIVT := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) (f := g ∘ β) (by rwa [uIcc_of_le zero_le_one])
  obtain ⟨u, hu, hu'⟩ := hIVT key
  rw [uIcc_of_le zero_le_one] at hu
  exact hav u hu (hgi hu')

end NoSplitting

end Causal
