import Causal.CurvesExtendSecondCountable

/-!
# A causal curve can be prolonged after its end as far as possible

Target `T-abs-extend-one-end` (layer 1: ETT-layer imports only; no model, no metric notion). There
is no paper label behind it, so **no label is marked**. It is assertion (2) of Theorem `thm:extend`
of the lecture notes `lectures/ett` (Chapter 2), used in Chapter 5:

> There is a causal curve which prolongs $c$ after its end, and which has no strict extension after
> its end: no causal curve prolongs it after its end and takes there a new value. The same holds
> before the beginning.

## What is proved

* `Causality.ProlongsFuture W I c J γ`: `γ` over `J` is a causal curve of `W` which prolongs `c`
  over `I` after its end: `γ ∘ φ = c` on `I`, `φ` strictly increasing, `φ(I)` an initial segment of
  `J`. This is `Causality.StrictlyExtendsFuture` without the clause « takes a new value »
  (`strictlyExtendsFuture_iff`). `Causality.ProlongsPast`: the same with a final segment.
* **`Causality.exists_futureInextensible_of_t1_secondCountable`**: on a T1, second countable space
  with a causality, every causal curve of an open `W` over an interval has such a prolongation which
  is `FutureInextensible` (DEC-13). `Causality.exists_pastInextensible_of_t1_secondCountable`: the
  past, by time reversal.
* `Causality.exists_inextensible_subArc_of_t1_secondCountable`: both ends one after the other. The
  curve is `Inextensible` and contains `c` as a sub-arc. The strict
  `exists_inextensible_of_t1_secondCountable` (images only) follows (`example`), and so does the sub-arc
  form of `Causal.CExtConnexeCauchy.SubArc`, but for its tail-freeness: `exists_subArc_of_tailFree` asks
  that `c` be constant on no end piece, `exists_subArc_of_t1_secondCountable` trims `c` first. Here `c`
  is kept whole.

This does not follow at once from `exists_inextensible_of_t1_secondCountable`, whose curve may
contain more than a prolongation of `c`. On the timelike circle `ℝ/ℤ`, the curve `t ↦ t` over
`]-∞, 0[` is inextensible, since it takes all the values; its part over `[-1/2, 0[` is not
future-inextensible. (Said here, not formalized.)

## The proof

1. *Zorn at one end.* The class of `Causal.CurvesExtendSecondCountable` (tail-free curves) with the
   morphisms whose image is an initial segment (`futureMor`). A chain is bounded by the bound of
   `tailFreeMor_chainsInherit` cut to the union of the images (`futureMor_chainsInherit`), so the
   argument on `ω₁` is not repeated. Maximal is future-inextensible
   (`futureInextensible_of_isMaximal`, the argument of `tailFreeMor_inextensible_of_isMaximal`).
2. *Gluing* (`exists_futureInextensible_of_after`): what precedes a parameter `p` is put back.
   An extension of the glued curve is one of its last part (`FutureExtensible.of_subArc`).
3. If `c` is constant after some `m`, one starts from the point `c m`, and the constant tail is
   squeezed into `[0, 1]`. Otherwise one takes `p` last such that `c` is constant from some `t₁` to
   `p`: after `p` the curve is tail-free.

## Hypothesis checklist

| the notes | here |
|---|---|
| topological spacetime: Hausdorff | ⚠ weakened: `[T1Space M]` |
| countable basis | ✓ `[SecondCountableTopology M]` |
| `c` a causal curve on an interval | ✓ `C.CausalCurveIn W I c`, any non-empty interval; ⚠ weakened: in any open `W` |
| prolongation: a larger interval, up to a change of parameter | ✓ `φ`, as in `StrictlyExtendsFuture` |

## SCOPE (disclosed)

* The change of parameter `φ` is not the identity in general, as in the definition of an extension
  (DEC-11, DEC-13): an interval without a last point has to be made shorter to be continued.
* « New value » is a value which the whole prolongation does not take, as in DEC-13.
* The second half of the proof of `FutureExtensible.of_subArc` is the time reversal of the strict
  `pastExtensible_of_subArc` (`Causal.CExtConnexeCauchy.SubArc`), written again: that module imports
  `Causal.NestedCausalities`, which nothing here needs.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Function

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

section Prolongation

variable (C : Causality M)

/-- `γ` over `J` is a causal curve of `W` which **prolongs `c` over `I` after its end**: `c` is `γ`
read on an initial segment of `J`, up to a strictly increasing change of parameter. -/
def ProlongsFuture (W : Opens M) (I : Set ℝ) (c : ℝ → M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  C.CausalCurveIn W J γ ∧
    ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I J ∧ (φ '' I).OrdConnected ∧
      (∀ t ∈ I, γ (φ t) = c t) ∧ ∀ t ∈ I, ∀ t' ∈ J, t' ≤ φ t → t' ∈ φ '' I

/-- `γ` over `J` is a causal curve of `W` which **prolongs `c` over `I` before its beginning**: `c`
is `γ` read on a final segment of `J`. -/
def ProlongsPast (W : Opens M) (I : Set ℝ) (c : ℝ → M) (J : Set ℝ) (γ : ℝ → M) : Prop :=
  C.CausalCurveIn W J γ ∧
    ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I J ∧ (φ '' I).OrdConnected ∧
      (∀ t ∈ I, γ (φ t) = c t) ∧ ∀ t ∈ I, ∀ t' ∈ J, φ t ≤ t' → t' ∈ φ '' I

end Prolongation

variable {C : Causality M} {W : Opens M} {I J K : Set ℝ} {c γ δ : ℝ → M}

theorem strictlyExtendsFuture_iff :
    C.StrictlyExtendsFuture W I c J γ ↔
      C.ProlongsFuture W I c J γ ∧ ∃ t' ∈ J, ∀ t ∈ I, γ t' ≠ c t :=
  and_assoc.symm

theorem strictlyExtendsPast_iff :
    C.StrictlyExtendsPast W I c J γ ↔
      C.ProlongsPast W I c J γ ∧ ∃ t' ∈ J, ∀ t ∈ I, γ t' ≠ c t :=
  and_assoc.symm

/-- Time reversal exchanges the two ends. -/
theorem ProlongsFuture.reverse (h : C.ProlongsFuture W I c J γ) :
    C.dual.ProlongsPast W (-I) (fun t => c (-t)) (-J) (fun t => γ (-t)) := by
  obtain ⟨hγ, φ, hφ, hm, ho, he, hend⟩ := h
  have him : (fun t => -φ (-t)) '' (-I) = -(φ '' I) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨-t, ht, (neg_neg _).symm⟩
    · rintro ⟨t, ht, hx⟩
      exact ⟨-t, by simpa using ht, by simp [hx]⟩
  refine ⟨hγ.reverse, fun t => -φ (-t), fun s hs t ht hst => neg_lt_neg (hφ ht hs (neg_lt_neg hst)),
    fun t ht => by simpa using hm ht, ?_, fun t ht => by simpa using he _ ht, ?_⟩
  · rw [him]
    exact ⟨fun x hx y hy z hz => ho.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩⟩
  · intro t ht t' ht' htt'
    rw [him]
    exact hend _ ht _ ht' (by simp only at htt'; linarith)

/-- **An extension after the end of a curve is one after the end of each of its sub-arcs**: if
`c` over `I` is, up to a strictly increasing change of parameter, a sub-arc of `γ` over `J`, a
strict extension of `γ` at the future end, cut before the start of `c`, is one of `c`. -/
theorem FutureExtensible.of_subArc (hI : I.Nonempty) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ I)
    (hm : MapsTo φ I J) (ho : (φ '' I).OrdConnected) (he : ∀ t ∈ I, γ (φ t) = c t)
    (hγ : C.FutureExtensible W J γ) : C.FutureExtensible W I c := by
  obtain ⟨K, δ, hδ, ⟨ψ, hψ, hψm, hψo, hψe, hψend⟩, u, hu, hnew⟩ := hγ
  obtain ⟨t₀, ht₀⟩ := hI
  have hafter : ∀ s ∈ J, ψ s < u := by
    intro s hs
    by_contra hle
    push Not at hle
    obtain ⟨w, hw, rfl⟩ := hψend s hs u hu hle
    exact hnew w hw (hψe w hw)
  have him : (ψ ∘ φ '' I).OrdConnected := by
    rw [image_comp]
    exact ordConnected_image_of_strictMonoOn hψ hψo hm.image_subset ho
  refine ⟨K ∩ {v | ∃ t ∈ I, ψ (φ t) ≤ v}, δ,
    ⟨⟨u, hu, t₀, ht₀, (hafter _ (hm ht₀)).le⟩, ⟨fun x hx y hy z hz => ?_⟩,
      fun a ha b hb => hδ.curve a ha.1 b hb.1⟩,
    ⟨ψ ∘ φ, fun s hs t ht hst => hψ (hm hs) (hm ht) (hφ hs ht hst),
      fun t ht => ⟨hψm (hm ht), t, ht, le_rfl⟩, him,
      fun t ht => (hψe _ (hm ht)).trans (he t ht), ?_⟩,
    ⟨u, ⟨hu, t₀, ht₀, (hafter _ (hm ht₀)).le⟩, fun t ht => ?_⟩⟩
  · obtain ⟨t, ht, hxt⟩ := hx.2
    exact ⟨hδ.ordConnected.out hx.1 hy.1 hz, t, ht, hxt.trans hz.1⟩
  · rintro t ht v ⟨-, t₂, ht₂, htv⟩ hvt
    exact him.out (mem_image_of_mem _ ht₂) (mem_image_of_mem _ ht) ⟨htv, hvt⟩
  · rw [← he t ht]
    exact hnew _ (hm ht)

/-! ## 2. The Zorn class, at the future end -/

variable (C W) in
/-- The morphisms of tail-free curves whose image is an **initial** segment. -/
def futureMor (X Y : C.TailFreeCurve W) (f : X.1.1 → Y.1.1) : Prop :=
  C.tailFreeMor W X Y f ∧ ∀ (t : X.1.1) (u : Y.1.1), u ≤ f t → ∃ s, f s = u

/-- These morphisms compose. -/
theorem futureMor_morphismsCompose :
    AbstractDev.MorphismsCompose (carrier := fun X : C.TailFreeCurve W => X.1.1)
      (C.futureMor W) := by
  refine ⟨fun X => ⟨tailFreeMor_morphismsCompose.isMor_id X, fun _ u _ => ⟨u, rfl⟩⟩, ?_⟩
  rintro X Y Z f g ⟨hf, hfe⟩ ⟨hg, hge⟩
  refine ⟨tailFreeMor_morphismsCompose.isMor_comp hf hg, fun t u hu => ?_⟩
  obtain ⟨v, rfl⟩ := hge _ u hu
  obtain ⟨s, rfl⟩ := hfe t v (hg.1.le_iff_le.1 hu)
  exact ⟨s, rfl⟩

/-- **Chain inheritance at the future end**: the upper bound of `tailFreeMor_chainsInherit`, cut
to the union of the images of the members of the chain. -/
theorem futureMor_chainsInherit [T1Space M] [SecondCountableTopology M] :
    AbstractDev.ChainsInherit.{u} (carrier := fun X : C.TailFreeCurve W => X.1.1)
      (C.futureMor W) := by
  intro ι _ _ r X φ hch
  obtain ⟨Z, g, hg, hgc⟩ := tailFreeMor_chainsInherit ι r X φ
    ⟨hch.refl, hch.trans, hch.total, fun _ _ h => (hch.isMor h).1, hch.map_refl, hch.map_comp⟩
  have hgc' : ∀ i j (h : r i j) t, g j (φ h t) = g i t := fun i j h t => congrFun (hgc h) t
  -- two points of the union are in the image of one member
  have hdir : ∀ i j (a : (X i).1.1) (b : (X j).1.1),
      ∃ k, ∃ a' b' : (X k).1.1, g k a' = g i a ∧ g k b' = g j b := by
    intro i j a b
    rcases hch.total i j with h | h
    · exact ⟨j, φ h a, b, hgc' i j h a, rfl⟩
    · exact ⟨i, a, φ h b, rfl, hgc' j i h b⟩
  set J : Set ℝ := {u | ∃ i, ∃ t : (X i).1.1, (g i t : ℝ) = u} with hJ
  have hJZ : J ⊆ Z.1.1 := by
    rintro _ ⟨i, t, rfl⟩
    exact (g i t).2
  have hJo : J.OrdConnected := by
    refine ⟨?_⟩
    rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩ z hz
    obtain ⟨k, a', b', ha', hb'⟩ := hdir i j a b
    obtain ⟨c, hc⟩ := (hg k).2.1.out ⟨a', rfl⟩ ⟨b', rfl⟩ (by simpa only [ha', hb'] using hz)
    exact ⟨k, c, hc⟩
  have hJn : J.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨t, ht⟩ := (X i).2.1.nonempty
    exact ⟨_, i, ⟨t, ht⟩, rfl⟩
  have hJt : TailFree J Z.1.2 := by
    constructor
    · rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩ hab
      obtain ⟨k, a', b', ha', hb'⟩ := hdir i j a b
      rw [← ha', ← hb'] at hab
      obtain ⟨s, hs, has, hne⟩ := (X k).2.2.1 a' a'.2 b' b'.2 ((hg k).1.lt_iff_lt.1 hab)
      refine ⟨_, ⟨k, ⟨s, hs⟩, rfl⟩, ?_, ?_⟩
      · rw [← ha']
        exact (hg k).1.monotone has
      · rw [← ha', (hg k).2.2, (hg k).2.2]
        exact hne
    · rintro _ ⟨i, a, rfl⟩ _ ⟨j, b, rfl⟩ hab
      obtain ⟨k, a', b', ha', hb'⟩ := hdir i j a b
      rw [← ha', ← hb'] at hab
      obtain ⟨s, hs, has, hne⟩ := (X k).2.2.2 a' a'.2 b' b'.2 ((hg k).1.lt_iff_lt.1 hab)
      refine ⟨_, ⟨k, ⟨s, hs⟩, rfl⟩, ?_, ?_⟩
      · rw [← ha']
        exact (hg k).1.monotone has
      · rw [← ha', (hg k).2.2, (hg k).2.2]
        exact hne
  let Y : C.TailFreeCurve W := ⟨(J, Z.1.2),
    ⟨hJn, hJo, fun a ha b hb => Z.2.1.curve a (hJZ ha) b (hJZ hb)⟩, hJt⟩
  refine ⟨Y, fun i t => ⟨g i t, i, t, rfl⟩, fun i => ⟨⟨fun s t hst => (hg i).1 hst, (hg i).2.1,
    fun t => (hg i).2.2 t⟩, ?_⟩, fun i j h => ?_⟩
  · rintro t ⟨_, j, b, rfl⟩ hu
    have hu' : g j b ≤ g i t := hu
    rcases hch.total i j with h | h
    · rw [← hgc' i j h t] at hu'
      obtain ⟨s, rfl⟩ := (hch.isMor h).2 t b ((hg j).1.le_iff_le.1 hu')
      exact ⟨s, Subtype.ext (show (g i s : ℝ) = g j (φ h s) from
        congrArg Subtype.val (hgc' i j h s).symm)⟩
    · exact ⟨φ h b, Subtype.ext (show (g i (φ h b) : ℝ) = g j b from
        congrArg Subtype.val (hgc' j i h b))⟩
  · funext t
    exact Subtype.ext (show (g j (φ h t) : ℝ) = g i t from congrArg Subtype.val (hgc' i j h t))

/-- **Maximal at the future end is future-inextensible** (T1): a strict extension after the end,
trimmed of its constant end pieces, would map back into the curve. -/
theorem futureInextensible_of_isMaximal [T1Space M] {Z : C.TailFreeCurve W}
    (hZ : AbstractDev.IsMaximal (carrier := fun X : C.TailFreeCurve W => X.1.1)
      (C.futureMor W) Z) :
    C.FutureInextensible W Z.1.1 Z.1.2 := by
  refine ⟨Z.2.1, ?_⟩
  rintro ⟨I'', c'', hcurve, ⟨φ, hφ, hφm, hφo, hφc, hφend⟩, ⟨t', ht', hnew⟩⟩
  obtain ⟨I₀, hI₀I, ρ, hne, ho, htf, hρm, hρmono, hρid, hρc, hρkp⟩ :=
    exists_tailFree_retraction hcurve.nonempty hcurve.ordConnected
      (fun a ha b hb => CurveOn.continuousOn C.isRelFamily_le (hcurve.curve a ha b hb))
  let Y : C.TailFreeCurve W :=
    ⟨(I₀, c''), ⟨hne, ho, fun a ha b hb => hcurve.curve a (hI₀I ha) b (hI₀I hb)⟩, htf⟩
  let f : Z.1.1 → Y.1.1 := fun t => ⟨ρ (φ t), hρm (hφm t.2)⟩
  have hf : C.futureMor W Z Y f := by
    refine ⟨⟨fun s t hst => ?_, ?_, fun t => ?_⟩, ?_⟩
    · have hst' : (s : ℝ) < t := hst
      have h1 : φ s < φ t := hφ s.2 t.2 hst'
      rcases (hρmono (hφm s.2) (hφm t.2) h1.le).lt_or_eq with h | h
      · exact h
      · exfalso
        rcases hρkp _ (hφm s.2) _ (hφm t.2) h1 h with hk | hk
        · obtain ⟨u, hu, hsu, hne'⟩ := Z.2.2.1 s s.2 t t.2 hst'
          apply hne'
          rw [← hφc u hu, ← hφc s s.2]
          exact hk _ (hφm hu) (hφ.monotoneOn s.2 hu hsu)
        · obtain ⟨u, hu, hut, hne'⟩ := Z.2.2.2 t t.2 s s.2 hst'
          apply hne'
          rw [← hφc u hu, ← hφc t t.2]
          exact hk _ (hφm hu) (hφ.monotoneOn hu t.2 hut)
    · have e : (range fun t : Z.1.1 => ((f t : Y.1.1) : ℝ)) = ρ '' (φ '' Z.1.1) := by
        ext x
        constructor
        · rintro ⟨t, rfl⟩
          exact ⟨φ t, ⟨t, t.2, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
          exact ⟨⟨t, ht⟩, rfl⟩
      rw [e]
      exact ordConnected_image_of_retraction hI₀I ho hρm hρmono hρid hφm.image_subset hφo
    · show c'' (ρ (φ t)) = Z.1.2 t
      rw [hρc _ (hφm t.2), hφc t t.2]
    · rintro t ⟨v, hv⟩ hvt
      have hvt' : v ≤ ρ (φ t) := hvt
      rcases le_or_gt v (φ t) with h | h
      · obtain ⟨s, hs, hsv⟩ := hφend t t.2 v (hI₀I hv) h
        exact ⟨⟨s, hs⟩, Subtype.ext (by show ρ (φ s) = v; rw [hsv, hρid v hv])⟩
      · refine ⟨t, Subtype.ext (le_antisymm ?_ hvt')⟩
        have := hρmono (hφm t.2) (hI₀I hv) h.le
        rwa [hρid v hv] at this
  obtain ⟨g, hg⟩ := hZ Y f hf
  have h1 : c'' t' = Y.1.2 (⟨ρ t', hρm ht'⟩ : Y.1.1) := (hρc t' ht').symm
  exact hnew _ (g ⟨ρ t', hρm ht'⟩).2 (h1.trans (hg.1.2.2 _).symm)

/-- The theorem for a tail-free curve. -/
theorem exists_futureInextensible_of_tailFree [T1Space M] [SecondCountableTopology M]
    (hc : C.CausalCurveIn W I c) (ht : TailFree I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.FutureInextensible W J γ ∧ C.ProlongsFuture W I c J γ := by
  let X : C.TailFreeCurve W := ⟨(I, c), hc, ht⟩
  obtain ⟨Z, f, hf, hZ⟩ := AbstractDev.exists_isMaximal_of_chainsInherit
    futureMor_morphismsCompose futureMor_chainsInherit X
  refine ⟨Z.1.1, Z.1.2, futureInextensible_of_isMaximal hZ, Z.2.1, intervalMap f,
    strictMonoOn_intervalMap hf.1.1, mapsTo_intervalMap f, ?_, fun t ht => ?_,
    fun t ht u hu hut => ?_⟩
  · rw [image_intervalMap]
    exact hf.1.2.1
  · rw [intervalMap_apply f ht]
    exact hf.1.2.2 _
  · rw [intervalMap_apply f ht] at hut
    obtain ⟨s, hs⟩ := hf.2 ⟨t, ht⟩ ⟨u, hu⟩ hut
    exact ⟨s, s.2, by rw [intervalMap_coe, hs]⟩

/-! ## 3. Putting back what precedes -/

/-- Future-inextensibility is not changed by a translation of the parameter. -/
theorem FutureInextensible.translate (h : C.FutureInextensible W J γ) (a : ℝ) :
    C.FutureInextensible W ((fun u => u + a) ⁻¹' J) (fun u => γ (u + a)) := by
  have hne : ((fun u : ℝ => u + a) ⁻¹' J).Nonempty := by
    obtain ⟨u, hu⟩ := h.1.nonempty
    exact ⟨u - a, by simpa using hu⟩
  refine ⟨h.1.comp hne ⟨fun x hx y hy z hz => h.1.ordConnected.out hx hy
      ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩ (fun s _ t _ hst => by simpa using hst)
      (by fun_prop) (fun u hu => hu), fun he => h.2 ?_⟩
  refine he.of_subArc (φ := fun u => u - a) h.1.nonempty (fun s _ t _ hst => by simpa using hst)
    (fun u hu => by simpa using hu) ?_ (fun t _ => by simp)
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  exact ⟨z + a, h.1.ordConnected.out hx hy ⟨by linarith [hz.1], by linarith [hz.2]⟩, by simp⟩

/-- **Gluing at a parameter `p`**: if the part of `c` after `p` is an initial piece of a
future-inextensible curve `γ` which starts at `f p`, then `c` before `p`, followed by `γ`, is a
future-inextensible prolongation of `c`. -/
theorem exists_futureInextensible_of_after (hc : C.CausalCurveIn W I c) {p : ℝ} (hp : p ∈ I)
    (hγ : C.FutureInextensible W J γ) {f : ℝ → ℝ} (hf : StrictMonoOn f (I ∩ Ici p))
    (hfm : MapsTo f (I ∩ Ici p) J) (hfe : ∀ t ∈ I ∩ Ici p, γ (f t) = c t)
    (hfend : ∀ t ∈ I ∩ Ici p, ∀ u ∈ J, u ≤ f t → u ∈ f '' (I ∩ Ici p)) :
    ∃ (K : Set ℝ) (δ : ℝ → M), C.FutureInextensible W K δ ∧ C.ProlongsFuture W I c K δ := by
  -- translate: `f p = p`
  wlog hfp : f p = p generalizing J γ f
  · refine this (hγ.translate (f p - p)) (f := fun t => f t - (f p - p))
      (fun s hs t ht hst => by have := hf hs ht hst; simp only; linarith)
      (fun t ht => by simpa using hfm ht) (fun t ht => by simpa using hfe t ht)
      (fun t ht u hu hut => ?_) (by simp)
    obtain ⟨s, hs, hsu⟩ := hfend t ht (u + (f p - p)) hu (by linarith)
    exact ⟨s, hs, by simp only; linarith⟩
  have hpI : p ∈ I ∩ Ici p := ⟨hp, le_refl p⟩
  have hpJ : p ∈ J := by simpa [hfp] using hfm hpI
  have hleast : ∀ u ∈ J, p ≤ u := by
    intro u hu
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hsu⟩ := hfend p hpI u hu (by rw [hfp]; exact hlt.le)
    have := hf.monotoneOn hpI hs hs.2
    rw [hfp, hsu] at this
    linarith
  have hcp : c p = γ p := by simpa [hfp] using (hfe p hpI).symm
  set δ : ℝ → M := fun t => if t ≤ p then c t else γ t with hδ
  have hδ1 : ∀ t, t ≤ p → δ t = c t := fun t ht => if_pos ht
  have hδ2 : ∀ t, p ≤ t → δ t = γ t := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hδ1 _ le_rfl, hcp]
    · exact if_neg (not_le.2 h)
  set K : Set ℝ := I ∩ Iic p ∪ J with hK
  have hKI : ∀ t ∈ K, t ≤ p → t ∈ I := by
    rintro t (ht | ht) htp
    exacts [ht.1, by rwa [le_antisymm htp (hleast t ht)]]
  have hKJ : ∀ t ∈ K, p ≤ t → t ∈ J := by
    rintro t (ht | ht) htp
    exacts [by rwa [le_antisymm ht.2 htp], ht]
  have hKo : K.OrdConnected := by
    refine ⟨fun x hx y hy z hz => ?_⟩
    rcases le_total z p with h | h
    · exact Or.inl ⟨hc.ordConnected.out (hKI x hx (hz.1.trans h)) hp ⟨hz.1, h⟩, h⟩
    · exact Or.inr (hγ.1.ordConnected.out hpJ (hKJ y hy (h.trans hz.2)) ⟨h, hz.2⟩)
  have hcurve : C.CausalCurveIn W K δ := by
    refine ⟨⟨p, Or.inr hpJ⟩, hKo, fun a ha b hb => ?_⟩
    rcases lt_or_ge b a with hab | hab
    · exact CurveOn.of_lt hab
    rcases le_total b p with hbp | hpb
    · exact (hc.curve a (hKI a ha (hab.trans hbp)) b (hKI b hb hbp)).congr
        fun t ht => (hδ1 t (ht.2.trans hbp)).symm
    rcases le_total p a with hpa | hap
    · exact (hγ.1.curve a (hKJ a ha hpa) b (hKJ b hb hpb)).congr
        fun t ht => (hδ2 t (hpa.trans ht.1)).symm
    · exact CurveOn.concat C.isRelFamily_le (hc.curve a (hKI a ha hap) p hp)
        (hγ.1.curve p hpJ b (hKJ b hb hpb)) hap hpb hcp
  -- the change of parameter
  set φ : ℝ → ℝ := fun t => if t ≤ p then t else f t with hφdef
  have hφ1 : ∀ t, t ≤ p → φ t = t := fun t ht => if_pos ht
  have hφ2 : ∀ t, p ≤ t → φ t = f t := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [hφ1 _ le_rfl, hfp]
    · exact if_neg (not_le.2 h)
  have hφp : ∀ t ∈ I, p < t → p < φ t := fun t ht h => by
    rw [hφ2 t h.le]
    have := hf hpI ⟨ht, h.le⟩ h
    rwa [hfp] at this
  have hφm : MapsTo φ I K := by
    intro t ht
    rcases le_total t p with h | h
    · rw [hφ1 t h]
      exact Or.inl ⟨ht, h⟩
    · rw [hφ2 t h]
      exact Or.inr (hfm ⟨ht, h⟩)
  have hφend : ∀ t ∈ I, ∀ u ∈ K, u ≤ φ t → u ∈ φ '' I := by
    intro t ht u hu hut
    rcases le_or_gt u p with hup | hpu
    · exact ⟨u, hKI u hu hup, hφ1 u hup⟩
    · have hpt : p ≤ t := by
        by_contra h
        push Not at h
        rw [hφ1 t h.le] at hut
        linarith
      rw [hφ2 t hpt] at hut
      obtain ⟨s, hs, hsu⟩ := hfend t ⟨ht, hpt⟩ u (hKJ u hu hpu.le) hut
      exact ⟨s, hs.1, (hφ2 s hs.2).trans hsu⟩
  refine ⟨K, δ, ⟨hcurve, fun he => hγ.2 ?_⟩, hcurve, φ, ?_, hφm, ?_, ?_, hφend⟩
  · refine he.of_subArc (φ := id) hγ.1.nonempty (fun _ _ _ _ h => h) (fun t ht => Or.inr ht) ?_
      (fun t ht => hδ2 t (hleast t ht))
    rw [image_id]
    exact hγ.1.ordConnected
  · intro s hs t ht hst
    rcases le_or_gt t p with h1 | h1
    · rw [hφ1 t h1, hφ1 s (hst.le.trans h1)]
      exact hst
    · rcases le_or_gt s p with h2 | h2
      · rw [hφ1 s h2]
        exact h2.trans_lt (hφp t ht h1)
      · rw [hφ2 t h1.le, hφ2 s h2.le]
        exact hf ⟨hs, h2.le⟩ ⟨ht, h1.le⟩ hst
  · refine ⟨?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ z hz
    exact hφend b hb z (hKo.out (hφm ha) (hφm hb) hz) hz.2
  · intro t ht
    rcases le_or_gt t p with h | h
    · rw [hφ1 t h, hδ1 t h]
    · rw [hδ2 _ (hφp t ht h).le, hφ2 t h.le]
      exact hfe t ⟨ht, h.le⟩

/-- A curve which is constant after a parameter has a future-inextensible prolongation. -/
theorem exists_futureInextensible_of_eventually_const [T1Space M] [SecondCountableTopology M]
    (hc : C.CausalCurveIn W I c) {m : ℝ} (hm : m ∈ I) (hcm : ∀ t ∈ I, m ≤ t → c t = c m) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.FutureInextensible W J γ ∧ C.ProlongsFuture W I c J γ := by
  have hW : c m ∈ W := hc.mem hm
  have hconst : ∀ {A : Set ℝ}, A.Nonempty → A.OrdConnected →
      C.CausalCurveIn W A (fun _ => c m) := fun hA hAo =>
    ⟨hA, hAo, fun _ _ _ _ => causalCurveOn_const hW⟩
  -- a future-inextensible curve from `c m`
  obtain ⟨J₀, γ₀, hγ₀, -, φ₀, -, hφ₀m, -, hφ₀e, hφ₀end⟩ :=
    exists_futureInextensible_of_tailFree (I := {0})
      (hconst (singleton_nonempty 0) ordConnected_singleton)
      ⟨fun t ht t' ht' h => absurd (ht.trans ht'.symm) h.ne,
        fun t ht t' ht' h => absurd (ht'.trans ht.symm) h.ne⟩
  -- the constant curve over `[0, 1]`, then this curve
  obtain ⟨J₁, γ₁, hγ₁, -, φ₁, hφ₁, hφ₁m, -, hφ₁e, hφ₁end⟩ :=
    exists_futureInextensible_of_after (I := Icc 0 1)
      (hconst (nonempty_Icc.2 zero_le_one) ordConnected_Icc) (p := 1)
      (right_mem_Icc.2 zero_le_one) hγ₀ (f := fun _ => φ₀ 0)
      (fun s hs t ht hst => absurd hst (by
        have h1 : (1 : ℝ) ≤ s := hs.2
        exact not_lt.2 (ht.1.2.trans h1)))
      (fun t _ => hφ₀m rfl) (fun t _ => hφ₀e 0 rfl) (fun t ht u hu hut => by
        obtain ⟨s, hs, rfl⟩ := hφ₀end 0 rfl u hu hut
        rw [mem_singleton_iff.1 hs]
        exact ⟨t, ht, rfl⟩)
  -- the tail `[m, ∞[` of `I` is squeezed into `[0, 1]`
  have hsq : ∀ t : ℝ, m ≤ t → (t - m) / (1 + (t - m)) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h0 : 0 ≤ t - m := by linarith
    exact ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
  refine exists_futureInextensible_of_after hc hm hγ₁
    (f := fun t => φ₁ ((t - m) / (1 + (t - m)))) ?_ (fun t ht => hφ₁m (hsq t ht.2))
    (fun t ht => (hφ₁e _ (hsq t ht.2)).trans (hcm t ht.1 ht.2).symm) ?_
  · intro s hs t ht hst
    refine hφ₁ (hsq s hs.2) (hsq t ht.2) ?_
    have h1 : 0 ≤ s - m := by linarith [show m ≤ s from hs.2]
    have h2 : 0 ≤ t - m := by linarith [show m ≤ t from ht.2]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · intro t ht u hu hut
    obtain ⟨v, hv, rfl⟩ := hφ₁end _ (hsq t ht.2) u hu hut
    have h2 : 0 ≤ t - m := by linarith [show m ≤ t from ht.2]
    have hvt : v ≤ (t - m) / (1 + (t - m)) := (hφ₁.le_iff_le hv (hsq t ht.2)).1 hut
    have hv1 : v < 1 := hvt.trans_lt ((div_lt_one (by linarith)).2 (by linarith))
    have h0 : 0 ≤ v / (1 - v) := div_nonneg hv.1 (by linarith)
    have hle : v / (1 - v) ≤ t - m := by
      rw [le_div_iff₀ (by linarith)] at hvt
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨m + v / (1 - v), ⟨hc.ordConnected.out hm ht.1 ⟨by linarith, by linarith⟩,
      by simpa using h0⟩, ?_⟩
    have : (m + v / (1 - v) - m) / (1 + (m + v / (1 - v) - m)) = v := by
      have : (1 - v) ≠ 0 := by linarith
      field_simp
      ring
    simp only [this]

/-! ## 4. The theorem -/

/-- **Prolongation at the future end.** In a T1, second countable space with a causality, every
causal curve of an open `W` over an interval has a prolongation after its end which is
future-inextensible: no causal curve prolongs it after its end and takes a new value. -/
theorem exists_futureInextensible_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.FutureInextensible W J γ ∧ C.ProlongsFuture W I c J γ := by
  by_cases hN : ∃ m ∈ I, ∀ t ∈ I, m ≤ t → c t = c m
  · obtain ⟨m, hm, hcm⟩ := hN
    exact exists_futureInextensible_of_eventually_const hc hm hcm
  push Not at hN
  obtain ⟨t₁, ht₁⟩ := hc.nonempty
  -- `p`: the last parameter until which `c` keeps the value `c t₁`
  obtain ⟨b, hb, h1b, hcb⟩ := hN t₁ ht₁
  set A : Set ℝ := {t | t ∈ Icc t₁ b ∧ ∀ s ∈ Icc t₁ t, c s = c t₁} with hA
  have h1A : t₁ ∈ A := ⟨⟨le_rfl, h1b⟩, fun s hs => by rw [le_antisymm hs.2 hs.1]⟩
  have hAb : BddAbove A := ⟨b, fun t ht => ht.1.2⟩
  set p := sSup A with hp
  have h1p : t₁ ≤ p := le_csSup hAb h1A
  have hpb : p ≤ b := csSup_le ⟨t₁, h1A⟩ fun t ht => ht.1.2
  have hpI : p ∈ I := hc.ordConnected.out ht₁ hb ⟨h1p, hpb⟩
  have hbefore : ∀ s, t₁ ≤ s → s < p → c s = c t₁ := fun s h1 h2 => by
    obtain ⟨t, ht, hst⟩ := exists_lt_of_lt_csSup ⟨t₁, h1A⟩ h2
    exact ht.2 s ⟨h1, hst.le⟩
  have hcp : c p = c t₁ := by
    rcases h1p.eq_or_lt with h | h
    · rw [← h]
    have hcont : ContinuousOn c (Icc t₁ p) :=
      CurveOn.continuousOn C.isRelFamily_le (hc.curve t₁ ht₁ p hpI)
    exact eq_of_continuousOn_of_rat h hcont
      (fun q hq => hbefore q hq.1.le hq.2) p ⟨h1p, le_rfl⟩
  have hafter : ∀ t ∈ I, p < t → ∃ s ∈ I, p ≤ s ∧ s ≤ t ∧ c s ≠ c p := by
    intro t ht hpt
    by_contra hall
    push Not at hall
    have hbt : b ≤ t → False := fun h => hcb ((hall b hb hpb h).trans hcp)
    have htb : t ≤ b := le_of_not_ge fun h => hbt h
    refine absurd (le_csSup hAb (⟨⟨h1p.trans hpt.le, htb⟩, fun s hs => ?_⟩ : t ∈ A)) (not_le.2 hpt)
    rcases lt_or_ge s p with h | h
    · exact hbefore s hs.1 h
    · exact (hall s (hc.ordConnected.out ht₁ ht hs) h hs.2).trans hcp
  -- the part of `c` after `p` is tail-free
  have hc' : C.CausalCurveIn W (I ∩ Ici p) c :=
    ⟨⟨p, hpI, le_refl p⟩, hc.ordConnected.inter ordConnected_Ici,
      fun a ha b hb => hc.curve a ha.1 b hb.1⟩
  have htf : TailFree (I ∩ Ici p) c := by
    refine ⟨fun t ht t' _ _ => ?_, fun t ht t' ht' h => ?_⟩
    · obtain ⟨s, hs, hts, hne⟩ := hN t ht.1
      exact ⟨s, ⟨hs, (show p ≤ t from ht.2).trans hts⟩, hts, hne⟩
    · have hpt : p < t := lt_of_le_of_lt ht'.2 h
      by_cases hct : c p = c t
      · obtain ⟨s, hs, hps, hst, hne⟩ := hafter t ht.1 hpt
        exact ⟨s, ⟨hs, hps⟩, hst, by rwa [← hct]⟩
      · exact ⟨p, ⟨hpI, le_refl p⟩, hpt.le, hct⟩
  obtain ⟨J, γ, hγ, -, f, hf, hfm, -, hfe, hfend⟩ := exists_futureInextensible_of_tailFree hc' htf
  exact exists_futureInextensible_of_after hc hpI hγ hf hfm hfe hfend

/-- **Prolongation at the past end**, by time reversal. -/
theorem exists_pastInextensible_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.PastInextensible W J γ ∧ C.ProlongsPast W I c J γ := by
  obtain ⟨J, γ, hγ, hpr⟩ := exists_futureInextensible_of_t1_secondCountable hc.reverse
  refine ⟨-J, fun t => γ (-t), ?_, ?_⟩
  · have := dual_pastInextensible_iff.2 hγ
    exact this
  · have := hpr.reverse
    simpa using this

/-- **Prolongation at both ends**: the inextensible curve of
`exists_inextensible_of_t1_secondCountable` can be taken to contain the given one as a sub-arc
(its statement gives the images only). -/
theorem exists_inextensible_subArc_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.Inextensible W J γ ∧
      ∃ φ : ℝ → ℝ, StrictMonoOn φ I ∧ MapsTo φ I J ∧ (φ '' I).OrdConnected ∧
        ∀ t ∈ I, γ (φ t) = c t := by
  obtain ⟨J, γ, hγ, -, φ, hφ, hφm, hφo, hφe, -⟩ :=
    exists_futureInextensible_of_t1_secondCountable hc
  obtain ⟨K, δ, hδ, -, ψ, hψ, hψm, hψo, hψe, -⟩ :=
    exists_pastInextensible_of_t1_secondCountable hγ.1
  refine ⟨K, δ, inextensible_iff.2 ⟨hδ, hδ.1, fun he => hγ.2 (he.of_subArc hγ.1.nonempty hψ hψm
    hψo hψe)⟩, ψ ∘ φ, fun s hs t ht hst => hψ (hφm hs) (hφm ht) (hφ hs ht hst),
    fun t ht => hψm (hφm ht), ?_, fun t ht => (hψe _ (hφm ht)).trans (hφe t ht)⟩
  rw [image_comp]
  exact ordConnected_image_of_strictMonoOn hψ hψo hφm.image_subset hφo

/-- The statement of `exists_inextensible_of_t1_secondCountable`, from the preceding theorem. -/
example [T1Space M] [SecondCountableTopology M] (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.Inextensible W J γ ∧ c '' I ⊆ γ '' J := by
  obtain ⟨J, γ, hγ, φ, -, hφm, -, hφe⟩ := exists_inextensible_subArc_of_t1_secondCountable hc
  exact ⟨J, γ, hγ, by rintro _ ⟨t, ht, rfl⟩; exact ⟨φ t, hφm ht, hφe t ht⟩⟩

end Causality

end Causal
