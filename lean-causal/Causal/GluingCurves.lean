import Causal.ArcConnected

/-!
# A precausality whose relations are realised by curves glues

No paper label is certified by this file. It is the tool by which a construction proves the sheaf
clause of `defi:causalite` (`ETT.tex:237`), read with gluing on every open set (DEC-167, DEC-308),
**before** any `Causality` exists: `docs/GLUING-DESIGN.md`, § 4, step 1. Cited:
`cor:causalement_connexe_minimal` — `ETT.tex:458`.

> If $M$ is causally arc-connected, then the causality of $M$ is absolutely minimal.

`Precausality.glues_of_curves` is that corollary for a precausality, on every open set. The step
along the Lebesgue number of the cover is `CurveOn.transGen_link`.

The four lemmas before it build its curves: `CurveOn.exists_const` for the reflexive case,
`CurveOn.imp` from a chronal curve to a causal one, `CurveOn.exists_unit` from a curve over `[a, b]`
to one over `[0, 1]`, and `CurveOn.exists_of_transGen` for a relation defined by chains of steps,
once each step is realised.

## Hypothesis checklist

| `cor:causalement_connexe_minimal` | here |
|---|---|
| `M` a topological spacetime with its causality | ⚠ weakened: a precausality; neither axiom (c) nor openness of `≪` |
| causally arc-connected, (i) ⇒ (ii): each relation is realised by a curve over `[0, 1]` | ✓ carried: `hle`, `hlt` |
| — (ii) ⇒ (i) | ⚠ weakened: not asked; it holds for every precausality (`CurveOn.rel_of_lt`) |
| `M` second countable, Hausdorff | ⚠ weakened: not used |

## SCOPE (disclosed)

* The form for a `Causality`, on one open set, is in `Causal.ArcConnected`
  (`Causality.CausallyArcConnectedOn.absolutelyMinimalOn`); it is not derived from this one.
* The conclusion is `P.Glues`, written out at one open set `W`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Relation

universe u

variable {M : Type u} [TopologicalSpace M]

namespace CurveOn

variable {r r' : Opens M → M → M → Prop} {W : Opens M} {c : ℝ → M} {a b : ℝ} {p q : M}

/-- For relations reflexive at `p`, the constant map at `p` is a curve from `p` to `p`. -/
theorem exists_const (hr : ∀ N : Opens M, p ∈ N → r N p p) (hp : p ∈ W) :
    ∃ c : ℝ → M, CurveOn r W c 0 1 ∧ c 0 = p ∧ c 1 = p :=
  ⟨fun _ => p, ⟨fun _ _ => hp, fun t _ N _ htN =>
    ⟨t - 1, t + 1, by linarith, by linarith, fun _ _ _ _ _ _ _ => hr N htN⟩⟩, rfl, rfl⟩

/-- A curve for `r` is a curve for every weaker family of relations. -/
theorem imp (h : ∀ (N : Opens M) (x y : M), r N x y → r' N x y) (hc : CurveOn r W c a b) :
    CurveOn r' W c a b where
  mem := hc.mem
  rel t ht N hN htN := by
    obtain ⟨l, u, hl, hu, hrel⟩ := hc.rel t ht N hN htN
    exact ⟨l, u, hl, hu, fun s hs s' hs' h1 h2 h3 => h N _ _ (hrel s hs s' hs' h1 h2 h3)⟩

/-- A curve over `[a, b]`, `a < b`, run over `[0, 1]`, with the same end points. -/
theorem exists_unit (hab : a < b) (hc : CurveOn r W c a b) :
    ∃ c' : ℝ → M, CurveOn r W c' 0 1 ∧ c' 0 = c a ∧ c' 1 = c b := by
  refine ⟨fun t => c ((b - a) * t + a), comp_affine (sub_pos.2 hab) ?_, ?_, ?_⟩
  · rw [show (b - a) * 0 + a = a by ring, show (b - a) * 1 + a = b by ring]
    exact hc
  · simp only [mul_zero, zero_add]
  · simp only [mul_one, sub_add_cancel]

/-- If every step is realised by a curve over `[0, 1]`, so is every chain of steps: the curves are
concatenated (`CurveOn.exists_concat`). -/
theorem exists_of_transGen (hr : IsRelFamily r) {step : M → M → Prop}
    (hstep : ∀ x y, step x y → ∃ c : ℝ → M, CurveOn r W c 0 1 ∧ c 0 = x ∧ c 1 = y)
    (h : TransGen step p q) : ∃ c : ℝ → M, CurveOn r W c 0 1 ∧ c 0 = p ∧ c 1 = q := by
  induction h with
  | single h => exact hstep _ _ h
  | tail _ h ih =>
    obtain ⟨c₁, hc₁, h0, h1⟩ := ih
    obtain ⟨c₂, hc₂, h2, h3⟩ := hstep _ _ h
    obtain ⟨c, hc, hc0, hc1⟩ := exists_concat hr hc₁ hc₂ (h1.trans h2.symm)
    exact ⟨c, hc, hc0.trans h0, hc1.trans h3⟩

end CurveOn

/-- If in every open set each causal and each chronological relation of a precausality is realised
by a curve over `[0, 1]`, locally increasing for the same relations, then the precausality glues:
it is absolutely minimal on every open set. -/
theorem Precausality.glues_of_curves (P : Precausality M)
    (hle : ∀ U p q, P.le U p q → ∃ c : ℝ → M, CurveOn P.le U c 0 1 ∧ c 0 = p ∧ c 1 = q)
    (hlt : ∀ U p q, P.lt U p q → ∃ c : ℝ → M, CurveOn P.lt U c 0 1 ∧ c 0 = p ∧ c 1 = q)
    (W : Opens M) : P.AbsolutelyMinimalOn W := by
  intro S hS V hV x y
  refine ⟨fun hxy => ?_, fun hxy => ?_⟩
  · obtain ⟨c, hc, rfl, rfl⟩ := hle V x y hxy
    exact hc.transGen_link S (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl
  · obtain ⟨c, hc, rfl, rfl⟩ := hlt V x y hxy
    exact hc.transGen_link S (fun t ht => hS _ (hV (hc.mem t ht))) le_rfl zero_lt_one le_rfl

end Causal
