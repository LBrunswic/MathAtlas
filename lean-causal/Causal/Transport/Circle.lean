import Causal.Transport

/-!
# The timelike line modulo the integers

Target `T-abs-transport-of-causality` (layer 1). No label is marked. An instance of the hypotheses of
`Causal.existsUnique_causality_quotient_of_strongMorphism` with a group that is not trivial: the integers
act on the timelike line by translations. The quotient is a circle.

* `existsUnique_causality_circle`, `circle_plain`: its causality; it is causally plain and has push-up.
* **`circle_lt_self`**: every point is in its own chronological future. So the absence of loops, which the
  line has, does not descend to a quotient, whereas plainness and push-up do.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Set TopologicalSpace Topology

namespace Causal.TransportCircle

/-- The group of the integers, written multiplicatively. -/
abbrev Z := Multiplicative ℤ

/-- The integers act on the line by translations. A local instance. -/
@[reducible] noncomputable def translations : MulAction Z ℝ where
  smul γ x := ((Multiplicative.toAdd γ : ℤ) : ℝ) + x
  one_smul x := by change ((0 : ℤ) : ℝ) + x = x; simp
  mul_smul γ γ' x := by
    change ((Multiplicative.toAdd γ + Multiplicative.toAdd γ' : ℤ) : ℝ) + x = _ + (_ + x)
    push_cast; ring

attribute [local instance] translations

theorem smul_def (γ : Z) (x : ℝ) : γ • x = ((Multiplicative.toAdd γ : ℤ) : ℝ) + x := rfl

theorem continuousConstSMul : ContinuousConstSMul Z ℝ := ⟨fun γ => by
  simp only [smul_def]; exact continuous_const.add continuous_id⟩

attribute [local instance] continuousConstSMul

/-- The translations are strong morphisms of the timelike line. -/
theorem translation_strongMorphism (γ : Z) : StrongMorphism timelikeLine timelikeLine fun p => γ • p := by
  have key : ∀ (U V : Opens ℝ), (V : Set ℝ) = (fun p : ℝ => γ • p) ⁻¹' U → ∀ x y,
      Icc x y ⊆ (V : Set ℝ) → Icc (γ • x) (γ • y) ⊆ (U : Set ℝ) := by
    intro U V hV x y h t ht
    have : t - ((Multiplicative.toAdd γ : ℤ) : ℝ) ∈ (V : Set ℝ) := h (by
      simp only [smul_def, mem_Icc] at ht ⊢; constructor <;> linarith [ht.1, ht.2])
    rw [hV] at this
    simpa [smul_def] using this
  refine ⟨continuous_const_smul γ, isOpenMap_smul γ, ?_, ?_⟩
  · rintro U V hV x y ⟨hxy, h⟩
    exact ⟨by simp only [smul_def]; linarith, key U V hV x y h⟩
  · rintro U V hV x y ⟨hxy, h⟩
    exact ⟨by simp only [smul_def]; linarith, key U V hV x y h⟩

/-- The action is free and discontinuous. -/
theorem translation_disjoint (x : ℝ) : ∃ O : Opens ℝ, x ∈ O ∧
    ∀ γ : Z, γ ≠ 1 → Disjoint ((γ • ·) '' (O : Set ℝ)) O := by
  refine ⟨⟨Ioo (x - 1/2) (x + 1/2), isOpen_Ioo⟩, by constructor <;> linarith, fun γ hγ => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, hy, rfl⟩ hy'
  set k : ℤ := Multiplicative.toAdd γ with hk
  have hk0 : k ≠ 0 := fun h => hγ (Multiplicative.toAdd.injective (by rw [← hk, h]; rfl))
  simp only [smul_def, ← hk, Opens.coe_mk, mem_Ioo] at hy hy'
  rcases lt_or_gt_of_ne hk0 with h | h
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    linarith [hy.1, hy.2, hy'.1, hy'.2]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    linarith [hy.1, hy.2, hy'.1, hy'.2]

/-- **The circle has one and only one causality** for which the projection of the line is a local isomorphism. -/
theorem existsUnique_causality_circle : ∃! D : Causality (MulAction.orbitRel.Quotient Z ℝ),
    LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ)) :=
  existsUnique_causality_quotient_of_strongMorphism timelikeLine translation_strongMorphism translation_disjoint

/-- It is causally plain, and has push-up. -/
theorem circle_plain {D : Causality (MulAction.orbitRel.Quotient Z ℝ)}
    (hD : LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ))) :
    D.CausallyPlain ∧ D.PushUp :=
  ⟨hD.causallyPlain Quotient.mk_surjective timelikeLine_causallyPlain,
    hD.pushUp Quotient.mk_surjective timelikeLine_causallyPlain⟩

/-- **A time loop**: every point of the circle is in its own chronological future. -/
theorem circle_lt_self {D : Causality (MulAction.orbitRel.Quotient Z ℝ)}
    (hD : LocalIsomorphism timelikeLine D (Quotient.mk (MulAction.orbitRel Z ℝ)))
    (m : MulAction.orbitRel.Quotient Z ℝ) : D.lt ⊤ m m := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective m
  have hx : timelikeLine.lt ⊤ x (x + 1) := ⟨by linarith, fun _ _ => trivial⟩
  choose V hxV _ hV using hD.2
  have hch := (timelikeLine.absolutelyMinimalOn ⊤ (range V) (fun y _ => ⟨V y, ⟨y, rfl⟩, hxV y⟩) ⊤
    le_rfl x (x + 1)).2 hx
  have key : ∀ y, Relation.TransGen (fun a b => ∃ O ∈ range V, timelikeLine.lt (⊤ ⊓ O) a b) x y →
      D.lt ⊤ (Quotient.mk (MulAction.orbitRel Z ℝ) x) (Quotient.mk (MulAction.orbitRel Z ℝ) y) := by
    have step : ∀ a b, (∃ O ∈ range V, timelikeLine.lt (⊤ ⊓ O) a b) →
        D.lt ⊤ (Quotient.mk (MulAction.orbitRel Z ℝ) a) (Quotient.mk (MulAction.orbitRel Z ℝ) b) := by
      rintro a b ⟨_, ⟨y, rfl⟩, h⟩
      refine D.lt_mono le_top ((hV y (⊤ ⊓ V y) inf_le_right
        ⟨_, hD.1.isOpenMap _ (⊤ ⊓ V y).isOpen⟩ rfl a ?_ b ?_).2.1 h)
      · exact timelikeLine.lt_mem_left h
      · exact timelikeLine.lt_mem_right h
    intro y h
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact D.lt_trans ih (step _ _ h)
  have e : Quotient.mk (MulAction.orbitRel Z ℝ) (x + 1) = Quotient.mk (MulAction.orbitRel Z ℝ) x :=
    Quotient.sound (MulAction.orbitRel_apply.2 ⟨Multiplicative.ofAdd 1, by
      show ((1 : ℤ) : ℝ) + x = x + 1
      push_cast; ring⟩)
  have := key _ hch
  rwa [e] at this

end Causal.TransportCircle
