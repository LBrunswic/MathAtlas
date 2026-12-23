import Causal.CBG.InitialData
import Causal.Flat.CBG
import Mathlib.Topology.PartitionOfUnity

/-!
# Probe of T-abs-cbg-glue-hausdorff: the old field `glue` fails where the new one holds

`GluesOn Str IsMor Z`: pieces glue to a structure on `Z`. The new field is `GluesOn` for every
Hausdorff, preconnected `Z` (`geometry_gluesOn`); the old one asked it of every `Z`.

The toy (`LogField`, `logMor`) keeps of a time orientation only the logarithm of the boost between
two fields: a structure on `M` is a function `h : M → ℝ`, read modulo continuous functions, that is,
`f` is a morphism on `W` when `t ∘ f - s` is continuous on `W`. Gluing along transitions is the
vanishing of a Čech class with values in the continuous functions.

* `not_gluesOn_branchingLine`: it does not glue on the branching line (transition `x ↦ x⁻¹`, `x < 0`,
  the boost of unbounded rapidity).
* `gluesOn_of_paracompact`: it glues on every paracompact Hausdorff space (partition of unity).
* `boost_unbounded`: the last step of the audit's counterexample, on null coordinates.

This is a predicate-level example: no causality is given, and the toy is not claimed to satisfy the
new field on a Hausdorff space that is not paracompact.
-/

open Set Topology Filter Function TopologicalSpace

universe u

namespace GlueProbe

/-- The conclusion of the field `glue`, for one space `Z`. -/
def GluesOn (Str : ∀ (M : Type u) [TopologicalSpace M], Type u)
    (IsMor : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
      Str M → Str N → Opens M → (M → N) → Prop) (Z : Type u) [TopologicalSpace Z] : Prop :=
  ∀ {ι : Type u} (M : ι → Type u) [∀ i, TopologicalSpace (M i)] (s : ∀ i, Str (M i))
    (e : ∀ i, M i → Z) (he : ∀ i, IsOpenEmbedding (e i)), (∀ z, ∃ i, z ∈ range (e i)) →
    (∀ i j, ∃ φ : M i → M j,
      IsMor (s i) (s j) ⟨e i ⁻¹' range (e j), (he j).isOpen_range.preimage (he i).continuous⟩ φ ∧
        ∀ x, e i x ∈ range (e j) → e j (φ x) = e i x) →
    ∃ t : Str Z, ∀ i, IsMor (s i) t ⊤ (e i)

/-- The field, as it is now. -/
theorem geometry_gluesOn (𝔊 : Causal.CBG.Geometry.{u}) (Z : Type u) [TopologicalSpace Z]
    [T2Space Z] [PreconnectedSpace Z] : GluesOn 𝔊.Str 𝔊.IsMor Z :=
  fun M _ s e he hc ht => 𝔊.glue M s e he hc ht

/-- A structure of the toy: a function. -/
abbrev LogField (M : Type u) [TopologicalSpace M] : Type u := M → ULift.{u} ℝ

/-- A morphism of the toy: the two functions differ by a continuous one. -/
def logMor {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] (s : LogField M)
    (t : LogField N) (W : Opens M) (f : M → N) : Prop :=
  ContinuousOn (fun x => (t (f x)).down - (s x).down) W

/-- **The old field fails**: the toy does not glue on the branching line. -/
theorem not_gluesOn_branchingLine :
    ¬ GluesOn LogField.{0} logMor Causal.CBG.BranchingLine := by
  intro h
  have hj := Causal.CBG.isOpenEmbedding_branchInc
  have key : ∀ x y : ℝ, Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc x =
      Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc y → x < 0 ∧ x = y := by
    intro x y hxy
    obtain ⟨w, rfl, rfl⟩ := (Causal.Gluing.ι₁_eq_ι₂_iff hj.injective hj.injective).1 hxy
    exact ⟨w.2, rfl⟩
  have key' : ∀ x : ℝ, x < 0 → Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc x =
      Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc x := fun x hx =>
    Causal.Gluing.ι₁_j₁ (j₁ := Causal.CBG.branchInc) (j₂ := Causal.CBG.branchInc) ⟨x, hx⟩
  have hinv : ∀ W : Set ℝ, (∀ x ∈ W, x < 0) → ContinuousOn (fun x : ℝ => x⁻¹) W :=
    fun W hW => continuousOn_inv₀.mono fun x hx => (hW x hx).ne
  obtain ⟨t, ht⟩ := h (ι := Bool) (fun _ => ℝ)
    (fun b (x : ℝ) => ⟨if b then 0 else x⁻¹⟩)
    (fun b => if b then Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc
      else Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc)
    (by
      rintro (_ | _)
      · exact Causal.Gluing.isOpenEmbedding_ι₂ hj hj
      · exact Causal.Gluing.isOpenEmbedding_ι₁ hj hj)
    (by
      intro z
      rcases Causal.Gluing.exists_ι z with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨true, x, rfl⟩
      · exact ⟨false, y, rfl⟩)
    (by
      rintro (_ | _) (_ | _)
      · exact ⟨id, by simp [logMor, continuous_const], fun _ _ => rfl⟩
      · refine ⟨id, ?_, ?_⟩
        · have := (hinv (Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc ⁻¹'
            range (Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc)) (by
              rintro x ⟨y, hy⟩
              obtain ⟨h0, rfl⟩ := key _ _ hy
              exact h0)).neg
          simpa [logMor] using this
        · rintro x ⟨y, hy⟩
          obtain ⟨h0, rfl⟩ := key _ _ hy
          exact key' _ h0
      · refine ⟨id, ?_, ?_⟩
        · have := hinv (Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc ⁻¹'
            range (Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc)) (by
              rintro x ⟨y, hy⟩
              exact (key _ _ hy.symm).1)
          simpa [logMor] using this
        · rintro x ⟨y, hy⟩
          exact (key' _ (key _ _ hy.symm).1).symm
      · exact ⟨id, by simp [logMor, continuous_const], fun _ _ => rfl⟩)
  have h1 : Continuous fun x : ℝ =>
      (t (Causal.Gluing.ι₁ Causal.CBG.branchInc Causal.CBG.branchInc x)).down := by
    simpa [logMor] using ht true
  have h2 : Continuous fun x : ℝ =>
      (t (Causal.Gluing.ι₂ Causal.CBG.branchInc Causal.CBG.branchInc x)).down - x⁻¹ := by
    simpa [logMor] using ht false
  have h3 : Tendsto (fun x : ℝ => x⁻¹) (𝓝[<] 0) (𝓝 _) :=
    (((h1.sub h2).tendsto 0).mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [key' x hx]; ring)
  exact not_tendsto_nhds_of_tendsto_atBot tendsto_inv_nhdsLT_zero _ h3

/-- **The toy glues on every paracompact Hausdorff space**, by a partition of unity. -/
theorem gluesOn_of_paracompact (Z : Type u) [TopologicalSpace Z] [T2Space Z]
    [ParacompactSpace Z] : GluesOn LogField logMor Z := by
  classical
  intro ι M _ s e he hcov htrans
  choose φ hφ hφe using htrans
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (X := Z) isClosed_univ
    (fun i => range (e i)) (fun i => (he i).isOpen_range)
    (fun z _ => mem_iUnion.2 (hcov z))
  -- the function of the piece `i`, read on `Z`, zero off the piece
  let G : ι → Z → ℝ := fun i z => if hz : z ∈ range (e i) then (s i hz.choose).down else 0
  have hG : ∀ i x, G i (e i x) = (s i x).down := by
    intro i x
    have hz : e i x ∈ range (e i) := ⟨x, rfl⟩
    show (if hz : e i x ∈ range (e i) then (s i hz.choose).down else 0) = _
    rw [dif_pos hz, (he i).injective hz.choose_spec]
  refine ⟨fun z => ⟨∑ᶠ i, ρ i z * G i z⟩, fun j => ?_⟩
  have hfin : ∀ z, (support fun i => ρ i z).Finite := fun z => ρ.locallyFinite.point_finite z
  have hsum : ∀ x, (∑ᶠ i, ρ i (e j x) * G i (e j x)) - (s j x).down =
      ∑ᶠ i, ρ i (e j x) * (G i (e j x) - (s j x).down) := by
    intro x
    have h1 : (s j x).down = ∑ᶠ i, ρ i (e j x) * (s j x).down := by
      rw [← finsum_mul, ρ.sum_eq_one (mem_univ _), one_mul]
    conv_lhs => rw [h1]
    rw [← finsum_sub_distrib]
    · exact finsum_congr fun i => by ring
    · exact (hfin (e j x)).subset fun i hi h0 => hi (by simp [show ρ i (e j x) = 0 from h0])
    · exact (hfin (e j x)).subset fun i hi h0 => hi (by simp [show ρ i (e j x) = 0 from h0])
  show ContinuousOn (fun x => (∑ᶠ i, ρ i (e j x) * G i (e j x)) - (s j x).down) _
  simp_rw [hsum]
  refine (continuous_finsum (fun i => ?_) ?_).continuousOn
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : e j x ∈ tsupport (ρ i)
    · have hxi : e j x ∈ range (e i) := hρ i hx
      have hO : e j ⁻¹' range (e i) ∈ 𝓝 x :=
        ((he i).isOpen_range.preimage (he j).continuous).mem_nhds hxi
      refine (((ρ i).continuous.comp (he j).continuous).continuousAt).mul ?_
      refine ((hφ j i).continuousAt hO).congr ?_
      filter_upwards [hO] with y hy
      show (s i (φ j i y)).down - _ = G i (e j y) - _
      rw [← hG, hφe j i y hy]
    · have hO : e j ⁻¹' (tsupport (ρ i))ᶜ ∈ 𝓝 x :=
        ((isClosed_tsupport _).isOpen_compl.preimage (he j).continuous).mem_nhds hx
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hO] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  · refine (ρ.locallyFinite.preimage_continuous (he j).continuous).subset fun i x hx h0 => hx ?_
    simp [show ρ i (e j x) = 0 from h0]

/-- **The last step of the audit's counterexample**, on a null coordinate: with `u k → a > 0` the
coordinate of the first field at `c k`, the second field has `exp k * u k` at `c' k`, which has no
limit, though continuity at the common limit point asks one. -/
theorem boost_unbounded {u : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hu : Tendsto u atTop (𝓝 a)) :
    ¬ Tendsto (fun k : ℕ => Real.exp k * u k) atTop (𝓝 b) :=
  not_tendsto_nhds_of_tendsto_atTop
    ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_pos ha hu) _

/-- `cbg` still runs on the flat geometry. -/
example (d : ℕ) := @Causal.CBG.cbg (Causal.CBG.flatGeometry d)

end GlueProbe

#print axioms GlueProbe.geometry_gluesOn
#print axioms GlueProbe.not_gluesOn_branchingLine
#print axioms GlueProbe.gluesOn_of_paracompact
#print axioms GlueProbe.boost_unbounded
#print axioms Causal.CBG.cbg
#print axioms Causal.CBG.exists_ppcm
#print axioms Causal.CBG.flatGeometry
