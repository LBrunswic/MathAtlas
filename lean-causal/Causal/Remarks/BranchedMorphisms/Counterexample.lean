import Causal.Remarks.BranchedMorphisms.Covering
import Causal.Remarks.BranchedMorphisms.Statement
import Causal.CurveComponents
import Causal.Remarks.EModelsBPrime

/-!
# `rem:hypotheses_proposition_prop_gx` fails at branch points, under (a), (b) and (b′)

`rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`, not marked: this file refutes the general reading only.
For the causalities of the paper the remark is true (`Causal.Remarks.BranchedMorphisms.Manifolds`). Checklist
and SCOPE: `Causal.Remarks.BranchedMorphisms`.

> Under the hypotheses of Proposition \ref{prop:GX_sing_espace_temps_topo}, every branched
> $(G,X)$-morphism is a morphism of topological spacetimes.

* `offSing D`: the causality of the curves of `D` that avoid the singular locus: `x ≤_U y` iff `x = y`, or
  `x ≤ y` in `U ∩ Reg`. It is a `Causality` (gluing included: `Causality.relativeTo`), causally
  arc-connected when `D` is (`offSing_causallyArcConnected`), with the relations of `D` on the open subsets of
  `Reg`, and every a.e. isomorphism chart which is a chart isomorphism for two causalities is one for
  their `offSing` (`chartIso_offSing`), because a.e. isomorphisms preserve the regular loci.
* **`offSing_hypotheses`**: so (a), (b) and (b′) of `prop:GX_sing_espace_temps_topo` hold for the paper's own
  singular structure `(Isom(E^{1,2}), E^{1,2}, E_{≥0})` with every model `E_κ`, `κ ≥ 0`, carrying
  `offSing` of its usual causality.
* **`not_remark_general`**: there the covering `E^{1,2} = E_{2π} → E_{2π/n}`, `n ≥ 2`, an a.e.
  `(G,X)`-morphism branched along the line, open, surjective, is not a weak morphism (so not a strong
  one) for the causalities the proposition gives: it sends the timelike line `{r = 0}` of `E^{1,2}`, a
  chronal curve, to the singular line, no two distinct points of which are related.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Real Topology TopologicalSpace Filter

namespace BranchedMorphisms

universe u v w y

section OffSing

variable {G : Type w} {X : Type v} [TopologicalSpace X] [Group G] [MulAction G X]
  {M : Type u} [TopologicalSpace M] [SingularGXStructure G X M]
  {N : Type y} [TopologicalSpace N] [SingularGXStructure G X N]

variable (G X M) in
/-- The regular locus, as an open set. -/
def regO : Opens M := ⟨Reg G X M, isOpen_reg G X M⟩

variable (G X) in
/-- **The causality of the curves which avoid the singular locus**: `x ≤_U y` iff `x = y` or
`x ≤ y` in `U ∩ Reg`; `x ≪_U y` iff `x ≪ y` in `U ∩ Reg`. -/
def offSing (D : Causality M) : Causality M := D.relativeTo (regO G X M)

theorem offSing_le_iff {D : Causality M} {U : Opens M} {x y : M} :
    (offSing G X D).le U x y ↔ (x = y ∧ x ∈ U) ∨ D.le (U ⊓ regO G X M) x y := Iff.rfl

theorem offSing_lt_iff {D : Causality M} {U : Opens M} {x y : M} :
    (offSing G X D).lt U x y ↔ D.lt (U ⊓ regO G X M) x y := Iff.rfl

/-- On the open subsets of the regular locus nothing changes. -/
theorem offSing_agree {D : Causality M} {U : Opens M} (hU : U ≤ regO G X M) (x y : M) :
    ((offSing G X D).le U x y ↔ D.le U x y) ∧ ((offSing G X D).lt U x y ↔ D.lt U x y) :=
  Precausality.relativeTo_agree hU x y

/-- `offSing` of a causally arc-connected causality is causally arc-connected. -/
theorem offSing_causallyArcConnected {D : Causality M} (hD : D.CausallyArcConnected) :
    (offSing G X D).CausallyArcConnected := by
  refine Causality.causallyArcConnectedOn_iff.2 fun U _ p q => ⟨fun h => ?_, fun h => ?_⟩
  · rcases offSing_le_iff.1 h with ⟨rfl, hp⟩ | h
    · exact ⟨fun _ => p, Causality.causalCurveOn_const hp, rfl, rfl⟩
    · obtain ⟨c, hc, h0, h1⟩ := (hD _ le_top p q).1.1 h
      refine ⟨c, CurveOn.mono_opens (offSing G X D).isRelFamily_le
        (Causality.curveOn_of_rel_imp (fun K hK x y hxy => ?_) hc) inf_le_left, h0, h1⟩
      exact (offSing_agree (hK.trans inf_le_right) x y).1.2 hxy
  · obtain ⟨c, hc, h0, h1⟩ := (hD _ le_top p q).2.1 (offSing_lt_iff.1 h)
    refine ⟨c, CurveOn.mono_opens (offSing G X D).isRelFamily_lt
      (Causality.curveOn_of_rel_imp (fun K hK x y hxy => ?_) hc) inf_le_left, h0, h1⟩
    exact (offSing_agree (hK.trans inf_le_right) x y).2.2 hxy

/-- **An a.e. isomorphism chart which is a chart isomorphism is one for the `offSing` causalities.** -/
theorem chartIso_offSing {D : Causality M} {D' : Causality N} {ψ : OpenPartialHomeomorph M N}
    (hψ : IsAEChart G X ψ) (h : ChartIso D D' ψ) :
    ChartIso (offSing G X D) (offSing G X D') ψ := by
  intro U hU x hx y hy
  have himg : chartImage ψ (U ⊓ regO G X M) = chartImage ψ U ⊓ regO G X N := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hpU, hpR⟩, rfl⟩
      exact ⟨⟨p, ⟨hp, hpU⟩, rfl⟩, (hψ.mem_reg_iff hp).1 hpR⟩
    · rintro ⟨⟨p, ⟨hp, hpU⟩, rfl⟩, hpR⟩
      exact ⟨p, ⟨hp, hpU, (hψ.mem_reg_iff hp).2 hpR⟩, rfl⟩
  have hxs := hU hx
  have hys := hU hy
  have hle : U ⊓ regO G X M ≤ chartSource ψ := inf_le_left.trans hU
  have hreg : ∀ {p}, p ∈ U → ψ p ∈ chartImage ψ (U ⊓ regO G X M) → p ∈ U ⊓ regO G X M :=
    fun {p} hp hq => by
      rw [himg] at hq
      exact ⟨hp, (hψ.mem_reg_iff (hU hp)).2 hq.2⟩
  constructor
  · rw [offSing_le_iff, offSing_le_iff, ← himg]
    refine or_congr ⟨fun ⟨e, _⟩ => ⟨by rw [e], mem_chartImage_of_mem hxs hx⟩, fun ⟨e, _⟩ =>
      ⟨ψ.injOn hxs hys e, hx⟩⟩ ⟨fun hD => ?_, fun hD => ?_⟩
    · exact (h _ hle x (D.le_mem_left hD) y (D.le_mem_right hD)).1.1 hD
    · exact (h _ hle x (hreg hx (D'.le_mem_left hD)) y (hreg hy (D'.le_mem_right hD))).1.2 hD
  · rw [offSing_lt_iff, offSing_lt_iff, ← himg]
    refine ⟨fun hD => ?_, fun hD => ?_⟩
    · exact (h _ hle x (D.lt_mem_left hD) y (D.lt_mem_right hD)).2.1 hD
    · exact (h _ hle x (hreg hx (D'.lt_mem_left hD)) y (hreg hy (D'.lt_mem_right hD))).2.2 hD

/-- The charts of the maximal a.e. atlas stay isomorphisms onto `X`: `offSing D` extends the natural
causality of the regular part when `D` does. -/
theorem chartIso_offSing_of_mem_aeAtlas {D : Causality M} {DX : Causality X}
    {r : OpenPartialHomeomorph M X} (hr : r ∈ aeAtlas G X M) (h : ChartIso D DX r) :
    ChartIso (offSing G X D) DX r := by
  intro U hU x hx y hy
  have hUR : U ≤ regO G X M := fun p hp => mem_support.2 ⟨r, hr, hU hp⟩
  rw [(offSing_agree hUR x y).1, (offSing_agree hUR x y).2]
  exact h U hU x hx y hy

end OffSing

/-! ### The paper's singular structure with the modified causalities -/

section Models

open MassAModelsInstance

/-- The models `E_κ`, `κ ≥ 0`, with the causality of the curves avoiding their singular locus. -/
noncomputable def offModel (o : Option {κ : ℝ // 0 < κ}) : Causality (MassAModel o) :=
  offSing (Flat.isom 2) (Minkowski 2) (massAModelCausality o)

/-- **Every hypothesis of `prop:GX_sing_espace_temps_topo` holds for `offModel`**, in the order of
`existsUnique_causality_singularGX_dec25`: (a), with `X = E^{1,2}` a Baire space; (b), both halves; (b′)
(DEC-173); and the models are Hausdorff and second countable. -/
theorem offSing_hypotheses :
    (minkowski 2).CausallyArcConnected ∧ BaireSpace (Minkowski 2) ∧
    (∀ g : Flat.isom 2, StrongMorphism (minkowski 2) (minkowski 2) fun p => g • p) ∧
    (∀ o, (offModel o).CausallyArcConnected) ∧
    (∀ o, ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o),
      ChartIso (offModel o) (minkowski 2) r) ∧
    (∀ o o' (ψ : OpenPartialHomeomorph (MassAModel o) (MassAModel o')),
      IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ChartIso (offModel o) (offModel o') ψ) ∧
    ∀ o, T2Space (MassAModel o) ∧ SecondCountableTopology (MassAModel o) := by
  refine ⟨minkowski_causallyArcConnected, inferInstance, Flat.isom_strongMorphism,
    fun o => offSing_causallyArcConnected (massAModel_facts o).1,
    fun o r hr => chartIso_offSing_of_mem_aeAtlas hr (hreg_massAModel o r hr),
    fun o o' ψ hψ => chartIso_offSing hψ (EModelsBPrime.hiso_massAModel o o' ψ hψ), fun o => ?_⟩
  rcases o with _ | κ
  · exact ⟨inferInstanceAs (T2Space E0), inferInstanceAs (SecondCountableTopology E0)⟩
  · haveI : Fact (0 < κ.1) := ⟨κ.2⟩
    exact ⟨inferInstanceAs (T2Space (Massive κ.1)),
      inferInstanceAs (SecondCountableTopology (Massive κ.1))⟩

/-- The angle `2π/n`, `n ≥ 2`. -/
noncomputable def nth (n : ℕ) (hn : 2 ≤ n) : {κ : ℝ // 0 < κ} :=
  ⟨2 * π / n, div_pos two_pi_pos (Nat.cast_pos.2 (by omega))⟩

theorem nth_mul (n : ℕ) (hn : 2 ≤ n) : twoPi.1 = n * (nth n hn).1 := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  show 2 * π = n * (2 * π / n)
  field_simp

theorem nth_ne (n : ℕ) (hn : 2 ≤ n) : (nth n hn).1 ≠ 2 * π := by
  intro h
  have h2 : 2 * π = n * (nth n hn).1 := nth_mul n hn
  rw [h] at h2
  have h3 : (n : ℝ) = 1 := mul_right_cancel₀ two_pi_pos.ne' (by rw [← h2, one_mul])
  have : n = 1 := by exact_mod_cast h3
  omega

attribute [local instance] EAlphaGX.singularGXFamily EAlphaGX.singularGX

/-- The `n`-fold covering `E^{1,2} = E_{2π} → E_{2π/n}`, `(t, r, θ) ↦ (t, r, θ mod 2π/n)`. -/
noncomputable def coverN (n : ℕ) (hn : 2 ≤ n) : Massive twoPi.1 → Massive (nth n hn).1 :=
  cover (nth_mul n hn)

/-- The causality the proposition gives to a model is the model's own. -/
theorem eq_model_of_isAtlas {DY : ∀ o, Causality (MassAModel o)} {o : Option {κ : ℝ // 0 < κ}}
    {C : Causality (MassAModel o)}
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) DY) : C = DY o :=
  eq_of_chartIso_refl (hC.2.1 o _ isAEChart_refl)

/-- `offModel` is, on each model, a causality given by the proposition. -/
theorem isAtlas_offModel (o : Option {κ : ℝ // 0 < κ}) :
    IsAtlasCausalityDEC25 (Flat.isom 2) (offModel o) (minkowski 2) offModel :=
  ⟨offSing_hypotheses.2.2.2.2.1 o, fun o' e he => offSing_hypotheses.2.2.2.2.2.1 o o' e he,
    (offModel o).absolutelyMinimal⟩

/-- `E^{1,2} = E_{2π}` has no singular point. -/
theorem le_inf_regO_twoPi (U : Opens (MassAModel (some twoPi))) :
    U ≤ U ⊓ regO (Flat.isom 2) (Minkowski 2) (MassAModel (some twoPi)) := fun p hp => by
  refine ⟨hp, ?_⟩
  show p ∈ @Reg _ _ _ _ _ _ _ (EAlphaGX.singularGX (2 * π))
  rw [EAlphaGX.reg_eq_univ_two_pi]; exact mem_univ _

/-- **The covering sends related points of the line to unrelated ones**: `(s, 0) ≪ (s', 0)` in every
neighbourhood in `E^{1,2}`, and no two distinct points of the line of `E_{2π/n}` are related for
`offModel`. -/
theorem line_relations (n : ℕ) (hn : 2 ≤ n) {s s' : ℝ} (h : s < s') :
    (offModel (some twoPi)).lt ⊤ ((s, Cone.apex) : Massive twoPi.1) (s', Cone.apex) ∧
    ∀ U, ¬ (offModel (some (nth n hn))).le U
      (coverN n hn ((s, Cone.apex) : Massive twoPi.1)) (coverN n hn (s', Cone.apex)) := by
  haveI h1 : Fact (0 < (nth n hn).1) := ⟨(nth n hn).2⟩
  constructor
  · exact offSing_lt_iff.2 ((massive (2 * π)).lt_mono (le_inf_regO_twoPi _) (singLine_lt h))
  · intro U hle
    rcases offSing_le_iff.1 hle with ⟨he, -⟩ | hle
    · exact h.ne (congrArg Prod.fst he)
    · have hmem := (massive (nth n hn).1).le_mem_left hle
      have hR : coverN n hn ((s, Cone.apex) : Massive twoPi.1) ∈
          @Reg _ _ _ _ _ _ _ (EAlphaGX.singularGX (nth n hn).1) := hmem.2
      rw [EAlphaGX.reg_eq (nth_ne n hn)] at hR
      exact hR ((cover_mem_singLine_iff (nth_mul n hn)).2 rfl)

/-- **The covering `E^{1,2} → E_{2π/n}`, `n ≥ 2`, is an a.e. `(G,X)`-morphism, open, surjective, not a
local homeomorphism, and not a weak morphism for the causalities of the proposition**, the models
carrying `offModel`. -/
theorem coverN_facts (n : ℕ) (hn : 2 ≤ n) :
    IsAEMorphism (Flat.isom 2) (Minkowski 2) (coverN n hn) ∧
    IsOpenMap (coverN n hn) ∧ Function.Surjective (coverN n hn) ∧
    ¬ IsLocalHomeomorph (coverN n hn) ∧
    ¬ WeakMorphism (offModel (some twoPi)) (offModel (some (nth n hn)))
      (coverN n hn) ∧
    ¬ StrongMorphism (offModel (some twoPi)) (offModel (some (nth n hn)))
      (coverN n hn) := by
  haveI h1 : Fact (0 < (nth n hn).1) := ⟨(nth n hn).2⟩
  haveI h2 : Fact (0 < twoPi.1) := ⟨two_pi_pos⟩
  have key : ¬ WeakMorphism (offModel (some twoPi)) (offModel (some (nth n hn))) (coverN n hn) := by
    intro hw
    obtain ⟨V, hxV, -, hV, -⟩ := hw.local_mono ((0, Cone.apex) : Massive twoPi.1) ⊤ trivial
    obtain ⟨ε, hε, -, hlt⟩ := singLine_locallyChronal (α := twoPi.1) (W := V) hxV
    have hs := hlt 0 ⟨by linarith, by linarith⟩ ε ⟨by linarith, by linarith⟩ hε
    refine (line_relations n hn hε).2 _ (hV (offSing_le_iff.2 (Or.inr
      ((massive twoPi.1).le_mono (le_inf_regO_twoPi V) ((massive twoPi.1).le_of_lt hs)))))
  exact ⟨isAEMorphism_cover (nth_mul n hn), isOpenMap_cover (nth_mul n hn),
    cover_surjective (nth_mul n hn),
    not_isLocalHomeomorph_cover (nth_ne n hn) (nth_mul n hn), key, fun h => key h.weakMorphism⟩

/-- Every model is an `E_{≥0}`-manifold. -/
theorem massACovered_model (o : Option {κ : ℝ // 0 < κ}) : SFALocal.MassACovered (MassAModel o) :=
  fun _ _ => ⟨o, _, isAEChart_refl, trivial⟩

/-- **`rem:hypotheses_proposition_prop_gx` is false at branch points under the general hypotheses.** For
the paper's singular structure there are causalities of the models `E_κ`, `κ ≥ 0` satisfying (a), (b)
and (b′) of the proposition for which the remark fails, for weak morphisms and for open maps and
strong morphisms alike. They are not the causalities of the paper, for which it holds (`remark_massA`,
`remarkOpen_massA`). Both manifolds of the witness (`coverN_facts`) are Hausdorff and second countable
(`offSing_hypotheses`). -/
theorem not_remark_general :
    ∃ DY : ∀ o, Causality (MassAModel o),
      ((minkowski 2).CausallyArcConnected ∧ BaireSpace (Minkowski 2) ∧
        ∀ g : Flat.isom 2, StrongMorphism (minkowski 2) (minkowski 2) fun p => g • p) ∧
      (∀ o, (DY o).CausallyArcConnected) ∧
      (∀ o, ∀ r ∈ aeAtlas (Flat.isom 2) (Minkowski 2) (MassAModel o),
        ChartIso (DY o) (minkowski 2) r) ∧
      (∀ o o' (ψ : OpenPartialHomeomorph (MassAModel o) (MassAModel o')),
        IsAEChart (Flat.isom 2) (Minkowski 2) ψ → ChartIso (DY o) (DY o') ψ) ∧
      ¬ RemarkFor.{0, 0} DY ∧ ¬ RemarkOpenFor.{0, 0} DY := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := offSing_hypotheses
  obtain ⟨hf, ho, -, -, hw, hs⟩ := coverN_facts 2 le_rfl
  have c := massACovered_model
  have a := isAtlas_offModel
  refine ⟨offModel, ⟨h1, h2, h3⟩, h4, h5, h6, fun h => ?_, fun h => ?_⟩
  · exact hw (h (Massive twoPi.1) (Massive (nth 2 le_rfl).1) (c (some twoPi))
      (c (some (nth 2 le_rfl))) _ _ (a (some twoPi)) (a (some (nth 2 le_rfl))) _ hf)
  · exact hs (h (Massive twoPi.1) (Massive (nth 2 le_rfl).1) (c (some twoPi))
      (c (some (nth 2 le_rfl))) _ _ (a (some twoPi)) (a (some (nth 2 le_rfl))) _ hf ho)

end Models

end BranchedMorphisms

end Causal
