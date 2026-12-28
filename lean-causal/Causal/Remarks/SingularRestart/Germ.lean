import Causal.Remarks.SingularRestart.Local
import Causal.CorrespondingSide

/-!
# The germ at a spacelike corresponding boundary point of `E_{≥0}`-manifolds

ETT programme, layer 3 (T-loc-singular-restart). **No label is marked.** `ψ : U → N` is a morphism of `E_{≥0}`-manifolds, `p ∈ ∂U` corresponds to `q`,
and `J⁻(p) ∩ J⁺(S) ⊆ U ∪ {p}`.

* `mem_sing_of_corresponds`: `p ∈ sing_α(M)` gives `q ∈ sing_α(N)`: the singular line below `p` is in `U`, its image is in
  `sing_α(N)`, tends to `q`, and `sing_α(N)` is closed.
* **`exists_germ`**: there is a morphism `φ` on a neighbourhood `O` of `p`, equal to `ψ` on the part of `O ∩ U` strictly above
  `S`; at every `p`, regular, massive or BTZ.

Both are for one side in time, given by a causality `C` in which the vertical lines of the charts go to the future
(`ChartsVert C rev`): the natural causality with `rev = false`, or its dual with `rev = true`.

## SCOPE (disclosed)

* The germ is at a corresponding boundary point with `J⁻(p) ∩ J⁺(S) ⊆ U ∪ {p}` only, and equals `ψ` strictly above `S`.
  At every corresponding point it follows from the restart: `Causal.CBG.Geometry.germExt_future`, `germExt_past`.
* That `p` and `q` have the same type, the second half of `cor:model_corresponding` (`ETT.tex:2158`), is proved for these `p` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology Filter TopologicalSpace SingularSmooth SingularRigid CBG VerticalBox

namespace SingularRestart

universe u v

/-- The coordinates of the models, upside down when `rev`. -/
noncomputable def coordM (rev : Bool) (o : Option {κ : ℝ // 0 < κ}) : MassAModel o ≃ₜ ℝ × ℂ :=
  match rev with
  | false => modelCoord o
  | true => (modelCoord o).trans (timeRev ℂ)

/-- The coordinates of `E^{1,2}`, upside down when `rev`. -/
noncomputable def coordX (rev : Bool) : Minkowski 2 ≃ₜ ℝ × EuclideanSpace ℝ (Fin 2) :=
  match rev with
  | false => Homeomorph.refl _
  | true => timeRev _

theorem coordM_snd (rev : Bool) (o : Option {κ : ℝ // 0 < κ}) (x : MassAModel o) :
    (coordM rev o x).2 = (modelCoord o x).2 := by cases rev <;> rfl

section Manifold

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) M]
  {N : Type v} [TopologicalSpace N] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N]

/-- In the charts of `M` the vertical lines go to the future of `C`. -/
def ChartsVert (C : Causality M) (rev : Bool) : Prop :=
  (∀ (o : Option {κ : ℝ // 0 < κ}) (e : OpenPartialHomeomorph M (MassAModel o)),
      IsAEChart (Flat.isom 2) (Minkowski 2) e →
        VertCausal C (e.trans (coordM rev o).toOpenPartialHomeomorph)) ∧
    ∀ e ∈ aeAtlas (Flat.isom 2) (Minkowski 2) M, VertCausal C (e.trans (coordX rev).toOpenPartialHomeomorph)

theorem chartsVert {C : Causality M}
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) : ChartsVert C false :=
  ⟨fun o e he => vertCausal_of_chartIso (m := modelCoord o) (hC.2.1 o e he) fun z a b _ => model_vertical o z a b,
    fun e he => vertCausal_of_chartIso (m := Homeomorph.refl (Minkowski 2)) (hC.1 e he)
      fun z a b _ => flat_vertical z a b⟩

theorem chartsVert_dual {C : Causality M}
    (hC : IsAtlasCausalityDEC25 (Flat.isom 2) C (minkowski 2) massAModelCausality) : ChartsVert C.dual true :=
  ⟨fun o e he => ((chartsVert hC).1 o e he).rev, fun e he => ((chartsVert hC).2 e he).rev⟩

variable {C : Causality M} {D : Causality N} {U : Opens M} {V : Opens N} {ψ : M → N} {g : N → M}
  {S SingM : Set M} {SingN : Set N} {p : M} {q : N} {rev : Bool}

omit [SingularGXStructure (Flat.isom 2) (Minkowski 2) M] [SingularGXStructure (Flat.isom 2) (Minkowski 2) N] in
/-- **The vertical line below `p`**: in `U`, strictly above `S`, tending to `p`, and its image to `q`. -/
theorem exists_line_data {F : Type*} [NormedAddCommGroup F] [T2Space M] [FirstCountableTopology M]
    [FirstCountableTopology N] (h : CorrSide C D U V ψ g S SingM SingN)
    {κ : OpenPartialHomeomorph M (ℝ × F)} (hV : VertCausal C κ) (hpκ : p ∈ κ.source)
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S) (hsp : C.Jminus ⊤ {p} ∩ C.Jplus ⊤ S ⊆ U ∪ {p})
    (hc : Corresponds (U : Set M) ψ p q) {O : Set M} (hO : O ∈ 𝓝 p) {Q : Set N} (hQ : Q ∈ 𝓝 q) :
    ∃ t₁ < (κ p).1, (∀ t ∈ Ioo t₁ (κ p).1, (t, (κ p).2) ∈ κ.target ∧ κ.symm (t, (κ p).2) ∈ U ∧
        κ.symm (t, (κ p).2) ∈ C.Jplus ⊤ S \ S ∧ κ.symm (t, (κ p).2) ∈ O ∧ ψ (κ.symm (t, (κ p).2)) ∈ Q ∧
        ContinuousAt (fun t => κ.symm (t, (κ p).2)) t) ∧
      Tendsto (fun t => κ.symm (t, (κ p).2)) (𝓝[<] (κ p).1) (𝓝 p) ∧
      Tendsto (fun t => ψ (κ.symm (t, (κ p).2))) (𝓝[<] (κ p).1) (𝓝 q) := by
  obtain ⟨t₁, ht₁, hline⟩ := exists_line hV hpκ (U := U) h.openM (h.mem_above hp hpS)
    (fun x hx hxp => hsp ⟨Precausality.mem_Jminus_singleton.2 hxp, hx.1⟩) hO
  have hcont : ∀ t, (t, (κ p).2) ∈ κ.target → ContinuousAt (fun t => κ.symm (t, (κ p).2)) t := fun t ht =>
    ContinuousAt.comp (f := fun t : ℝ => (t, (κ p).2)) (κ.continuousAt_symm ht)
      (Continuous.continuousAt (by fun_prop))
  have hb : Tendsto (fun t => κ.symm (t, (κ p).2)) (𝓝[<] (κ p).1) (𝓝 p) := by
    have h1 := (hcont (κ p).1 (κ.map_source hpκ)).tendsto
    rw [show ((κ p).1, (κ p).2) = κ p from rfl, κ.left_inv hpκ] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hψb := h.tendsto hp hpS hc hb (by
    filter_upwards [Ioo_mem_nhdsLT ht₁] with t ht using ⟨(hline t ht).2.1, (hline t ht).2.2.2.2⟩)
  obtain ⟨t₂, ht₂, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 (hψb hQ)
  refine ⟨max t₁ t₂, max_lt ht₁ ht₂, fun t ht => ?_, hb, hψb⟩
  obtain ⟨h1, h2, h3, h4, -⟩ := hline t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  exact ⟨h1, h2, h3, h4, hsub ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩, hcont t h1⟩

/-- The points of the vertical line through a singular point are singular. -/
theorem mem_sing_of_line {o : Option {κ : ℝ // 0 < κ}} {e : OpenPartialHomeomorph M (MassAModel o)}
    (he : IsAEChart (Flat.isom 2) (Minkowski 2) e) (hpe : p ∈ e.source)
    (hps : p ∈ Sing (Flat.isom 2) (Minkowski 2) M) {t : ℝ}
    (ht : (t, (e.trans (coordM rev o).toOpenPartialHomeomorph p).2) ∈
      (e.trans (coordM rev o).toOpenPartialHomeomorph).target) :
    (e.trans (coordM rev o).toOpenPartialHomeomorph).symm
        (t, (e.trans (coordM rev o).toOpenPartialHomeomorph p).2) ∈ e.source ∧
      (e.trans (coordM rev o).toOpenPartialHomeomorph).symm
        (t, (e.trans (coordM rev o).toOpenPartialHomeomorph p).2) ∈ Sing (Flat.isom 2) (Minkowski 2) M := by
  set κ := e.trans (coordM rev o).toOpenPartialHomeomorph with hκ
  have h1 : κ.symm (t, (κ p).2) ∈ e.source := by
    have := κ.map_target ht
    rw [hκ, OpenPartialHomeomorph.trans_source] at this
    exact this.1
  have h2 := (mem_sing_model_iff o (e p)).1 fun h => hps ((he.mem_reg_iff hpe).2 h)
  have h3 : (modelCoord o (e (κ.symm (t, (κ p).2)))).2 = 0 := by
    have h4 : κ (κ.symm (t, (κ p).2)) = (t, (κ p).2) := κ.right_inv ht
    have h5 : (coordM rev o (e (κ.symm (t, (κ p).2)))).2 = (κ p).2 := by
      have := congrArg Prod.snd h4
      exact this
    rw [← coordM_snd rev, h5]
    exact (coordM_snd rev o (e p)).trans h2.2
  exact ⟨h1, fun h => ((mem_sing_model_iff o _).2 ⟨h2.1, h3⟩) ((he.mem_reg_iff h1).1 h)⟩

variable [T2Space M] [FirstCountableTopology M] [FirstCountableTopology N]

/-- **The type passes from `p` to `q`.** -/
theorem mem_sing_of_corresponds (h : CorrSide C D U V ψ g S SingM SingN) (hV : ChartsVert C rev)
    (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hψ : IsMorOn (Flat.isom 2) (Minkowski 2) U ψ) (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S)
    (hsp : C.Jminus ⊤ {p} ∩ C.Jplus ⊤ S ⊆ U ∪ {p}) (hc : Corresponds (U : Set M) ψ p q) {α : ℝ} (hα : 0 ≤ α)
    (hpα : p ∈ SFALocal.sing M α) : q ∈ SFALocal.sing N α := by
  have hps := SFALocal.sing_subset α hpα
  obtain ⟨o, e, he, hpe⟩ := hcovM p hps
  have hpκ : p ∈ (e.trans (coordM rev o).toOpenPartialHomeomorph).source := by
    rw [OpenPartialHomeomorph.trans_source]; exact ⟨hpe, trivial⟩
  obtain ⟨t₁, ht₁, hline, -, hlim⟩ := exists_line_data h (hV.1 o e he) hpκ hp hpS hsp hc univ_mem univ_mem
  have ho := (SFALocal.mem_sing_iff_of_mem_source he hpe hps α).1 hpα
  refine (SFALocal.isClosed_sing hcovN α hα).mem_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT ht₁] with t ht
  obtain ⟨h1, h2, -⟩ := hline t ht
  obtain ⟨h3, h4⟩ := mem_sing_of_line he hpe hps h1
  exact (hψ.mem_sing_iff h2 α).1 ((SFALocal.mem_sing_iff_of_mem_source he h3 h4 α).2 ho)

omit [T2Space M] [FirstCountableTopology M] [FirstCountableTopology N] in
/-- From one chart along the vertical line to a germ equal to `ψ` above `S`: the box and rigidity. -/
theorem exists_germ_of_chart [T2Space N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : CorrSide C D U V ψ g S SingM SingN) {κ : OpenPartialHomeomorph M (ℝ × F)} (hV : VertCausal C κ)
    (hpκ : p ∈ κ.source) (hψ : IsMorOn (Flat.isom 2) (Minkowski 2) U ψ) {t₁ : ℝ} (ht₁ : t₁ < (κ p).1)
    (hline : ∀ t ∈ Ioo t₁ (κ p).1, (t, (κ p).2) ∈ κ.target ∧ κ.symm (t, (κ p).2) ∈ U ∧
      κ.symm (t, (κ p).2) ∈ C.Jplus ⊤ S \ S) {χ : OpenPartialHomeomorph M N}
    (hχ : IsAEChart (Flat.isom 2) (Minkowski 2) χ) (hpχ : p ∈ χ.source)
    (heq : ∀ t ∈ Ioo t₁ (κ p).1, ∀ᶠ x in 𝓝 (κ.symm (t, (κ p).2)), χ x = ψ x) :
    ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ IsMorOn (Flat.isom 2) (Minkowski 2) O φ ∧
      EqOn φ ψ (O ∩ U ∩ (C.Jplus ⊤ S \ S)) := by
  have hAf : ∀ x ∈ C.Jplus ⊤ S \ S, ∀ y, C.le ⊤ x y → y ∈ C.Jplus ⊤ S \ S := by
    rintro x ⟨⟨σ, hσ, hσx⟩, hxS⟩ y hxy
    refine ⟨⟨σ, hσ, C.le_trans hσx hxy⟩, fun hyS => ?_⟩
    -- `y ∈ S` is above `σ`, hence equal to it
    exact hxS (by
      have : σ = y := h.acausal hσ hyS (C.le_trans hσx hxy)
      subst this
      exact h.sideM.causal hσx hxy ▸ hσ)
  obtain ⟨O, hpO, hOχ, hconn, t, ht, htO⟩ := exists_box hV hpκ h.convM h.openM hAf ht₁ hline
    (χ.open_source.mem_nhds hpχ)
  have hOmor : IsMorOn (Flat.isom 2) (Minkowski 2) O χ := hχ.isMorOn.mono hOχ
  refine ⟨O, χ, hpO, hOmor, ?_⟩
  let W : Opens M := O ⊓ U ⊓ ⟨C.Jplus ⊤ S \ S, h.openM⟩
  obtain ⟨T, hT, hTo, htT⟩ := mem_nhds_iff.1 (heq t ht)
  have htW : κ.symm (t, (κ p).2) ∈ (W : Set M) := ⟨⟨htO, (hline t ht).2.1⟩, (hline t ht).2.2⟩
  exact (hOmor.mono (W' := W) (inf_le_left.trans inf_le_left)).eqOn (hψ.mono (inf_le_left.trans inf_le_right)) hconn
    (hTo.inter W.isOpen) inter_subset_right ⟨_, htT, htW⟩ fun x hx => hT hx.1

/-- **The germ at a spacelike corresponding boundary point.** -/
theorem exists_germ [T2Space N] (h : CorrSide C D U V ψ g S SingM SingN) (hVM : ChartsVert C rev)
    (hVN : ChartsVert D rev) (hcovM : SFALocal.MassACovered M) (hcovN : SFALocal.MassACovered N)
    (hψ : IsMorOn (Flat.isom 2) (Minkowski 2) U ψ) (hg : IsMorOn (Flat.isom 2) (Minkowski 2) V g)
    (hp : p ∈ frontier (U : Set M)) (hpS : p ∈ C.Jplus ⊤ S) (hsp : C.Jminus ⊤ {p} ∩ C.Jplus ⊤ S ⊆ U ∪ {p})
    (hc : Corresponds (U : Set M) ψ p q) :
    ∃ (O : Opens M) (φ : M → N), p ∈ O ∧ IsMorOn (Flat.isom 2) (Minkowski 2) O φ ∧
      EqOn φ ψ (O ∩ U ∩ (C.Jplus ⊤ S \ S)) := by
  by_cases hps : p ∈ Sing (Flat.isom 2) (Minkowski 2) M
  · -- a singular point: `q` is of the same type
    obtain ⟨o, e, he, hpe⟩ := hcovM p hps
    have hpα := SFALocal.mem_sing_iff_of_mem_source he hpe hps (SFALocal.angle o)
    have hqα := mem_sing_of_corresponds h hVM hcovM hcovN hψ hp hpS hsp hc (SFALocal.angle_nonneg o) (hpα.2 rfl)
    have hqs := SFALocal.sing_subset _ hqα
    obtain ⟨o', e', he', hqe'⟩ := hcovN q hqs
    obtain rfl : o' = o := SFALocal.angle_injective ((SFALocal.mem_sing_iff_of_mem_source he' hqe' hqs _).1 hqα)
    have hpκ : p ∈ (e.trans (coordM rev o').toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hpe, trivial⟩
    obtain ⟨t₁, ht₁, hline, hbp, hbq⟩ := exists_line_data h (hVM.1 o' e he) hpκ hp hpS hsp hc univ_mem
      (e'.open_source.mem_nhds hqe')
    obtain ⟨χ, hχ, hpχ, heq⟩ := exists_chart_of_sing he he' hψ ht₁ (fun t ht => (hline t ht).2.2.2.2.2)
      (fun t ht => ⟨(hline t ht).2.1, (mem_sing_of_line he hpe hps (hline t ht).1).1, (hline t ht).2.2.2.2.1⟩)
      (fun t ht => (mem_sing_of_line he hpe hps (hline t ht).1).2) hpe hqe' hbp hbq
    exact exists_germ_of_chart h (hVM.1 o' e he) hpκ hψ ht₁
      (fun t ht => ⟨(hline t ht).1, (hline t ht).2.1, (hline t ht).2.2.1⟩) hχ hpχ heq
  · -- a regular point: `q` is regular, or its type would pass to `p`
    have hpr : p ∈ Reg (Flat.isom 2) (Minkowski 2) M := not_not.1 hps
    have hqr : q ∈ Reg (Flat.isom 2) (Minkowski 2) N := by
      by_contra hqs
      obtain ⟨α, hα, hqα⟩ := (SFALocal.mem_sing_iff hcovN q).1 hqs
      exact hps (SFALocal.sing_subset α (mem_sing_of_corresponds h.symm hVN hcovN hcovM hg
        (h.pair.mem_frontier_of_corresponds hp hc) (h.mem_Jplus hp hpS hc) (h.subset_of_spacelike hp hpS hc hsp)
        (h.pair.corresponds_symm hc) hα hqα))
    obtain ⟨e, he, hpe⟩ := mem_support.1 hpr
    obtain ⟨e', he', hqe'⟩ := mem_support.1 hqr
    have hpκ : p ∈ (e.trans (coordX rev).toOpenPartialHomeomorph).source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hpe, trivial⟩
    obtain ⟨t₁, ht₁, hline, hbp, hbq⟩ := exists_line_data h (hVM.2 e he) hpκ hp hpS hsp hc
      (e.open_source.mem_nhds hpe) (e'.open_source.mem_nhds hqe')
    obtain ⟨χ, hχ, hpχ, heq⟩ := exists_chart_of_reg he he' hψ ht₁ (fun t ht => (hline t ht).2.2.2.2.2)
      (fun t ht => ⟨(hline t ht).2.1, (hline t ht).2.2.2.1, (hline t ht).2.2.2.2.1⟩) hpe hqe' hbp hbq
    exact exists_germ_of_chart h (hVM.2 e he) hpκ hψ ht₁
      (fun t ht => ⟨(hline t ht).1, (hline t ht).2.1, (hline t ht).2.2.1⟩) hχ hpχ heq

end Manifold

end SingularRestart

end Causal
