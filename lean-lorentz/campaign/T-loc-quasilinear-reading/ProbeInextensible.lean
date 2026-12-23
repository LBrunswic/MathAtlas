import Lorentz.AmbientReading
/-! Probe: the hypothesis `hinext` of `ers_theorem_4_79`, `ers_theorem_4_80` for a subluminal equation, `g` of class C²
and `u` of class C³ on `U`. It is the statement of T-loc-quasilinear-inextensible; the field is `T^μ = -g^{0μ}`. -/
open Set Topology TopologicalSpace
open scoped ContDiff
namespace Lorentz.Quasilinear
universe u
variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {g : ℝ → ((ℝ × F) →L[ℝ] ℝ) → (ℝ × F) →L[ℝ] (ℝ × F) →L[ℝ] ℝ} {u : ℝ × F → ℝ} {U : Opens (ℝ × F)}
set_option maxSynthPendingDepth 3

theorem probe_inextensibleNestedOn {h : IsHyperbolicOn g u U} (hs : IsSubluminalOn g u U)
    (hg : ContDiff ℝ 2 (fun p : ℝ × ((ℝ × F) →L[ℝ] ℝ) ↦ g p.1 p.2)) (hu : ContDiffOn ℝ 3 u U)
    {σ : TimeOrientation (metric h)} (hσ : ∀ x : U, 0 < (σ.field x : ℝ × F).1) :
    Causal.Causality.InextensibleNestedOn σ.ambientCausality (minkowskiTime F).causality U := by
  have hf : ContDiffOn ℝ 2 (field g u) U := contDiffOn_field hg (by convert hu using 1; norm_num)
  set T : ℝ × F → ℝ × F := fun x ↦ (field g u x).inverse (-ContinuousLinearMap.fst ℝ ℝ F) with hT
  have hTw : ∀ x ∈ U, ∀ w : ℝ × F, field g u x (T x) w = -w.1 := fun x hx w ↦
    congrArg (fun L : (ℝ × F) →L[ℝ] ℝ ↦ L w)
      ((h.lorentz x hx).isInvertible.self_apply_inverse (-ContinuousLinearMap.fst ℝ ℝ F))
  have hTc : ContDiffOn ℝ 1 T U := fun x hx ↦
    (((h.lorentz x hx).isInvertible.contDiffAt_map_inverse (n := 1)).comp_contDiffWithinAt x
      ((hf x hx).of_le (by norm_num))).clm_apply contDiffWithinAt_const
  obtain ⟨σ', hpos, hσ'⟩ := exists_timeOrientation h hs
  have hTe : ∀ x : U, T x = (σ'.field x : ℝ × F) := fun x ↦ (h.lorentz x x.2).injective
    (ContinuousLinearMap.ext fun w ↦ (hTw x x.2 w).trans (hσ' x w).symm)
  have hF : ∀ x : U, σ.IsFutureCausal (x := x) (T x : ℝ × F) := fun x ↦ by
    have hp : 0 < (T x).1 := hTe x ▸ hpos x
    refine ⟨⟨fun h0 ↦ hp.ne' (congrArg Prod.fst (h0 : T x = 0)), ?_⟩, ?_⟩
    · change field g u x (T x) (T x) ≤ 0
      rw [hTw x x.2]; linarith
    · change field g u x (σ.field x : ℝ × F) (T x) < 0
      rw [(h.lorentz x x.2).symm, hTw x x.2]; linarith [hσ x]
  have hcaus := ambientCausality_isCausal hs hσ
  exact TimeOrientation.inextensibleNestedOn_of_curveNestedOn
    ((Metric.ofFormOn_isCkMetric_iff _ _ _ 2).2 hf) hTc hF
    (fun x y h h' ↦ hcaus (σ.ambientCausality.le_mono le_top h) (σ.ambientCausality.le_mono le_top h'))
    (curveNestedOn_minkowski hs hσ)
#print axioms probe_inextensibleNestedOn
end Lorentz.Quasilinear
