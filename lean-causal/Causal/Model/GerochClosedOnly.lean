import Causal.GerochClosedOnly
import Causal.Splitting
import Causal.Flat.GerochFlat
import Causal.Remarks.Tarentin

/-!
# Instances of the generalised Geroch theorem: Minkowski space and the lightlike line

Programme target T-abs-geroch-closed-only: `Causal.Causality.geroch_of_locallyClosedLe` applied twice.
A model module: no module of the ETT layer may import it. **No label is marked.**

* `minkowski_geroch_of_locallyClosedLe`: `𝐌^{1,d}`, every `d`, with the Cauchy surface `{t = 0}`.
* `lightlikeLine_geroch_of_locallyClosedLe`: the lightlike line, where `≪` is empty, so that no
  hypothesis on chronological cones is hidden in the theorem.

## SCOPE (disclosed)

* Both spacetimes are known to be globally hyperbolic by a direct proof: what is checked is that the
  hypotheses hold together. In both, local causal closedness comes from the formula for `≤_M`, strong
  causality from small diamonds, and the Cauchy surface (`{t = 0}`, `{0}`) is given, not taken from the
  theorem. Global hyperbolicity is still used in two inputs: the measures on Minkowski space
  (`Flat.minkowski_admissible_pair`), and the proof that `{0}` is a Cauchy surface, through the strong
  causality of the timelike line (`timelikeLine_stronglyCausal`).
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Topology TopologicalSpace MeasureTheory Causality

theorem minkowski_locallyClosedLe {d : ℕ} : (minkowski d).LocallyClosedLe := by
  refine locallyClosedLe_of_isClosed_le ?_
  simp only [minkowski_le_top_iff]
  exact isClosed_le (by fun_prop) (by fun_prop)

/-- **Minkowski space has every hypothesis of `theo:geroch`**, and a Cauchy surface. -/
theorem minkowski_geroch_of_locallyClosedLe {d : ℕ} :
    (minkowski d).IsCauchySurface (minkowskiSlice d 0) ∧
    List.TFAE [(minkowski d).GloballyHyperbolic,
      ∃ T : Minkowski d → ℝ, (minkowski d).IsCauchyTimeFunction T ∧
        ∀ x y, (minkowski d).le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set (Minkowski d), (minkowski d).IsCauchySurface S] := by
  obtain ⟨μ, hm, hp⟩ := Flat.minkowski_admissible_pair d
  exact ⟨minkowski_isCauchySurface_slice 0,
    geroch_of_locallyClosedLe minkowski_tarentin minkowski_causallyArcConnected
      minkowski_stronglyCausal (fun _ => staticCausality.Jminus_ne_singleton _)
      (fun _ => staticCausality.Jplus_ne_singleton _) hp hm minkowski_locallyClosedLe⟩

theorem lightlikeLine_locallyClosedLe : lightlikeLine.LocallyClosedLe := by
  refine locallyClosedLe_of_isClosed_le ?_
  simp only [lightlikeLine_le_top]
  exact isClosed_le continuous_fst continuous_snd

/-- The lightlike line is strongly causal: the diamonds `[x - ε, x + ε]`. -/
theorem lightlikeLine_stronglyCausal : lightlikeLine.StronglyCausal := by
  intro x N hN
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hN
  rw [Real.closedBall_eq_Icc] at hball
  have hd : lightlikeLine.diamond ⊤ (x - ε) (x + ε) = Icc (x - ε) (x + ε) := by
    rw [diamond, lightlikeLine_Jminus_top, lightlikeLine_Jplus_top, inter_comm, Ici_inter_Iic]
  exact ⟨_, hd ▸ Icc_mem_nhds (by linarith) (by linarith), hd.trans_subset hball,
    causallyConvexIn_diamond⟩

/-- **The lightlike line has every hypothesis of `theo:geroch`**, the Cauchy surface `{0}`, and `≪`
empty. -/
theorem lightlikeLine_geroch_of_locallyClosedLe :
    (∀ x y, ¬ lightlikeLine.lt ⊤ x y) ∧ lightlikeLine.IsCauchySurface ({0} : Set ℝ) ∧
    List.TFAE [lightlikeLine.GloballyHyperbolic,
      ∃ T : ℝ → ℝ, lightlikeLine.IsCauchyTimeFunction T ∧
        ∀ x y, lightlikeLine.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set ℝ, lightlikeLine.IsCauchySurface S] := by
  have h := geroch_of_locallyClosedLe lightlikeLine_tarentin lightlikeLine_causallyArcConnected
    lightlikeLine_stronglyCausal
    (fun p h => by
      have : p - 1 ∈ lightlikeLine.Jminus ⊤ {p} := by rw [lightlikeLine_Jminus_top]; simp
      rw [h] at this; simp at this)
    (fun p h => by
      have : p + 1 ∈ lightlikeLine.Jplus ⊤ {p} := by rw [lightlikeLine_Jplus_top]; simp
      rw [h] at this; simp at this)
    lightlikeLine_admissible_past_and_future.2 lightlikeLine_admissible_past_and_future.1
    lightlikeLine_locallyClosedLe
  exact ⟨fun x y h => by simp at h, lightlikeLine_isCauchySurface_zero, h⟩

end Causal
