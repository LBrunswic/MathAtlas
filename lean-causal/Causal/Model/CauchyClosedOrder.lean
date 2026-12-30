import Causal.CauchyClosedOrder
import Causal.Splitting
import Causal.Remarks.Tarentin

/-!
# Instances of « a Cauchy surface closes the causal relation »

Programme target T-abs-cauchy-closed-order: `Causal.CauchyClosedOrder` on Minkowski space and on the
lightlike line. A model module: no module of the ETT layer may import it. **No label is marked.**

* `minkowski_of_isCauchySurface`: on `𝐌^{1,d}`, every Cauchy surface gives strong causality and global
  hyperbolicity; `minkowski_isCauchySurface_slice` gives one.
* `lightlikeLine_of_isCauchySurface`: the same on the lightlike line, where `≪` is empty.

## SCOPE (disclosed)

* Both conclusions are known by direct proofs. What is checked is that the hypotheses hold together;
  none is taken here from strong causality or global hyperbolicity. The library's proof that `{t = 0}`
  is a Cauchy surface uses strong causality.
* No `sorry`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set Causality

/-- Minkowski space, every dimension. -/
theorem minkowski_of_isCauchySurface {d : ℕ} {S : Set (Minkowski d)}
    (hS : (minkowski d).IsCauchySurface S) :
    (minkowski d).StronglyCausal ∧ (minkowski d).GloballyHyperbolic := by
  have hL : (minkowski d).LocalLimitsLe := by
    refine (locallyClosedLe_of_isClosed_le ?_).localLimitsLe
    simp only [minkowski_le_top_iff]
    exact isClosed_le (by fun_prop) (by fun_prop)
  exact ⟨hS.stronglyCausal_of_localLimitsLe minkowski_tarentin minkowski_causallyArcConnected
      minkowski_isCausal hL,
    hS.globallyHyperbolic_of_localLimitsLe minkowski_tarentin minkowski_causallyArcConnected
      minkowski_isCausal hL⟩

/-- The lightlike line, where `≪` is empty. -/
theorem lightlikeLine_of_isCauchySurface {S : Set ℝ} (hS : lightlikeLine.IsCauchySurface S) :
    lightlikeLine.StronglyCausal ∧ lightlikeLine.GloballyHyperbolic := by
  have hL : lightlikeLine.LocalLimitsLe := by
    refine (locallyClosedLe_of_isClosed_le ?_).localLimitsLe
    simp only [lightlikeLine_le_top]
    exact isClosed_le continuous_fst continuous_snd
  exact ⟨hS.stronglyCausal_of_localLimitsLe lightlikeLine_tarentin
      lightlikeLine_causallyArcConnected lightlikeLine_isCausal hL,
    hS.globallyHyperbolic_of_localLimitsLe lightlikeLine_tarentin
      lightlikeLine_causallyArcConnected lightlikeLine_isCausal hL⟩

end Causal
