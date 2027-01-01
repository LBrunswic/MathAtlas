import Lorentz.OsgoodDuality.Statement
import Lorentz.OsgoodDuality.Scale
import Lorentz.OsgoodDuality.MollifyTime
import Lorentz.OsgoodDuality.LinearOde
import Lorentz.OsgoodDuality.Galerkin
import Lorentz.OsgoodDuality.Energy
import Lorentz.OsgoodDuality.Reduction
import Lorentz.OsgoodDuality.Pairing
import Lorentz.OsgoodDuality.TimeApprox
import Lorentz.OsgoodDuality.Main
import Lorentz.OsgoodDuality.Examples

/-!
# Uniqueness for second order hyperbolic equations under Osgood's condition in time

Programme target `T-lor-osgood-duality`. Abstract Hilbert space form; no manifold and no metric. No label is marked.

| file | what |
|---|---|
| `Statement` | the setting: `Coefficients`, `IsWeakSolution`, `IsEnergyLimit`, `LowerOrder`, `IsWeakSolutionLower`, and the dictionary with the wave equation |
| `Scale` | `exists_scale`: the scale `δ` with `K ω(δ) ≤ δ'`, `0 < δ ≤ r`, from Osgood's condition |
| `MollifyTime` | `movingMean`: the mean in time on a segment of length `δ t`; its derivative is at most `(1 + |δ'|) ω(δ)/δ` |
| `LinearOde` | global solutions of linear differential equations with continuous coefficients |
| `Galerkin` | the backward dual problem in finite dimension |
| `Energy` | the energy estimate, with the loss `(r/δ)^{1/2}` and a constant independent of the dimension |
| `Reduction`, `Pairing` | the weak equation for curves with values in a finite dimensional space; the pairing |
| `TimeApprox` | the term of order zero, only bounded and measurable in time |
| `Main` | **`ae_eq_zero`**, **`ae_eq_zero_lower`** |
| `Examples` | coefficients which are not Lipschitz, with one and with infinitely many degrees of freedom; `IsEnergyLimit` cannot be removed |

## Hypothesis checklist

There is no paper: the source is the draft `campaign/T-lor-osgood-duality/HAND-0.md`, steps 1, 2', 3', redone in `HAND.md`.

| the draft | here |
|---|---|
| `ω` continuous, nondecreasing, `ω(0) = 0`, `∫₀ ds/ω = ∞` | ✓ `IsModulus ω`, `Osgood ω`; `ω` is positive after `0` |
| `|G(t,x) - G(s,x)| ≤ C ω(|t-s|)` | ✓ in the norm of the operators, `C` absorbed in `ω` |
| `G` symmetric, `G^{00} ≤ -c`, `G^{ab} ≥ c` | ⚠ weakened: the signs are asked on `J e` and on `D e` only |
| `G` continuous in `x` | ⚠ weakened: nothing is asked in `x` |
| `w ∈ H¹`, `w = 0` for `t < 0`, compact support in `x` | read as: `w, W ∈ L²(0,T; H)` and `IsEnergyLimit`, which contains `w = 0` at `t = 0` |
| weak solution | read as: `IsWeakSolution`, on the time slices; it contains the condition on the derivative in time at `t = 0`, and not `w = 0` |
| `T` small | ⚠ weakened: any `T ≥ 0` |
| `J` injective | ✓ asked; it is so for `J e = (e, 0)` |
| `w = 0` near `t = 0` | ✓ `w = 0` almost everywhere on `[0, T]` |

## SCOPE (disclosed)

* The form is abstract: the passage from functions in `L²(]0,T[ × B)` to curves in `L²(0,T; L²(B))` is the consumer's.
* The condition is sufficient. Its necessity is not claimed; in finite dimension it is not needed.
* Not covered: `b^i ∂_i w` with `b` only bounded, and the terms `∂_i (b^i w)`.
* The instances of `Examples` to which the theorem is applied have one degree of freedom; for infinitely many, `coefficients_operator` gives the hypotheses on the
  coefficients only.
* `IsWeakSolution` and `IsEnergyLimit` use the integral of Bochner, which is `0` for a function that is not integrable: they have their meaning for `w`, `W` in
  `L²(0,T; H)`, which the theorems assume.
* The modulus is exactly `ω`: a consumer with `C (ω(L s) + s)` takes this function as the modulus, and proves Osgood's condition for it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
