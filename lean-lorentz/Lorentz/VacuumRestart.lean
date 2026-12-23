import Lorentz.VacuumRestart.SmallDevelopment
import Lorentz.VacuumRestart.Foot
import Lorentz.VacuumRestart.LocalUniqueness
import Lorentz.VacuumRestart.Restart
import Lorentz.VacuumRestart.Structure
import Lorentz.VacuumRestart.Flat
import Lorentz.VacuumRestart.Examples

/-!
# The restart at a corresponding boundary point, for a class of metrics with local uniqueness

Target T-loc-vacuum-restart (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked in these files.
Sbierski (arXiv:1309.7591), Thm 3.6, with Thm 2.6 as a named hypothesis on a class of metrics; for `Ric = 0` it is proved in
`Lorentz/VacuumUniqueness/Local.lean`.

| module | what |
|---|---|
| `SmallDevelopment` | near a point of a spacelike slice, small globally hyperbolic open sets with the slice as a Cauchy surface |
| `Foot` | two maps with the same first jet at the foot of a geodesic; the foot on the slice |
| `LocalUniqueness` | **the named hypothesis `LocalUniqueness E K P`**, its form near one point |
| `Restart` | **Theorem 3.6** and the restart, for the Cauchy surfaces of the timelike curves and for those of ETT |
| `Structure` | the time reversal of a `LorentzStructure`; **the fields `restart_future`, `restart_past`** for structures in the class |
| `Flat` | **`LocalUniqueness` holds for flat metrics** |
| `Examples` | Theorem 3.6 for flat metrics; a boost of a half-plane; `LocalUniqueness` is false for all smooth metrics, in dimension two |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
