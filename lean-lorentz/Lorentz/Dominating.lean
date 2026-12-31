import Lorentz.Dominating.Form
import Lorentz.Dominating.System
import Lorentz.Dominating.Normed
import Lorentz.Dominating.Transport
import Lorentz.Dominating.Examples
import Lorentz.Dominating.Wave
import Lorentz.Dominating.Slab
import Lorentz.Dominating.LinearWave

/-!
# The energy current is causal: a causality which dominates a system, from its coefficients

Target `T-loc-dominating-energy` (`programme/roadmap.toml`, DEC-386). **No label is marked**: no label of `ETT.tex`. Lecture notes: `lectures/ett/16-dominating.tex`, sections « The energy
current », « On a slab », « Unknown solutions »; `thm:linear-waves` is in `lectures/ett/15-determination.tex`. This module imports the others, and has no declaration.

A causality dominates an equation at a solution `u` if `u` is determined by the past and by the future for it (`Causal.Causality.Dominates`). For a symmetric first order system it is
enough that the energy currents of `u` are in the cones.

| the text | theorem | file |
|---|---|---|
| `def:energy-current` | `SymmetricSystem`, `SymmetricSystem.energyCurrent` | `System` |
| `thm:energy` | **`SymmetricSystem.dominates`**; `FormSystem.dominates` (the analysis); `dominates_of_isSymmetrization` | `System`, `Form` |
| `prop:several` | `SymmetricSystem.energyCurrent_mem_of_isCompl`, `SymmetricSystem.dominates_of_isCompl` | `System` |
| `cor:states` | `SymmetricSystem.dominates_of_states` | `System` |
| `ex:energy-cones` (a) | `transport_dominates`, `flow_dominates`, `flowOn_dominates_ode` | `Transport` |
| `ex:energy-cones` (b) | `lightCone_dominates_waveEquation`, `waveForm_mem_iff`; `dominates_waveEquation_iff` | `Wave` |
| `thm:slab` (3) | **`eq_of_speed_le_manifoldSlab`**; `eq_of_speed_le_normedSlab` | `Slab` |
| `thm:linear-waves` | **`Lorentz.coneCausality_dominates_linearWaveEquation`** | `LinearWave` |

`Normed` has the systems on an open set of a normed space, and `Examples` the instances: Burgers' equation, a symmetrizer which is not constant, two coupled fields.

## Hypothesis checklist

Each file has its own. Common to all: `M` of class `C^∞`, of finite dimension, Hausdorff and σ-compact, and a closed cone field without full fibre, as in the text.

## SCOPE (disclosed)

* Uniqueness only: no existence theorem.
* The namespace is `SymmetricHyperbolic`, that of `Lorentz.HyperbolicSystem`, and `Lorentz` for `LinearWave`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
