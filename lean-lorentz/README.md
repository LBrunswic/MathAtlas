# lean-lorentz — Lorentzian manifolds on mathlib's manifolds

Layer 3 of the ETT programme (DEC-147, DEC-307): Lorentzian metrics of any regularity from C⁰ to
smooth (DEC-310), the causality of their curves, exponential maps, and the localisation properties
that lean-causal's abstract theorems take as hypotheses. A strict library `Lorentz` and a scaffold
library `LorentzScaffold`, Lean `v4.31.0`, mathlib `fabf563a` (the hub's pin, `hub.toml`), and
lean-causal pinned by commit in `lakefile.toml`.

    python3 ../tools/dropbox_ignore.py                   # once, BEFORE any build: .lake must never sync
    taskset -c 0-11 lake build LorentzScaffold.<Module>  # one module — the iteration loop
    make check                                           # strict build, scaffold build, import gate, sorry count, axiom sweep

Read `docs/DESIGN.md` (the representation) before stating anything, and `docs/CAMPAIGN.md` (the
protocol) before writing a file.

| module | what |
|---|---|
| `Lorentz.Metric` | `Metric`, its regularity classes, `TimeOrientation`, timelike and causal vectors |
| `Lorentz.Curves` | C¹ arcs, `TimeOrientation.precausality` with axioms (a), (b), (c) |
| `Lorentz.Minkowski` | Minkowski space `ℝ × F`, the first instance |
| `Lorentz.MetricCausality` | `TimeOrientation.causality`: `≪` is open, the precausality glues, causally arc-connected, for a continuous metric; the light cone of Minkowski space |
| `Lorentz.MetricRegularity` | locally Lipschitz does not depend on the chart on a C² manifold; C¹ implies Lipschitz; orientations with the same cones |
| `Lorentz.OdeDependence.*` | pure analysis: the maximal flow of a C^n field on a Banach space is C^n jointly in time and initial point; variational equation (namespace `ODE`, stated as mathlib would) |

## Conventions

- **Strict and scaffold.** `Lorentz/` is `warningAsError`: no `sorry`, no warning.
  `scaffold/LorentzScaffold/` allows tagged `sorry -- SORRY(<label>): <obstruction>`; graduation into
  `Lorentz/` is a file move, by the master session only.
- **Weakest regularity.** State a theorem for a continuous metric unless its proof uses more.
- **Ladder properties by name.** A localisation property is an instance of lean-causal's definition
  (`Causal.Causality.PushUp`, …), never a restatement.
- **Names.** Namespace `Lorentz`. lean-causal has a namespace `Causal.Lorentz`: do not `open Causal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml` and `lake-manifest.json`.
