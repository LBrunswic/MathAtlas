---
id: 0104
title: "Dimension `1 + 1`: null coordinates for a fibre of dimension one; the circle in the punctured plane"
kind: pattern
created: 2026-12-24
---
- `IsNullModel`: give functions `T` and `v` on an open set of a vector space of dimension two, by their differentials, and the fibre moved by an angle. `IsNullModel.not_isPastCkInextendible` does the rest for every `a → 0`.
- `ℝ × S¹` is the punctured plane by `(T, q) ↦ e^T q`: the metric of the extension is then a function on an open set of a vector space (`Metric.ofFormOn`), and no bundle is needed. `T = log |X|`, `dRadius`, `dAngle`.
- Compute in `EuclideanSpace ℝ (Fin (1 + 1))` in the coordinates (`inner_plane`, `inner_quarter`), and derive a map of several variables along a line, by `HasDerivAt.unique`, rather than its Fréchet derivative.
- A form `A dv² - B (dT dv + dv dT) + C dT²` is Lorentzian when `A C < B²` and `A > 0`, or for `(0, 1, 0)` (`isLorentzForm_nullForm`).
- `Plane`, `rot`, `quarter`, `spiral`, `nullForm` are names in `Lorentz.WarpedProduct`; `Schwarzschild` has a `nullForm` of its own.
