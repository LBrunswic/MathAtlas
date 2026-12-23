---
id: 0070
title: "Homotopies of timelike curves by a change of time and convex combinations; the Schwarzschild exterior in the tortoise coordinate"
kind: pattern
created: 2026-12-23
---
- Change the parameter of a timelike curve: `TimeOrientation.timelikeHomotopic_comp_time`, any spacetime. Give a lower bound on the rate, `κ (t - s) ≤ h t - h s`, not on the derivative. To take a component as parameter: `exists_inverse_time` on the normalised component. If only the sign of its one-sided derivatives is known, `exists_rate_of_deriv_pos` (`Lorentz/InteriorOneConnected.lean`) gives the rate.
- To show that a spacetime is future one-connected: give both curves the same clock component, then take convex combinations of the others, on common pieces (scheme of `timelikeHomotopic_of_snd_eq`). It needs the cone convex in the remaining coordinates.
- Exterior, `(t, ρ, φ)`, `ρ = r^*(r)`: `radius`, `ofTort`, `isTimelikeSegment_ofTort_iff`: `ρ′² + (f φ′)² < t′²`; clock φ, or φ = 0; `f = optRadius` is convex (`convexOn_optRadius`), and `cone_convex` does the algebra. Interior: clock r, and the convexity of x² is enough.
- From `B × S^n` to `B × ℝ`: `WarpedProduct.timelikeHomotopic_of_line` gives an angle that increases at a rate ≥ κ φ; `isFutureOneConnected_of_line` if the line case is known for all curves.
- With `[Fact (0 < m)]` give `(d := d) (m := m)` to the lemmas on `rPlus`: the instance is stuck on a metavariable otherwise.
