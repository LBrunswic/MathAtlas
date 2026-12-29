---
id: 1452
title: Quotient of an open set of ũAdS₃ by one element of a one-parameter group of isometries that shifts a function
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-shift-quotients. Fill GX.ShiftQuotient.Datum (GX/BBS/AdSShiftQuotient.lean): U open, Φ_s lifts of elements of G₋₁ with Φ_s U = U, f continuous on U with f(Φ_s w) = f(w) + s. For ζ ≠ 0: construction_printed (regular Hausdorff κ-structure Datum.quot, class map a local isomorphism, {a < f ≤ a + |ζ|} meets each orbit once); with coordinates (σ, f), a Datum.Coord, orbitsHomeo : U/⟨Φ_ζ⟩ ≃ₜ S × ℝ/ζℤ; Datum.metric_of_lift gives the metric in every chart from a lifted parametrisation; Datum.isClosedCurve_orbit gives closed time-like orbits. Instances: photon (light-like c̃, E, slope), misner (|t| < y₂, |θ| < π/2, rapidity), static (space-like c̃, E). Near the space-like geodesic of record: mem_iminus_adsInstLift_iff, mem_misnerDomain_iff, misnerWedge_eq (I⁺(S₁) ∩ I⁻(S₂) is the region between S₁ and S₂). Not there: that a glued closed wedge is the quotient; for the space-like wedge see GX/BBS/AdSBTZRegularPart.lean.
