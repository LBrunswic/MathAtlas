---
id: 1201
title: A de Sitter annulus is the strip x − 1 < y < x modulo its holonomy: AnnulusNormalForm.annulus_normal_form, exists_form
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-annulus-normal-form. GX/BBS/HSAnnulusNormalForm.lean. Hypotheses: a compact singular HS-surface, no photon of degree ≥ 4, T a de Sitter region without singular point nor closed causal curve, no isolated photon in frontier T, Z a circle of photons of sign b beside T. For every de Sitter-side pair (E, D) of Z, D is a homeomorphism of ℝ, D (a + 1) = f (D a) for exactly one f ∈ G̃, and IsAnnulusForm gives Ψ from the closed strip x − 1 ≤ y ≤ x onto closure T, a local homeomorphism for the subspace topologies, with Ψ w = Ψ w′ iff w′ = (fⁿ x, fⁿ y), read in every chart as G • labelPt b. If both circles are given (DeSitterSide.Hyps for Z, b and Z′, !b) use exists_form, which asks nothing on isolated photons. Light-like points on the circles are allowed; at such a point there is no chart, so reads says nothing there. The two ends on Z do not determine the point when f y can be in the window with y (cone angle < 2π): use the labels (x, y). labelPt_apply: g ∈ G̃ acts on the labels as lor g on HS²; a map of annuli with holonomies f and g f g⁻¹ is (x, y) ↦ (g x, g y), and only fields of IsAnnulusForm are needed for it.
