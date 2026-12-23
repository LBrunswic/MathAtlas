---
id: 0384
title: "The smooth structure of an E≥0-manifold comes from the coordinates of its models, not from its flat charts"
kind: fact
created: 2026-12-23
---
`Causal.SingularSmooth.exists_smooth_structure` (`Causal.Remarks.SingularSmooth`): the charts into `E_κ` read in
`(t, r e^(2πiθ/κ))`, into `E₀` read in `(τ, r e^(iθ))`, and the flat charts of `Reg M`, generate one real-analytic
structure. These are the coordinates of `ℝ³` in which brunswic2021cauchy defines the models (`BTZ_1.tex:267–268`).

The flat charts of `Reg M` do not determine it: `(t + |z|, z)` gives another structure with the same flat charts, the same
closed singular lines and smooth a.e. isomorphisms (`exists_two_smooth_structures`). Name the model coordinates in every
smooth statement; look in the paper cited for how it defines the model before calling a structure unspecified.

Technique: to put charts in `contDiffGroupoid` without computing inverses, show that near each point the two coordinate
maps are analytic functions of each other (`CompatAt`, `symm_trans_mem_contDiffGroupoid`); the relation is symmetric and
transitive, and a branch of `log(u/u₀)` crosses the seam of the angle.

`smoothStructure` is a definition, not an instance: state with the `ChartedSpace` as an explicit argument.
