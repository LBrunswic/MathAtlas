---
id: 1257
title: A recursion whose steps live in charts with different base spaces: CauchySmoothing.Box and exists_steps
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-cauchy-smooth. GX/Lorentz/CauchySmoothing.lean. Put each step in a structure on M (support, marks, and one clause « for every surface with sides that respects the marks there is a next homeomorphism ») that hides the base space of the chart; then run the recursion on the homeomorphism already built. exists_steps gives the sequence from « from each h with Inv k h there is a next step ».
