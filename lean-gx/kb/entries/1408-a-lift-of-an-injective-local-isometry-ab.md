---
id: 1408
title: A lift of an injective local isometry about a cone axis: use the injectivity on turns, not the type of the holonomy; GX.IsomStrong.local_form asks nothing at the axis
kind: pattern
created: 2026-12-29
---
Found by T-btz-isom-strong-family. GX/BTZ/IsomStrong.lean. For an injective E-morphism F from the regular part of a neighbourhood of one singular point of E_α, α ≠ 2π, into any E_β: α = β and F is a rotation-translation on an open set (local_form); on reg(U), U connected, everywhere (btzprop_isom_strong). GX.cyl_lift gives D_β L = g D_α on a box of log-polar coordinates and one deck element k for a turn by α; it asks nothing at the axis, but its target must have Reg = {r > 0}, so β = 2π goes through the global chart GX.IsomFamily.devTwoPi and Liouville (twoPi_false). To see whether L closes up, turn by 2π, by α and by β and use the injectivity: at the angles 2πm, m ≥ 2, the holonomy is trivial and separates nothing (lift_period_false). If g sends the full box off the axis of E_β, its image is convex, a linear form is negative on it, and the angle of L cannot go half a turn (lift_two_pi_of_avoid). GX.IsomStrong.IsEMorphism is an E-morphism everywhere, and for a source without singular point the same as an a.e. one that is a local homeomorphism.
