---
id: 1085
title: No closed causal curve on a quotient whose time function is multi-valued: lift locally, then monotone_of_local (LeafExtended.Parabolic)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-trapped-extended. not_hasCCC_of_lexTime asks the second function to be monotone over the whole source of each chart, which can fail on a quotient, where the source can be disconnected. Instead lift the causal curve near each parameter to a curve ordered by DSLe (Parabolic.exists_lift), and use monotone_of_local with eq_of_monotone_periodic. Example: Ω = dS² minus one isotropic line, P = parab (1/2). w = t − x is invariant and phi = (t + x)/(1 − y) = −(y + 1)/(t − x) is translated by 1. By Dom.step, along the causal order w does not decrease, and where it is constant the points are equal if w ≠ 0 and ordered by phi if w = 0. So a closed causal curve of Ω/⟨P⟩ lies in the closed leaf w = 0; with one point of that leaf declared singular there is none, the fractional part of phi being a time function on the rest.
