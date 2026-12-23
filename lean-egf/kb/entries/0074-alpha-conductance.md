---
id: 0074
title: Edge-symmetric conductances: an explicit reversible invariant measure and the gap 1 - (a/A)(1 - r), the softmax form
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-conductance (EGF/Alpha/Conductance.lean) and its audit (AUDIT-1 minor).
- Conductance weights: lambda-hat is explicit and reversible; Mathlib's Kernel.IsReversible gives IsReversibleL2 through the swap of the composition product; for a self-adjoint transfer the density comparison is linear (1 - (kappa/M)(1 - r)), with sumForm = 2|f|^2 - dirForm for the bottom of the spectrum.
