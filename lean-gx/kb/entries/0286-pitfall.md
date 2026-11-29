---
id: 0286
title: Pitfall
kind: pattern
created: 2026-11-29
---
Found by T-bbs-kappa-model. Pitfall: in `have h : forall p, ... kRot a p ...` with an implicit dimension, annotate `p : KAmb d`, else the statement carries a metavariable and linarith/linear_combination fail with 'contains metavariables' or 'cannot synthesize b''.
