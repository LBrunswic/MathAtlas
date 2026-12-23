---
id: 0079
title: "The last step of a proof by contradiction cut into targets, and finitely many symmetries"
kind: pattern
created: 2026-12-23
---
- The final file imports the steps and never a consumer of the theorem. If a consumer already states the theorem as a hypothesis (`InteriorNotExtends`), prove the printed statement and let it unfold; a lemma with the consumer's name in the final file makes an import cycle as soon as the consumer uses the theorem.
- The two halves of a contradiction must be about the same term. In `InteriorExit.not_stepOneChart` one record `R : StepData d m` comes with `diam_s = ⊤`, and Step 3 bounds `((intTime d m).restrict R.region).spacelikeDiam` for that `R`.
- To check that the theorem is not empty, drop one hypothesis at a time and exhibit the rest: `exists_interior_extends` (all but r → 0).
- A compact group that acts on an open set N: `restrictMap` of the global isometry (`StepData.rot`), then `exists_finset_forall_mem` on the orbit space, here the sphere, with the subtype of the group elements as index (`StepData.exists_finite_rotations`).
