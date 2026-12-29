---
id: 1404
title: The surgery of BBS § 7.2 backwards for every M̂, slab included, no slice given: GX.SurgeryEvery.example_every
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s7-example-every. GX/BBS/SurgeryEvery.lean. The definition of the surgery (l.3053–3059) asks for the retract and the space-like boundary in the spacetime without interaction, not in M̂, and the proposition says « a subset »: so example_slab is applied to a small ball W ∋ p₀, which has a slice ≃ₜ ℂ through p₀ (exists_ball_slice). M′ is then small and its frontier is known in W only (compact_of_closed: no slice of a small M′ is closed in M̂). For a large M′: GX.SurgerySlab.example_slab with a slice of M̂; example_slab_closed if S₀ is closed in M̂ and acausal in some open W ⊇ S₀ only, M̂ perhaps with closed time-like curves; GX.SurgeryCylindrical.example_surgery_cylindrical_both with no slice and no slab. For any open W with a slice: example_slab_open.
