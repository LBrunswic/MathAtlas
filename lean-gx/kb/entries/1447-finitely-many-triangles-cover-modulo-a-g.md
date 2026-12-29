---
id: 1447
title: Finitely many triangles cover ℋ modulo a group: count them with signs (GX.SignedCount)
kind: pattern
created: 2026-12-29
---
Found by T-btz-surj-signed-count. GX/BTZ/SignedCount.lean. To show that the translates of finitely many triangles cover ℋ, ideal vertices allowed, no triangulation and no fundamental domain is needed. (1) Points and ideal points are vectors of 𝕄, a triangle is the cone over it, its sign that of GX.vol3. (2) Give a SidePairing: for each side an element of Γ that sends it, reversed, to another side, up to a positive factor at each end. (3) LocFin: locFin_orbit, then locFin_of_proper, which asks that Γ be proper on ℋ and that the orbit of each light-like vertex, as a vector, have heights ≥ m > 0; no horoball. (4) exists_degree_orbit: the count is a constant d off the sides, and if d ≠ 0 the translates cover. (5) d is read near a cusp by count_comp and strip_count, or by count_ne_zero_of_sign when all the triangles have one orientation. The count is a finsum: without LocFin it may mean nothing. exists_coeff_bound bounds a coefficient for a given height only; for a vertex in ℋ the coefficient of a point of ℋ is at most 1.
