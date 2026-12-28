---
id: 1355
title: Discreteness and hyperbolicity of a concrete free group in SL(2, ℝ): generators in an order of a division quaternion algebra
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-holonomy. GX.Pants in GX/BBS/HolonomyPair.lean. With the entries given by integers in the order of (2, 3) over ℚ, a bound on the matrices leaves finitely many elements, and |tr| ≤ 2 forces 2x² + 3y² = 6z², so ± the identity, by descent modulo 3 (GX.Pants.descent, GX.Pants.four_lt). Ping-pong (GX.Pants.word) is needed only for freeness and for the side of the axes. The three boundary loops of the pair of pants are a, b, ab⁻¹, not ab: check the sign, tr a · tr b · tr(third) < 0.
