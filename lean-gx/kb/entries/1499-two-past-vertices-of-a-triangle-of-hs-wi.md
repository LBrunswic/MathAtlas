---
id: 1499
title: Two past vertices of a triangle of HS² with their angles: the whole triangle in the frame (v₂, e, n₀), and the third vertex without normalisation (GX.PairTable.IsPairTriangle.coordinates, vertex, table)
kind: pattern
created: 2027-01-02
---
Found by T-gx-two-particle-table. GX/BBS/PairTable.lean. IsPairTriangle T β₁ β₂ η asks nothing of v₀. gram: −⟨n₁|n₂⟩ = Δ, for every sign of ⟨v₀|v₀⟩; it contains the law of cosines of HypTriangle, HSTriangle and GottHole.HoleTriangle. vertex: ⟨v₀|v₀⟩ = k(Δ² − 1), ⟨v₀|v₂⟩ = −k′(cosh η sin β₁ cos β₂ + cos β₁ sin β₂), k, k′ > 0. time_sign: a causal vector x ≠ 0 is future iff ⟨x|v⟩ > 0, v past time-like. scale replaces v₀ by c v₀. To send one triangle to another with the same data: F.toLin.symm.trans F′.toLin for two orthonormal frames (GX.IsOrthoFrame2).
