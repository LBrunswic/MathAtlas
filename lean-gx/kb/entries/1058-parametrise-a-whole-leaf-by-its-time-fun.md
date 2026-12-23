---
id: 1058
title: Parametrise a whole leaf by its time function: PosposLeafClosure.exists_arc
kind: pattern
created: 2026-12-23
---
Found by T-bbs-pospos-leaf-closure. exists_arc needs no chart and no parametrisation of the leaf. Input: ψ : M → ℝ continuous and injective on L, any two points of L in a compact connected subset of L, Φ : M → Y continuous into a T1 space, and two points q₀, q₁ off Φ(L) such that every neighbourhood of q₀ (of q₁) contains Φ w for all w ∈ L with ψ w small (large) enough. Output: a continuous e : ℝ → Y with e 0 = q₀, e 1 = q₁, and e = Φ ∘ g on ]0, 1[, g onto L and increasing for ψ. It does not say that e is injective on [0, 1]: for that use Φ injective and q₀ ≠ q₁, as in leaf_closure. LeafArc then gives the closure, the homeomorphism from [0, 1] and the two half-leaves.
