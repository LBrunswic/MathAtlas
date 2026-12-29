---
id: 1440
title: The quotient of the domain of dependence of an invariant (CC′) surface, with no loxodromic element: GX.DomainQuotient
kind: pattern
created: 2026-12-29
---
Found by T-btz-surj-domain-quotient. GX/BTZ/DomainQuotient.lean, in 𝐌ⁿ. From Causal.Flat.CCAction Γ S alone: D(S) is open and convex, Γ∖D(S) is globally hyperbolic and Γ∖S is an acausal Cauchy surface of it (quotient_dependenceDomain). It is smaller than the Ω(S) of Causal.Flat.Lox.bcor_loxo_proper_both, which asks a loxodromic element and does not say that Γ∖S is a Cauchy surface. (1) z ∈ D(S) if and only if for each null (1, u) the surface has points strictly on both sides of the null hyperplane through z (mem_domOpens_iff); openness, convexity and « D(S) is a future set » are read on it. (2) State the results for a given projection π with IsQuotProj, not for the constructed quotient: exists_isometry carries them from one model to another. (3) π p ≤ π q if and only if p ≤ γq for some γ (le_iff). (4) A torsion-free Fuchsian lattice with cusps, ready for use: Causal.Flat.gamma4 0, level 4, ccAction_gamma4; by hand index 24 in PSL₂(ℤ), six cusps, genus 0. (5) That Γ∖S is smooth when S is: compiled in lean-gx/campaign/T-btz-surj-domain-quotient/AUDIT-1.json, compiled_probe.
