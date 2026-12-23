# robertson2024resistance — Resistance Distance and Linearized Optimal Transport on Graphs

Sawyer Jack Robertson, Zhengchao Wan, Alexander Cloninger
arXiv preprint · arXiv:2404.15261 (archived text: **v4, 7 Apr 2026**; v1–v3 were titled "All You Need is Resistance") · `pdf/robertson2024resistance.pdf`

**Tier: T3** — `preprint_only`; complete proofs, elementary and consistent with levin2008markov Thm 9.10 (`consensus`).
**Relevance: 3** — Q12 (a), the length: W₁ as a minimal ℓ¹ flow (Beckmann), the ℓ² version as resistance between measures = squared Ḣ⁻¹ norm.
**Read:** §1, §3.1–§3.2 (Thms 3.4–3.10, Cor. 3.11), the λ₂ estimate of §2; the rest skimmed.

## Summary
Linearizes Maas's discrete transport distance and studies R(µ, ν) = (µ − ν)ᵀL†(µ − ν), a resistance distance between probability measures, by Beckmann, Benamou–Brenier, Sobolev, spanning-forest and hitting-time formulas.

## Key points
- [V] **Beckmann (36)**: W₁ is the least weighted ℓ¹ norm of a flow with divergence µ − ν, by linear programming duality. Their edge lengths are the weights w_xy.
- [P] **Thm 3.4**: R(µ, ν) is the least energy Σ|J|²/w among flows with divergence µ − ν: Thomson's principle for measures.
- [P] **Thm 1.5 (3)**: R(µ, ν) = ‖µ − ν‖²_{Ḣ⁻¹}.
- [V] hᵀL†h ≤ λ₂⁻¹‖h‖₂² (§2, proof): the spectral-gap step.
- [D] **These three plus Cauchy–Schwarz give the programme's bound**: ‖J‖₁ ≤ √(Σw)·√R ≤ √(Σw/λ₂)‖h‖₂. The paper does not combine them into a W₁ bound in the parts read; it does state a bound on R by access times (Cor. 3.11).
- [P] Access time H(µ, ν): the least mean length of a stopping rule of the **fixed** walk (Def. 3.8); compared with R in Cor. 3.11.

## Verified quotes
> "In the setting p = 1, the Wasserstein distance admits several equivalent characterizations, including the so-called Beckmann formulation" — §3.1

> "can be proved by two applications of strong duality for linear programs" — §3.1

> "RV0 , we have h⊤ L†w(µ) h ≤ λ2 (Lw(µ) )−1 ∥h∥22" — §2

> "An extension of this sort appears to have been first mentioned in passing in [37] but to the best of these authors’ knowledge has not attracted deeper scrutiny in the literature." — §1

> "H(µ, ν) is the minimum mean length of walks that originate with distribution µ and terminate according to a stopping rule that achieves distribution ν at stopping time." — §3.2

> "which can be viewed as a form of resistance distance between probability measures" — p. 1, abstract

## Methods and evidence
- Finite connected weighted graphs.

## Limitations and caveats
- No sampling by the minimizing flow; finite graphs only.

## Contradictions and tensions
- Consistent with [[beveridge2010exit]] and [[choi2018hitting]] on access times.
- The access time concerns a fixed kernel; the Beckmann cost lets the kernel depend on the state. The two must not be confused (round 5 treats the first).

## Open questions
- A measured-group-action version of Thm 1.5: not found.

## Leads for next round
- term: p-Beckmann distance; resistance distance between measures
- cited: Maas 2011; Lovász–Winkler
