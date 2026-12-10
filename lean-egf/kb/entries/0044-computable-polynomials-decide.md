---
id: 0044
title: Computing with polynomials at this pin: list presentations, decide +kernel, MvPolynomial
kind: pitfall
created: 2026-12-10
---
Found by T-egf-sg-sphere-moments.
- Computation at this pin: MvPolynomial is noncomputable (AddMonoidAlgebra.semiring), so #eval needs a list presentation plus an adequacy theorem (EGF.sphereMeanTerms, EGF.sphereMean_termsPoly). On ℚ, plain `decide` gets stuck on Rat.mul and `rfl` fails with Mathlib imported: use `decide +kernel` (no extra axiom) for checks, and `#guard` for compiled evaluation that prints nothing on success.
- MvPolynomial pitfalls: Finsupp.sum_smul_index does not apply to MvPolynomial's smul (instance mismatch): prove linearity by MvPolynomial.induction_on' (monomial / add). eval of bind₁: eval₂Hom_bind₁ then simp only [coe_eval₂Hom]; eval_rotPoly is the RingHom.id case of eval_map_rotPoly (simpa). An orthogonal matrix gives a LinearIsometryEquiv as rotLIE does (EGF.orthLIE: Unitary.linearIsometryEquiv ⟨toEuclideanCLM A, Unitary.map_mem _ hA⟩), and ofLp of its value is A *ᵥ ofLp x by rfl.
- To rewrite π as √π² in a goal containing √π, `set t := √Real.pi` first: rw would also rewrite the π under the square root.
