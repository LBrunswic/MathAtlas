# kontoyiannis2011geometric — Geometric ergodicity and the spectral gap of non-reversible Markov chains

Ioannis Kontoyiannis, Sean P. Meyn
Probability Theory and Related Fields 2011 (online; printed vol. 154 (2012) 327–339, as cited in [[chatterjee2025spectral]] ref. [28]) · doi:10.1007/s00440-011-0373-4 · arXiv:0906.5322 · `pdf/kontoyiannis2011geometric.pdf` — **the archived file is the arXiv v1 preprint of 29 June 2009** (footer "Draft copy May 28, 2018"), not the journal typeset version; the two were not compared.

**Tier: T1** — peer-reviewed (PTRF), short with complete proofs; its definition of the L² spectral gap and its counterexample are the standard reference (reused by chatterjee2025spectral and widely cited); caveat: read the 2009 preprint, not the journal text.
**Relevance: 2** — Q1 (which notion of "L² spectral gap", and which equivalences with exponential convergence need reversibility). Its total-variation / Lyapunov framework is vacuous for the EGF deterministic-map families (see Limitations), so only its L² statements transfer.
**Read:** full text (arXiv v1, 10 pp.)

## Summary
The paper asks whether the Hilbert space L²(π) is the right place to do spectral theory for non-reversible Markov chains on general state spaces. It defines the spectrum of the transition kernel P on L²(π) and on the weighted sup-norm space L^V_∞, and says P "admits a spectral gap" when the spectrum near the unit circle is a finite set of finite-multiplicity poles; under ψ-irreducibility and aperiodicity this means 1 is the only spectral value on the circle and it is simple. It proves: geometric ergodicity ⇔ spectral gap in L^V_∞ (any chain); geometric ergodicity ⇔ spectral gap in L² (reversible chains); an L² gap always yields a Lyapunov function for every h ∈ L²; and, using Häggström's CLT counterexample, there is a (necessarily non-reversible) geometrically ergodic chain with no L² spectral gap. The proof that an L² gap gives exponential L² decay goes through a resolvent (Cauchy-integral) bound and does not use reversibility.

## Key points
- [V] Spectrum is defined as the nonzero λ for which (Iλ − P)⁻¹ is not a bounded operator; P "admits a spectral gap" if the spectrum meets {|z| ≥ 1 − ε0} in a finite set of poles of finite multiplicity (§2).
- [V] All results assume ψ-irreducibility and aperiodicity; under these, an L² spectral gap is equivalent to 1 being the only spectral value on the unit circle, with multiplicity one; the gap size is δ2 = 1 − sup{|λ| : λ ∈ S2, λ ≠ 1} (§2, Lemma 2.1 and the paragraph after it).
- [P] Reader's reformulation: L²(π) = ℂ1 ⊕ L²₀ is a P-invariant splitting, so δ2 = 1 − r(P|L²₀). The paper's "spectral gap in L²" is therefore the **spectral-radius** notion, identical to Conze–Guivarc'h's property (SG) [[conze2013ergodicity]], and not a norm bound (§2; inference, not stated by the authors).
- [V] Proposition 1.1: a ψ-irreducible aperiodic chain is geometrically ergodic with Lyapunov function V iff P has a spectral gap in L^V_∞, with no reversibility needed (§1.1; proof §3 via [12, Prop. 4.6]).
- [V] Proposition 1.2: for **reversible** ψ-irreducible aperiodic chains, geometric ergodicity ⇔ spectral gap in L² (§1.2).
- [V] Without reversibility the forward direction survives: an L² gap implies geometric ergodicity in L² and a (V4) Lyapunov function (§1.3, citing [19][20]); Theorem 1.3 constructs, for each h ∈ L², a π-integrable Lyapunov function V_h with h ∈ L^{V_h}_∞ (§1.3, §3).
- [V] Theorem 1.4: there is a ψ-irreducible aperiodic, geometrically ergodic chain with **no spectral gap in L²**. It lives on a countable state space and is built from Häggström's chain [9] (Prop. 3.1), on which the CLT fails for some G ∈ L² (§1.3, §3).
- [V] The proof of the converse in Prop. 1.2 derives ‖Pⁿg − π(g)‖₂ ≤ b_ρ‖g‖₂ρⁿ⁺¹ from a uniform resolvent bound b_ρ on |z| = ρ. That step uses only the L² gap and no self-adjointness (§3, proof of Prop. 1.2).
- [V] Lemma 2.2: for **reversible** chains, δ2 equals both 1 − sup‖νP‖₂/‖ν‖₂ over mean-zero signed measures (a norm) and 1 − lim |||Pⁿ − 1⊗π|||₂^{1/n} (a spectral radius). The analogous spectral-radius formula for δV holds without reversibility (Lemma 2.3) (§2).
- [V] Proposition 1.6: in L^V_∞ the gap δV gives the exact exponential rate: (1/n) log‖Pⁿ(x,·) − π‖_V → log(1 − δV) (§1.4).
- [V] Proposition 1.5 (reversible): an L² gap δ2 gives ‖µPⁿ − π‖_TV ≤ ½‖µ − π‖₂(1 − δ2)ⁿ. The factor ½ is [P], read from a garbled extraction; it agrees with Roberts–Rosenthal Thm 2(iv) [[roberts1997geometric]] (§1.4).

## Verified quotes
> "arXiv:0906.5322v1 [math.PR] 29 Jun 2009" — p.1

> "A discrete-time Markov chain with values in a general state space is geometrically ergodic if and only if its transition kernel admits a spectral gap in LV∞ ." — §Abstract

> "If the chain is reversible, the same equivalence holds with L2 in place of LV∞ , but in the absence of reversibility it fails: There are (necessarily non-reversible, geometrically ergodic) chains that admit a spectral gap in LV∞ but not in L2 ." — §Abstract

> "In this paper we argue that, in the absence of reversibility, the Hilbert space framework may not be the appropriate setting for spectral analysis." — §1

> "Throughout the paper, we assume that the chain X = {X(n)} is ψ-irreducible and aperiodic" — §1

> "Proposition 1.1. A ψ-irreducible and aperiodic Markov chain X = {X(n)} is geometrically ergodic with Lyapunov function V if and only if P admits a spectral gap in LV∞ ." — §1.1

> "Proposition 1.2. A reversible, ψ-irreducible and aperiodic Markov chain X = {X(n)} is geometrically ergodic if and only if P admits a spectral gap in L2 ." — §1.2

> "One direction is true without reversibility: A spectral gap in L2 implies that the chain is “geometrically ergodic in L2 ” [19][20], and this implies the existence of a Lyapunov function V satisfying (V4) [20]." — §1.3

> "Theorem 1.3. Suppose that a ψ-irreducible, aperiodic chain X = {X(n)} admits a spectral gap in L2 . Then, for any h ∈ L2 , there is π-integrable function Vh , such that the chain is geometrically ergodic with Lyapunov function Vh and h ∈ LV∞h ." — §1.3

> "Theorem 1.4. There exists a ψ-irreducible, aperiodic Markov chain X = {X(n)} which is geometrically ergodic but does not admit a spectral gap in L2 ." — §1.3

> "There exists a geometrically ergodic Markov chain on a countable state space X and a function G ∈ L2 with mean π(G) = 0, for which the central limit theorem fails" — §3, Prop. 3.1

> "Based on these counterexamples we now show that geometric ergodicity does not imply a spectral gap in the Hilbert space setting." — §3

> "In either case, the spectrum is defined as the set of nonzero λ ∈ C for which the inverse (Iλ − P )−1 does not exist as a bounded linear operator on the domain of P ." — §2

> "The transition kernel admits a spectral gap if there exists ε0 > 0 such that S ∩ {z : |z| ≥ 1 − ε0 } is finite, and contains only poles of finite multiplicity" — §2

> "Lemma 2.1. If a ψ-irreducible, aperiodic Markov chain admits a spectral gap in LV∞ or L2 , then the only pole on the unit circle in C is λ = 1, and this pole has multiplicity one." — §2

> "Therefore, for a ψ-irreducible, aperiodic chain, the existence of a spectral gap in L2 is equivalent to the existence of a single eigenvalue λ = 1 on the unit circle, which has multiplicity one." — §2

> "δ2 = 1 − sup{|λ| : λ ∈ S2 , λ 6= 1}," — §2

> "Suppose X is a ψ-irreducible, aperiodic, reversible Markov chain. Then, its L2 -spectral gap δ2 admits the alternative characterizations," — §2, Lemma 2.2

> "A similar result holds for δV , even in the absence of reversibility; see, e.g., [13]." — §2

> "In the absence of reversibility, the size of the spectral gap in LV∞ precisely determines the exponential convergence rate of any geometrically ergodic chain." — §1.4

> "Suppose that a reversible chain X = {X(n)} is ψ-irreducible, aperiodic, and has initial distribution µ. If the chain X admits a spectral gap δ2 > 0 in L2 , then," — §1.4, Prop. 1.5

> "kµP n − πkTV ≤ kµ − πk2 (1 − δ2 )n , n ≥ 1," — §1.4, Prop. 1.5 (extraction drops the leading ½)

> "Following the proof of [12, Theorem 4.1], we conclude that finiteness of bρ implies a form of geometric ergodicity: For any g ∈ L2 ," — §3, proof of Prop. 1.2

> "kP n g − π(g)k2 ≤ bρ kgk2 ρn+1 ," — §3, proof of Prop. 1.2

## Methods and evidence
- Data / setting: general-state-space discrete-time Markov chains, countably generated σ-algebra, ψ-irreducible and aperiodic; operators on L²(π) and on L^V_∞.
- Baselines: builds on Kontoyiannis–Meyn 2003 [12] (V-uniformity ⇔ spectral gap in L^V_∞), Meyn–Tweedie [15], Roberts–Rosenthal [19], Roberts–Tweedie [20], Häggström [9] and Bradley [1] (CLT counterexamples).
- Evaluation: pure mathematics (proofs). No computation, no examples beyond the counterexample.
- Artifacts: none.

## Limitations and caveats
- Version: the archived text is arXiv v1 (2009). The journal version (PTRF, online 2011, vol. 154, 2012) was not compared, so theorem numbering may differ.
- **Scope mismatch with EGF (reader's observation).** Every theorem assumes ψ-irreducibility and measures convergence in total variation or V-norm from point masses. For an EGF family P f = Σα_i f∘Φ_i of finitely many deterministic maps, Pⁿ(x,·) is finitely supported while λ is non-atomic, so ‖Pⁿ(x,·) − λ‖_TV = 1 for every n. Each orbit is countable, so the chain is not ψ-irreducible for any non-atomic ψ. Prop. 1.1, Theorem 1.3, the drift condition (V4) and Prop. 1.6 are therefore vacuous for EGF. Only the L²-operator statements (the definition, Lemma 2.1's consequences, and the resolvent argument) transfer.
- The L² "spectral gap" here is qualitative and spectral. For non-normal P it does not give ‖Pⁿ|L²₀‖ ≤ (1 − δ2)ⁿ, only ≤ C_ρρⁿ for ρ > 1 − δ2, and C_ρ (via b_ρ, a resolvent norm) is never made explicit.
- The counterexample (Theorem 1.4) is an abstract countable-state chain, not a group action, and its proof is indirect (from CLT failure). It says nothing about operators of the form P = π(µ) with π unitary.
- The abstract's headline claims match Props. 1.1, 1.2 and Theorems 1.3, 1.4; `claims_exceed_evidence = false`.

## Relevance to the questions
- **(i) Notion.** "Spectral gap in L²" = 1 is an isolated simple eigenvalue and the rest of the spectrum lies in a disk of radius 1 − δ2. Under the paper's hypotheses this is equivalent to r(P|L²₀) < 1, the notion EGF correction C-30 needs. Implications the paper proves or cites: for any chain, L² gap ⇒ exponential L² decay (resolvent argument) ⇒ L²-geometric ergodicity ⇒ (V4) Lyapunov function. For reversible chains, TV-geometric ergodicity ⇒ L² gap, and δ2 equals both the norm gap and the spectral-radius gap (Lemma 2.2). **Counterexample:** without reversibility, TV-geometric ergodicity does not imply an L² gap (Theorem 1.4). The paper does not treat one-sided Rayleigh bounds, numerical ranges, almost-invariant vectors or Kazhdan constants.
- **(ii) Constants.** No family-specific constants. Generic reversible bound: rate (1 − δ2)ⁿ with prefactor ½‖µ − π‖₂ (Prop. 1.5).
- **(iii) Computation.** None in the paper. It cites set-oriented numerics for transfer-operator spectra (Dellnitz–Junge [5]; Huisinga–Meyn–Schütte [11]) as leads.
- **(iv) Lean.** *Definition:* `HasL2Gap P := spectralRadius ℂ (P restricted to complexified L²₀) < 1`, the same as (SG) in [[conze2013ergodicity]]. *Provable from Mathlib:* geometric decay `∀ ρ > r, ∃ C, ‖Pⁿ|L²₀‖ ≤ C ρⁿ` follows from Gelfand's formula `spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius` (`Mathlib/Analysis/Normed/Algebra/GelfandFormula.lean`). This replaces the paper's resolvent-integral argument. In the self-adjoint (symmetric-family) case, `ContinuousLinearMap.spectralRadius_eq_nnnorm` (`Mathlib/Analysis/InnerProductSpace/Rayleigh.lean`) gives δ2 = 1 − ‖P|L²₀‖. *Not needed as a cited Prop:* Theorem 1.4 and the L^V_∞ theory, because TV from point masses is unavailable for EGF. *EGF application:* for symmetric families (S, T and their inverses with symmetric weights; the six ±π/4 axis rotations with uniform weights) the one-sided bound plus a lower bound ⟨Pf,f⟩ ≥ −c′‖f‖² gives δ2 ≥ 1 − max(c, c′). For non-symmetric families the paper gives nothing beyond the warning that spectral radius and norm differ.

## Contradictions and tensions
- **Terminology clash on "L² spectral gap".** Here it means the spectral-radius notion (δ2), the same as property (SG) in [[conze2013ergodicity]]. In [[roberts1997geometric]] Theorem 2(ii) it means the one-step norm bound ‖P|L²₀‖ ≤ ρ < 1. In [[chatterjee2025spectral]] it means the second-smallest singular value of I − P. The three agree only for reversible chains, and Chatterjee's then equals 1 − λ₂, not the absolute gap. A downstream synthesis must fix one meaning per symbol.
- **Cross-paper inference with [[roberts1997geometric]]** (neither paper states it). RR show, by Cauchy–Schwarz and without reversibility, that Proposition 1 conditions (V-uniform ergodicity with V ∈ L²) imply Theorem 2(iii), i.e. TV-geometric convergence from every L² initial law. KM's Theorem 1.4 chain is geometrically ergodic, so it satisfies RR's Theorem 2(iii), yet it has no L² gap and hence no norm gap. So RR's step (iii) ⇒ (ii) genuinely requires self-adjointness.
- [[benoist2014spectral]] and [[bekka2015spectral]] also use the spectral-radius meaning (r(T_µ|L²₀) < 1). The latter shows an EGF family ({S, T} on T²) where it holds while the norm equals 1, so "L² gap" in KM's sense is the right target for C-30, not the norm. Consistent.
- [[chatterjee2025spectral]] §1.9 restates this paper's definition and agrees that it implies geometric ergodicity. No disagreement.
- [[rudolf2012explicit]] (round 5) Prop. 3.23: ‖Pⁿ − S‖_{L^∞→L^∞} = 2·ess sup of the TV distance from points, so an atomic kernel on a non-atomic space has ‖Pⁿ − S‖ = 2 on L^∞ (and on L¹) for every n while an L² gap holds — the L^∞ face of the V-uniform vs L² distinction drawn here. [[brunswic2026universality]] and [[korolev2026stop]] show that this L^∞ side is what exact flow matching needs.

## Open questions
- Can the resolvent constant b_ρ be bounded explicitly for P = Σα_i (Koopman operator of Φ_i)? Pseudospectral bounds would make the L² gap quantitative for non-normal P.
- Is there an analogue of Theorem 1.4 inside the unitary-average class P = π(µ)? That is, an action and a µ with exponential decay of ⟨Pⁿf, g⟩ for a dense set of f, g but r(P|L²₀) = 1. This is not addressed in the paper.

## Leads for next round
- term: V-uniform ergodicity; weighted-L∞ (L^V_∞) spectral gap; drift condition (V4); "geometric ergodicity in L²"; isolated simple eigenvalue / quasi-compactness; pseudospectrum and resolvent bounds for non-normal operators.
- cited: [12] Kontoyiannis & Meyn 2003, Ann. Appl. Probab. 13:304–362 ("Spectral theory and limit theorems for geometrically ergodic Markov processes"); [13] Kontoyiannis & Meyn 2005, EJP 10:61–123; [9] Häggström 2005, PTRF 132:74–82 (CLT counterexample); [1] Bradley 1983; [20] Roberts & Tweedie 2001, J. Appl. Probab. 38A:37–41 ("Geometric L2 and L1 convergence are equivalent for reversible Markov chains"); [5] Dellnitz & Junge 1999, SIAM J. Numer. Anal. 36:491–515 (set-oriented approximation of transfer-operator spectra, a computation lead for Q3); [11] Huisinga, Meyn & Schütte (metastability, spectral computation); [16] Meyn & Tweedie 1994, Ann. Appl. Probab. ("Computable bounds for geometric convergence rates").
- author: S. P. Meyn; I. Kontoyiannis; O. Häggström; G. O. Roberts; R. L. Tweedie.
