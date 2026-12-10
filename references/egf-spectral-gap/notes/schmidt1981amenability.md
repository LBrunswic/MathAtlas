# schmidt1981amenability — Amenability, Kazhdan's property T, strong ergodicity and invariant means for ergodic group-actions

Klaus Schmidt
Ergodic Theory and Dynamical Systems 1 (1981) 223–236 · doi:10.1017/s014338570000924x · `pdf/schmidt1981amenability.pdf`

**Tier: T1** — peer-reviewed (ETDS), a classic: its equivalences are reproduced in the standard texts and used as a baseline by later work in this KB (Bekka–Guivarc'h cite its Example 2.7 and its amenability statement); short complete proofs; no published critique.
**Relevance: 3** — Q1 (exact relations between spectral gap / almost-invariant vectors, uniqueness of invariant means and strong ergodicity, with a counterexample) and Q2 (the amenability obstruction that kills translation-only and abelian families).
**Read:** full text (Cambridge scan; the extraction garbles symbols and drops some displayed formulas, but every statement used here is legible).

## Summary
The paper sorts out how three properties of an ergodic, measure-preserving action of a countable group G on a non-atomic standard probability space relate: strong ergodicity (no non-trivial asymptotically invariant sequence of sets), uniqueness of the G-invariant mean on L^∞, and the Koopman representation on L^p_0 weakly containing the trivial representation (that is, having almost-invariant vectors: in L², no spectral gap). Prop. 2.3 shows that almost-invariant vectors in some L^p_0, in every L^p_0, and the existence of more than one invariant mean are all equivalent. Prop. 2.2 shows that failure of strong ergodicity implies more than one invariant mean. So spectral gap ⇒ strong ergodicity. Example 2.7 gives an action of the free group on three generators that is strongly ergodic without a spectral gap, so the converse fails. Theorems 2.4 and 2.5 characterise the group: G is amenable iff no ergodic action is strongly ergodic (equivalently, none has a gap), and G has property (T) iff every ergodic action is strongly ergodic (equivalently, every one has a gap). §3–4 translate this into cohomology: Theorem 3.1 characterises the gap by B¹(G, L^p) being closed, Theorem 3.2 strong ergodicity by closed coboundaries with values in abelian groups, and Theorem 3.4 property (T) by H¹(G, U(X, μ, 𝕋)) being countable. They also cover bounded cocycles.

## Key points
- [V] Strong ergodicity is defined as the absence of almost invariant sets: a non-trivial asymptotically invariant sequence (C_n) has μ(C_n Δ gC_n) → 0 for every g, while μ(C_n)(1 − μ(C_n)) does not tend to 0 (§1, §2).
- [V] A single ergodic transformation is never strongly ergodic (by Rokhlin's lemma) (§1). So a one-map family never has a spectral gap.
- [V] Not strongly ergodic ⇒ more than one invariant mean (Prop. 2.2).
- [V] For an ergodic measure-preserving action of a countable G, the following are equivalent: almost-invariant vectors in V^(p) on L^p_0 for some p, the same for every p, and more than one invariant mean on L^∞ (Prop. 2.3). Hence spectral gap on L²_0 ⇔ unique invariant mean (Theorem 3.1, (2) ⇔ (4)).
- [V] Strongly ergodic does not imply unique mean or spectral gap. Example 2.7 builds, for the free group on three generators a, b, c, a strongly ergodic action with more than one invariant mean. The converse implication always holds (§1, Example 2.7).
- [V] G is amenable iff no ergodic measure-preserving action on a non-atomic standard space is strongly ergodic, iff none has a unique invariant mean (Theorem 2.4). Direction (3) ⇒ (1) rests on Connes–Feldman–Weiss (ref. [3]): every action of an amenable G is approximately finite.
- [V] G has property (T) iff every ergodic measure-preserving action is strongly ergodic, iff every one has a unique invariant mean (Theorem 2.5; (1) ⇔ (3) is Connes–Weiss, ref. [2]).
- [V] A countable group that is neither amenable nor (T) has both a strongly ergodic and a non-strongly-ergodic ergodic action (Corollary 3.6).
- [V] The linear action of SL(2, ℤ) on the 2-torus is strongly ergodic (proved in ref. [15]; used in Examples 2.7 and 3.7) (§2, §3).
- [V] Example 3.7: a skew-product action of SL(2, ℤ) on the 3-torus 𝕋² × 𝕋, g(y, t) = (gy, t + α·a(g, y)) with a ℤ-valued cocycle a and α irrational, is ergodic but not strongly ergodic. A non-amenable group can therefore act on a torus without a gap, but this action is not affine (§3, Example 3.7).
- [P] The paper has no quantitative content: no rates, no constants, and no averaging operator P_μ of a finite measure anywhere. Every notion is qualitative, stated through weak containment or invariant means (whole paper).

## Verified quotes
> "Following [2] we call afinitemeasure preserving ergodic action of G strongly ergodic if it admits no almost invariant sets."

> "From Rokhlin's lemma it is clear that single ergodic transformations can never be strongly ergodic"

> "a recent result by Connes, Feldman and Weiss implies that no measure preserving action of an amenable group G can ever be strongly ergodic."

> "they can be characterized as precisely those groups for which every finite measure preserving ergodic action is strongly ergodic"

> "Furthermore, one can have strongly ergodic actions without a unique invariant mean, but not the other way round."

> "the action of G on (X, if, fi) is not strongly ergodic then G has more than one invariant mean"

> "There exists a p with 1 < p < oo such that V contains the trivial representation weakly."

> "(3) G admits more than one invariant mean on V°(X, if, /x)."

> "does not contain the trivial representation weakly, for some p with 1 < p < oo."

> "(4) G has a unique invariant mean on L°°(X, y, ft)."

> "No ergodic measure preserving action of G on (X, if, ix) is strongly ergodic."

> "(1) Every ergodic measure preserving action of G on (X, y, n) is strongly ergodic."

> "(3) G has property T of Kazhdan."

> "we shall construct a finite measure preserving ergodic action of the free group G on three generators a, b, c, which is strongly ergodic, but which has more than one invariant mean."

> "we prove that the action of all of SL(2, Z) on (Y, ST, v) is strongly ergodic"

> "Let G be a countable group which is neither amenable nor satisfying property T. Then Ghas two measure preserving ergodic actions on"

> "We have thus constructed a measure preserving ergodic action of G on the 3-torus which is not strongly ergodic."

> "The final implication (3)=>(1) follows from the fact that every (measure preserving) action of G on {X, y, fi) is approximately finite"

## Methods and evidence
- Data / setting: countable group G acting ergodically and preserving the measure on a standard non-atomic probability space. The Koopman representation is (U_g f)(x) = f(g⁻¹x) on L^p, restricted to L^p_0. Means are on L^∞.
- Baselines: n/a (pure mathematics).
- Evaluation: complete proofs. Prop. 2.3 (1) ⇒ (3) builds asymptotically invariant sets from level sets of almost-invariant functions, using Namioka's trick as adapted by Connes. Theorem 2.4 (2) ⇒ (3) uses a Bernoulli action on K^G, after Losert–Rindler (ref. [7]). Theorem 2.4 (3) ⇒ (1) uses Connes–Feldman–Weiss (ref. [3], a preprint at the time). Theorem 2.5 uses Connes–Weiss (ref. [2]).
- Artifacts: none.

## Limitations and caveats
- Everything is qualitative. There are no rates, constants or operators P_μ, and the paper never mentions a spectral radius or the norm of an averaging operator. Turning "no almost-invariant vectors" into a bound on ⟨Pf, f⟩ or ‖P‖ for a finite family is not done here (see [[bekka2015spectral]] §1 for the norm/spectral-radius link under aperiodicity).
- Weak containment is taken in complex L^p. The proof of Prop. 2.3 (1) ⇒ (3) works with real-valued functions, so the real L²_0 of lean-egf is covered (reviewer's reading).
- Theorems 2.4 and 2.5 are about all ergodic actions of a group. They classify groups, not individual actions. For a given action of a group that is neither amenable nor (T), such as SL(2, ℤ) or free groups, the paper decides nothing beyond the examples it builds.
- Two inputs were preprints in 1981: Connes–Feldman–Weiss (ref. [3]) and Rosenblatt (ref. [12]). Both appeared later.
- Example 3.7's non-strongly-ergodic SL(2, ℤ)-action on 𝕋³ is a cocycle skew product, not an affine action. It does not contradict the affine classification in [[bekka2015spectral]].
- Abstract vs body: they agree. The abstract claims only the characterisations, and these are what is proved.

## Relevance to the questions
- **(i) Notion.** The paper's notions:
  - "V^(p) contains the trivial representation weakly": unit vectors f_n ∈ L^p_0 with ‖f_n − U_g f_n‖ → 0 for each g. Its negation is the spectral gap in the almost-invariant-vector sense.
  - Strong ergodicity: no non-trivial almost invariant sets.
  - Uniqueness of the invariant mean on L^∞.

  Proved relations: gap ⇔ unique mean (Prop. 2.3), gap ⇒ strong ergodicity (Prop. 2.2 with 2.3), and strong ergodicity does not imply gap (Example 2.7, free group on three generators). The notions sit on the group action, not on a measure μ, so the paper is silent on symmetric vs non-symmetric μ. The link to the EGF one-sided bound runs in one direction only and is elementary (reviewer's step, not in the paper). If f_n are almost invariant under every Φ_i, then ⟨Pf_n, f_n⟩ = Σ α_i ⟨f_n∘Φ_i, f_n⟩ → 1, so no c < 1 works. Without a gap, therefore, every finitely supported μ fails `HasBGSpectralGap`, and both ‖P‖_{L²_0} = 1 and r(P|L²_0) = 1.
- **(ii) Constants.** None. The results are existence/non-existence only.
- **(iii) Computation.** None.
- **(iv) Lean.**
  - Definitions: `AlmostInvariantVectors` (Koopman representation on L²_0) and `StronglyErgodic` (asymptotically invariant sequences of sets).
  - Provable from Mathlib (MeasureTheory.Lp, indicator functions, measure of a symmetric difference): (a) not strongly ergodic ⇒ almost-invariant vectors in L²_0. Take f_n = (1_{C_n} − μ(C_n)) / ‖·‖, and ‖f_n∘g − f_n‖² is controlled by μ(C_n Δ g⁻¹C_n)/(μ(C_n)(1 − μ(C_n))). (b) Almost-invariant vectors ⇒ ¬`HasBGSpectralGap` for every finitely supported μ, and r(P|L²_0) = 1.
  - Named cited Prop `Schmidt81.amenable_not_strongly_ergodic`. Hypotheses: G countable amenable; (X, μ) a standard non-atomic probability space; a measure-preserving action. Conclusion: the action has almost-invariant vectors in L²_0. A non-ergodic action already has invariant vectors in L²_0, so ergodicity can be dropped from the conclusion's use.
  - Application to EGF: translation-only families on 𝕋^d, rotations of the circle (SO(2)) and any single map generate abelian (amenable) groups, so none of them has a gap in any sense. This matches lean-egf's SO(2) result and is the general reason behind it. For translations by b_i, a direct Lean proof avoiding the cited Prop is possible (reviewer's suggestion): the characters e_k are eigenfunctions with eigenvalue Σ α_i e^{2πi k·b_i}, and Dirichlet's simultaneous approximation gives k ≠ 0 with this eigenvalue within ε of 1.

## Contradictions and tensions
- [[bekka2015spectral]] agrees: it cites this paper's Example 2.7 for "strong ergodicity does not imply spectral gap" and its result that amenable groups have no strongly ergodic action. For affine actions on nilmanifolds it proves the two notions coincide (its Corollary 2). This sharpens the picture rather than contradicting it.
- [[ozawa2014noncommutative]] takes up this note's open question (what certifies a gap for a fixed action of a group that is neither amenable nor (T)). It finds that group-ring SOS certificates characterise (T) itself, so they cannot certify a gap for one action of such a group. Consistent: it sharpens why this paper's qualitative picture has no computational counterpart.
- Attribution differs. Bekka–Guivarc'h credit "no action of a countable amenable group … has a spectral gap" to del Junco–Rosenblatt [JuRo79, Theorem 2.4]. Here the stronger "no action is strongly ergodic" is credited to Connes–Feldman–Weiss. The statements are consistent: "not strongly ergodic" is the stronger conclusion, since it implies "no gap".

## Open questions
- For a fixed action of a group that is neither amenable nor (T), here SL(2, ℤ) or the free group acting on 𝕋² or S², what certifies a gap, as opposed to strong ergodicity? The paper only shows the two can differ.
- The paper never touches an explicit criterion turning "unique invariant mean" (Rosenblatt's theorem for torus automorphisms, ref. [12]) into a quantitative gap for a given finite generating set.

## Leads for next round
- term: "asymptotically invariant sequence", "I-sequence", "approximately finite action", "unique invariant mean", "almost invariant sets", "weak containment of the trivial representation"
- cited: [12] J. Rosenblatt, "The Haar integral is the unique invariant mean for automorphisms of the torus" (uniqueness of mean, hence a gap, for torus automorphism groups: the qualitative origin of the torus result); [15] K. Schmidt, "Asymptotically invariant sequences and an action of SL(2, Z) on the 2-sphere", Israel J. Math. 37 (1980) (strong ergodicity of SL(2, ℤ) on 𝕋² and on S² as a quotient); [2] Connes–Weiss, "Property T and almost invariant sequences", Israel J. Math. 37 (1980); [3] Connes–Feldman–Weiss (amenable ⇒ hyperfinite); [4] del Junco–Rosenblatt, "Counterexamples in ergodic theory and number theory", Math. Ann. 245 (1979); [7] Losert–Rindler, "Almost invariant sets", Bull. LMS (1981)
- author: K. Schmidt; J. Rosenblatt; V. Losert; A. Connes; B. Weiss
- in KB already: rosenblatt1981uniqueness (likely the published form of ref. [12])
- term (follow-on, not cited here): Jones–Schmidt, "Asymptotically invariant sequences and approximate finiteness" (1987), cited by Bekka–Guivarc'h as [JoSc87]: the equivalence-relation version of "no gap ⇒ amenable factor"
