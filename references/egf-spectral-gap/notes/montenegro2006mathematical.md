# montenegro2006mathematical — Mathematical Aspects of Mixing Times in Markov Chains

Ravi Montenegro, Prasad Tetali
Foundations and Trends in Theoretical Computer Science 2006 · doi:10.1561/0400000003 · `pdf/montenegro2006mathematical.pdf` — the archived text is the typeset FnT version (Vol. 1, No. 3, pp. 237–354); the open copy is the one hosted at stat.berkeley.edu (Aldous's course page).

**Tier: T1** — peer-reviewed survey in a recognised venue, complete proofs. Its discrete-time non-reversible core (Mihail's identity, Fill's multiplicative reversibilization, the operator-norm bound) is classical and reproduced in this KB by [[dyer2006markov]] (Thm 23) and [[chatterjee2025spectral]] (Thm 1.3); Levin–Peres point to it for analytic tools. Caveats: finite state spaces only; two small imprecisions noted below.
**Relevance: 3** — Q9 / V1: it states, without reversibility, the operator-norm and Mihail–Fill bounds ‖k_n − 1‖₂ ≤ ‖P*‖ⁿ‖k₀ − 1‖₂ and Var(k_n) ≤ (1 − λ_{PP*})ⁿVar(k₀) for an arbitrary initial density k₀. Together with its Appendix inequality TV ≤ ½·L², that is V1's reversibility-free bound. It also gives the examples showing what fails: a one-sided gap without holding, a one-step singular value of 1 for a fast-mixing chain, and the deterministic rotation.
**Read:** §1, §2 (all), §3.2 (Thm 3.10), §4.1 (Thms 4.5–4.6, Cor. 4.9), §5.1–5.2 (Thms 5.1, 5.9) and §5.3 remarks, Thm 5.17, §6.1 (Examples 6.2, 6.3, 6.6), §6.2 (Pollard Rho bound), §6.3 (Thm 6.11, Ex. 6.12), §7.2–7.3, Appendix; §3.1, §4.3–4.4 and §6.4 skimmed.

## Summary
A survey of analytic (functional and isoperimetric) bounds on mixing times of finite Markov chains, written to avoid reversibility wherever possible. In continuous time, the Dirichlet form of P equals that of its additive reversibilization (P + P*)/2. The spectral gap λ (a one-sided, Poincaré-type constant) therefore controls L² decay of e^{−t(I−P)} with no reversibility (Cor. 2.6). In discrete time the right object is the multiplicative reversibilization PP*. Mihail's identity, as formulated by Fill, gives Var(P*f) = Var(f) − E_{PP*}(f, f) (Lemma 2.13). The n-step density therefore contracts by 1 − λ_{PP*} = ‖P*|L²₀‖² per step, from any initial density (Prop. 2.12, Cor. 2.14, (2.11)). Holding probability α converts the one-sided gap into the multiplicative one, λ_{PP*} ≥ 2αλ (Cor. 2.15). Section 2.4 sets the reversible two-sided characterisation by λ_max against the non-reversible sandwich ½|λ_max|ⁿ ≤ d(n) ≤ ½(1 − λ_{PP*})^{n/2}√((1 − π*)/π*). Examples show the upper bound can be useless (λ_{PP*} = 0 for convergent chains). Lower bounds via eigenvalues hold for any chain (Thm 5.9), and Theorem 6.11 relates Re λ to the additive and |λ| to the multiplicative reversibilization. The Appendix converts L² bounds to TV, KL and L∞.

## Key points
- [V] Setting: a finite state space Ω, P irreducible, π the unique invariant measure with full support. Convex distances are maximised at point-mass initial laws, so mixing is studied from δ_x (§2.1, (2.1)).
- [V] P* is the L²(π) adjoint (time reversal), and the n-step density k_n = Pⁿ(x,·)/π satisfies k_n = P*k_{n−1} = (P*)ⁿk₀. Two reversible chains come with any P: the additive reversibilization (P + P*)/2 and the multiplicative reversibilization PP* (§2.1).
- [P] Dirichlet form E(f, g) = ⟨f, (I − P)g⟩_π with E_P(f, f) = E_{P*}(f, f) = E_{(P+P*)/2}(f, f) (Def. 2.2, (2.3); display garbled). The spectral gap λ is the optimal constant in λVar_π f ≤ E(f, f) (Def. 2.5): a one-sided Rayleigh gap of (P + P*)/2. For reversible chains 1 − λ₁ = λ (Courant–Fischer, Lemma 2.21) (§2.2).
- [V] Corollary 2.6 (continuous time, "reversibility is not needed"): τ₂(ε) ≤ (1/λ)(½ log((1 − π*)/π*) + log(1/ε)). It is obtained from d/dt Var(h_t) = −2E(h_t, h_t) ≤ −2λVar(h_t) (Lemma 2.4, (2.9)). The constants are [P] (garbled displays) (§2.2).
- [P] Proposition 2.7(a) as printed: Var_π(H_t f) ≤ e^{−ct}Var_π f for all f, t ⟺ λ ≥ c; only (b) is proved. Reader's check, a [D]: by (2.9) the decay rate is 2λ. So "λ ≥ c" gives e^{−2ct}, and the converse yields only λ ≥ c/2; the "iff" holds with e^{−2ct} (§2.2).
- [P] Proposition 2.12 (discrete time, operator norm): τ₂(ε) ≤ (1/(1 − ‖P*‖)) log(1/(ε√π*)), where ‖P*‖ = sup over Ef = 0 of ‖P*f‖₂/‖f‖₂. The proof: k_{i+1} − 1 = P*(k_i − 1) and E(k_i − 1) = 0, so ‖k_n − 1‖₂ = ‖P*ⁿ(k₀ − 1)‖₂ ≤ ‖P*‖ⁿ‖k₀ − 1‖₂. Displays garbled; the proof's first sentence is [V]. π* enters only through ‖k₀ − 1‖²₂ ≤ (1 − π*)/π* for a point start (§2.3).
- [V] Lemma 2.13 (Mihail, "as formulated by Fill"): Var(P*f) − Var(f) = −E_{PP*}(f, f) ≤ −Var(f)λ_{PP*}. It is the discrete analogue of Lemma 2.4 (§2.3).
- [V] Corollary 2.14 and (2.11): Var(k_n) ≤ Var(k₀)(1 − λ_{PP*})ⁿ by induction, for **any** initial density k₀; hence τ₂(ε) ≤ (2/λ_{PP*}) log(1/(ε√π*)). The τ₂ formula is [P] (garbled). "To study mixing in discrete-time consider the multiplicative reversibilization PP*, and in continuous-time consider the additive" (§2.3).
- [V] Remarks 2.17 and 2.19: 1 − λ_{PP*} = ‖P*‖², and ‖P*‖ = ‖P* − E‖_{2→2} = ‖P − E‖_{2→2} = ‖P‖ (sup over mean-zero f). The same value is obtained over complex-valued f. The chain of equalities is [P] (garbled display); the sentences are [V]. Hence σ₁ := √(1 − λ_{PP*}) = ‖P|L²₀(π)‖ = ‖P*|L²₀(π)‖, the largest non-trivial singular value (§2.3).
- [V] Imprecision: the text says "1 − λ_{PP*} is the largest non-trivial singular value of P". By Remark 2.17, 1 − λ_{PP*} = ‖P*‖² is the **square** of that singular value, i.e. the second eigenvalue of PP* (§2.3; the reading is the reader's, from the paper's own Remark 2.17).
- [V] Corollary 2.15 / (2.12): with holding probability α (P(x, x) ≥ α), E_{PP*}(f, f) ≥ αE(f, f) + αE(f, f) = 2αE(f, f), so **λ_{PP*} ≥ 2αλ** and τ₂(ε) ≤ (1/(αλ)) log(1/(ε√π*)) ([P] formula). For reversible P, λ_{PP*} = 1 − λ_max² (§2.3).
- [V] Remark 2.16: "the additive reversibilization can be used to lower bound the multiplicative reversibilization". For general P (Thm 6.11), 1 − max_{λ_i≠1}|λ_i| ≥ ½λ_{PP*} ≥ αλ ([P], garbled display) (§2.3).
- [P] Section 2.4 sandwich: for reversible P, ½λ_maxⁿ ≤ d(n) ≤ ½λ_maxⁿ√((1 − π*)/π*). For non-reversible P, ½max_{i>0}|λ_i|ⁿ ≤ d(n) ≤ ½(√(1 − λ_{PP*}))ⁿ√((1 − π*)/π*). This is **Fill's bound in point-start form**: d(n) ≤ ½σ₁ⁿ√((1 − π*)/π*). The display is badly garbled and reconstructed from Prop. 2.12, Cor. 2.14 and (8.1); the surrounding sentences are [V] (§2.4).
- [V] Example 6.2 (triangle, P(0,1) = P(1,2) = 1, P(2,2) = P(2,0) = ½): the chain mixes rapidly, |λ_max| = 1/√2, yet λ_{PP*} = 0, "so all discrete time upper bounds fail". The reason given: "these methods require that distance decrease at every step", and from vertex 0 the distance needs two steps to decrease (§6.1, §2.4).
- [V] Example 6.3 (Diaconis–Holmes–Neal lifted chain on ℤ/2mℤ): PP* is disconnected, so λ_{PP*} = 0 while the chain mixes in Θ(m log(1/ε)) ([P], ε dropped in extraction). Fast non-reversible chains that move to a preferred neighbour make PP* "like the identity matrix" (§6.1).
- [V] Example 6.12 (deterministic rotation of the n-cycle): λ = 1 − cos(2π/n) > 0 for the additive reversibilization, but PP* = I, so λ_{PP*} = 0. The eigenvalues e^{2πki/n} lie on the unit circle; both inequalities of Thm 6.11 are equalities (§6.3). **A one-sided gap does not bound discrete-time mixing.** With no holding there are "no guarantees possible" (§2.4).
- [V] Example 6.6: two lazy walks on a pair of cycles have the same conductance and spectral gap (the non-reversible one's additive reversibilization is the reversible one). The reversible walk mixes in Θ(n²) and the non-reversible one in Θ(n), so λ-based bounds are about the square of the truth for the non-reversible walk (§2.4, §6.1).
- [V] Theorem 5.9 (any chain): d(n) ≥ ½|λ_max|ⁿ in discrete time and d(t) ≥ ½e^{−(1−Re λ)t} in continuous time, hence τ(ε) ≥ log(1/(2ε))/log(1/|λ_max|) ≥ (|λ_max|/(1 − |λ_max|)) log(1/(2ε)). Formulas [P]; the proof uses Lemma 5.7's operator form of d̄(n) with complex test vectors and point-mass differences (§5.2).
- [V] Theorem 6.11 (finite irreducible P): 1 − max Re λ_i ≥ λ and 1 − max|λ_i| ≥ 1 − √(1 − λ_{PP*}) ≥ λ_{PP*}/2 ([P] formulas). The real parts relate to the additive and the moduli to the multiplicative reversibilization, "not just an artifact of the method of proof" (§6.3).
- [V] Theorem 3.10 (spectral profile, arbitrary initial distribution σ and holding probability α): τ₂(ε) is bounded by an integral from 4/Var(σ/π) to 4/ε² of dr/(rΛ_{PP*}(r)) in discrete time ([P], garbled). With the trivial bound Λ(r) ≥ λ, the result is about a factor two worse than Cors. 2.6/2.14/2.15. This is a warm-start form: only Var(σ/π) enters, and Var(σ/π) ≤ 1/π* − 1 for point starts (§3.2).
- [P] Appendix (8.1): ‖ν − µ‖_TV = ½‖ν/µ − 1‖_{1,µ} ≤ ½‖ν/µ − 1‖_{2,µ}. Pinsker (8.2): ‖ν − µ‖²_TV ≤ ½D(ν‖µ). (8.3): D(ν‖µ) ≤ ‖ν/µ − 1‖²_{2,µ}, "valid for all measurable functions on an arbitrary probability space" ([V] for that sentence). (8.4): |H_t(x,y)/π(y) − 1| ≤ ‖h^x_{t₁} − 1‖₂‖h^{*y}_{t₂} − 1‖₂ by Cauchy–Schwarz, an L∞ bound that needs point-start densities of **both** P and P* (Appendix).
- [P] Pollard Rho (§6.2): a non-reversible, non-lazy walk, so "classical bounds in terms of λ could not be used". Via (8.4) and Prop. 2.12, τ_∞(ε) ≤ (1/(1 − ‖P − E‖_{2→2})) log((1 − π*)/(επ*)).
- [V] Theorem 5.17 (comparison): little is lost if both chains are reversible. A non-reversible P with α ≈ 0 causes problems, and a non-reversible comparison chain P̂ forces a squared mixing time (§5.4).
- [V] The log-Sobolev lower bound (Thm 5.13) is continuous-time and reversible only: "the bound does not hold for non-reversible chains either, even with a laziness assumption" (Remark 5.14).
- [V] Theorem 7.5 (Mitrophanov, continuous time, finite): the perturbation bound ‖π̃ − π‖ ≤ b^{−1}(log(c/2) + 1)‖E‖ needs ‖H_t(x,·) − H_t(y,·)‖ ≤ ce^{−bt} for all x, y. That is uniform TV ergodicity from points. Extensions to general state spaces are in Mitrophanov [53] (uniformly ergodic chains) (§7.3; formula [P]).

## Verified quotes
> "Vol. 1, No 3 (2006) 237–354" — p. 237

> "Let (Ω, P, π) denote a transition probability matrix (or Markov kernel) of a ﬁnite Markov chain on a ﬁnite state space Ω with a unique invariant measure π." — §2.1

> "We assume throughout this survey that P is irreducible (i.e. Ω is strongly connected under P) and that π has full support (Ω)." — §2.1

> "and so distance is maximized when the initial distribution is concentrated at a point." — §2.1

> "The time-reversal P∗ is deﬁned by the identity π(x)P∗ (x, y) = π(y)P(y, x), x, y ∈ Ω and is the adjoint of P in the standard inner product for L2 (π)" — §2.1

> "A useful property of the reversal is that kn = P∗ kn−1 , and inductively kn = (P∗ )n k0 ." — §2.1

> "Given any Markov kernel P, two ... natural reversible chains are the additive reversibilization ... multiplicative reversibilization PP∗ ." — §2.1

> "Lemma 2.21 (Courant-Fischer theorem) shows that for a reversible Markov chain, the second largest eigenvalue λ1 (of P) satisﬁes the simple relation 1 − λ1 = λ." — §2.2

> "However, reversibility is not needed for the following result." — §2.2

> "Let π∗ = minx∈Ω π(x). Then, in continuous time," — §2.2, Cor. 2.6

> "Proposition 2.7. If c > 0 then" — §2.2

> "(a) Varπ (Ht f ) ≤ e−ct Varπ f , for all f and t > 0, if and only if λ ≥ c." — §2.2, Prop. 2.7

> "The “if” part of the proofs follows from (2.9) and (2.10)." — §2.2

> "In discrete time we consider two approaches to mixing time, both of which are equivalent. The ﬁrst approach involves operator norms, and is perhaps the more intuitive of the two methods." — §2.3

> "This result has appeared in mixing time literature in many equivalent forms." — §2.3, after Prop. 2.12

> "Since ki+1 − 1 = P∗ (ki − 1) and E(ki − 1) = 0 for all i then" — §2.3, proof of Prop. 2.12

> "The analog of Equation (2.4) is the following lemma of Mihail [50], as formulated by Fill [26]." — §2.3

> "Lemma 2.13. Given Markov chain P and function f : Ω → R, then Var(P∗ f ) − Var(f ) = −EPP∗ (f, f ) ≤ −Var(f ) λPP∗ ." — §2.3

> "In Lemma 2.21 it will be found that 1 − λPP∗ is the largest non-trivial singular value of P." — §2.3

> "Hence, to study mixing in discrete-time consider the multiplicative reversibilization PP∗ , and in continuous-time consider the additive" — §2.3

> "Lemma 2.13, Var(kn ) ≤ Var(kn−1 ) (1 − λPP∗ ), and by induction" — §2.3, proof of Cor. 2.14

> "Var(kn ) ≤ Var(k0 ) (1 − λPP∗ )n ." — §2.3, (2.11)

> "In discrete time, a Markov chain with holding probability α satisﬁes" — §2.3, Cor. 2.15

> "Observe that ∀x ∈ Ω : P∗ (x, x) = P(x, x) ≥ α, and so" — §2.3, proof of Cor. 2.15

> "EPP∗ (f, f ) ≥ α E(f, f ) + α E(f, f ) = 2αE(f, f ) ," — §2.3, (2.12)

> "and so λPP∗ ≥ 2αλ." — §2.3, proof of Cor. 2.15

> "this is a statement that the additive reversibilization can be used to lower bound the multiplicative reversibilization." — §2.3, Remark 2.16

> "In Theorem 6.11 we will see that this holds as an inequality, with ... even for non-reversible walks with complex eigenvalues." — §2.3, Remark 2.16

> "while in general if {λi } are the eigenvalues of P then" — §2.3, Remark 2.16

> "The second supremum is equal to the ﬁrst because the numerator and denominator in the ﬁrst are invariant under addition of a constant to f , so it may be assumed that Ef = 0." — §2.3, Remark 2.17

> "Remark 2.19. It has already been seen that ... = 1 − λPP∗ . We now consider a few other equivalent forms which have appeared in mixing bounds equivalent to Proposition 2.12." — §2.3

> "It may seem more intuitive to work with P instead of P∗ . In fact, both cases are the same." — §2.3, Remark 2.19

> "would be the same, even if deﬁned over complex valued functions." — §2.3, Remark 2.19

> "The diﬀerence between reversible and non-reversible results is most apparent when upper and lower bounds on distances are given." — §2.4

> "In particular, in the reversible case the variation distance is determined, up to a multiplicative factor, by the size of the largest magnitude eigenvalue." — §2.4

> "In contrast, Example 6.2 gives a convergent non-reversible chain ... with complex eigenvalues such that ... |λi | = 1/ 2 and λPP∗ = 0." — §2.4

> "The non-reversible lower bound given above then converges to zero with n, as it should, while the upper bound is constant and useless." — §2.4

> "with no guarantees possible if the minimal holding probability α is 0." — §2.4

> "and yet the reversible walk mixes in Θ(n2 ), while the nonreversible walk mixes in Θ(n)." — §2.4

> "The main reason why a reversible Markov chain is better behaved is that it has a complete real valued spectral decomposition, and because the spectral gap λ is exactly related to eigenvalues of the reversible chain." — §2.4

> "In Section 6.3 we will ﬁnd that the relation 1 − λ1 = λ becomes an inequality 1 − Reλi ≥ λ in the non-reversible case." — §2.4

> "Consider a Markov chain P, initial distribution σ and holding probability α." — §3.2, Thm 3.10

> "The theorem, with the trivial bound Λ(r) ≥ λ, produces bounds about a factor of two worse than those of Corollaries 2.6, 2.14, and 2.15." — §3.2

> "Recall from Equation (2.1) that if a distance dist(µ, π) is convex in µ then the worst initial distribution is a point mass." — §4.1

> "Let λmax denote the second largest magnitude (complex valued) eigenvalue of P, and λ be the non-trivial eigenvalue with largest real part. In discrete and continuous time respectively" — §5.2, Thm 5.9

> "Likewise, the bound does not hold for non-reversible chains either, even with a laziness assumption." — §5.3, Remark 5.14

> "In short, little is lost if P and P̂ are reversible, while if P is nonreversible and α ≈ 0 then problems occur, and in the worst case if P̂ is non-reversible then its mixing time must be squared." — §5.4

> "Consider a non-reversible walk on the triangle {0, 1, 2} with P(0, 1) = P(1, 2) = 1 and P(2, 2) = P(2, 0) = 1/2." — §6.1, Example 6.2

> "the chain mixes quite rapidly, but λPP∗ = 0 and Cf = 1 for any choice of f (x), so all discrete time upper bounds fail." — §6.1, Example 6.2

> "This failure occurs because these methods require that distance decrease at every step, but if the initial distribution is all at vertex {0} then it will take two steps before distance decreases (once vertex {2} is reached)." — §6.1, Example 6.2

> "The space is then disjoint, such that no transitions can be made between set A" — §6.1, Example 6.3

> "In particular, if f = 1A then EPP∗ (f, f ) = 0 and so λPP∗ = 0." — §6.1, Example 6.3

> "Again, the upper bound tells nothing." — §6.1, Example 6.3

> "Many of the fast mixing non-reversible chains are designed in a similar fashion, moving with high probability to a speciﬁc neighbor, and while this can speed mixing, it worsens our bounds because PP∗" — §6.1

> "This illustrates the reason ... for which our results are often not sharp on non-reversible chains, as the reversible version of the same chain may mix much more slowly." — §6.1, Example 6.6

> "but since the random walk is non-reversible and non-lazy then classical bounds in terms of λ could not be used." — §6.2

> "The non-trivial (complex-valued) eigenvalues of a ﬁnite, irreducible Markov chain P will satisfy" — §6.3, Thm 6.11

> "The theorem shows that the real part of the eigenvalues is related ... to the eigenvalue gap of the additive reversibilization" — §6.3

> "while the magnitude of the eigenvalues is related to the ... eigenvalue gap of the multiplicative reversibilization PP∗ . This is not just an artifact of the method of proof, as the following shows:" — §6.3

> "Consider the walk on a cycle of length n that steps in the counterclockwise direction with probability one." — §6.3, Example 6.12

> "Then λPP∗ = 0 since PP∗ = I" — §6.3, Example 6.12

> "Theorem 7.5. If b > 0, c > 2 are constants such that for all x, y," — §7.3

> "Further extensions of results of this type for discrete-time Markov chains on general state spaces and for hidden Markov models are discussed in [53] and [54], respectively." — §7.3

> "Our bounds on mixing times in L2 and relative entropy also yield bounds on the total variation mixing time using the following well-known inequality relating probability measures ν and µ." — p. 352, Appendix

> "Finally the general inequality (Eµ f )Entµ (f ) ≤ Varµ (f ), valid for all measurable functions on an arbitrary probability space" — p. 352, Appendix

> "In a sense the L∞ , or relative pointwise distance, is the strongest of all distances. Our L2 bounds also induce L∞ bounds." — p. 353, Appendix

> "The second bound unfortunately requires study of both P and P∗ ." — p. 353, Appendix

> "Although often a convenient assumption, we avoid as much as possible this additional assumption." — §1

> "In particular, we include a proof of the lower bound on the total variation mixing time in terms of the second eigenvalue in the general case." — §1

> "It is classical and elementary to show that the inverse spectral gap of a lazy reversible Markov chain captures the mixing time (in L1 and L2 ) up to a factor of log(1/π∗ )" — §1

## Methods and evidence
- Data / setting: finite state space, irreducible P, π of full support; discrete and continuous (continuized, H_t = e^{−t(I−P)}) time; distances L^p(π) of densities, relative entropy, separation; worst case over point starts by convexity (2.1). Theorem 3.10 alone is stated for an arbitrary initial σ.
- Baselines: classical results restated with proofs (Mihail 1989, Fill 1991, Diaconis–Saloff-Coste 1996, Morris–Peres 2005, Goel–Montenegro–Tetali 2006, Lovász–Kannan 1999, Mitrophanov 2003).
- Evaluation: proofs; sharpness examples (Ex. 6.1–6.6, 6.12): the triangle, the Diaconis–Holmes–Neal lifted chain, the paired cycles, and the deterministic rotation.
- Artifacts: none.

## Limitations and caveats
- **Finite state space and π*.** Every mixing-time statement is from point starts and pays log(1/π*). For EGF's atomic kernels on a non-atomic λ, P^t(x,·) ⊥ λ, so τ(ε) = ∞ and π* = 0 (reader). What transfers is the **L²(π) operator content**: the identity k_n − 1 = P*ⁿ(k₀ − 1), Lemma 2.13, (2.11), (2.12) and Remarks 2.17/2.19. Their proofs use only that P* is the L²(π) adjoint of a π-preserving Markov operator with P1 = 1, not finiteness, irreducibility or π* (reader's audit of §2.3).
- **The L∞ route does not transfer.** (8.4) needs the point-start L² densities of both P and P*, which do not exist for atomic kernels. An L² gap gives no L²→L∞ smoothing (reader; consistent with the round's L^∞ observation).
- **Wording imprecision 1.** "1 − λ_{PP*} is the largest non-trivial singular value of P" (§2.3) should read "the square of". Remark 2.17 itself gives 1 − λ_{PP*} = ‖P*‖².
- **Wording imprecision 2.** Prop. 2.7(a) "⟺ λ ≥ c" for Var(H_t f) ≤ e^{−ct}Var f is off by a factor 2 in one direction, given the paper's own (2.9). This is a reader's [D]; the paper proves only part (b).
- The §2.4 sandwich display and most constants are garbled in the extraction. Constants are graded [P] and reconstructed from the proofs; the reconstructions are consistent with [[dyer2006markov]] Thm 23 and with Fill as cited there.
- Nothing on stopping rules, hitting times, Green operators, concentration or sample complexity. The survey is about mixing-time upper and lower bounds.
- Abstract versus content: the abstract's claims (functional, spectral-profile, evolving-set techniques; lower bounds; Thorp shuffle) match the text. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - *V1 / Fill's bound, exact form.* With k₀ = dµ/dπ, Prop. 2.12's proof and (2.11) give ‖k_n − 1‖₂ ≤ ‖P*‖ⁿ‖k₀ − 1‖₂ = σ₁ⁿ√χ²(µ‖π), where σ₁ = ‖P*|L²₀‖ = ‖P|L²₀‖ = √(1 − λ_{PP*}). Here 1 − λ_{PP*} is the largest non-trivial eigenvalue of PP* (Remarks 2.17, 2.19). (8.1) then gives **‖µPⁿ − π‖_TV ≤ ½σ₁ⁿ√χ²(µ‖π)**. The sentences are `[V]`, the displays `[P]`; the composition is the reader's one-line [D].
    - The paper's §2.4 display is the point-start case, d(n) ≤ ½σ₁ⁿ√((1 − π*)/π*) `[P]`.
    - Hypotheses actually used: P* is the L²(π)-adjoint, P1 = 1 and πP = π. **No reversibility, irreducibility, aperiodicity, minorization or π* > 0**; π* enters only to bound χ²(δ_x‖π).
    - So the bound survives for EGF's atomic kernels on (𝕋², λ) for any initial density in L²(λ) (reader's [D]).
    - In lean-egf's convention tvMass = ‖·‖₁ = 2·TV, so V1 reads tvMass(F_init Lⁿ, F_term Lⁿ) ≤ σ₁ⁿ‖f_init − f_term‖₂ for equal masses. By linearity this is the same proof applied to the mean-zero φ = f_init − f_term rather than k₀ − 1.
  - *PowContraction N₀ c.* The paper states the one-step form only. Example 6.2 shows why one step is not enough: there σ₁ = 1 although |λ_max| = 1/√2 and the chain mixes fast, because "distance [need not] decrease at every step". Applying the same argument to P^{N₀} gives ‖Lⁿφ‖₂ ≤ c^{⌊n/N₀⌋}‖φ‖₂ whenever ‖P^{N₀}|L²₀‖ ≤ c, by submultiplicativity (reader's [D]). That is V1 as written.
  - *Which gap bounds discrete-time mixing.*
    - The norm / top singular value of P on L²₀ does (above).
    - A one-sided gap alone does not: Example 6.12 has λ = 1 − cos(2π/n) > 0, PP* = I and no convergence; "no guarantees possible if the minimal holding probability α is 0" `[V]`.
    - A one-sided gap plus holding α does: λ_{PP*} ≥ 2αλ ((2.12), `[V]`). With α = ½ this is exactly lean-egf's B7, `OneSidedGap.normGap_lazyOp`: ‖(I + T)/2‖² ≤ (1 + c)/2. The paper's finite-state proof is entrywise; lean-egf's proof is the Hilbert-space one.
    - In continuous time a one-sided gap suffices with no reversibility: Var(h_t) ≤ e^{−2λt}Var(h₀) (Cor. 2.6, (2.9) `[V]`/`[P]`).
    - The spectral radius alone gives only lower bounds (Thm 5.9) and asymptotics.
  - *A reader's corollary for V2, [D], unchecked against lean-egf.* The continuized chain is the discrete chain stopped after an independent N_t ∼ Poisson(t) number of steps, a randomised stopping rule with E N_t = t. By Cor. 2.6 and (8.1), from an L² initial density it has TV error ≤ ½e^{−λt}‖k₀ − 1‖₂, where λ ≥ 1 − c is **lean-egf's one-sided gap**. So an ε-approximate rule with E τ = log(‖k₀ − 1‖₂/(2ε))/(1 − c) exists without any norm gap. Whether lean-egf's `tvMass_construction` can be reweighted by P(N_t > n) instead of a deterministic T + 1 is an open check (see Open questions).
  - *Initial laws.* Points (all theorems) and an arbitrary σ through Var(σ/π) (Thm 3.10, warm start). Nothing on stopping rules, exit frequencies, access times or Green-operator bounds; those come from [[levin2008markov]] Ch. 24 and the round-5 stopping-rule keys.
- **(x) Q10 sample complexity.** Nothing on concentration, MSE, truncation, path buffers or GFlowNets. One tool transfers: (8.3), D(ν‖µ) ≤ χ²(ν‖µ) on an arbitrary probability space `[V]`. Combined with (2.11), it gives D(µPⁿ‖π) ≤ σ₁^{2n}χ²(µ‖π), a KL decay rate from an L² start (reader's [D]). It may serve for the KL/cross-entropy terms of the weakFM loss.
- **(xi) Q11 / Lean.**
  - *Provable from Mathlib, short.*
    - (1) V1: ‖Lⁿφ‖_{L¹} ≤ ‖Lⁿφ‖_{L²} ≤ ‖L₀ⁿ‖·‖φ‖₂ on a probability space. This is the L¹ ≤ L² comparison for finite measures in `MeasureTheory.Lp` plus the operator-norm bound; lean-egf already has the transfer operator and ‖Lⁿ|L²₀‖ = ‖Pⁿ|L²₀‖.
    - (2) Mihail's identity, Lemma 2.13 (= F4's second identity, see [[dyer2006markov]]).
    - (3) (2.12) / B7, already proved (`EGF.SpectralGap.Relations`, `OneSidedGap.normGap_lazyOp`).
    - (4) The continuized decay e^{−t(I−P)} from the one-sided gap (`NormedSpace.exp` plus Grönwall, as in the dyer note).
    - (5) (8.1) and (8.3) by Cauchy–Schwarz and log x ≤ x − 1.
  - *Nothing needs to be carried as a cited Prop.* The example counterexamples (triangle, rotation on `ZMod n`) are finite and decidable.
  - *V status.*
    - **V1 confirmed `[V]`** in its one-step, any-initial-density, non-reversible form (Prop. 2.12 proof, (2.11), (8.1)). The N₀-step form follows by submultiplicativity (reader's [D]).
    - V2 silent (no stopping times); the Poisson-time variant above is a reader's [D].
    - V3 silent.
    - V4 silent.
    - V5 partly: Thm 5.9 gives d(n) ≥ ½|λ_max|ⁿ, so any deterministic-time ε-rule needs n ≥ log(1/(2ε))/log(1/|λ_max|) from the worst point. That is of order log(1/ε)/(1 − |λ_max|), matching V2's log(1/ε)/(1 − c) up to the difference between |λ_max| and σ₁, which can be large for non-normal P (Ex. 6.2).
    - For EGF the lower bound transfers to L² starts only if an eigenfunction with bounded density exists (reader's [D]). It says nothing about randomised rules (see [[levin2008markov]] Thm 6.19 and Ex. 24.20).

## Contradictions and tensions
- [[levin2008markov]]: Levin–Peres Ex. 12.4 states Var_π(P^t f) ≤ (1 − γ⋆)^{2t}Var_π(f) without "reversible" (its solution uses the reversible eigenbasis). This survey's Example 6.2 (|λ_max| = 1/√2, λ_{PP*} = 0, i.e. ‖P*‖ = 1) shows the statement fails for non-reversible chains; the one-step contraction factor is σ₁, not λ⋆. Both texts agree that eigenvalue moduli govern lower bounds and asymptotic rates only.
- [[dyer2006markov]]: agrees.
  - Lemma 2.13 is Dyer's Thm 23 (Mihail, after Fill).
  - E_P = E_{(P+P*)/2} is in Dyer's proof of Thm 19.
  - Cor. 2.6 / (2.9) is Dyer's Thm 22 (var decays as e^{−2λ₁t}).
  - Example 6.12 generalises Dyer's directed 3-cycle; Example 6.3 is Dyer's Observation 21 chain (Diaconis–Holmes–Neal).
  - Thm 5.17's squared comparison is Dyer's Thms 24–26.
  - Tension: this survey's Prop. 2.7(a), "e^{−ct} ⟺ λ ≥ c", against the e^{−2λt} rate in (2.9) and in Dyer Thm 22. The factor-2 imprecision is in Prop. 2.7(a), not in Dyer.
- [[chatterjee2025spectral]]: consistent. This survey is the "singular value analysis already in use for nonreversible chains" that Chatterjee distinguishes from his gap. Thm 6.11's 1 − max|λ_i| ≥ λ_{PP*}/2 parallels his ½γ_M ≤ γ (different left-hand sides: eigenvalue modulus here, smallest non-trivial singular value of I − P there). Example 6.12 is his deterministic rotation (γ_M = 0, never mixes). Example 6.6 (non-reversible walk mixing in Θ(n) while its additive reversibilization takes Θ(n²)) illustrates his remark that γ_A can be far smaller than γ.
- [[roberts1997geometric]]: confirms and strengthens. RR Thm 2(iv), ‖µPⁿ − π‖_TV ≤ ½‖µ − π‖_{L²}ρⁿ, is stated for reversible P with ρ the spectral radius. This survey gives the same inequality with ρ = ‖P*|L²₀‖ for any P (Prop. 2.12 + (8.1)). That is precisely the reversibility-free half V1 cites, now with a source that says so explicitly.
- [[kontoyiannis2011geometric]]: consistent. KM's L² gap is a spectral-radius notion giving C_ρρⁿ with an implicit constant. Example 6.2 is a 3-state instance where the spectral radius on L²₀ is 1/√2 but the norm is 1, so the one-step norm bound fails while the radius bound holds asymptotically.
- [[rudolf2018perturbation]]: Mitrophanov's perturbation bound (Thm 7.5) needs uniform TV contraction from points, the same assumption the rudolf note finds vacuous for EGF's atomic kernels. No L² perturbation result here.
- [[choi2017metropolis]] (round 4): uses the same two reversibilizations; consistent.
- [[paulin2012concentration]] (round-5 key, note pending): its pseudo-spectral gap max_k γ(P*ᵏPᵏ)/k is the k-step version of this survey's λ_{PP*}. That is the published form of "apply the multiplicative reversibilization to a power", i.e. PowContraction (reader's identification, to be checked in that note).

## Open questions
- Does lean-egf's `tvMass_construction` admit a Poisson-weighted variant, F_out = Σₙ P(N_t > n)(F_init πⁿ − F_term πⁿ) + R? It would turn the one-sided gap already proved (no norm gap, no laziness) into E τ = O(M·log(‖φ‖₂/ε)/(1 − c)) with error e^{−(1−c)t}‖φ‖₂.
- Fill (1991) [26] itself (KB candidate fill1991eigenvalue) should be read for the original constant: the point-start form 4‖Pⁿ(x,·) − π‖²_TV ≤ (λ(PP̃))ⁿ/π(x) as relayed by others. Is there a version with a general initial law there?
- For EGF's 𝕋² family, how far apart are σ₁ = ‖P₀‖ ≤ 1 − 23/2640 and the spectral radius? Is the family normal (as translation-only families are) so that the two coincide?

## Leads for next round
- term: multiplicative reversibilization PP*; additive reversibilization; Mihail's identity; singular value of P; operator norm ‖P − E‖_{2→2}; continuized chain / heat kernel H_t; spectral profile Λ(r); evolving sets; f-congestion; modified conductance; holding probability; Nash and log-Sobolev inequalities; L∞ mixing via duality (8.4); Doob transform; ergodicity coefficient d̄(n).
- cited: [26] Fill 1991, Ann. Appl. Probab. 1(1) 62–87 (KB candidate fill1991eigenvalue): the original multiplicative-reversibilization bound; [50] Mihail 1989, FOCS 30, 526–531; [57] Montenegro 2006, "Eigenvalues of non-reversible Markov chains: their connection to mixing times, reversible Markov chains, and Cheeger inequalities", arXiv:math.PR/0604362: the source of Thm 5.9 and Thm 6.11; [30] Goel, Montenegro & Tetali 2006, EJP 11: the spectral profile from an initial σ; [56] Montenegro, duality and evolving set bounds; [61] Morris & Peres 2005, PTRF 133; [19] Diaconis, Holmes & Neal 2000, Ann. Appl. Probab. 10; [18] Diaconis & Fill 1990, Ann. Probab. 18 (strong stationary duality); [21] Diaconis & Saloff-Coste 1996, Ann. Appl. Probab. 6; [46] Lovász & Kannan 1999, STOC; [52] Mitrophanov 2003, J. Appl. Probab. 40, and [53] Mitrophanov 2005, J. Appl. Probab. 42 (general state spaces); [51] Miller & Venkatesan 2006 (Pollard Rho, non-reversible non-lazy); [12] Chung 2005 (Cheeger for directed graphs).
- author: R. Montenegro; P. Tetali; J. A. Fill; M. Mihail; S. Goel; A. Yu. Mitrophanov; B. Morris; Y. Peres.
