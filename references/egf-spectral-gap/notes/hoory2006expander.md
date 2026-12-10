# hoory2006expander — Expander graphs and their applications

Shlomo Hoory, Nathan Linial, Avi Wigderson
Bulletin of the American Mathematical Society 43(4) 2006, 439–561 · doi:10.1090/s0273-0979-06-01126-8 · `pdf/hoory2006expander.pdf` (official Bull. AMS PDF; the refs.jsonl `pdf`/`text` fields are null but `text/hoory2006expander.txt` exists and was used)

**Tier: T1** — standard peer-reviewed survey (Bull. AMS), the textbook reference for spectral expansion. Its §8 proof has been independently machine-checked in Isabelle ([[karayel2025derandomization]]), and the facts it reports (Alon–Boppana, Cartier, Cheeger–Dodziuk–Alon–Milman, Gabber–Galil) are classical.
**Relevance: 3** — Q2/Q3: §8 is the classical precedent for a Fourier-analytic, fully explicit spectral bound for an affine SL₂(Z)-family on a torus. Q1: notions for symmetric operators (λ₂ vs max |λᵢ|, bipartite obstruction, Kazhdan constant). Q2: Alon–Boppana / tree lower bounds.
**Read:** §1 overview (skimmed), §2, §3.1, §4.3–4.5, §5 (5.1–5.3), §6.3, **§8 in full**, §11 intro, §11.1.3, §11.4. Not read: §§7, 9, 10, 12, 13 and most of §11.1–11.3.

## Summary
A 123-page survey of expander graphs from the computer-science side. Expansion is defined combinatorially (edge expansion h(G)) and spectrally (second eigenvalue of the adjacency matrix of a d-regular undirected graph), and the two are linked by the discrete Cheeger inequality. Random walks mix in ℓ² at rate λ/d per step, extremal bounds come from the infinite d-regular tree (spectrum [−2√(d−1), 2√(d−1)], Alon–Boppana), and Ramanujan graphs meet them. §8 gives a complete elementary proof (after Gabber–Galil, Jimbo–Maruoka, Boppana) that the 8-regular Margulis-type graphs on Z_n × Z_n, built from (x, y) ↦ (x+2y, y), (x, 2x+y), their e-shifted versions and inverses, have a uniform spectral gap. The proof Fourier-transforms the quadratic form, turns the affine maps into permutations of frequencies (by the inverse transpose) times phases, and bounds the resulting form term by term with a weighted AM–GM inequality whose weights come from a partial order on Z_n². The survey states the continuous-torus analogue (Theorem 4.4) without proof.

## Key points
- [V] Construction 8.1: G_n on Z_n × Z_n, T₁ = [[1,2],[0,1]], T₂ = [[1,0],[2,1]], e₁ = (1,0), e₂ = (0,1). The neighbours of v are T₁v, T₂v, T₁v + e₁, T₂v + e₂ and the images under the four inverse maps. The graph is 8-regular, undirected, with loops and multi-edges allowed (§8).
- [V] Theorem 8.2 (Gabber–Galil): λ(G_n) ≤ 5√2 < 8 for every n, i.e. normalised second eigenvalue ≤ 5√2/8 ≈ 0.884 (§8). The survey proves in full only the weaker per-term bound 3.65 (versus 5√2/2 ≈ 3.53), i.e. λ ≤ 7.3, normalised ≈ 0.9125 (§8.2).
- [V] Margulis' 1973 proof was existential, via Kazhdan's property (T) (Margulis' SL₃ → affine-SL₂ reduction, §11), and gave no explicit gap. Gabber–Galil obtained an explicit bound by classical harmonic analysis, Jimbo–Maruoka improved it with Fourier analysis on Z_n², and the survey presents Boppana's simplification (§8).
- [V] Proof structure (§8.1–8.2): (1) the variational formula reduces to Σ_z f(z)[f(T₁z) + f(T₁z+e₁) + f(T₂z) + f(T₂z+e₂)] ≤ (5√2/2)Σ f² for mean-zero f (Thm 8.3). (2) The shift property says f(Ax+b) has Fourier transform ω^{−⟨A⁻¹b,y⟩} f̂((A⁻¹)ᵀ y), so the form becomes Σ F(z)·conj[F(T₂⁻¹z)(1+ω^{−z₁}) + F(T₁⁻¹z)(1+ω^{−z₂})] with F(0) = 0 (Thm 8.7). (3) Pass to G = |F| and use |1+ω^{−t}| = 2|cos(πt/n)| (Thm 8.8). (4) Apply 2αβ ≤ γα² + γ⁻¹β² with γ(x, y) ∈ {α, 1/α, 1} set by a partial order (|z₁′| ≥ |z₁| and |z₂′| ≥ |z₂|, one strict, coordinates in [−n/2, n/2)), α = 5/4. (5) Split frequencies: outside the "diamond" |z₁| + |z₂| ≥ n/2 the cosines sum to ≤ √2. Inside, Prop. 8.9 (case analysis) shows that of T₁^{±1}z, T₂^{±1}z either three are > z and one < z, or two are > z and two incomparable, so the weights sum to 3/α + α or 2/α + 2 ≤ 3.65.
- [P] Reader's adaptation to the continuous torus (not in the survey): on L²₀(T²) without translations, the Fourier side is ℓ²(Z² \ 0), there are no cos factors and no diamond split, and Prop. 8.9's case analysis holds for every z ≠ 0 with the maps [[1,2],[0,1]], [[1,0],[2,1]]. Choosing α = √3 gives ‖(1/4)Σ_{A ∈ {T₁^{±1}, T₂^{±1}}} f∘A‖_{L²₀} ≤ 2√3/4 = √3/2 ≈ 0.866. **The same partial order fails for unit shears** [[1,1],[0,1]], [[1,0],[1,1]]: at z = (3, 2) two neighbours go up and two go down, so the weights sum to 2α + 2/α ≥ 4. It also fails for EGF's {S = [[0,−1],[1,0]], T = [[1,1],[0,1]]}^{±1} (S gives incomparable points, T one up and one down). The shear-by-2 choice is load-bearing for this proof. A cross-check, also the reader's: √3/2 = 2√3/4 is exactly Kesten's spectral radius for the free group of rank 2 with 4 symmetric generators, and ⟨T₁, T₂⟩ is the free Sanov subgroup of SL₂(Z). So the bound is plausibly sharp; this is unverified.
- [V] Continuous analogue (§4.3, Theorem 4.4, Margulis / Gabber–Galil): on the torus I × I with T(x, y) = (x+y, y), S(x, y) = (x, x+y) mod 1 and inverses, there is an explicit ε > 0 with µ(A ∪ Γ(A)) ≥ (1+ε)µ(A) for µ(A) ≤ 1/2. This is a measure-expansion (isoperimetric) statement; the survey gives neither ε nor a proof. Linial–London proved the sharp analogue for the same maps on R² (no mod 1) (§4.3).
- [V] §8 notes that the linear maps alone (no affine shifts) suffice for expansion when n is prime, via SL₂(p) representation theory (Selberg 3/16, Lubotzky's property (τ)), a proof "far from elementary" (§8, §11).
- [V] Notions (§2–3): λ(G) = max(|λ₂|, |λ_n|) is the norm on 1^⊥; λ₂ alone is the top of the spectrum on 1^⊥. Cheeger–Dodziuk–Alon–Milman: (d − λ₂)/2 ≤ h(G) ≤ √(2d(d − λ₂)). ℓ² mixing contracts by α = λ/d per step (Thm 3.3), which needs the two-sided α. A graph is bipartite iff λ₁ = −λ_n, so a one-sided λ₂ bound does not give convergence.
- [V] Extremal (§5): the d-regular tree T_d has spectrum [−2√(d−1), 2√(d−1)] (Cartier). Alon–Boppana: λ₂ ≥ 2√(d−1)(1 − c/Δ²) for diameter Δ. Ramanujan: λ ≤ 2√(d−1). Greenberg–Lubotzky: λ(G_i) ≥ ρ(T) − o(1) for graphs with common universal cover T. Kesten is never cited by name; the tree spectral radius plays that role.
- [V] Kazhdan constant (§11.1.3): K(H, S) = min_{v ⊥ 1} max_{h ∈ S} ‖r(h)v − v‖²/‖v‖², related to the gap g = 1 − λ₂ (normalised) by K/(2|S|) < g < K/2. K is monotone in S, and words of length ≤ m in S give K(H, S) ≥ K(H, S̃)/m (Claim 11.19); the gap lacks this monotonicity.
- [V] Obstructions (§11): an abelian group needs |S| ≥ log|H|/3 for λ(H, S) ≤ 1/2 (Prop. 11.5); solvable groups of bounded derived length cannot be bounded-degree expanders (Lubotzky–Weiss, cited). Expansion depends on the generating set, not only on the group (§11.4).

## Verified quotes
> "Each vertex v = (x, y) is adjacent to the four vertices T1 v, T2 v, T1 v + e1 , T2 v + e2 , and the other four neighbors of v obtained by the four inverse transformations." — §8, Construction 8.1

> "Theorem 8.2 (Gabber-Galil [GG81]). The graph Gn satisfies λ(Gn ) ≤ 5 2 < 8 for every positive integer n." — §8

> "We will, in fact, prove in full a slightly weaker bound on λ that is still smaller than 8." — §8

> "However, his method was inherently existential (using the machinery of Kazhdan’s property (T)) and could not give an explicit lower bound on the spectral gap." — §8

> "In 1987 Jimbo and Marouka [JM87] improved it further using Fourier analysis on the group Z2n . We present here a slight simplification of their proof, due to Boppana." — §8

> "Nevertheless, the simplest known proof that it is an expander (only a few pages of basic linear algebra), which we present here, is still subtle and mysterious." — §8

> "In Section 11 we will see that the linear transformations themselves suffice for expansion, at least when n is a prime." — §8

> "(e) The shift property: If A is a nonsingular 2 × 2 matrix over Zn , b ∈ Z2n and g(x) = f (Ax + b), then" — §8.1, Prop. 8.6

> "This shows how the Fourier Transform behaves under a composition with a nonsingular affine transformation. It is this relation which makes it possible to analyze the non-Abelian group action of 2 × 2 matrices based on Fourier analysis of the Abelian group (Zn )2 ." — §8.1, footnote 15

> "We observe that using Cauchy-Schwartz to upper bound the inner product would give a √trivial upper of 4 times the L2 norm of F" — §8.2

> "Indeed we set α = 5/4, so that γ takes only the values 1, α = 5/4 and 1/α = 4/5." — §8.2

> "If the present approach to proving Theorem 8.2 is viable, then it should work term by term." — §8.2

> "We split the proof into two domains. Outside the diamond in Figure 10" — §8.2

> "In the first case, the left-hand side of (16) is 3/α + α, while in the second case it is 2/α + 2. Since √ α = 5/4, the left-hand side of (15) is bounded by 3.65." — §8.2

> "This is not as good as 5 2/2 = 3.53" — §8.2

> "To define the partial order on Z2n , we use the convention that our variables take values in the interval [−n/2, n/2)." — §8.2

> "We know how to verify Proposition 8.9 only by a case analysis." — §8.2

> "The vertex set of this infinite graph is the unit square (or torus) I × I, where I is the half-open interval [0, 1). The edges are defined by two linear transformations:" — §4.3

> "Theorem 4.4 (Margulis [Mar73], Gabber-Galil [GG81]). There exists an explicit" — §4.3

> "(no mod 1 here; namely the ground set is no longer the unit torus but rather the Euclidean plane R2 ) was recently proved by Linial and London [LL06]." — §4.3

> "Theorem 4.11. Let G = (V, E) be a finite, connected, d-regular graph and let λ be its second eigenvalue. Then" — §4.5

> "uniform distribution shrinks by a factor of α at each step." — §3.1.1

> "The graph is bipartite iff λ1 = −λn ." — §2.3

> "Theorem 2.7 (Alon-Boppana). For every (n, d)-graph, ... λ ≥ 2 d − 1 − on (1)." — §2.5

> "Theorem 5.2 (Cartier [Car72]). The spectrum of the infinite tree Td is ... spec(AT ) = [−2 d − 1, 2 d − 1]." — §5.1.2

> "A d-regular graph G is Ramanujan if λ(G) ≤ 2 d − 1." — §5.3

> "Theorem 6.6 (Greenberg-Lubotzky [Gre95]). Let {Gi } be a family of graphs covered by the same universal cover T . Then λ(Gi ) ≥ ρ(T ) − o(1)." — §6.3

> "The spectral gap of C(H, S) and the Kazhdan constant are therefore related as follows: K(H, S)/(2|S|) < g(H, S) < K(H, S)/2." — §11.1.3

> "Note that this property is not shared by the spectral gap." — §11.1.3

> "The proof relies on a theorem of Kazhdan that the “mother group” of these finite groups, namely SL3 (Z), has the Kazhdan property (T)." — §11

> "While the “mother group” here, SL2 (Z), fails to have Kazhdan property (T), Lubotzky observes that Selberg’s celebrated 3/16 theorem suffices to establish the spectral gap on all these quotients in an identical way." — §11

> "Proposition 11.5. Let H be an Abelian group, and let S be a generating set such that λ(H, S) ≤ 1/2. Then |S| ≥ log |H|/3." — §11

> "In simple words this asks whether expansion is a property of the groups Hi that is independent of the choice of a specific generating set. The answer is negative," — §11.4

## Methods and evidence
- Data / setting: finite undirected d-regular graphs (symmetric adjacency matrices); Cayley graphs of finite groups; infinite analogues on the torus and R² (stated only).
- Baselines: trivial Cauchy–Schwarz bound (4 per term, i.e. λ ≤ 8); Alon–Boppana / Ramanujan as the optimum.
- Evaluation: complete proofs for §8 (weaker constant 3.65), Cartier (partial proof), Alon–Boppana (two proofs), Cheeger; the rest cited.
- Artifacts: none; the §8 argument was later formalized in Isabelle by [[karayel2025derandomization]].

## Limitations and caveats
- The survey treats only symmetric (undirected, reversible) walks. Nothing on non-self-adjoint P, the numerical range, or spectral radius versus norm; reversible Markov chains are mentioned only via conductance (§4.5).
- §8 is for the finite tori Z_n² with shears by **2** composed with unit shifts. The headline constant 5√2 (Thm 8.2) is stated, but only 3.65 per term (λ ≤ 7.3) is proved in full; the survey says so ("a different choice for α and a more careful analysis" gives 5√2/2).
- The continuous-torus statement (Thm 4.4) is an isoperimetric inequality for unit shears with an unstated explicit ε and no proof; the survey has no L²(T²) operator-norm statement. The adaptation to L²₀(T²) in Key points is the reader's.
- The partial-order trick is tied to the specific generators (see Key points). It does not cover unit shears or EGF's {S, T}; a different potential or order would be needed.
- The abstract/overview makes no quantitative headline claim, so there is nothing to compare.

## Relevance to the questions
- **(i) Notion.** For symmetric P: two-sided λ = max(|λ₂|, |λ_n|), the norm on 1^⊥, gives ℓ² contraction per step (Thm 3.3). One-sided λ₂, the top of the spectrum on 1^⊥, is equivalent to edge expansion via Cheeger but does not give convergence: bipartite graphs have λ_n = −d. This is the symmetric analogue of EGF's warning that ⟨Pf,f⟩ ≤ c‖f‖² does not control ‖Pⁿf‖. Kazhdan constant K(H, S) versus normalised gap g: K/(2|S|) < g < K/2 (symmetric S). Nothing on non-symmetric μ.
- **(ii) Constants.** Gabber–Galil: λ ≤ 5√2 for the 8-regular G_n (normalised 5√2/8 ≈ 0.884), uniform in n. Proved here: per-term 3.65 (normalised ≈ 0.9125). Margulis 1973: ineffective (property (T)). Lower benchmarks: tree spectral radius 2√(d−1) (normalised 2√(d−1)/d), Alon–Boppana. Reader's continuous-torus corollary (not in the survey): ‖P‖_{L²₀(T²)} ≤ √3/2 for the four linear maps T₁^{±1}, T₂^{±1} (shears by 2). This needs checking before reuse.
- **(iii) Computation.** No numerics. The method is a **certified analytic upper bound on the Rayleigh quotient**, an upper bound on the top of the spectrum and hence a lower bound on the gap. It is valid uniformly over all frequencies, because the frequency-wise inequality (15) is checked by a finite case analysis on sign patterns plus an elementary trigonometric bound outside the diamond. This "frequency-wise weighted AM–GM with a potential/order" is a template for certifying affine torus families. Truncation to finitely many Fourier modes is not used; the infinite frequency set is handled by a uniform pointwise inequality.
- **(iv) Lean.** The §8 proof is a strong Lean target and the closest classical precedent for EGF family (a). Ingredients: the DFT on ZMod n × ZMod n (Mathlib's `ZMod.dft` / `AddChar`; for T² the multivariate Fourier basis of L²(UnitAddTorus), names to be checked by mathlib-scout), Parseval, the shift rule f(Ax+b) ↦ phase·f̂(A^{−T}y), the pointwise inequality 2ab ≤ γa² + b²/γ, and a decidable case analysis on Z². A Lean theorem for EGF would read: for A₁, …, A_p ∈ SL₂(Z), b_i ∈ R², and a function γ : Z²∖0 × Z²∖0 → R_{>0} with γ(x, y)γ(y, x) = 1 and sup_z Σ_i [γ(z, A_i^{−T}z) + γ(z, A_i^{T}z)]·w_i(z) ≤ 2c, then ⟨Pf, f⟩ ≤ c‖f‖² on L²₀(T²) (with w_i absorbing the |phase-sum| factors). That is a sound **certificate format** for a gap lower bound, and its side condition is checkable symbolically per sign pattern. The isoperimetric Thm 4.4 can be carried as a cited Prop, but it gives no operator constant.

## Contradictions and tensions
- [[karayel2025derandomization]] describes the "Margulis–Gabber–Galil family" with unit shears and pure unit translations, (x±1, y), (x, y±1), (x, y±x), (x±y, y), and says its formal proof follows this survey's §8. §8 here uses shears by 2 composed with unit shifts (Construction 8.1), and §2.2's Margulis example uses unit shears with +1 shifts. These are three different graph families with the same quoted constant. Which one the AFP entry formalizes must be checked against its definition. Mirrored in [[karayel2025derandomization]].
- [[bekka2015spectral]] and [[shalom2000explicit]] (reviewers' derivations there) reach the same value √3/2 for the shears by 2 on L²₀(𝕋²) by the route "amenable stabilisers ⇒ weak containment in λ ⇒ Kesten". Here it is reached by the §8 partial-order argument adapted to ℤ²∖0. Two independent derivations agree, but neither is a published statement. Consistent.
- [[gamburd1999spectra]], [[parzanchevski2017super]]: the tree/Kesten value 2√(d−1)/d used here as the extremal benchmark is the same floor those notes apply to rotation families of S². Consistent.

## Open questions
- Is there an explicit operator-norm bound on L²₀(T²) for the unit-shear Margulis pair (x+y, y), (x, x+y) and inverses, and for EGF's {S, T}, with or without translations? Neither the §8 order nor its obvious variants work. Candidates: Gabber–Galil's original continuous lemma, Jimbo–Maruoka, Lee (arXiv 1301.6296), or relative property (T) of SL₂(Z) ⋉ Z² (Burger) with explicit constants.
- Reader's lead (not from the paper): L²₀(T²) ≅ ℓ²(Z²∖0) is a monomial (quasi-regular) representation of the affine group with virtually cyclic, hence amenable, stabilisers. If it is weakly contained in the regular representation, then ‖P‖ ≤ ‖λ_G(μ)‖ for symmetric μ (Kesten). [[bekka2015spectral]] and [[shalom2000explicit]] now carry reviewers' derivations along this route; a clean published statement is still wanted. Is ‖λ_{SL₂(Z)}(μ)‖ for μ uniform on {S^{±1}, T^{±1}} known in closed form (SL₂(Z) ≅ Z/4 ∗_{Z/2} Z/6)?
- Does the √3/2 continuous-torus bound for shears by 2 appear in the literature?

## Leads for next round
- term: Margulis–Gabber–Galil expander; Jimbo–Maruoka; "shift property" of the DFT under affine maps; weighted AM–GM / partial-order potential method; Cheeger constant; Alon–Boppana; Kazhdan constant of a finite generating set; property (τ); expansion is not a group property; Linial–London symmetrization on R².
- cited: [GG81] Gabber–Galil, Explicit constructions of linear-sized superconcentrators (JCSS 1981); [JM87] Jimbo–Maruoka, Expanders obtained from affine transformations (Combinatorica 1987); [Mar73] Margulis 1973; [LL06] Linial–London, On the expansion rate of Margulis expanders (JCTB 2006); [Lub94] Lubotzky, Discrete groups, expanding graphs and invariant measures (incl. Banach–Ruziewicz); [Kas05a], [Kas05b] Kassabov; [Sha99] Shalom (bounded generation and (T)); [LW93] Lubotzky–Weiss (solvable groups not expanders); [Gre95] Greenberg; [DSV03] Davidoff–Sarnak–Valette; [Fri93] Friedman (test-function proof of Alon–Boppana).
- author: Boppana (course notes for the §8 proof); J. R. Lee (expanders from the action of GL(2, Z), arXiv 1301.6296).
