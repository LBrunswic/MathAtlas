# karayel2025derandomization — Derandomization with Pseudorandomness

Emin Karayel
Annals of Formalized Mathematics 1 (2025), 57–102 · doi:10.46298/afm.13477 · arXiv:2404.16614 (v4, 25 Jun 2025) · `pdf/karayel2025derandomization.pdf`

**Tier: T2** — peer-reviewed (AFM, accepted May 2025). The results are machine-checked AFP entries (artifacts). Its libraries are used by others (Tan–Yang's model-counting verification), but only by the author's own report. The mathematics formalized is classical.
**Relevance: 3** — Q4: the only formalization I know of a Margulis–Gabber–Galil-type spectral bound on a discrete torus. It shows which definitions (variational λ_a, λ₂), libraries (type-indexed matrices, simultaneous diagonalization, DFT on Z_n²) and effort (7054 LoC for the expander entry) such a proof takes. Q1: one-sided versus two-sided notions for symmetric operators.
**Read:** full text of §§1–6 and 8 and Appendix A; §7 (the application) skimmed.

## Summary
The paper presents an Isabelle/HOL library of "pseudorandom objects" (k-independent hash families over GF(pⁿ), and random walks on strongly explicit expander graphs) that can be chained, sampled as probability spaces (Giry monad), and exported as code. Its application is the verification of randomized streaming algorithms, notably a space-optimal distinct-elements algorithm. For this note the relevant part is §6. The AFP entry `Expander_Graphs` formalizes regular multigraphs, three expansion conditions (two-sided λ_a, one-sided λ₂, edge expansion h), the Cheeger inequality, a Chernoff bound for expander walks, and the Margulis–Gabber–Galil spectral bound λ_a ≤ 5√2/8 for all n, following Hoory–Linial–Wigderson §8. It also formalizes graph operations: vertex contraction to any size, with bound (λ+1)/2, and powers, with λᵏ. Together these give strongly explicit expanders of every size and every spectral bound.

## Key points
- [V] Effort: the supporting libraries exceed 16300 lines (Appendix A: 16365 LoC in total). The `Expander_Graphs` AFP entry alone is 7054 LoC; finite fields take 7173 LoC (§1, App. A).
- [V] Prior art: the author found Markov-chain formalizations (Perron–Frobenius, MDPs) but "could not find any work on the formalization of expander graphs" (§2.2).
- [V] Notions formalized (§6, §6.1): λ_a(G) = max(|λ₂|, |λ_n|) and λ₂(G) for the symmetric stochastic matrix of an undirected d-regular multigraph (parallel edges and loops allowed), plus edge expansion h(G). Property (1) (λ_a < c) implies (2) (λ₂ < c), and the converse fails. Cheeger relates (2) and (3) qualitatively: (d/2)(1 − λ₂) ≤ h ≤ d√(2(1 − λ₂)) (display garbled; the reading is consistent with HLW Thm 4.11 after normalisation).
- [V] Formalization design (§6.1–6.2): λ_a and λ₂ are *defined* variationally, λ_a = max_{‖x‖=1, x⊥u} |xᵀAx| = max ‖Ax‖ and λ₂ = max_{‖x‖=1, x⊥u} xᵀAx, then proved equal to the eigenvalue definitions. This lets theorems avoid the stochastic matrix, and so avoid the types-to-sets assumption needed for the type-indexed (HOL-Library, Harrison-style) matrix representation. Identifying u as an eigenvector when eigenvalue 1 has multiplicity > 1 used simultaneous diagonalization of A and J (Echenim's formalization).
- [V] MGG bound: Gabber–Galil's concrete bound λ_a(G_n) ≤ (5/8)√2 ≈ 0.884 is formally proved for all n ("the best-known spectral bound"), following HLW §8. The author reduced the number of case splits with one extra symmetry argument (§6.3). The proof "heavily relies on the discrete Fourier transform on the torus Z/nZ × Z/nZ, followed by a number of careful decoupling steps, a partial order, many case splits, and symmetry arguments" (§6.3).
- [V] The article's informal description of the formalized family has each (x, y) joined to (x±1, y), (x, y±1), (x, y±x), (x±y, y) (§6.3). This differs from HLW Construction 8.1 (shears by 2 composed with unit shifts); see Contradictions.
- [V] Graph operations: contracting an expander to any vertex count yields degree 2d and spectral bound ≤ (λ_a + 1)/2, a generalization of Murtagh et al. who showed 1/4 → 1/2. With a square between n and 2n this gives strongly explicit degree-16 expanders with bound (5√2 + 8)/16 ≈ 0.942 for every vertex count. Powers give λ_a(Gᵏ) ≤ λ_a(G)ᵏ (§6.4).
- [V] Chernoff bound for expander walks (`expander_chernoff_bound`): deviation threshold c + Λ with probability ≤ 2exp(−l c²) (§6, eq. 6.4, §6.4).
- [V] Ramanujan graphs and other Cayley-graph constructions "heavily rely on representation theory, which would require much more groundwork in Isabelle/HOL"; the author calls their formalization "a significant open problem" (§6.3).
- [V] Lee [Lee24] gives a weaker spectral bound for the same family with a less complex proof (§6.3).
- [V] Transfer to Lean and other provers is possible but "may require the development of additional libraries for algebra, analysis, and probability theory" (§8).

## Verified quotes
> "The supporting libraries require more than 16300 lines of code4 because the construction of the pseudorandom objects builds on mathematical foundations such as (nonprime) finite fields and spectral graph theory." — §1

> "There is work on the formalization of Markov Chains, for example the Perron–Frobenius theorem [Thi21; Thi17], and Markov decision processes [Höl17; SA23]. I could not find any work on the formalization of expander graphs." — §2.2

> "Moreover, it is essential to note that parallel edges and self-loops are allowed." — §6

> "Property (1) of course implies Property (2). The converse is not true. The Cheeger inequality shows that Property (2) and (3) are qualitatively equivalent:" — §6

> "For such graphs all three types of expansion conditions are introduced. As well as theorems such as the Cheeger inequality, Eq. 6.1 or 6.2, and the previously mentioned Chernoff bound for random walks (Eq. 6.4.)" — §6.1

> "The proofs rely heavily on matrix algebra." — §6.1

> "The alternative representation—the one I chose—is part of the HOL-Library and relies on numeral types." — §6.1

> "To be able to use the type-based representation, it was necessary to rely on the types-to-set mechanism [Kun16; KP16]." — §6.1

> "A trick I employed is to introduce λa (G), λ2 (G) using the variational definitions (Eq. 6.1 and 6.2), i.e., without referring to the stochastic matrix, and show they are equivalent to the spectral definition, i.e., with respect to the multiset of eigenvalues." — §6.1

> "The best strategy to solve this problem is to use simultaneous diagonalization." — §6.2

> "different family of graphs, a concrete spectral bound: λa (Gn ) ≤ 58 2 ≈ 0.884." — §6.3

> "Then each vertex (x, y) ∈ Gn is connected to the vertices: (x + 1, y), (x − 1, y)(x, y + 1), (x, y − 1), (x, y + x), (x, y − x), (x + y, y), (x − y, y)" — §6.3

> "It heavily relies on the discrete Fourier transform on the torus Z/nZ × Z/nZ, followed by a number of careful decoupling steps, a partial order, many case splits, and symmetry arguments." — §6.3

> "For example, Lee [Lee24] shows a weaker spectral bound for the same family but with a less complex proof." — §6.3

> "The formalized proof [Kar23d, Expander_Graphs_MGG] obtains the best-known spectral ... bound 58 2 and follows the previously mentioned proof by Hoory et al." — §6.3

> "The proofs heavily rely on representation theory, which would require much more groundwork in Isabelle/HOL." — §6.3

> "I believe the formalization of such a construction is a significant open problem." — §6.3

> "Using the Margulis construction and the fact that there is a square between any n and 2n (inclusive), it follows that there is a strongly explicit expander graph with spectral bound ... (5 2 + 8)/16 and degree 16 for every vertex count." — §6.4

> "It is easy to verify that λa (G k ) ≤ λa (G)k ." — §6.4

> "theorem expander_chernoff_bound:" — §6.4

> "Expander Graphs [Kar23d] Formalization and construction of (strongly explicit) expander graphs. Section 6 summarizes this AFP entry. (7054 LoC)" — §A (Appendix, p. 101)

> "While this work has been done in Isabelle/HOL [NPW02], the approach is transferrable to other theorem provers/checkers/proof assistants such as Agda, Rocq, Idris, Lean, etc. However, depending on the proof assistant, this may require the development of additional libraries for algebra, analysis, and probability theory." — §8

> "The mathlib library [Com20] in Lean has a proof of existence for both prime and non-prime finite fields." — §2.2

## Methods and evidence
- Data / setting: Isabelle/HOL; finite undirected regular multigraphs; symmetric stochastic matrices over type-indexed vector spaces (HOL-Library numeral types, Harrison's representation); Giry monad for probability; code export.
- Baselines: textbook proofs (HLW06 §8 for MGG; Murtagh et al. for contraction).
- Evaluation: machine-checked proofs (AFP); no numerical experiments on spectral gaps.
- Artifacts: AFP entries `Expander_Graphs` (theories `Expander_Graphs_Eigenvalues`, `Expander_Graphs_MGG`, `Expander_Graphs_Strongly_Explicit`, `Expander_Graphs_Power_Construction`, and others), `Universal_Hash_Families`, `Finite_Fields`, `Distributed_Distinct_Elements`.

## Limitations and caveats
- Only finite, undirected (symmetric) graphs. Nothing on non-self-adjoint operators, infinite-dimensional L², the continuous torus, or compact groups.
- The informal description of the MGG family in §6.3 (unit shears plus pure unit translations) does not match HLW §8's family (shears by 2 composed with unit shifts), although the text says the formal proof follows HLW §8. Which graph the AFP theory defines was not checked; the constant 5√2/8 should be tied to the formal definition, not to the prose.
- The Cheeger display and the 5√2/8 constant are garbled in the PDF text. The constant is confirmed by the "≈ 0.884" in the same sentence.
- Abstract versus body: the abstract claims a library for verifying derandomized algorithms and its use for Błasiok's distinct-elements algorithm. The body and appendix support this (distinct elements is a separate AFP entry). No overstatement found.

## Relevance to the questions
- **(i) Notion.** Two-sided λ_a (= ‖A|u^⊥‖ for symmetric A) and one-sided λ₂ (top of the spectrum on u^⊥), both defined variationally. λ_a < c ⇒ λ₂ < c, and not conversely (bipartite-type examples). Only λ_a enters the walk Chernoff bound, and only λ₂ enters Cheeger. Nothing on non-symmetric μ.
- **(ii) Constants.** λ_a(MGG_n) ≤ 5√2/8 ≈ 0.884 for all n, machine-checked. Contraction: ≤ (λ + 1)/2, so (5√2 + 8)/16 ≈ 0.942 at degree 16 for all sizes. Powers: λᵏ. All are for finite graphs, not for operators on L²(Tᵈ).
- **(iii) Computation.** None numerical. The spectral bound is a uniform-in-n analytic proof (Fourier plus a partial order plus case splits), i.e. a certified **upper** bound on λ_a, which is a lower bound on the gap, for an infinite family.
- **(iv) Lean.** This is the template for the closest Lean target in lean-egf: a Margulis-type Fourier proof for affine torus maps. Things to take from it: (a) define the gap variationally (sup of the Rayleigh quotient over mean-zero unit vectors), which matches EGF's `HasBGSpectralGap`, and keep the two-sided version (sup |⟨Pf,f⟩| or ‖P|L²₀‖) separate from the one-sided one. (b) Expect thousands of lines: 7054 LoC in Isabelle for finite graphs, including linear-algebra infrastructure that Mathlib already has (`Matrix.IsHermitian` spectral theorem, `ZMod` characters and `ZMod.dft`; names to be confirmed by mathlib-scout). (c) The continuous-torus version replaces the DFT on Z_n² by Fourier series on L²(T²) (Mathlib: `fourierBasis` on `AddCircle`, multivariate torus Fourier; to be checked) and removes the cos/"diamond" part, so it should be *shorter* than the finite proof. (d) Ramanujan/LPS-type bounds for S² should be carried as cited Props: even finite Ramanujan graphs are, per the author, an open formalization problem.

## Contradictions and tensions
- [[hoory2006expander]]: this paper's prose describes the MGG family as unit shears plus pure unit translations, while HLW §8 (which the formal proof is said to follow) uses shears by 2 composed with unit shifts, and HLW §2.2's Margulis graph uses unit shears with +1 shifts. The same constant 5√2/8 is attached to these different families. To resolve, read the AFP `Expander_Graphs_MGG` definition. Mirrored in [[hoory2006expander]].
- [[fan2018hoeffding]] (round 5): the general-state, non-reversible Hoeffding bound with variance proxy (1+λ)/(1−λ)·Σ(bᵢ − aᵢ)²/4 under the absolute L² gap is the general-space counterpart of this AFP entry's expander-walk Chernoff bound (finite regular graphs, λ_a). Neither is in Mathlib at the pin (rounds/mathlib-inventory.md, round-5 section).

## Open questions
- Which exact 8-regular graph does `Expander_Graphs_MGG` define, and does its proof follow HLW's partial order verbatim? HLW's order fails for unit shears; see [[hoory2006expander]].
- Can the Isabelle proof be ported to an L²(T²) statement with Fourier series instead of the finite DFT? What is Lee [Lee24]'s simpler argument, and does it cover unit shears or EGF's {S, T}?

## Leads for next round
- term: strongly explicit expander; variational definition of λ_a / λ₂; simultaneous diagonalization; types-to-sets; expander Chernoff bound; vertex contraction of expanders.
- cited: [Kar23d] Karayel, Expander Graphs, AFP 2023 (read the MGG theory); [Lee24] J. R. Lee, On expanders from the action of GL(2,Z), arXiv 1301.6296 (simpler, weaker MGG proof); [JM85]/[JM87] Jimbo–Maruoka; [GG81] Gabber–Galil; [Mur+19] Murtagh et al. (contraction); [Ech22] Echenim (simultaneous diagonalization in Isabelle); [Thi21; Thi17] Thiemann (Perron–Frobenius in Isabelle); [KLN06] Kassabov–Lubotzky–Nikolov; [Lub11] Lubotzky (expander Cayley graphs survey).
- author: Emin Karayel; Yong Kiam Tan; René Thiemann (Isabelle matrices, Perron–Frobenius).
