# lovasz2021flows — Flows on measurable spaces

László Lovász
Geometric and Functional Analysis 2021 · arXiv:2008.10101 (archived text: v2, 16 Feb 2021) · `pdf/lovasz2021flows.pdf`

**Tier: T2** — peer-reviewed (GAFA), complete proofs, a standard author; used by kun2021measurable for circulations.
**Relevance: 3** — Q12 (a), (b), (c): **the measure-theoretic flow theory in which the programme's edge flows live**: σ-τ flows, existence under capacities, least cost, and the random walk that realises an acyclic flow with its mean number of steps.
**Read:** §1, §2, §4.3 (Thms 4.10–4.17 with the proof of 4.17); §4.2 and §5 skimmed.

## Summary
Extends Hoffman's circulation theorem, max-flow-min-cut, supply-demand and minimum-cost duality to a standard Borel space with a measure on its square. Existence proofs use Hahn–Banach. An acyclic flow is decomposed into walks by running the Markov chain it defines.

## Key points
- [V] **σ-τ flow (§4.3)**: a measure ϕ ≥ 0 on J × J whose marginals satisfy ϕ₁ − ϕ₂ = σ − τ. [D] For EGF, ϕ(dx, dy) = Σ_i J_i(x)λ(dx)δ_{Φ_i x}(dy), σ = F_init, τ = F_term: flow matching.
- [V] **Supply-demand (Thm 4.11)**: a flow ϕ ≤ ψ from σ to τ exists iff ψ(S × S^c) ≥ σ(S) − τ(S) for every S.
- [P] **Minimum cost (Thm 4.12)**: duality with bounded measurable test functions. With cost 1 it is the weak and strong duality of the least outflow over capacities ψ.
- [V] **Path decomposition (Thm 4.17)**: every acyclic flow is E(τ) for a finite measure τ on walks, obtained by running the walk of the flow; V(τ) counts expected exits, V(τ_n) ≤ ϕ₁. [D] This is EGF's sampling theorem for an acyclic flow; the potential flow is acyclic, u decreasing along each edge used.
- [V] The proofs of existence are not constructive.
- [V] Expansion is not treated: it needs a node measure (§1).
- [D] **A bounded exact flow under a one-sided gap.** Take ψ = C·η, η(dx, dy) = λ(dx)P(x, dy), C = (ess sup φ − ess inf φ)/g. Since ∫_S φ ≤ (sup φ − inf φ)λ(S)λ(S^c) and η(S × S^c) = ⟨1_S, (I − P)1_S⟩ ≥ gλ(S)λ(S^c), Thm 4.11 gives an exact flow with J_i ≤ C w_i, hence f_out ≤ osc(φ)/g a.e. Non-constructive. Checked by linear programming on 185 random symmetric chains of 4 to 11 states, no failure. Not in the paper.

## Verified quotes
> "We call a measure ϕ ∈ M+ (A2 ) a flow from σ to τ , or briefly a σ-τ flow, if ϕ1 − ϕ2 = σ − τ ." — §4.3

> "a feasible σ-τ flow if and only if ψ(S × S c ) ≥ σ(S) − τ (S) for every S ∈ A." — §4.3.1, Thm 4.11

> "For every acyclic measure ϕ ∈ M+ (A2 ) there is a finite measure τ ∈ M+ (B) for which E(τ ) = ϕ." — §4.3.3, Thm 4.17

> "our proofs for the existence various (generalized) flows in this paper are not constructive, because of the use of the Hahn–Banach Theorem." — §1

> "it is clearly needed for extending other graph-theoretic notions, like expansion or matchings" — §1

> "Our results may be considered as extensions of flow theory for directed graphs to the measurable case." — §1 (abstract)

## Methods and evidence
- Standard Borel spaces; no invariance or graph structure needed.

## Limitations and caveats
- No spectral gap and no length bound. No potential (electrical) flow.

## Contradictions and tensions
- The measurable form of [[maksimov2026your]]'s linear program.
- Path decomposition agrees with [[brunswic2024theory]] and [[morozov2025revisiting]].

## Open questions
- Whether the bounded flow of the last [D] item can be made explicit.

## Leads for next round
- cited: Laczkovich [18], closed groups and flows in the function setting
- term: Markov space; double measure space; transshipment
