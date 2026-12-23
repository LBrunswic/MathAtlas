# kolesov2026electric — Electric currents for discrete data generation

Alexander Kolesov, Stepan Manukhov, Vladimir V. Palyulin, Alexander Korotin
Vyčislitelʹnye metody i programmirovanie 27 (2026) · arXiv:2509.23825 (archived text: v1, 28 Sep 2025) · `pdf/kolesov2026electric.pdf`

**Tier: T3** — peer-reviewed in a national journal per OpenAlex, but proof-of-concept experiments only (1D and 2D), no baseline, and the archived text is the arXiv v1, not the journal version. The construction quoted is elementary and proved.
**Relevance: 3** — Q12 (a): **the potential flow as a generative sampler from p to q on a connected finite graph**, movement rule and stopping rule included. The closest statement to the planned theorem in machine learning.
**Read:** full main text (§1–§6) and Appendix A.1; the closed-form potentials of A.2 were skimmed.

## Summary
ECD²G puts the source law p on input nodes and the target law q on output nodes of a resistor network, solves for the potential, and moves a sample along each edge with probability proportional to the current. The walk ends at the target law. A network learns the currents on a layered graph.

## Key points
- [V] **Movement rule (Def. 3.1).** From v, move to v′ ∈ J_out(v) with probability proportional to the current I(v, v′); at a sink, stop with probability I_snk(v)/(I_snk(v) + outgoing current). [D] With I(x, Φ_i x) = w_i(u(x) − u(Φ_i x))⁺ this is α_i = J_i/ΣJ_j and the stop probability f_term/(f_term + f_out).
- [P] The current is the potential difference over the resistance (Ohm, (4)), and the potential solves the node-voltage equation (App. A, (18)).
- [V] **Exact transport (Cor. 3.3)**: if v ∼ p then T(v) ∼ q. Proof by reference to network flow theory and to absorbing chains.
- [V] **Termination (Prop. 3.2)**: the walk is finite since the current goes from higher to lower potential. [D] A finite-graph argument: on 𝕋² there are infinitely many levels, and termination comes from the finite mean length.
- [V] They state it for a general connected graph (§3.2), then specialize to an L-partite graph where the length is L by construction.
- [P] **No bound on the length**, no spectral gap, no general state space, no group action anywhere in the paper.
- [V] They contrast with GFlowNets: there the edge flows are learned; here resistances are fixed and the flow is computed (§4). Priority claim: "the first generative modeling framework for discrete data grounded in the principles of electrical engineering".

## Verified quotes
> "the first generative modeling framework for discrete data grounded in the principles of electrical engineering" — §1

> "we consider a general electric circuit as a connected graph G(V, E)" — §3.2

> "The transfer of probability mass from source to sink is realized by the stochastic walk on the circuit." — §3.2

> "The probability of transition from vertex v" — §3.2, Def. 3.1

> "the flow of current either terminates with probability prob(term|v), or, if possible," — §3.2, Def. 3.1

> "The denominator represents the total current flowing out of vertex v. Therefore, the probabilities (9) and (10) of movement to neighboring vertices are proportional to the current in the respective edges." — §3.2

> "the movement through the circuit with probabilities proportional to the currents transforms distribution p on V" — §3.2, Cor. 3.3

> "However, current flows from higher to lower potential." — §3.2, Prop. 3.2

> "This result follows directly from classical network flow theory (Ahuja et al., 1993" — §3.2

> "However, they learn edges of a graph unlike our method, where we first predefine resistance of edges and then compute the flow." — §4

> "In this section, we present proof-of-concept experiments for our proposed method" — §5

> "However, the denominator in (9) likely becomes computationally infeasible as the dimensionality and number of categories increase." — §6

## Methods and evidence
- Data / setting: 1D uniform → Gaussian on 50 categories; 2D moons → Swiss roll on 2500 points.
- Baselines, seeds, variance: none. Artifacts: none named.

## Limitations and caveats
- Sources and sinks are assumed disjoint; [D] cancelling min(f_init, f_term) or adding a stop edge removes the assumption, as EGF does.
- Theory is by citation (Ahuja et al.; Kemeny–Snell), not new mathematics.

## Contradictions and tensions
- [[kelner2010electric]] defined the same walk in 2009, with general start and exit laws; it is not cited, so the priority claim holds at most for generative modeling.
- [[morozov2025revisiting]] (non-acyclic GFlowNets) is not cited either.

## Open questions
- Does the journal version add a length bound? Not checked: only arXiv v1 is archived.

## Leads for next round
- term: ECD²G; movement rule; node-voltage equation
- cited: Ahuja–Magnanti–Orlin 1993, Kemeny–Snell 1960
- author: A. Korotin's group (field matching, interaction field matching)
