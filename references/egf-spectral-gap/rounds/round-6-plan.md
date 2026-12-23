# Round 6 plan — exact flows with a prescribed divergence (T-egf-quant-flow-litreview)

Written before any search of the round. Round 5 established that flow matching is the conservation
equation of a stopping rule (`[V beveridge2010exit, levin2008markov, korolev2026stop]`), and that for a
**fixed** kernel the least exact length is a sup-norm quantity, possibly infinite for EGF. This round
asks what is known when the **transition weights are free**.

## The construction to place

`[D]`, planned for Lean (T-egf-quant-exact-steering). λ a probability, Φ₁…Φ_p λ-preserving, the family
closed under inversion with symmetric weights w, P f = Σ wᵢ f∘Φᵢ, a gap g on L²₀(λ),
φ = f_init − f_term.
- Potential: (I − P)u = φ.
- Edge flow: J_i = w_i (u − u∘Φ_i)⁺, with outflow − inflow = φ.
- Policy: α_i = J_i / Σ_j J_j, stopping with probability f_term/(f_term + Σ_j J_j).
- Length: E τ ≤ 1 + ‖φ‖₂/√(2g).

## Questions (added to Q1–Q11)

- **Q12 — exact flows.**
  - **(a)** Is the potential flow used as a transition policy to sample a prescribed law, on Markov
    chains or measured group actions, and is the bound ‖φ‖₂/√(2g) stated? Under which name?
  - **(b)** L¹ or bounded flows of a prescribed bounded divergence on graphings: is "a gap gives exact
    transport with finite mean length" stated, and what is known without a gap?
  - **(c)** Non-acyclic GFlowNets: the least expected trajectory length, and the role of a fixed
    uniform backward policy.
  - **(d)** Random walks on ℝ² or 𝕋² under SL₂(ℤ) with state-dependent weights and an attracting
    fixed point.

## Rows

Budget: 10 to 18 papers read, tagged `r6#n`. The names in the query column marked (m) are leads from
memory, unverified until `kb.py` resolves them and the PDF is read.

| # | derived from | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | (a); round-5 dictionary | terminology | electrical flow random walk sampling; Thomson's principle Markov chain; unit current flow as a random walk; "electric flow sampling" (m) | a paper that runs the walk with probabilities proportional to the current and states where it stops: the policy is then prior art |
| 2 | (a), the length | terminology | Beckmann minimal flow graph; p-Beckmann, effective resistance between measures (m); Wasserstein-1 bounded by a negative Sobolev norm, spectral gap (m) | the inequality "transport cost ≤ ‖φ‖₂/√(2g)" or its W₁ ≤ Ḣ⁻¹ form: the length bound is then prior art |
| 3 | (a), machine learning | terminology | discrete flow matching, rate matrix from a positive part, kinetic-optimal flux (m); Poisson flow generative models (m) | a generative model that solves a graph Poisson equation and uses the positive part of a gradient as a rate |
| 4 | (b) | named work | Lovász flows on measurable spaces (m); Laczkovich circle squaring (m); Marks–Unger (m); Grabowski–Máthé–Pikhurko (m) | bounded divergence ⇒ bounded flow under expansion: exact transport with bounded length, stronger than the L¹ statement |
| 5 | (b), adversarial | adversarial | Kechris–Miller; Lyons–Nazarov; cocycle/coboundary with no L¹ transfer function; irrational rotation (m) | an amenable or rotation case where exact finite-mean transport fails: the gap cannot be dropped |
| 6 | (b), (a) | terminology | mean-length bounds for allocations/transport of stationary measures; shift-coupling; controlled stopping | "exact with finite mean" under a gap in the point-process or ergodic literature |
| 7 | (c); morozov2025revisiting's open question | recency + named work | non-acyclic GFlowNet expected trajectory length; minimal total flow; Deleu 2025 (lead of morozov2025revisiting); morozov2026learning (candidate); brunswic2026universality (read) | a characterisation of the minimum over all policies as an optimal transport cost |
| 8 | (c) | terminology | GFlowNet uniform backward policy; maximum entropy backward policy | a theorem on the uniform backward policy: reversibility, length, or "one network" |
| 9 | (d); round-4 synthesis, "What the literature does not settle (α)" 1 | terminology | place-dependent random walk SL₂(ℤ) torus; state-dependent weights, attracting fixed point; Euclid algorithm random walk | a published example of sinking at the origin, or a theorem excluding it |
| 10 | the claim itself | adversarial | sampling from an electrical flow: limitations; hitting time of the current walk; lower bounds | evidence that the bound, or exactness, needs more than stated |
| 11 | saturation | citation snowballing | `KB chain` from the T1/T2 round-6 papers | share already in the KB |

## Process

As rounds 4 and 5: `kb.py` for every record, quotes verified against `text/`, `[D]` for derivations.
Web hits enter by `--found-by web:<query>`. Nothing outside this directory is written; no git write.
