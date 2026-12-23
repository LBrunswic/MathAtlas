# mohammadpour2024maximum — Maximum entropy GFlowNets with soft Q-learning

Sobhan Mohammadpour, Emmanuel Bengio, Emma Frejinger, Pierre-Luc Bacon
AISTATS 2024 (per OpenAlex) · arXiv:2312.14331 (archived text: v2, 2 May 2024) · `pdf/mohammadpour2024maximum.pdf`

**Tier: T2** — peer-reviewed, proofs given; acyclic setting.
**Relevance: 2** — Q12 (c): what the uniform backward policy is and is not, on acyclic graphs.
**Read:** abstract, §2, §3 (Thms 1–3, Remarks 1–3); experiments not read.

## Summary
The GFlowNet of maximum entropy among those sampling a target has the path-counting backward policy n(s)/n(s′), not the uniform one, on finite acyclic graphs.

## Key points
- [P] **Thm 3**: q(s, a|s′) = n(s)/n(s′), n the number of trajectories from s₀; it gives a uniform law over backward trajectories (Remark 1).
- [V] It equals the uniform backward policy when "the number of paths to all parent nodes is equal" (Remark 3).
- [P] Everything is for acyclic MDPs: n(s) is infinite on a graph with cycles, so nothing transfers to EGF without a discount [D].

## Verified quotes
> "achieve the maximum entropy attainable by GFNs without constraints on the state space" — p. 1, abstract

> "We find the uniform backward if the number of paths to all parent nodes is equal." — §3, Remark 3

> "The backward policy q gives a uniform distribution over all backward trajectories leading to" — §3, Remark 1

> "GFNs assume that the transition function T is acyclic" — §2

## Methods and evidence
- Finite acyclic deterministic MDPs.

## Limitations and caveats
- No trajectory-length statement.

## Contradictions and tensions
- The non-acyclic uniform backward policy is treated by [[morozov2025revisiting]] (existence, uniqueness, possibly large length) and, as a failure on an infinite graph, by [[brunswic2026universality]].

## Open questions
- —

## Leads for next round
- cited: Zhang et al. 2022, uniform backward and flow entropy
