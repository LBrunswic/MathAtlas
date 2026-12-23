# li2025noise — Is Noise Conditioning Necessary? A Unified Theory of Unconditional Graph Diffusion Models

Jipeng Li, Yanning Shen
NeurIPS 2025 (listed on the conference site) · arXiv:2505.22935 (archived text: v2, 10 Jun 2025) · `pdf/li2025noise.pdf`

**Tier: T3** — peer-reviewed by its listing, but the theorems rest on strong assumptions (nearly non-expansive denoiser) and the proofs were not checked.
**Relevance: 1** — Q13, the time collapse in generation: a sampler without the noise level as input, for discrete noise.
**Read:** abstract, §1, §4 (Theorems 4.1–4.3), §7 skimmed.

## Summary
Graph diffusion models with the noise level removed from the input. The network averages over the posterior of the noise level given the noisy graph. The error is claimed to be O(T/|E|) for edge flips.

## Key points
- [V] « omitting timesteps yields a reconstruction error bounded by O(T/|E|) over T steps » (§1).
- [P] The time is still used to schedule the sampler; only the network does not see it.
- [D] Different from the one-head collapse, which is exact on visit counts and needs no concentration of the posterior.

## Verified quotes
> "omitting timesteps yields a reconstruction error bounded by" — §1

> "challenge this assumption by investigating whether denoisers can implicitly infer noise levels directly from corrupted graph structures" — p. 1, abstract

> "explicit noise-level conditioning is not critical for effective GDMs, allowing" — §4

## Methods and evidence
- Synthetic and real graph data; GDSS and DiGress variants.

## Limitations and caveats
- The noise acts on the edges of a graph that is itself the sample; the state space is not walked.

## Contradictions and tensions
- —

## Open questions
- —

## Leads for next round
- term: noise-unconditional generation; blind denoising
