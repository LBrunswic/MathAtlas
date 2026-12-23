# christensen2026beyond — Beyond Fixed Horizons: A Theoretical Framework for Adaptive Denoising Diffusions

Sören Christensen, Jan Kallsen, Claudia Strauch, Lukas Trottner
Transactions on Machine Learning Research 2026 (venue as indexed) · arXiv:2501.19373 (archived text: v2, 21 Jan 2026) · `pdf/christensen2026beyond.pdf`

**Tier: T2** — peer-reviewed as indexed; the propositions used rest on the classical reversal theorems it cites.
**Relevance: 3** — Q13, one head: **the time-homogeneous generative reversal, as an h-transform by the Green potential of the target**, with a random number of steps. The closest generative source for the one-head policy.
**Read:** abstract, §1–§3 (Propositions 3.1–3.4, examples 1–2). §4–§5 and the appendices skimmed.

## Summary
The fixed horizon of a denoising diffusion is replaced by an exponential random time. The forward process and its reversal are then both time-homogeneous, each an h-transform killed at a random time. The backward transform is by the Green potential of the data distribution, and the process is killed on the data.

## Key points
- [V] « a time-homogeneous structure for both the noising and denoising processes, allowing the number of steps to adaptively adjust » (abstract).
- [P] **Proposition 3.3.** The reversal of the h-transform from its lifetime is the h⃗-transform with h⃗(x) = ∫ G_r(x,y)/h(y) α(dy), killed on the support of the data law α.
- [P] **Example 1 (§3.4).** With h = 1 the forward process is the unmodified process stopped at an independent exponential time, and h⃗ = ∫G_r(x,y)α(dy), **the Green potential of the target**.
- [D] **The one-head policy resembles Example 1, with one difference that matters.** V = Σ_{t<T} Pᵗf₁ stands for h⃗, w_iV(Φ_i x)/PV(x) for the transform, f₁/(f₁ + PV) for the killing. But the reversal here is homogeneous because the horizon is exponential and independent, and the potential is the resolvent G_r. With a cut at a fixed T the reversal depends on the time, and the one-head policy has only its visits.
- [V] The authors call the reversal from a random time « much less elaborated in the literature » than from a fixed one (§3.3).
- [P] Symmetric diffusions on ℝ^d only; the start is the law at the lifetime, not a prescribed law.

## Verified quotes
> "denoising processes, allowing the number of steps to adaptively adjust based on the noise" — p. 1, abstract

> "This is accomplished by conditioning the forward process using Doob’s ℎ-transform, which terminates the process at a suitable sampling distribution at a random time." — p. 1, abstract

> "By replacing the fixed deterministic time horizon with a random one" — §1

> "Compared to the deterministic case, the time reversal from a random time is much less elaborated in the literature." — §3.3

> "is killed on the support of" — §3.3, Prop. 3.3

> "has the same dynamics as" — §3.4, Example 1

## Methods and evidence
- Diffusions on ℝ^d; proofs by the general theory of h-transforms; simulations not used here.

## Limitations and caveats
- No discrete state space, no family of moves, no spectral gap, no bound on the lifetime of the kind asked.

## Contradictions and tensions
- Same reversal theorem as [[nagasawa1964time]].
- Discrete counterparts: [[takano2023self]] (time not given to the network), [[douglas2025diffusion]] (time kept).

## Open questions
- Prescribed starting law other than that of the forward process at its lifetime.

## Leads for next round
- cited: Ye, Wu, Liu (first hitting diffusion models)
- cited: Christensen et al., companion on natural conditioning
