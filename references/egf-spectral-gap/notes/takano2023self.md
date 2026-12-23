# takano2023self — Self-Supervision is All You Need for Solving Rubik's Cube

Kyo Takano
Transactions on Machine Learning Research 2023 (venue as indexed) · arXiv:2106.03157 (archived text: v5, 23 May 2023) · `pdf/takano2023self.pdf`

**Tier: T3** — the method and its loss are explicit, but one author, few comparisons, no theorem; the use made of it here is a derivation of the reader.
**Relevance: 3** — Q13, one head: **the time-collapsed reversal of a uniform random walk, learned without the time**, on puzzles with one goal state.
**Read:** §1–§4 (method, Algorithm 1, training, inference). Results and scaling skimmed.

## Summary
A network is trained on random scrambles from the goal to predict the last move from the state alone. Solving reverses the predicted moves. Every step n = 1…N of a scramble is a training point and the step number is not given to the network.

## Key points
- [V] The network is « trained to predict the last random move applied to a given state » (§3), and the solver reverses the predictions in sequence.
- [P] **Algorithm 1**: for n = 1 to N, draw m at random, apply it, add (S, m) to the batch. The step n is not recorded.
- [D] **The minimiser is the one-head policy.** With uniform moves of weight w, scrambles of length N from the law f₁ and cross-entropy loss, the best prediction at S is P(last move = i | S) ∝ w Σ_{n≤N} m_{n−1}(previous state). The reversed move from x to y = Φ_i x therefore has probability ∝ w V(Φ_i x), V = Σ_{t<N} Pᵗf₁: exactly α_i = w V∘Φ_i/PV of `SourceHead.lean` with a = 0, T = N.
- [V] The paper uses it for search: beam search over the product of probabilities, not sampling.
- [D] The paper does not mention Cayley graphs. Rubik's cube is one; the 15 puzzle is not, its legal moves depending on the state, so there the formula above needs the state-dependent moves of the scramble.
- [V] In the experiments « redundant or self-canceling » moves are excluded, so the trained object is not exactly the formula above.

## Verified quotes
> "At the heart of our method is a DNN trained to predict the last random move applied" — §3

> "We find a solution path by sequentially reversing the predicted moves from a scrambled" — §3

> "By accumulating the probabilities of paths terminating with each move, we derive the probability distribution of incoming moves at every node." — §3, Fig. 2

> "Additionally, the training process excludes clearly redundant or self-canceling" — §4.4

> "we follow the learned distribution to traverse backward from S to G with the reverse moves" — §3, Fig. 2

> "which is equivalent to 2 billion solutions." — §4.4

## Methods and evidence
- Rubik's cube, 15 puzzle, 7×7 lights out; one trained model per puzzle.

## Limitations and caveats
- One target point. No target law, no stopping probability f₁/(f₁ + PV), no exactness or length statement.
- The identification with α_i is not in the paper [D].

## Contradictions and tensions
- [[douglas2025diffusion]] restates it as « a predictor for the last move » and passes to a time-dependent diffusion model.

## Open questions
- —

## Leads for next round
- cited: McAleer et al. 2018, Agostinelli et al. 2019 (DeepCubeA)
- author: Chervov et al. 2025 (CayleyPy), diffusion distance
