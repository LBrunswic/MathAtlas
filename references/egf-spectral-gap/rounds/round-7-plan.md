# Round 7 plan — the one-head and the two-head policies (T-egf-quant-heads-litreview)

Written before any search of the round. What comes first was read in the archive only: the notes and
`text/` of earlier rounds. The citation chain logged as round 7 in `searches.jsonl` was run at the end
of round 6; it is counted here.

## The constructions to place

λ a probability, Φ₁…Φ_p λ-preserving bijections, constants wᵢ, P u = Σ wᵢ u∘Φᵢ, P* its adjoint,
‖Pᵀ‖ < 1 on L²₀(λ) for some T. **No inverse move is available.**
- **Two heads** (`EGF/Quant/TwoHeads.lean`): Jᵢ(x) = wᵢ(U(x) + V(Φᵢx)); one round is
  U = Σ_{t<T} P*ᵗf₀, V = Σ_{t<T} Pᵗf₁; iterating on the residual is exact; 𝔼τ ≤ C + K log(M₀M₁).
- **One head** (`EGF/Quant/SourceHead.lean`): U = 0, V = a + Σ_{t<T} Pᵗf₁, αᵢ(x) = wᵢV(Φᵢx)/PV(x);
  backward weights constant; error ε from λ; 𝔼τ ≤ 1 + ε/2 + a + T.

## The planner's observation, tested first

`[D]`, by hand, then on 200 random permutation families (5 to 39 points, 2 to 4 moves; error below
3·10⁻¹⁴):
1. The walk from f₀ with weights w has visits U and edge counts wᵢU(x). The inverse walk from f₁ has
   visits V, and crosses the edge Φᵢx → x with expected count wᵢV(Φᵢx). Read backwards in time this is
   the count on x → Φᵢx. So **J is the expected edge count of « T steps of the walk from f₀, then T steps of
   the inverse walk from f₁, reversed »**: correct.
2. Total flow = 2T, the sum of the two legs: the length bound of one round is the length of the legs.
3. The one-head policy, stopped with probability f₁/(f₁ + PV) and started from Pᵀf₁, has final law f₁
   exactly. Since V = f₁ + PV − Pᵀf₁, the move x → Φᵢx has the form wᵢV(Φᵢx)/PV(x) of an h-transform.
4. The passage from the two-leg process (which knows its time and its leg) to one Markov policy keeps
   the edge counts and loses the clock. This « time collapse » has to be placed on its own.

**Consequence for the search.** The policy is a composition of three possibly known items: (A) route by
a random walk to the uniform law and back along a reversed walk; (B) sample a law by reversing a noising walk;
(C) replace a process by the stationary policy with the same occupation counts. The search looks for
each, then for a source that joins them.

## What the archive already says

- `brunswic2026universality` Theorems 20 and 21: with a frozen star backward policy and a free star
  inflow f ≥ 0, the flows on a general state space are weakly L^p universal under a summable mixing sum,
  proof by « truncating the Neumann series of the Green operator and clipping »; exact at p = ∞. This is
  the one-head family with constant weights as a special case. Q12 did not use it for the source head.
- `morozov2025revisiting` Prop. 3.7, 3.8, Cor. 3.11; `lovasz2021flows` §4.3 (edge counts of a law on
  walks, Thm 4.17); `marks2017borel` §4 (flows from averages of f₀ − f₁, telescoped).
- `levin2008markov` §17.6 (h-transform), (1.32) (time reversal); `deleu2025generative` §4.1.2 (a clock added
  to a cyclic graph; the least flow of given divergence): the reverse passage of item 4.

## Questions

- **Q13 — head constructions.** For one head and for two: **(p)** policy, **(e)** exactness, **(l)** length, one
  verdict each among: known; known on finite spaces; elementary combination, statement not found; not
  found. The criteria are those of the roadmap block.

## Rows

Budget 8 to 15 papers, tagged `r7#n`. Names marked (m) are leads from memory (planner or reader).

| # | derived from | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | (A); block (a) | named work | Sinclair 1992, multicommodity flow from random walks (m); Valiant's randomized routing (m); oblivious routing by random walks | a flow between two laws made of p(x,y)·visits plus reversed visits: the two-head policy on finite chains |
| 2 | (B); block (e) | terminology | discrete diffusion on groups and Cayley graphs; learning the last move of a scramble (m: Takano, Rubik's cube) | a sampler ∝ Σ_t m_t(neighbour) without the time: the one-head policy, collapsed |
| 3 | (B), (C) | terminology | time-independent / time-homogeneous discrete diffusion; random stopping time denoising | the time collapse stated for generation |
| 4 | (C) | named work | occupation measures and stationary policies, Derman–Strauch (m), Altman (m) | the general theorem on the time collapse |
| 5 | block (a) | named work | Doob h-transform with a Green potential; time reversal from a last exit or cooptional time, Nagasawa (m), Chung–Walsh (m) | the one-head policy as the reversal of a killed walk |
| 6 | block (b) | named work | Lovász–Winkler, Mixing times; filling scheme; Baxter–Chacon (m); infinite state spaces | exact stopping of finite mean from an L² gap; a rule through π |
| 7 | block (c) | named work | residual demand and congestion approximators, Sherman (m); Laplacian solvers for directed graphs (m) | the iteration as a known device |
| 8 | block (d) | terminology | transport kernels between stationary measures, Last–Thorisson (m); Beckmann flow, expander, L² density | exact transport from a gap, forward moves only |
| 9 | block (e) | terminology | GFlowNet, two flow functions; uniform backward policy; reversible; edge flow as a sum of state flows | the policy as a parametrisation |
| 10 | exactness | adversarial | semigroup actions with a gap, no inverses; coboundary with positive parts; directed expansion | exactness between densities without inverse moves |
| 11 | length | terminology | expander routing O(log n), random-walk routing in directed expanders; lawler2009mixing, harsha2008minimizing (deferred) | a logarithmic length for a flow or a stopped policy |
| 12 | saturation | citation snowballing | chain from the T1/T2 round-7 papers | share already in the KB |

## Stop rule

Stop early if one source gives policy, exactness and length together (rows 1 to 3).

## Process

As rounds 4 to 6: `kb.py` for every record, quotes verified against `text/`, `[D]` for derivations. Web
hits enter by `--found-by web:<query>`. Nothing outside this directory is written; no git write.
