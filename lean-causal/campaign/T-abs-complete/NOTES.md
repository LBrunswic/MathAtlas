# Complete spacetimes, and the theorem of Geroch

Targets `T-abs-complete` and `T-abs-geroch-complete` (DEC-376). Written by the master on 2026-12-30, **by hand, read by nobody else yet**: check every step.

`M` is a topological spacetime (Hausdorff, countable basis). « Arcs » = causally arc-connected; « locally closed » = each point has arbitrarily small open
neighbourhoods `V` with `≤_V` closed in `V × V`; « closed » = `≤` closed in `M × M`.

**Definition.** `M` is *complete* if every sequence `x_{n+1} ≤ x_n` with `q ≤ x_n` for all `n` converges, and every sequence `x_n ≤ x_{n+1}` with `x_n ≤ q` too.

1. **No time loop.** If `x ≤ y ≤ x`, the sequence `x, y, x, y, …` is monotone and bounded; Hausdorff gives `x = y`.
2. **Compact diamonds, no loop, closed ⇒ complete** (exercise « Increasing sequences » of the notes). Tarentin gives closed. Known: `IsCausal.exists_tendsto_of_chain`.
3. **Clock ⇒ complete.** Arcs, and a strict Cauchy time function `T`. Let `x_{n+1} ≤ x_n`, `q ≤ x_n`, not eventually constant. Put curves end to end: a causal
   curve on `]-∞, 0]` through all the `x_n`. If it had no strict extension before its beginning, prolong it after its end to an inextensible curve
   (`CurvesExtendOneEnd`); along it `T → -∞`, but `T(x_n) ≥ T(q)`. So it extends, and the `x_n` converge. Nothing else is used: not closed, not tarentin.
4. **Complete ⇒ clock.** Arcs, tarentin, without end point, closed, locally closed, admissible measures. The volumes are continuous because `J^±(K)` is closed for `K`
   compact (`AdmissiblePast.continuous_measure_Jminus_of_isClosed_le`). At the ends: if `T ∘ c` is bounded below for `t → -∞`, there is `q ≤ c(t) ≤ c(0)`, as now; by completeness
   `c(t) → x`; by local closedness `x ≤_V c(t)`, so `c` is prolonged by `x`, then before `x` (no end point): `c` was not inextensible. Is « strongly causal » a possible
   replacement for « locally closed »? (`LimitCurves` adjoins a limit with it.) Is one of them needed?
5. **Hopf-Rinow.** `M` locally compact, arcs, closed. Complete ⇒ compact diamonds. Fix `p`; let `P` be the set of the `y` such that `J⁻(V) ∩ J⁺(p)` is in no compact set, for every
   neighbourhood `V` of `y`. `P ⊆ J⁺(p)`. As in part 2 of the proof of the converse of Geroch (lectures/ett/04-geroch.tex, and `CausalScaffold.CauchyClosedOrder.exists_antitone_chain_of_hereditary`), if `P`
   is not empty it contains a decreasing sequence with no limit; it is bounded below by `p`: contradiction. These scaffold files wait on OQ-202: **do not import them**; prove the
   lemma on sequences again, by another route if possible (a limit curve, or a chain argument), or copy its idea with the reason said.
6. **Closed is not needed in 5?** `M` locally compact, arcs, tarentin, push-up, locally closed, each point a limit of its chronological future (true on BTZ lines). Complete ⇒ closed. If
   `(x, w₀)` is in the closure of `≤` and not in `≤`, the bad points `w` for `x` contain a decreasing sequence `w_k` with no limit (part 1 of the same proof). Take `x'` with
   `x ∈ Int J⁺(x')`, and `u_k ≫ w_k`, `u_{k+1} ≪ u_k`, `u_k` closer and closer to `w_k`: possible since `w_{k+1} ≤ w_k ≪ u_k`. As `(x, w_k)` is a limit of relations `a_n ≤ b_n`, with
   `a_n ∈ J⁺(x')` and `b_n ∈ I⁻(u_k)`, we get `x' ≤ u_k`. So `(u_k)` is monotone and bounded, and converges; so does `(w_k)`: contradiction. Hence, in the locally compact case and under
   local hypotheses: **complete ⇔ no time loop and compact diamonds.**
7. **Examples.** (a) `ℝ × X`, `X` geodesic: complete ⇔ `X` complete; compact diamonds ⇔ closed balls of `X` compact. For `X` a separable Hilbert space: all the hypotheses of 4 hold (closed, locally
   closed, measure: `dt`-density times a probability of full support on `X`), and the diamonds are not compact. (b) Minkowski space without the light: complete, with a clock, and `≤` not
   closed: so closed is not necessary in « clock ⇒ complete », nor implied by it.
8. **Questions.** (a) Does a Cauchy surface alone give completeness without local compactness? The sequences above `S` converge (Lemma « Sequences above a Cauchy surface »); those below `S`
   and bounded below are not controlled: a counter-example in infinite dimension is plausible. (b) DEC-21: every maximal chain of `(M, ≤)` Dedekind-complete. Complete ⇒ DEC-21 needs nets or
   a countable cofinality; the converse needs that a supremum is a limit. Under which hypotheses do they agree? (c) Complete ⇔ no indecomposable future set `F ⊆ J⁺(x)` other than the
   `I⁺(y)` (`Causal.IdealPoints`)? One side of time gives one half of completeness only.
