# Adding points by their future: ideal points

Target `T-abs-ideal-points`, for Chapter 9 of `lectures/ett`. 2026-12-30.

Marks: **[L]** proved in Lean (module given); **[H]** proof by hand, below; **[K]** known, reference given; **[S]** sketch only, to be
checked; **[O]** open. The Lean is in `scaffold/CausalScaffold/IdealPoints.lean` and `IdealPoints/`.

## Answers in short

1. `I⁺(x)` is indecomposable as soon as it is not empty. An indecomposable future is a *directed* one; it is the future of a *sequence* when `M` is
   separable, and not always otherwise. With push-up and `J⁺(x)` closed the order is the inclusion of the futures, so `x ↦ I⁺(x)` is
   injective on a causal spacetime; in particular if it is globally hyperbolic and tarentin with no empty `I⁺(x)`.
2. **In general no.** The futures alone have no causality for the plane less a closed timelike segment, whatever the `T1` topology: the
   missing end of the segment is one future with two pasts. The obstruction is a condition: the common past of each indecomposable
   future must be directed. **Yes if `M` is globally hyperbolic**, with the closed limit topology and the relations given by curves; the
   chronological relation is then that of Geroch, Kronheimer and Penrose, but the order can be smaller than the inclusion.
3. The new points of the maximal BTZ-extension are the ideal points **all of whose successors among the ideal points** (themselves included) have a
   punctured neighbourhood isometric to that of a point of the axis of `E₀`. A condition at the point alone is not enough.
   The causality alone does not see them: a causal automorphism of a part of `E₀` exchanges the BTZ line and a line of the past null infinity.
   The topology of `M₂` is induced from `M̂` with the closed limit topology.
4. Yes: an `E_{≥0}`-manifold and its regular part have the same completion, so the points of the massive lines and the BTZ-points are, alike, indecomposable
   futures of the regular part. What differs is the existence.

## 0. Conventions

`M` is a topological spacetime in the sense of the library: a causality on each open set, with the gluing axiom. `≤`, `≪` without index are those of `M`.
Futures are used where Geroch, Kronheimer and Penrose (GKP) use pasts: their « IP », « PIP », « TIP » are here, after time reversal, the indecomposable futures, the
`I⁺(x)`, and the ideal points.

* A **future set** is `F` with `F = I⁺(F)`. It is open.
* It is **indecomposable** if it is not empty and `F = A ∪ B`, `A`, `B` future sets, implies `F = A` or `F = B`.
* `M̂` is the set of the indecomposable futures. An **ideal point** is an element of `M̂` which is not an `I⁺(x)`.
* `F ≤̂ G` if `G ⊆ F`. `F ≪̂ G` if `G ⊆ I⁺(x)` for some `x ∈ F`.
* The **common past** of `F` is `↓F = {a : a ≪ a', F ⊆ I⁺(a') for some a'}`. If `I⁺(a) ≠ ∅`, then `a ∈ ↓F` iff `I⁺(a) ≪̂ F`.

Two facts of the library are used throughout, on a `T1` space: `≪` is dense (`interpolatesOn_of_absolutelyMinimalOn`), and a point with a chronological future is a limit of it
(`AbsolutelyMinimal.mem_Zplus_iff`). Both come from the gluing axiom. So « each point is a limit of its chronological future » is not a hypothesis: it says that no `I⁺(x)` is empty.

## 1. Indecomposable futures

**Proposition 1.1 [L]** (`isIndecomposableFuture_iff`; [K] for spacetimes, GKP). *`M` is `T1`. A future set `F ≠ ∅` is indecomposable iff it is directed: for `x, y ∈ F` there is
`z ∈ F` with `z ≪ x`, `z ≪ y`.*

Proof. Let `F` be indecomposable, `x, y ∈ F`. Cut `F` in `A = I⁺(F ∩ I⁻(x))` and `B = I⁺(F ∖ I⁻(x))`. By density they are future sets, and `A ∪ B = I⁺(F) = F`. Not `B = F`: `x ∈ B` would give
a point of `F ∖ I⁻(x)` before `x`. So `y ∈ A`. Conversely let `F` be directed, `F = A ∪ B`, `a ∈ F ∖ A`, `b ∈ F ∖ B`; take `z ∈ F` before both; if `z ∈ A` then `a ∈ A`, if `z ∈ B` then `b ∈ B`. ∎

Neither push-up nor countability is used; the converse uses no separation.

**Proposition 1.2 [L]** (`isIndecomposableFuture_Iplus_iff`). *`M` is `T1`. `I⁺(x)` is indecomposable iff it is not empty.*

Proof. If `a, b ∈ I⁺(x)`, then `I⁻(a) ∩ I⁻(b)` is a neighbourhood of `x`, and `x` is a limit of `I⁺(x)`. ∎

**Proposition 1.3 [L]** (`exists_seq`, `isIndecomposableFuture_of_seq`). *`M` is `T1`. If `xₙ₊₁ ≪ xₙ` for all `n`, `I⁺({xₙ})` is indecomposable. If `M` is separable each indecomposable future is of this form.*

Proof of the second. Let `(dₙ)` be dense. By direction choose `xₙ₊₁ ∈ F`, `xₙ₊₁ ≪ xₙ`, and `xₙ₊₁ ≪ dₙ` if `dₙ ∈ F`. If `y ∈ F`, the open set `F ∩ I⁻(y)` is not empty and has some `dₙ`; so `xₙ₊₁ ≪ y`. ∎

A countable basis is not needed. What is needed exactly is a countable `D ⊆ F` with `F = I⁺(D)`. If `M` is causally arc-connected the sequence is on a chronological curve, open at its past end.

*Without it* [H]. Let `R` be the long half-line with the order reversed: every countable part of `R` has a lower bound. On `R × ℝ`, with `x ≪ y` when both coordinates increase (locally, along curves),
`M` itself is an indecomposable future and is not the future of a sequence. It is not even the future of a totally ordered set. Such a set would have points `cₙ` with second coordinate below `-n`; all the `cₙ` have
first coordinate above some `ρ`; a point `c` of the set with first coordinate below `ρ` exists, is comparable to each `cₙ`, so is before it, and its second coordinate is below every `-n`. So « directed », and not « of a
chain », is the good definition in general.

**Proposition 1.4 [L]** (`Iplus_subset_Iplus_iff`, `Iplus_injective`). *`M` is `T1`, with push-up, `J⁺(x)` closed and `I⁺(y) ≠ ∅`. Then `I⁺(y) ⊆ I⁺(x)` iff `x ≤ y`. So `x ↦ I⁺(x)` is injective if `M` is
causal, the `J⁺(x)` are closed, no `I⁺(x)` is empty, and push-up holds.*

Proof. `y` is a limit of `I⁺(y) ⊆ I⁺(x) ⊆ J⁺(x)`. The converse is push-up. ∎

* The injectivity is the condition « future distinguishing ». The library has another sufficient condition, `Iplus_injOn_Zplus`: strongly causal and Hausdorff, at the points with `I⁺(x) ≠ ∅`.
* Globally hyperbolic, tarentin and Hausdorff gives `J⁺(x)` closed. **Tarentin does not give `I⁺(x) ≠ ∅`**: the light-like line is globally hyperbolic and tarentin with `I⁺ = ∅`. This is to be asked.
* In a spacetime with a BTZ line the *pasts* do not separate: `I⁻(x) = ∅` at each BTZ-point. This is why futures are the right choice here.

**Proposition 1.5 [L]** (`exists_eq_Iplus`; [K] for spacetimes). *Suppose the diamonds compact, the `J⁻(w)` closed, and push-up. An indecomposable future `F ⊆ J⁺(x)` is `I⁺(y)` for some `y ≥ x`.*

Proof. Let `w₀ ∈ F`. The sets `F ∩ I⁻(w) ∩ I⁻(w₀)`, `w ∈ F`, are directed and lie in the compact set `J(x, w₀)`: their closures have a common point `y`. As `J⁻(w)` is closed, `y ≤ w` for `w ∈ F`; so `F ⊆ I⁺(y)`, each
`w ∈ F` having `w' ≪ w` in `F`. If `y ≪ z`, then `I⁻(z)` is a neighbourhood of `y` and has a point of `F`; so `z ∈ F`. ∎

So in a globally hyperbolic spacetime **the ideal points have an empty common past**: they are added at the beginning, and `F ∈ M̂` is a point iff `F ⊆ J⁺(x)` for some `x`. (Not « iff `↓F ≠ ∅` »: a point of a BTZ line has an empty common past.)
This is the « chronocompleteness » of the literature; Minguzzi, 2608.03476, shows that for spacetimes it is *equivalent* to global hyperbolicity [K].

## 2. Is `M̂` a topological spacetime?

(2026-12-30, for the lecture notes: the closed limit topology on `M̂` is generated by the sets `{F : closure F meets O}`, `O` open, and `{F : closure F misses K}`, `K` compact, the topology of Fell; on a
locally compact space with a countable basis its convergent sequences are those of the closed limits: a standard fact, not proved here.)

### 2.1 What is free, and what is not

`≤̂` is an order, `≪̂` is transitive and contained in it, and push-up holds: if `F ≤̂ G ≪̂ H`, a point `x ∈ G ⊆ F` has `H ⊆ I⁺(x)`; if `F ≪̂ G ≤̂ H`, then `H ⊆ G ⊆ I⁺(x)` [H].
Openness and gluing are not free. They ask a topology, and relations for each open set.

### 2.2 The obstruction

**Theorem 2.1 [L]** (`IdealFuture.exists_common_of_causality`). *`M` is `T1`. Suppose that `M̂` has a `T1` topology and a causality whose chronological relation, on the whole of `M̂`, is `≪̂`. Then for each `F ∈ M̂` the common
past `↓F` is directed: for `a, b ∈ ↓F` there is `c ∈ ↓F` with `a ≪ c`, `b ≪ c`.*

Proof. Put `â = I⁺(a)`, `b̂ = I⁺(b)`. Then `â ≪̂ F`, `b̂ ≪̂ F`, and `I⁺(â) ∩ I⁺(b̂)` is an open neighbourhood of `F` in `M̂`. The past of `F` is not empty; by the gluing axiom on the `T1` space `M̂`, `F` is a limit of it. So there is
`R` with `â ≪̂ R`, `b̂ ≪̂ R`, `R ≪̂ F`. Take `c₁ ∈ R` with `F ⊆ I⁺(c₁)`, and `c ∈ R` with `c ≪ c₁`. As `R ⊆ I⁺(a')` with `a ≪ a'`, `a ≪ c`; the same for `b`. ∎

It is Proposition 1.2 in `M̂`, read for the pasts. Nothing is asked of the topology, not even that it be that of `M` on `M`.

**Theorem 2.2 [L]** (`Barrier.not_exists_causality`). *Let `W = ℝ^{1,1} ∖ ([-1, 0] × {0})`, a closed timelike segment being taken away. On `Ŵ` no `T1` topology has a causality with chronological relation `≪̂`.*

Proof. Let `F` be the trace of `I⁺(0, 0)`: the future of the missing upper end. It is indecomposable, by the points `(δ, 0)`, `δ ↓ 0`. The points `(-1/2, -1/8)` and `(-1/2, 1/8)`, one on each side, are in `↓F`: go up, then to `(δ, 0)`.
A point `c ∈ ↓F` has `c ≪ c'` with `F ⊆ I⁺(c')`, so the time of `c` is negative; a curve to `c` from the left stays on the left, since it would cross the segment; the same on the right. So no `c` is after both. ∎

`W` is an open set of a plane, strongly causal, with the best local properties. It is not globally hyperbolic. This is the reason, known since GKP, to use both the pasts and the futures; the final definition of Flores, Herrera and
Sánchez (1001.3270) takes the pairs `(P, F)` in the relation of Szabados, and `F` gives here two points, one on each side [K]. Theorem 2.1 says that this is not a matter of the choice of a topology.

**[O]** Is the condition of Theorem 2.1 sufficient, for a strongly causal `M`? Do the pairs `(P, F)` always have a causality per open set?

### 2.3 The topologies

* **Coarse**: generated by the open sets of `M` and the sets `{F : y ∈ F}`, `y ∈ M`. The second must be open if `≪̂` is to be, when push-up holds and the `J⁺(x)` are closed. For Minkowski space `𝐌` it is not `T1`: `𝐌 ∈ 𝐌̂` is in every
  neighbourhood of every ideal point.
* **Chronological** (Flores; 1001.3270): `F` is a limit of `(Fₙ)` if `F ⊆ lim inf Fₙ` and `F` is maximal among the indecomposable futures in `lim sup Fₙ` [K].
* **Closed limits** (Hausdorff, Beem; Costa e Silva, Flores and Herrera, 1811.02670; `τ₊` of Müller, 1909.03797): `Fₙ → F` if the closures converge, `cl F = lim inf cl Fₙ = lim sup cl Fₙ`. A future set is given by its
  closure, `F = I⁺(cl F)`. The space of the closed subsets of a locally compact space with a countable basis is compact and metrizable, so `M̂` is **metrizable with a countable basis** [K].
  This is the topology which suits topological spacetimes, which are asked to be Hausdorff with a countable basis.

### 2.4 The globally hyperbolic case

Hypotheses **(GH)**: `M` Hausdorff, locally compact, with a countable basis, strongly causal, with compact diamonds and `≤` closed, causally arc-connected, with push-up, and `I⁺(x) ≠ ∅` for all `x`. They hold for globally hyperbolic Lorentzian manifolds,
and for globally hyperbolic singular flat spacetimes. `M̂` has the closed limit topology.

**Lemma 2.3 [H]** (squeezing). *If `F'ₙ ⊇ Gₙ ⊇ Hₙ`, `F'ₙ → F` and `Hₙ → F`, then `Gₙ → F`.* Clear on the closures. *If `(xₙ)` goes to the past and `F = I⁺({xₙ})`, then `I⁺(xₙ) → F`*: an increasing union.

**Lemma 2.4 [H].** *`x ↦ I⁺(x)` is a homeomorphism of `M` onto a dense open subset of `M̂`. For `y ∈ M`, `{F : y ∈ F}` is open.*

Proof. *Continuous*: if `xₙ → x` and `x ≪ y` then `xₙ ≪ y` for `n` large; if `xₙ ≤ yₙ → y` then `x ≤ y`, and `y ∈ cl I⁺(x)`. *`{F : y ∈ F}` is open*: let `z ∈ F`, `z ≪ y`; if `Fₙ → F` there are `zₙ ∈ cl Fₙ`, `zₙ → z`, so `zₙ ≪ y` and `y ∈ Fₙ`.
*Open image and continuous inverse*: let `Fₙ → I⁺(x)`, `Fₙ ∈ M̂`; I show `Fₙ = I⁺(xₙ)`, `xₙ → x`, for `n` large. If not, there is a compact neighbourhood `K` of `x` such that, for a subsequence, `Fₙ` is not `I⁺` of a point of `K`. Let
`yₖ → x`, `yₖ ∈ I⁺(x) ∩ int K`. For `n ≥ n(k)`, `yₖ ∈ Fₙ`, and `Fₙ` has a point `u ≪ yₖ` out of `K` (if `Fₙ = I⁺(xₙ)` with `xₙ ∉ K`, near `xₙ`; if `Fₙ` is ideal, because a sequence going to the past in `K` would converge, and `Fₙ` would be `I⁺` of its limit).
A curve from `u` to `yₖ` meets the frontier of `K` at `qₖ ∈ Fₙ`, `qₖ ≤ yₖ`. Let `qₖ → q ∈ ∂K`; then `q ≤ x`. If `z ≫ q` then `z ≫ qₖ`, so `z ∈ F_{n(k)}`, and we may take `n(k) → ∞`: `z ∈ cl I⁺(x)`, `x ≤ z`. So `x ≤ q`, and `q = x`, which is false.
*Dense*: Lemma 2.3. ∎

**The relations.** For `U ⊆ M̂` open: `F ≤_U G` if there is a continuous `c : [0, 1] → U` from `F` to `G`, increasing for `≤̂`; `F ≪_U G` if `G = I⁺(y)` is a point and there is such a curve whose restriction to `]0, 1]` is a chronological curve of `M`, and to
`[0, 1]` if `F` is a point.

**Theorem 2.5 [H].** *Under (GH) this is a causality on `M̂`, gluing included; its restriction to `M` is the causality of `M`; `≪` on `M̂` is `≪̂`; it has push-up; and `M` is a future set in `M̂`: nothing of `M` is before an ideal point.*

Proof. *(a)–(c)*: curves are concatenated; a point with something before it is a point of `M` (Proposition 1.5), so a curve which starts in `M` stays in `M`. *Gluing*: cut `[0, 1]` in small intervals, by compactness. *On `M`*: a curve of `M` increasing for `≤` is
causal, by strong causality, and `M` is causally arc-connected. *`≪̂`*: let `F ≪̂ G`; then `G = I⁺(y)`, and `y ∈ F` by Proposition 1.4 and push-up. Let `(xₙ)` be as in Proposition 1.3 with `x₀ = y`; join `xₙ₊₁` to `xₙ` by chronological curves; the curve obtained tends to `F` at its
past end, by Lemma 2.3. The converse is clear.
*Openness.* `I⁺_U(F)` is open, being a union of sets `I⁺_{U ∩ M}(x)`. `I⁻_U(G) = ∅` if `G` is ideal. *Push-up.* `F ≪_U G ≤_U H`: from `c(1/2)` on, all is in `M`, where push-up holds. Let `F ≤_U G ≪_U H` along `c`, and `T = {s : c(s) ≪_U H}`; it is open in `[0, 1]` (openness, below), and `1 ∈ T`. If `T ≠ [0, 1]`, let `s₀ ∉ T` with `]s₀, 1] ⊆ T`, `F₀ = c(s₀)`. By Lemma 2.3 there is a neighbourhood `W ⊆ U` of `F₀` such that `A ⊇ B ⊇ D` with `A, D ∈ W` gives `B ∈ U`. For `s > s₀` close to `s₀`, `c(s) ∈ W`, and there is `G' ≫̂ c(s)` in the open set `W ∩ I⁻_U(H)`, `c(s)` being a limit of its chronological future. Then `F₀ ≪̂ G'` by 2.1; the curve which gives it lies between `F₀` and `G'`, so in `U`. Hence `F₀ ≪_U G' ≪_U H`, a contradiction.
*Openness, the rest.* Let `F ≪_U I⁺(y)` along `c`, `F` ideal; I find a neighbourhood of `F` in `I⁻_U(y)`. Put `zₙ = c(1/n)`. The set `Oₙ` of the `F'` with `zₙ ∈ F'` at a distance `< 1/n` of `F`
is a neighbourhood of `F`. For `F' ∈ Oₙ` there is a chronological curve from `F'` to `zₙ`. If for each `n` one of them, from `F'ₙ`, goes out of `U` at `Gₙ`, then `F'ₙ ⊇ Gₙ ⊇ I⁺(zₙ)`, and `Gₙ → F` by Lemma 2.3, which is false since `Gₙ ∉ U`. So for some `n` they are all in `U`, and end with `c`. ∎

**Remark 2.6 [H]: the order can be smaller than `≤̂`.** Let `X` be a ladder: two half-lines `r₁, r₂`, their points of same integer abscissa `m` joined by an edge of length 1. `M = ℝ × X` is static and globally hyperbolic. Its ideal points are `M` itself and
the epigraphs of `b₁ + c`, `b₂ + c`, `c ∈ ℝ`, `bᵢ` being the Busemann function of `rᵢ`: `bᵢ = -m` on `rᵢ`, `-m + 1` on the other. (A sequence going to the past which changes of side infinitely often loses 1 each time: its future is `M`.) As `b₁ ≤ b₂ + 1`,
`{t > b₁} ≤̂ {t > b₂ + 1}`. But the ideal points form two lines, which meet at `M` only, and `M` is before all: from `{t > b₁}` one can only go up its own line, or into `M` and then never to an ideal point. No chain of small steps gives the relation: **`≤̂` does not glue**, and the
gluing axiom corrects it. `≪̂` has no such defect.

**Example 2.7: Minkowski space** ([K]; [L] for the half-plane `t > x` of `ℝ^{1,1}`, in the Probe). The ideal points of `𝐌` are the half-spaces `{⟨v, ·⟩ < s}`, `v` null and future, on the side of the future, and `𝐌`. With the closed limit topology they are the past null infinity `𝒥⁻`
and the point `i⁻` of the conformal compactification. The relations are those of the curves of the closed set `𝐌 ∪ 𝒥⁻ ∪ {i⁻}` of the Einstein universe. So here the answer is yes, with the order: `{⟨v, ·⟩ < s}` is before the points of its closure, along the null generators.

**Example 2.8: a half-plane.** `{t > 0}` is globally hyperbolic, and completed by the line `t = 0` only. `{x > 0}` in `ℝ^{1,1}` is not globally hyperbolic. Its points at `x = 0` have one future and one connected past each: the condition of Theorem 2.1 holds there.
So timelike boundaries are not the obstacle; two sides at one future are.

**Who knows what.** The point set and `≪̂`: GKP 1972. Universality among the completions, for `≪` only: Harris, gr-qc/9704011; the topology: Harris, gr-qc/9907062. The pairs and the final topology: 1001.3270. Static and stationary cases, Busemann functions:
1011.1154. Closed limits for globally hyperbolic `M`: 1811.02670, 1909.03797. The equality with the directed completion of the order for globally hyperbolic spacetimes: Gigli and others, 2608.04718. I read the abstracts of these, not the papers, except what I
knew of them before. The question of relations *per open set*, with gluing, does not appear in these abstracts; I have found no source for Theorems 2.1 and 2.5 in this form.

## 3. The BTZ-extensions

`M` is a connected globally hyperbolic `E_{≥0}`-manifold, `E` a BTZ-extension: `E` globally hyperbolic, the points missed being BTZ-points. `M₂` is the maximal one. `E.fut x = I⁺(x) ∩ M`.

**Theorem 3.1 [L]** (`IdealPoints/BTZ.lean`).
*(i) `E.fut x` is an indecomposable future of `M`. (ii) If `x ∉ M` it is an ideal point, with an empty common past. (iii) `M` and `E` have the same completion: `F ↦ F ∩ M` is a bijection of `Ê` onto `M̂`, for the inclusion too. (iv) If `G ∈ M̂` is contained in `E.fut x`, then `G = E.fut y` with
`x ≤ y`; so an ideal point after a new point is a new point.*

(iii) is general (Theorem 4.1); (iv) is Proposition 1.5 in `E`.

### 3.2 Which ideal points?

In `E₀`, with the metric `-2dτdr + dr² + r²dθ²`, let `T(p, ε) = {|τ - τ_p| < ε, 0 < r < ε}` be the **punctured tube** at the point `p` of the axis `r = 0`.

**Definition.** An ideal point `F` of `M` is **fillable** if there are `ε > 0`, `p` on the axis, and an isometry `ψ` of `T(p, ε)` onto an open set of `M`, future to future, with `F = F_p`, where `F_q = ⋃ I⁺(ψ(y))`, `y ∈ T(p, ε)`, `y ≫ q`; and `q ↦ F_q` is injective on the segment of axis `|τ - τ_p| < ε`.

**Theorem 3.2 [H].** *`F ∈ M̂` is a new point of some BTZ-extension of `M`, equivalently of `M₂`, iff **every ideal point `G ⊆ F` is fillable**.*

Proof. *Necessary.* A new point is fillable: a chart at `x` carries a neighbourhood to one of a point of the axis, and the regular points of `E` are in `M`; the injectivity is `fut_injective`. Then Theorem 3.1 (iv).

*Sufficient.* Let `𝓑` be the set of the fillable ideal points, `𝓑*` that of the `F` with the property. I show that `M' = M ∪ 𝓑*` is a BTZ-extension.

*Step 0: leaving a tube.* Let `F` be fillable, `T` its tube, `T'` a smaller closed one with its axis. Let `xₙ ∈ T'`, `xₙ → q` on the axis, `xₙ ≤ yₙ` in `M`, and suppose that the curves from `xₙ` to `yₙ` leave `T'`. The points `qₙ` where they do have a limit `q'` on the frontier of `T'`, and `q ≤ q'` in the tube of `E₀`.
Either `q'` is on the axis, after `q`; or it is regular, a point of `M`. In the second case, if `G ∈ M̂` and `yₙ` may be any point of `G` (`xₙ ≤ y` for `n` large, for each `y ∈ G`), then, taking `yₙ` going to `G`, `G ⊆ J⁺(q')`, and `G` is a point of `M` (Proposition 1.5).

*Step 1: the tube is given by `F`.* Two tubes of `F` agree near `F`. Let `(xₙ)`, `(yₙ)` be sequences going to `F` in each. By direction they are interlaced. By step 0, and the injectivity, `J(xₘ, xₙ)` is in the first tube for `n` large, the same for the second. So `F ∩ I⁻(x)` is in both, for `x ∈ F` near `F`. The two isometries
differ there by an isometry of `E₀` which keeps the axis and the point. The points of a tube which are not in `F` are reached from there by the null lines `r, θ` constant, towards the past.

*Step 2: `M'` is a Hausdorff `E_{≥0}`-manifold.* The tubes, with their axes, are glued to `M` along their regular parts. The transitions are isometries, by step 1. A point `q` of the axis of a tube may be in `M` already, when `F_q = I⁺(m)`: then `m` is a BTZ-point, because `ψ(y) → m` for `y → q` in `I⁺(q)`, and small circles around the axis, whose holonomy is parabolic, come in every neighbourhood of `m`, which would have no holonomy, or an elliptic one, at another point; and the tube agrees near `q` with a chart at `m`, by step 1. The axes are glued to the BTZ lines of `M` at these points. Separation: if `wₙ → m ∈ M` and `wₙ → F`, then `m ≤ x` for all `x ∈ F`, and `F` is a point of `M`. If `wₙ → F` and `wₙ → G`, and `x ∈ F`,
take `x₀ ≪ x` in `F`; `wₙ ≪ x₀` for `n` large, and by step 0 in the tube of `G`, `x ∈ G`. So `F ⊆ G`, and `F = G`.
`M'` is open in `M ∪ 𝓑`: if `F ∈ 𝓑*` and `F'` is just before it on the axis, an ideal `G ⊆ F'` is on the segment of axis between them, or contained in the future of the upper end of the tube, which is after `F` (step 0).

*Step 3: `M'` is causal.* A curve which enters `M` stays there, and `M` is causal. Two points of `𝓑*` each before the other have the same future, so are equal.

*Step 4: the diamonds are compact.* (Sequentially; compact at step 5.) If a point `aⱼ` of the line of `a` is in `M`, all is in the compact `J(aⱼ, b)`; so let them be new. Let `a ≤ b` in `M'`. If `b ∈ 𝓑*` the diamond is a segment of axis. Let `b ∈ M`, and `a ∈ 𝓑*`, the other case being in `M`. Let `wₙ ∈ J(a, b)`. Let `e` be the supremum, on the line of `a`, of the points which are before infinitely many `wₙ`, and extract a sequence such that `aⱼ ↑ e` (`e` is the end of the line, perhaps at infinity, if it is not in `M'`) and `aⱼ ≤ wₙ` for
`n ≥ j`. If `e ∈ M'`, use its tube: either infinitely many `wₙ` stay there, and a subsequence converges, or the curves from `aⱼ` leave it at points which tend to `q`. If `q` is on the axis it is after `e`, against the choice of `e`. So `q ∈ M`, and `wₙ ∈ J(q⁻, b)` with `q⁻ ≪ q`: compact.

It remains to see that `e ∈ M'`. Suppose not. Let `cⱼ` be curves from `aⱼ` to `b`; in `M` they have no past end. By the limit curve theorem in `M` they have a limit `c`, from `b`, with no past end. Each point of `c` is after all the `aⱼ`. Let `b⁺ ≫ b`. Then `I⁺(c)` is an indecomposable future, contained in each `F_{aⱼ}`, and `b⁺ ∈ I⁺(c)`. It is
ideal: if `I⁺(c) = I⁺(m)`, `c` would be in the compact `J(m, b)`, and have an end. An increasing union of indecomposable futures is one; by Zorn there is a **maximal** `G ∈ M̂` with `I⁺(c) ⊆ G ⊆ ⋂ F_{aⱼ}`. It is ideal, for a point of `M` is not after `I⁺(c)` in this sense (`I⁺(c)` would be bounded). As `G ⊆ F_a` and `a ∈ 𝓑*`, `G ∈ 𝓑*`; let `T_G` be its tube.
If some `aⱼ` is on the axis of `T_G`, then so are the next ones, all before `G`; the segment `[aⱼ, G]` is compact, and `e` is on it: `e ∈ M'`. If not, let `yₙ → G` in `G`. The curves from `aⱼ` to `yₙ`, followed to the past from `yₙ`, have `r` decreasing: they leave `T_G` by its lower end, at points which tend to a point `g'` of the axis,
`g' < G`. So `aⱼ ≤ g'` for all `j`, `G ⊊ F_{g'} ⊆ ⋂ F_{aⱼ}`, against the maximality.

*Step 5.* A diamond is contained in `M` and one line of new points, that of its first point; so it is in an open set with a countable basis, `M` with countably many tubes, and being sequentially compact it is compact. So `M'` is globally hyperbolic and tarentin, `≤` is closed (no countable basis is needed for this), and `M'` has a countable basis (`Causality.secondCountable_of_dense`), and the points missed are BTZ-points. So `M'` is a BTZ-extension. ∎

So the maximal BTZ-extension is `M ∪ 𝓑*`, a description with no extension in it. Its proof is by hand; before it is stated in the lectures it should be read by somebody else, steps 1 and 4 first.

### 3.3 The condition at the point alone is not enough

**Example 3.3 [H, on two facts marked S].** *Two particles born at the end of a BTZ line.* In the hyperbolic plane the product of two rotations of angles `δ₁, δ₂ > 0`, `δ₁ + δ₂ < 2π`, about two points at distance `d₀`, is parabolic when
`cosh d₀ = (1 + cos(δ₁/2) cos(δ₂/2)) / (sin(δ₁/2) sin(δ₂/2))`. For `d < d₀` it is elliptic, and a hyperbolic plane with two cone points of deficits `δ₁, δ₂` looks from afar like a cone; its angle tends to `0` when `d → d₀`. At `d₀` it looks like the wide end of `ℍ² / ⟨parabolic⟩`, that is, like the future of a point `e` of the axis of `E₀`, from afar.
So there is a flat spacetime `N`, a cone with apex `e`, which is `E₀` out of a conical neighbourhood of the half-axis above `e`, and where the BTZ line stops at `e`, two massive lines being born there. *Explicitly*: in `𝐌³` let `ξ` be null, `p₁`, `p₂` timelike, all future and independent, and `Q = {e + αξ + βp₁ + γp₂ : α ≤ 0, β ≥ 0, γ ≥ 0}`, a closed convex cone with three timelike faces. `N` is the double of `Q`: two copies glued along the faces. Along the edge `-ξ` it is the double of a wedge between two timelike planes which contain a null line, that is `E₀` (its holonomy is the product of two reflections, a parabolic); along the edges `p₁`, `p₂` it is a cone of angle twice the dihedral angle, less than `2π`; at the faces it is flat. Let `M = N ∖ {the half-axis below e, and e}`.

* `M` is a globally hyperbolic `E_{≥0}`-manifold: let `f : N → Q` be the folding map. It is continuous and proper, its fibres have at most two points, and it sends causal curves to causal curves of `𝐌³`. So a causal loop is constant. Let `b = -⟨ξ, x - e⟩`, up to a positive factor the coordinate `b` of `E₀`: it does not decrease along causal curves, it is `≥ 0` on `Q`, and zero on the edge `-ξ` only. So the causal curves from `m` to `m'` in `M` stay in the set `f⁻¹(J(f(m), f(m'))) ∩ {b ≥ b(m)}`, compact in `M`; by the limit curve theorem `J(m, m')` is closed, hence compact.
* A point `a < e` of the half-axis is fillable. The ideal point `F_e = I⁺(e)`, contained in `F_a`, is not: points of the massive lines tend to it.
* No BTZ-extension, globally hyperbolic, contains `a`: in `J(a, b)`, `b ≫ e`, the segment `[a, e[` would have a limit `m`; then `E.fut m = F_e`, by the formula for the future of a limit; the points of the massive lines before each `y ∈ F_e` would tend to `m`, and `m` is a BTZ-point, which has a neighbourhood without massive points.

So `M` is its own maximal BTZ-extension, though it has fillable ideal points. (No other ideal point can be added: the holonomy group fixes `e`, so the axis of a tube develops on a line through `e`; above `e`, the tube would give loops of length tending to 0 with parabolic holonomy in the hyperbolic surface with two cone points, which has none; below `e`, it is the axis of `N`.) The obstruction is above the point, at the end of its line. Whether this happens for an `E₀`-manifold (no massive line) is **[O]**; it does not seem to for an open set of `E₀` [S].

If one does not ask the extension to be globally hyperbolic, the fillable points are exactly those which can be added, by step 2.

### 3.4 The causality alone does not see them

**Theorem 3.4 [H].** *Let `Q` be the open set `{σ < 0}` of the regular part of `E₀`, `σ = τ - r/2`. It is globally hyperbolic, and has an automorphism of its causality (of the relations of every open set) which sends the BTZ-point `σ = s` of the axis, `s < 0`, to the ideal point `{r > -1/s}`, and conversely. The first is a point of a
BTZ-extension of `Q`; the second is not: it is a point of the past null infinity.*

Proof. With `ρ = 1/r`,

    -2dτdr + dr² + r²dθ²  =  -2dσdr + r²dθ²  =  r² (2dσdρ + dθ²).

The future is `dσ ≥ 0`, `dρ ≤ 0`. `Q` is `{σ < 0, ρ > 0} × S¹`. The map `Φ(σ, ρ, θ) = (-ρ, -σ, θ)` is an involution of `Q`, an isometry of `2dσdρ + dθ²`, and keeps the future. So it is conformal, and keeps the causal curves, that is, the causality. The diamonds are closed in `[σ_a, σ_b] × [ρ_b, ρ_a] × S¹`, compact.
The future of the point `σ = s` of the axis is `{σ > s}`; `Φ` sends it to `{ρ < -s} = {r > -1/s}`, which is `⋃ I⁺(σ, r = -1/s, θ)`, `σ → -∞`. The points of the axis with `s < 0` are added by the BTZ-extension `{σ < 0}` of `E₀`. If `{r > c}` were fillable, by a tube `ψ : T → Q`, then `ψ` would be the restriction of an isometry `A` of `𝐌` which
conjugates the parabolic holonomy `P` to a power of `P`, so keeps the axis, and multiplies `r` by a constant. So `r → 0` along the sequences which go to the ideal point, against `r → c`. ∎

Out of the axis the ideal points of `E₀` are `M`, the `{σ > s}`, `s ∈ ℝ`, and the `{r > c}`, `c > 0` [H]: two lines, which `Φ` exchanges. **So a BTZ line and a line of the Penrose boundary are the same object for the causality.** This is the most direct form of the remark of the author that they are one construction; what
distinguishes them is the metric: `r → 0`, at a finite distance, or not. The flat structure near `F` is needed in Theorem 3.2.

### 3.5 The topology

**Theorem 3.5 [H].** *`M₂ → M̂`, `x ↦ M₂.fut x`, is a homeomorphism onto an open set, for the closed limit topology. It is not for the coarse topology.*

Proof. `M₂` satisfies (GH). By Lemma 2.4, `M₂` is an open subspace of `M̂₂`, and `M̂₂ = M̂` as a set, by Theorem 3.1. The two topologies agree. Let `Gₙ → G` in `M̂`, and `yₙ → y` in `M₂`, `yₙ` in the closure of `Gₙ` in `M₂`. If `z ∈ M`, `z ≫ y`, then `z ≫ yₙ`, so `z ∈ Gₙ` for `n` large and `z ∈ cl G`; such `z` tend to `y`. The other inclusion is clear, `M` being dense.
In the coarse topology the neighbourhoods of an ideal point `F` contain all the `F' ⊇ F` which are ideal; if `F` is a BTZ-point, those of its line which are before it. ∎

So `M ⊂ M₂ ⊂ M̂`, all three with one completion. The construction of the library, the set of all the `E.fut x`, takes in `M̂` the points which are allowed, and its topology is the right one.

## 4. Branched coverings, and one statement for both

### 4.1 Fox

Let `p : N₀ → B ∖ S` be a covering, `S` closed in `B` with a dense complement which does not separate locally. Fox (1957) adds above `s ∈ S` the threads `U ↦ x(U)`, `x(U)` a connected component of `p⁻¹(U ∖ S)`, `U` a neighbourhood of `s`, with `x(V) ⊆ x(U)` for `V ⊆ U` [K]. A new point is given by its punctured neighbourhoods. Two remarks.

* A BTZ-extension is locally of this form: near a new point `M` is a tube, which is a covering of a tube of `E₀ ∖ axis`. The `k`-sheeted one is a tube again: `r' = kr`, `σ' = σ/k`, `θ' = θ/k` is an isometry of the `k`-fold covering onto `E₀ ∖ axis` [H].
* What the global BTZ-extension has and Fox's completion has not is the condition on what comes after (Theorem 3.2), since there is no base to say which points may be added.

### 4.2 One statement

**Theorem 4.1 [L]** (`idealFutureEquiv`, `idealFutureEquiv_le_iff`, `trace_eq_iff`, `trace_injective`). *Let `φ : M → N` have a dense image, `M`, `N` be `T1`, and `φ(a) ≪ φ(b)` iff `a ≪ b`. Then `F ↦ φ⁻¹(F)` is a bijection from `N̂` onto `M̂`, for the inclusion too, with inverse `F ↦ I⁺(φ(F))`. If `y ↦ I⁺(y)` is
injective on `N`, `y ↦ φ⁻¹(I⁺(y))` is an injection of `N` in `M̂`, and `y` goes to a point `I⁺(m)` iff `y = φ(m)`.*

No continuity is asked. The proof is short: each chronological relation of `N` has room for a point of the dense image.

**Theorem 4.2 [L]** (`idealFutureEquiv_away`). *Let `S` be closed in `N`, with a dense complement, `N` with push-up. If each relation of `N` is a limit of relations of `N ∖ S`, then `N` and `N ∖ S` have the same completion.*

The hypothesis is the first half of the closure criterion of `Causal.SingularClosure`, on the whole space.

**Theorem 4.3 [L]** (`idealFutureEquiv_reg`, `trace_reg_injective`). *An `E_{≥0}`-manifold and its regular part have the same completion. If it is strongly causal and Hausdorff, each of its points, regular, massive or BTZ, is given by the trace of its chronological future on the regular part.*

**This is the common statement**: the points of a massive line (which a branched covering adds) and the BTZ-points are indecomposable futures of the regular part. For the relations, both satisfy the closure criterion (`isClosureAlong_sing`), and the causality is the only one which does and is causally arc-connected with push-up
(`eq_of_isClosureAlong_of_lt`). For the course:

> A point may be added to a spacetime when its future is already there. The new point *is* that future; the order is the inclusion; and the relations of the open sets are the limits of those which were there.

### 4.3 What differs

| | BTZ-point | point above a massive line |
|---|---|---|
| in the regular part `R`, its common past | empty | `I⁻(x) ∩ R`, not empty |
| `R` near it | globally hyperbolic is possible | never: a timelike line is missing |
| `R` is a future set of the extension | yes | no |
| « `≪` of `R` is that of `N` » | automatic, `R` being a future set | true because the line has codimension 2; false in Theorem 2.2, codimension 1 |
| the futures alone are enough | yes, Theorem 2.5 applies to `R` | for the points, yes; Theorem 2.5 does not apply to `R` |
| existence | local, and hereditary towards the future (3.2) | local (Fox), then the closure criterion |

For the existence of the causality on the completed space there is one condition, `Causality.exists_isClosureAlong_iff`, for both: the limits of regular relations must be transitive, and glue, near the new points.

**[O]** A theorem of existence in one form: for which sets `𝒮` of ideal points of `M` is `M ∪ 𝒮`, with the closed limit topology, a topological spacetime with the closure criterion along `𝒮`? For `M` globally hyperbolic, and `𝒮` all the ideal points, Theorem 2.5 gives a causality; that it has the criterion is not
examined.

## 5. For the lectures

* In 1.4, ask « no `I⁺(x)` is empty »; tarentin does not give it.
* Definition by directed sets; the sequences are a proposition, for separable spaces.
* The barrier (2.2) is a good exercise after the gluing axiom: it uses it on `M̂`, for a negative result.
* The identity `-2dτdr + dr² + r²dθ² = r²(2dσdρ + dθ²)` and its symmetry (3.4) is the shortest illustration of « one construction ».

## References

* R. Geroch, E. H. Kronheimer, R. Penrose, *Ideal points in space-time*, Proc. Roy. Soc. London Ser. A 327 (1972) 545–567.
* R. H. Fox, *Covering spaces with singularities*, in: Algebraic geometry and topology, a symposium in honor of S. Lefschetz, Princeton (1957) 243–257.
* S. G. Harris, *Universality of the future chronological boundary*, gr-qc/9704011; *Topology of the future chronological boundary: universality for spacelike boundaries*, gr-qc/9907062.
* J. L. Flores, J. Herrera, M. Sánchez, *On the final definition of the causal boundary and its relation with the conformal boundary*, 1001.3270; *Gromov, Cauchy and causal boundaries for Riemannian, Finslerian and Lorentzian manifolds*, 1011.1154; *Hausdorff separability of the boundaries for spacetimes and sequential spaces*, 1501.00689.
* I. P. Costa e Silva, J. L. Flores, J. Herrera, *Hausdorff closed limits and the causal boundary of globally hyperbolic spacetimes with timelike boundary*, 1811.02670.
* O. Müller, *Topologies on the future causal completion*, 1909.03797.
* E. Minguzzi, *Global hyperbolicity meets order completeness*, 2608.03476.
* N. Gigli, A. Ohanyan, M. Picerni, Z.-F. Xu, M. Zanardini, *Ideal points, directed completion and the case of the maximally extended Schwarzschild spacetime*, 2608.04718.
* L. Brunswic, *BTZ extensions of globally hyperbolic singular flat spacetimes*, 1605.05530; *On branched coverings of singular (G,X)-manifolds*, 2010.10610.

The arXiv abstracts of 1001.3270, 1011.1154, 1501.00689, 1811.02670, 1909.03797, gr-qc/9704011, gr-qc/9907062, 2608.03476 and 2608.04718 were read on 2026-12-30. GKP, Fox, Szabados and Beem are cited from memory.
