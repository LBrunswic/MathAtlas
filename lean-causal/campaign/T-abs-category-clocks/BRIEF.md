Read first `campaign/T-abs-category-maps/BRIEF.md`, the part « Common brief »: it binds you too.

# Target T-abs-category-clocks (files `Category/Nachbin.lean`, `Category/Clocks.lean`, `Category/Curves.lean`, `Category/ExamplesClocks.lean`)

Idea: a causal curve is a causal map from the line, a clock is a causal map to the line. The first determine a causality from below, the second from above.

`Curves.lean`:
1. `c : I → M`, `I` an interval (`[0,1]`, or `c : ℝ → M` over `ℝ`), is a causal curve (`CausalCurveOn`) iff it is a causal map from the line (or the interval with the induced causality). `weakMorphism_lightlikeLine_iff` is close.
2. **`C` is causally arc-connected (on `≤`, `forget_causallyArcConnected_iff`) iff `C` has the `≤` of the final causality of all its causal curves `[0,1] → M`** (index: the subtype of the causal curves; domain the interval with the causality induced by the line).

`Clocks.lean`:
3. **`f : M → ℝ` is a causal map from `C` to the line iff it is continuous and `x ≤_M y` implies `f x ≤ f y`** (no other hypothesis; proof: if `x ≤_{f⁻¹V} y`, cut along the preimages of the components of `V`; so `f x`, `f y` are in the same component, and `[f x, f y] ⊆ V`).
   Same for `f : U → ℝ`, `U` open. « Clock of `U` »: such an `f`. The clocks form a sheaf: local, and stable by restriction.
4. Say that `C` is *determined by its clocks* if every causality `D` on `M` for which, for every open `U`, every clock of `U` for `C` is a clock of `U` for `D`, is `Below C`.
   **If `M` is Hausdorff and locally compact and `≤` is locally closed (each point has arbitrarily small open neighbourhoods `U` with `≤_U` closed in `U × U`), then `C` is determined by its clocks.**
   Proof: let `x ≤^D_V y`. Each point of `V` has an open `U ⊆ V` with `≤_U` closed, a compact neighbourhood `K ⊆ U`, `W = interior K`. Cut along the `W`. For a step `z ≤^D_W z'`: if not `z ≤_U z'`, Nachbin on the compact `K` with the closed preorder
   induced by `≤_U` gives a continuous non-decreasing `f : K → ℝ` with `f z > f z'`; `f` restricted to `W` is a clock of `W` for `C` (as `≤_W ⊆ ≤_U`), hence for `D`: contradiction. So `z ≤_U z'`, hence `z ≤_V z'`.
5. Converse direction, as far as true: a causality determined by its clocks is the largest with its clocks; is `≤` then locally closed? Say what you find, do not force it.

`Nachbin.lean` (no causality, general topology; check first that mathlib has nothing):
6. **Nachbin.** `K` compact Hausdorff, `r` a preorder on `K` closed in `K × K`, not `r x y`. There is a continuous `f : K → [0,1]`, `r a b → f a ≤ f b`, with `f x = 1`, `f y = 0`. Proof: the increasing hull of a closed set is closed; hence between a
   closed increasing set and an open increasing set containing it there are an open increasing set and a closed increasing set (order-normality); then Urysohn's construction (`Mathlib/Topology/UrysohnsLemma.lean`, `Urysohns.CU`, may be reusable with a predicate).

`ExamplesClocks.lean`:
7. **Two causalities with the same clocks.** On `ℝ²` (or `minkowski`), `x ≤_U y` iff `x = y` or there is a time-like curve in `U` from `x` to `y` (the chronology of Minkowski with equality): a causality, causally arc-connected, different from Minkowski's, with the same clocks on every open set.
   So « locally closed » cannot be dropped in 4.
