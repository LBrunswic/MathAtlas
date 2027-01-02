# Common brief: the categorical view (lecture notes `lectures/ett`, new last chapter of Part I)

Asked by the author on 2027-01-02: « a Category theoretical, sheaf, [stalk], limit of diagram view point would clarify things in part I ».
There is no roadmap block and no paper label: the statements below are the statement of record. Mark no label.

**Shared file, read first, do not edit:** `scaffold/CausalScaffold/Category/Basic.lean` (built): `CausalMap`, `Causality.Below`, `final`, `sup`, `initial`
and their universal properties. Everything is on `≤` alone. « The line » is `lightlikeLine` (empty `≪`, `x ≤_U y` iff `x ≤ y` and `[x,y] ⊆ U`);
`timelikeLine` has the same `≤`. If you need equality of causalities, state it on `≤` (`Below` both ways, or `forget C = D`).

Rules: `docs/CAMPAIGN.md`. Write only your files and your campaign directory. `taskset -c 0-15 lake env lean <file>`; at the end build your own modules only, each
under `flock /tmp/lean-causal.build.lock`. Never `pkill`/`kill`: node1 is shared. No git writing. No `sorry`, no axiom, no added hypothesis without saying so;
if a statement below is false, give the counter-example and the strongest true form. Imports: the ETT layer only (no metric, `Causal.Model.*`,
`Causal.Minkowski`, `Causal.Static`), except in files named `Examples*.lean`. Follow the docstring contract of the package (SCOPE, Provenance line).

# Target T-abs-category-maps (files `Category/Local.lean`, `Category/Limits.lean`, `Category/Examples.lean`)

`Local.lean`:
1. An isomorphism (homeomorphism `e` with `C.le U x y ↔ D.le (e '' U) (e x) (e y)`) is the same as a homeomorphism causal in both directions. A local isomorphism
   (`LocalIsomorphism`, `Causal.Morphism`) is a causal map (on `≤`).
2. **Initial and final commute with open sets.** For `W` open in `M`: the restriction to `W` of `initial f C` is the initial causality of the `f i` restricted to `W`. For `W`
   open in `N`: the restriction to `W` of `final f C` is the final causality of the maps `f i : (f i)⁻¹W → W`. Key for the first: a causality `D` on `W` extends to `M` by
   equality (`x ≤_U y` iff `x = y ∈ U` or `x ≤^D_{U∩W} y`), and this is the smallest extension (`extendByEq`). Use whichever restriction of the library is most convenient (`Causality.onOpen`, `res`).
3. **Complete lattice.** Every family has a greatest lower bound `inf` (= `initial` for identities), and restriction to an open set preserves `sup` and `inf` (`Below` both ways). `⊥`: `x ≤_U y` iff `x = y`.
   `⊤`: if `M` is locally connected, `x ≤_U y` iff `y` is in the connected component of `x` in `U`.
4. **Local isomorphisms are final**: `f i : X i → N` local isomorphisms (on `≤`) from `C i` to `D`, jointly surjective ⇒ `D` has the `≤` of `final f C`.
   Consequences stated separately: quotient by a properly discontinuous group, amalgam (`Gluing`, `IsGluingCausality`), cover by open sets.
5. **A local isomorphism is initial**: `φ : N → M` a local isomorphism from `C` to `D` ⇒ `C` has the `≤` of `initial (φ) D` (one map). In particular the induced causality on an open set, and a covering.

`Limits.lean`: the category `CausTop.{u}` of all topological spaces with a causality with empty `≪` (or a quotient/bundle of your choice that makes `≤` the only datum), morphisms the
causal maps; the forgetful functor to `TopCat`. **It has all small limits and colimits, and the forgetful functor preserves them** (the limit in `TopCat` with the initial
causality, the colimit with the final one); the forgetful functor has a left adjoint (`⊥`) and a right adjoint (`⊤`). Also: the pushout square of an amalgam is a pushout in `CausTop`.

`Examples.lean`:
6. **The initial causality of a family of functions.** `C` a causality on `M`, `f i : M → ℝ` continuous, non-decreasing for `≤` on `M`. If for every open `U` and `p ∈ U` there is an open `R ∋ p`,
   `R ⊆ U`, such that for `x, y ∈ R`, (`f i x ≤ f i y` for all `i`) implies `C.le U x y`, then `C` has the `≤` of `initial f (lightlikeLine)`.
7. **The Minkowski plane is the product of two lines**: for `Causal.minkowski` in dimension 1+1, with `t+x` and `t-x`. And for every `n` (and a Hilbert space if the library's `minkowski`/`staticCausality`
   allows it): the initial causality of the functions `t - ⟨u,x⟩`, `‖u‖ = 1` (for n ≥ 1). And `ℝ × X` static, `X` geodesic: the functions `t + h(x)`, `h` 1-Lipschitz.
8. **The intersection of two causalities is not a causality**: on the cylinder `ℝ × ℝ/ℤ` (or a space of your choice), two flows (relation: `y` is on the positive orbit arc of `x`, inside `U`) with
   `p ≤ q` for both, `p ≠ q`, while `inf` has only equality. State: not `(C₁ ∩ C₂).Glues`, and `inf` is `⊥`.
9. **The point put back**: on `ℝ`, the largest causality whose restriction to `ℝ∖{0}` is below that of the line is the line. (Compare `timelikeLine_no_closure`.)
