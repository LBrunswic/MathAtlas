import Causal.Remarks.SingularClosure.Manifolds
import Causal.Remarks.SingularClosure.Misner

/-!
# When does the causality of the regular locus extend to the singular locus in one way

Target `T-abs-singular-causal-criterion` (DEC-341). No label of ETT is certified; cited: `prop:GX_sing_espace_temps_topo`, `rem:hypotheses_proposition_prop_gx` — `ETT.tex:635`, `defi:causal_Ealpha`,
`defi:causal_E0` — `ETT.tex:1336–1347`, `cexemple:misner_tarentin` — `ETT.tex:1368`.

**The criterion**: near each point of the closed set `S`, for a basis of open `U`, `≤_U` is the closure in `U × U` of the relation `≤` of `U ∖ S` (`Causality.IsClosureAlong`).

| question | answer | where |
|---|---|---|
| uniqueness of `≤` | yes | `Causality.le_iff_of_isClosureAlong` |
| uniqueness of `≪` | no; yes with causal arc-connectedness and push-up, if the `≪` of the regular part is given; or, from `≤` alone, with chronal futures at every point too | `Causality.hollow_spec`, `Causality.eq_of_isClosureAlong_of_lt`, `Causality.eq_of_isClosureAlong` |
| (b′) of DEC-173 | an isomorphism off the singular loci is an isomorphism, under the criterion, causal arc-connectedness and push-up | `Causality.chartIso_of_isClosureAlong` |
| existence | an exact condition on the regular part, which can fail | `Causality.exists_isClosureAlong_iff`, `timelikeLine_no_closure` |
| `E_κ` (`κ > 0`), `E₀`, `E_{≥0}`-manifolds | have it, and are tarentin | `SingularClosure.isClosureAlong_and_tarentin` |
| Misner cone | has it, is not tarentin | `SingularClosure.criterion_separates` |
| `Misner.slideCausality` | has it not, is tarentin | `SingularClosure.criterion_separates` |
| curves that avoid the singular locus | have it not | `SingularClosure.not_isClosureAlong_offSing` |
| morphisms | a continuous map which respects both relations off the bad set is a weak morphism, if the relations of the source are limits of relations off the bad set, the target is locally causally closed at its image, the source is causally arc-connected and both have push-up | `Causality.le_map_of_limit`, `Causality.weakMorphism_of_limit`, `SingularClosure.le_map_sing` |

## SCOPE (disclosed)

* The definition of a conical singularity is the author's; nothing here changes a definition of ETT.
* Chronal futures at every point (a hypothesis of `Causality.eq_of_isClosureAlong`) fail on a lightlike line; there the interior of `≤` is not the `≪` of ETT. With push-up `≪` is read off the singular locus,
  `x ≤_U a ≪ b ≤_U y` (`Causality.lt_iff_through_away`), and this question does not arise at the singular points. OQ-217, on cone fields, is not decided here.
* The criterion and « tarentin » are necessary conditions, proved for the `E_{≥0}`-manifolds. They do not characterise them (`SingularClosure.Manifolds`, SCOPE).
* For a branched morphism between other singular manifolds the condition on the limits, off the points where the map is not regular, stays a hypothesis. It is not known to follow from « almost everywhere ».
* The existence theorem does not say that the extension is causally arc-connected, nor what its `≪` is.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
