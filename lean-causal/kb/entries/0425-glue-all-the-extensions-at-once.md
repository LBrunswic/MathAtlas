---
id: 0425
title: "Glue all the extensions at once: a point of an extension as a subset of the base; second countability from a dense open set"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularBTZExists` and its `.Future`, `.Overlap`, `.Example`; `Causal.SecondCountableOfDense`; T-loc-singular-btz-extension-exists.

**When a point of an extension is determined by a set of the base** (here `I⁺(x) ⊆ M₀`, `BTZExtension.fut`), the maximal extension is the set of all
these sets, for all extensions: a type in the universe of the base. No gluing of two, no directed system, no skeleton, no cocycle. To check:
* the common part of two extensions is open (`isOpen_common`): the one local step, and the place to attack;
* Hausdorff: the set of a limit is computed from the sequence (`fut_eq_interior`);
* the rest is read in one piece, each piece being a future set (entry 0421).
For `exists_massGlue` choose one extension for each point: the index stays in the universe.

**The local step.** On `J⁺(x)` the identification is continuous, the other extension trapping sequences in a compact diamond. It reads as one
isometry along the line after `x`; the chart that this gives at `x` carries it to the points before `x`.

**Second countability without a Cauchy surface**: `Causality.secondCountable_of_dense`. It needs a dense second countable open set, `≤` closed and
antisymmetric, arcs, and `x ∈ closure I⁺(x)`. It replaces the theorem of Richards on the ends of surfaces. Use on the space only facts that do not
assume it second countable (`SFALocal.*`, not `SFAManifolds.singularFlatAxioms`).

**A continuous injective map that is a morphism on the regular points is one**: pass to the open set as a space (`isMorOn_of_subset_Jplus`).

**After a theorem of existence, look for the hypotheses that it makes useless**: second countable was asked of every competitor
(`IsMassBTZEmbedding.secondCountable`).

**What may be said**: « globally hyperbolic » is « causal, with compact diamonds » in these files; with « has a Cauchy surface » the statements are in
`CausalScaffold.SingularBTZMaximalPaper`, until OQ-202 is answered.
