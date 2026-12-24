import CausalScaffold.GerochEquiv
import CausalScaffold.GerochIIIImpI
import CausalScaffold.SingularGeroch
import CausalScaffold.SubExtension
import CausalScaffold.CompactCauchy
import CausalScaffold.ConeStart
import CausalScaffold.LemmaKSCOpen
import CausalScaffold.GerochCauchy
import CausalScaffold.GerochClosedOnly.Chains
import CausalScaffold.GerochClosedOnly
import CausalScaffold.CauchyClosedOrder.Step
import CausalScaffold.CauchyClosedOrder
import CausalScaffold.CompactSlabsCounterexample
import CausalScaffold.SingularRowsGerochEquiv
import CausalScaffold.SingularLocallyClosed.Engine
import CausalScaffold.GluingModels.ModelScaffold

/-!
# CausalScaffold

Work on *Topological spacetimes (I)* which is not in the strict library yet: either a proof is
missing (a tagged `sorry`), or the file rests on a reading of the paper which awaits the author's
ruling. Each module says which. Never imported by `Causal`.

Since the Barbot graduation of 2026-11-02 it also holds the bare DEC-44 form of Lemma K
(`CompactCauchy`, the scaffold half of `Causal.CompactCauchy`); the Barbot campaign's CBG work
(`CBG.*`, `Flat.CBG`, `Flat.CBGGerm`, `Flat.CBGSlice`), held here until then, graduated to the
strict library on 2026-11-02 (`Causal.CBG.*`, `Causal.Flat.CBG*`).

The modules of the campaign of 2026-09-27 (DEC-9) land here, one package per agent; graduation
into `Causal/` is a file move and is the master session's. Every module is imported here, so
that `scripts/AxiomSweep.lean` sweeps it: a module not imported is a module the gate cannot see.
-/
