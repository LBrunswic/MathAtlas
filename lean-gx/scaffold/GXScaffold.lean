import GXScaffold.Basic
import GXScaffold.Interaction.PuncturedSphere
import GXScaffold.Interaction.TheoremM
import GXScaffold.Interaction.TheoremMTheta
import GXScaffold.Spherical.TroyanovAngles
import GXScaffold.Spherical.ThurstonSuspension
import GXScaffold.Interaction.FunnelGTilde
import GXScaffold.Interaction.TheoremGEnds
import GXScaffold.Interaction.TheoremGOutcome
import GXScaffold.BBS.ThetaZero
import GXScaffold.BBS.SingularCausalityOpen
import GXScaffold.BBS.InteractionClauseOpen

/-! The scaffold library of the paper `gx`. Modules here may carry tagged `sorry`s; every module has graduated to `GX` (BBS § 3.3 and its HS chain included: T-bbs-hs-graduate, T-bbs-hs-chain-graduate) except the 3+1 research modules (`Interaction`, T-3p1-theorem-m and T-3p1-theorem-m-theta, sorry-free, kept here as research until the author reads them), the angle-tied Troyanov statement (`Spherical.TroyanovAngles`, two tagged sorrys: T-gx-troyanov, T-gx-troyanov-suspension), the sorry-free tools `C1SpacelikeDev`, `C1SpacelikeDevLip`, `AxisNoLimit`, `TraceDev`, `TraceComplete` which graduated to `GX.BTZ` (T-btz-trace-graduate; the module they served, `BTZ.CauchySpear`, was deleted, `GX.BTZ.EGeZeroBluntInside` having its result for every `𝔼_{≥0}`-manifold with no `sorry`, T-btz-cauchy-spear-m0); the `btzprop:reg_complete` chain (`CompleteCauchy` to `RegComplete`) graduated to `GX.BTZ` (T-btz-reg-complete-graduate), and the sorry-free btz § 4.1 and § 5 modules (`MaxExtension`, `CommonReg`, `CommonRegIso`, `CauchyEasy`, `SurfaceCompleteLip`, `LineStructure`, `RichardsSplit`, `AdmissibleLinear`, `Admissible`, `SurfaceGroupNonMetabelian`) graduated to `GX.BTZ` (T-btz-s5-graduate). -/
