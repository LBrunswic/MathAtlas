import Causal.AbstractDev
import Causal.ArcConnected
import Causal.BoundaryChartCauchy
import Causal.BubbleK
import Causal.C0ExtensionSkeleton
import Causal.CBG.A2Facts
import Causal.CBG.Bound
import Causal.CBG.CausalConvex
import Causal.CBG.Corresponding
import Causal.CBG.ETTSection4
import Causal.CBG.ETTSubExtension
import Causal.CBG.FamilyGluing
import Causal.CBG.FromModel
import Causal.CBG.Geometry
import Causal.CBG.GermGeometry
import Causal.CBG.InitialData
import Causal.CBG.Injective
import Causal.CBG.LocalModel
import Causal.CBG.Maximal
import Causal.CBG.NoCorresponding
import Causal.CBG.Pgcd
import Causal.CBG.Ppcm
import Causal.CBG.SingularPast
import Causal.CBG.SubExtensionAbstract
import Causal.CExtConnexeCauchy.Basic
import Causal.CExtConnexeCauchy.SubArc
import Causal.CExtConnexeSecondCountable
import Causal.Cauchy
import Causal.CauchyDiamond
import Causal.CauchyDual
import Causal.CauchyExtension
import Causal.CauchySeparation
import Causal.CauchySliceCausal
import Causal.CausalIsoInvariance
import Causal.Causality
import Causal.CausallyPlainLocZ
import Causal.Chains
import Causal.ChainsCurves
import Causal.ChainsOrder
import Causal.ChainsOrderCompact
import Causal.ChronalNeighbourBridge
import Causal.ChronalNeighbourConjoined
import Causal.ChronalTarentin
import Causal.CompactCauchy
import Causal.CompactMinimal
import Causal.CompactSlabs
import Causal.CompactSlabsBase
import Causal.CorrespondingPoints
import Causal.CorrespondingSpacelike
import Causal.CurveComponents
import Causal.Curves
import Causal.CurvesExtend
import Causal.CurvesExtendSecondCountable
import Causal.CurvesFreeCauchy.Basic
import Causal.CurvesFreeCauchy.CausalConvex
import Causal.CurvesFreeCauchy.CompactCauchy
import Causal.CurvesFreeLemmaK.Bare
import Causal.CurvesFreeLemmaK.Local
import Causal.CurvesFreeLemmaK.Reduction
import Causal.CurvesFreeLemmaK.SC
import Causal.CutLineInextensible
import Causal.Dec8MinimalWitness
import Causal.DensSeparates
import Causal.DependenceDomain
import Causal.DeuxPushup
import Causal.DiamondConfinement
import Causal.Ers464SecondCountable
import Causal.Ers464WithoutArc
import Causal.Ers475CauchyForm
import Causal.Ers482RestartSeparation
import Causal.Ers482Solution
import Causal.ErsEtaleGluing
import Causal.ErsEtaleMghd
import Causal.ErsEtaleMghdWitnesses
import Causal.ErsMughd
import Causal.ErsSCWitnesses
import Causal.ErsSecondCountable
import Causal.ErsUnions
import Causal.ErsUniqueness
import Causal.ErsWitnesses
import Causal.ExtensibleAlongCurve
import Causal.Flat.ACDHall
import Causal.Flat.ACDLoxodromic
import Causal.Flat.ACDNull
import Causal.Flat.ACDProof
import Causal.Flat.ACDReduction
import Causal.Flat.Abel
import Causal.Flat.Achronal
import Causal.Flat.AchronalDomains
import Causal.Flat.AffACDBase
import Causal.Flat.AffACDLocal
import Causal.Flat.AffACDProof
import Causal.Flat.AffACDTriang
import Causal.Flat.AffUnipCocycle
import Causal.Flat.AffUnipFitting
import Causal.Flat.AffUnipProof
import Causal.Flat.AgissonsGeneral
import Causal.Flat.BarbotUnconditional
import Causal.Flat.Bieberbach
import Causal.Flat.BieberbachAbelian
import Causal.Flat.BieberbachEffective
import Causal.Flat.BieberbachMinSet
import Causal.Flat.BieberbachProof
import Causal.Flat.BieberbachZassenhaus
import Causal.Flat.CBG
import Causal.Flat.CBGCompact
import Causal.Flat.CBGGerm
import Causal.Flat.CBGSlice
import Causal.Flat.CauchyComplete
import Causal.Flat.Cla.CCComponent
import Causal.Flat.Cla.CompactComplete
import Causal.Flat.Cla.CoverComp
import Causal.Flat.Cla.CoverMGH
import Causal.Flat.Cla.CoverMax
import Causal.Flat.Cla.FiniteCover
import Causal.Flat.Cla.G9
import Causal.Flat.Cla.G9Pair
import Causal.Flat.Cla.G9PairLin
import Causal.Flat.Cla.LTPConvex
import Causal.Flat.Cla.LTPEnlarge
import Causal.Flat.Cla.LocallyCauchy
import Causal.Flat.Cla.RegularComplete
import Causal.Flat.Cla.SmoothCap
import Causal.Flat.Cla.SmoothCone
import Causal.Flat.Cla.SmoothGlue
import Causal.Flat.Cla.TameNested
import Causal.Flat.Cla.UnipComplete
import Causal.Flat.Cla.UnipEnvelope
import Causal.Flat.Classification
import Causal.Flat.Cosmological
import Causal.Flat.Develop
import Causal.Flat.Developing
import Causal.Flat.Examples
import Causal.Flat.Externals
import Causal.Flat.FlatSpacetime
import Causal.Flat.Form
import Causal.Flat.Geroch.ChartMeasure
import Causal.Flat.Geroch.ChartNull
import Causal.Flat.Geroch.ConeNull
import Causal.Flat.Geroch.Reach
import Causal.Flat.GerochFlat
import Causal.Flat.GromovBase
import Causal.Flat.GromovBounded
import Causal.Flat.GromovProof
import Causal.Flat.GromovUnbounded
import Causal.Flat.InducedLength
import Causal.Flat.IsomCausal
import Causal.Flat.Isometries
import Causal.Flat.Laoucapulse
import Causal.Flat.LaoucapulseVolume
import Causal.Flat.LimitesGeneral
import Causal.Flat.LipLength
import Causal.Flat.LipschitzGraph
import Causal.Flat.Lox.CentralFix
import Causal.Flat.Lox.ClosedSubgroupNhds
import Causal.Flat.Lox.CommuteOnFix
import Causal.Flat.Lox.EllipticCommonFix
import Causal.Flat.Lox.FiniteIndexND
import Causal.Flat.Lox.FixLoxodromic
import Causal.Flat.Lox.LatticeTrivial
import Causal.Flat.Lox.LevelComplete
import Causal.Flat.Lox.MisnerBieberbach
import Causal.Flat.Lox.MisnerFrame
import Causal.Flat.Lox.MisnerLimitSet
import Causal.Flat.Lox.MisnerRestrict
import Causal.Flat.Lox.NilpotentFix
import Causal.Flat.Lox.NullLevelFix
import Causal.Flat.Lox.PastProper
import Causal.Flat.Lox.PerpInvariant
import Causal.Flat.Lox.QuotientComplete
import Causal.Flat.Lox.RegularLattice
import Causal.Flat.Lox.RestrictFix
import Causal.Flat.Lox.RestrictLimitSet
import Causal.Flat.Lox.RestrictOrient
import Causal.Flat.Lox.RestrictUnipotent
import Causal.Flat.Lox.SecondNullFix
import Causal.Flat.Lox.SelbergMono
import Causal.Flat.Lox.TwoNullNormalForm
import Causal.Flat.Lox.UnipotentCentre
import Causal.Flat.Loxodromic
import Causal.Flat.MaxUnipCocycle
import Causal.Flat.MaxUnipFitting
import Causal.Flat.MaxUnipHirsch
import Causal.Flat.MaxUnipProof
import Causal.Flat.Nonlox.BTrivial
import Causal.Flat.Nonlox.EllipticBieberbach
import Causal.Flat.Nonlox.NullFrame
import Causal.Flat.Nonlox.NullSlices
import Causal.Flat.Nonlox.SpacelikeSpan
import Causal.Flat.Nonlox.TranslationLTP
import Causal.Flat.Nonlox.UnipotentFrame
import Causal.Flat.Nonlox.UnipotentLTP
import Causal.Flat.Nonlox.UnipotentRestriction
import Causal.Flat.Nonlox.UnipotentUpToFrame
import Causal.Flat.Nonloxodromic
import Causal.Flat.Penrose
import Causal.Flat.QuoFull
import Causal.Flat.Quotient
import Causal.Flat.SecondCountable
import Causal.Flat.SelbergBase
import Causal.Flat.SelbergMatrix
import Causal.Flat.SelbergProof
import Causal.Flat.SelbergResidue
import Causal.Flat.SelbergTorsion
import Causal.Flat.Semicomplete
import Causal.Flat.SplittingFull
import Causal.Flat.TheoremBInputs
import Causal.Flat.TitsNull
import Causal.Flat.TwistedProduct
import Causal.FlrwType
import Causal.FlrwTypeClosedAmbient
import Causal.FutureOneConnectedVacuous
import Causal.GHWithoutTarentin
import Causal.GXSingular
import Causal.GXSingularDEC25
import Causal.GXStructure
import Causal.Galileo
import Causal.GalileoCurveForm
import Causal.GateLineLocal
import Causal.Generated
import Causal.Geroch
import Causal.GlobalHyperbolicity
import Causal.GluedArcs
import Causal.GluedPgcd
import Causal.GluingCausality
import Causal.GluingCompact
import Causal.GluingCurves
import Causal.GluingGeneric.Basic
import Causal.GluingGeneric.GX
import Causal.GluingGeneric.Generated
import Causal.GluingGeneric.Linear
import Causal.GluingGeneric.OfRelation
import Causal.GluingGeneric.Pullback
import Causal.GluingHausdorff
import Causal.GluingModels.Minimal
import Causal.GluingModels.ModelSingular
import Causal.GluingModels.ModelStatic
import Causal.GluingModels.NonMinimal
import Causal.GluingModels.Pushout
import Causal.GluingModels.Tools
import Causal.GluingTools
import Causal.HalfLitDual
import Causal.Inextensible
import Causal.InextensibleNestedBasics
import Causal.InextensibleNotLeNested
import Causal.InextensiblePiece
import Causal.IsolatedLineConjoined
import Causal.KBorelien
import Causal.Ladder.Basic
import Causal.Ladder.Dual
import Causal.Ladder.DualExamples
import Causal.Ladder.DualTest
import Causal.Ladder.Rules
import Causal.Ladder.Test
import Causal.LadderLocal
import Causal.LemmaK
import Causal.LemmaKBare
import Causal.LemmaKLocal
import Causal.LemmaKObstruction
import Causal.LemmaKReduction
import Causal.LemmaKSC
import Causal.LemmaKSCLocal
import Causal.LevinTimeFunction
import Causal.LevinUtility
import Causal.LimitCurves
import Causal.LineDevelopment
import Causal.Lines
import Causal.LinesCurves
import Causal.LinesReachable
import Causal.Local
import Causal.LocalOfOpens
import Causal.LocateExtension
import Causal.LongRayPgcd
import Causal.LoopFanEveryScale
import Causal.LscSeparations
import Causal.MaximalAEAtlasIso
import Causal.MaximalZorn
import Causal.Measure
import Causal.MeasureLocal
import Causal.MeasureRemarks
import Causal.MeasureSum
import Causal.MeasureTransfer
import Causal.MeetsCauchyAntisymmetrySharp
import Causal.Minimal
import Causal.Minkowski
import Causal.MinkowskiMeasure
import Causal.Model.BPrimeEAlpha
import Causal.Model.CauchySliceCausal
import Causal.Model.CompactSlabs
import Causal.Model.Cone
import Causal.Model.CurvesExtendModels
import Causal.Model.E0ChronalNeighbour
import Causal.Model.EAlphaCauchy
import Causal.Model.EAlphaContinuation
import Causal.Model.EAlphaGX
import Causal.Model.EAlphaPlain
import Causal.Model.EAlphaSectors
import Causal.Model.FlatSpaceCylinder
import Causal.Model.FlatTimeCylinder
import Causal.Model.HalfPlaneLadder
import Causal.Model.InjectiveMinkowski
import Causal.Model.LemmaKModels
import Causal.Model.Massive
import Causal.Model.MeasuresEAlpha
import Causal.Model.MinkowskiFutureOneConnected
import Causal.Model.MinkowskiPastBoundaryChart
import Causal.Model.QuasilinearOneSided
import Causal.Model.StaticCauchy
import Causal.Model.TimeCylinderLSC
import Causal.Model.UnionGloballyHyperbolic
import Causal.Morphism
import Causal.NestedCausalities
import Causal.NestedConverse
import Causal.NestedPushUp
import Causal.NestedTransfer
import Causal.NoGluing.Arcs
import Causal.NoGluing.Basic
import Causal.NoGluing.ChainsAllRelated
import Causal.NoGluing.ChainsDoubledLine
import Causal.NoGluing.ChainsInextensibleNested
import Causal.NoGluing.ChainsLinear
import Causal.NoGluing.ChainsLinearGluing
import Causal.NoGluing.ChainsOfRelation
import Causal.NoGluing.ChainsPathRelated
import Causal.NoGluing.ChainsRational
import Causal.NoGluing.Curves
import Causal.NoGluing.Dens
import Causal.NoGluing.DensPredicates
import Causal.NoGluing.DensSeparates
import Causal.NoGluing.DeuxPushup
import Causal.NoGluing.Galileo
import Causal.NoGluing.GalileoCurveForm
import Causal.NoGluing.GateLine
import Causal.NoGluing.GlobalLine
import Causal.NoGluing.JumpLine
import Causal.NoGluing.Measures
import Causal.NoGluing.Morphisms
import Causal.NoGluing.OrderLine
import Causal.NoGluing.PointedLine
import Causal.NoGluing.PuncturedPlane
import Causal.NoGluing.Restriction
import Causal.NoGluing.TarentinLines
import Causal.NoGluing.TimelikeLineTop
import Causal.NoGluing.TopEnlarge
import Causal.NoGluing.TopEnlargeE0
import Causal.NoGluing.TopEnlargeMassADEC25
import Causal.NoGluing.TransparentLine
import Causal.NotchedPlane
import Causal.OmegaOneConstant
import Causal.OneWayMembrane
import Causal.OneWayMembraneChronal
import Causal.OpenSetDictionary
import Causal.PastInextensibleMeetsCauchy
import Causal.PastSeparation
import Causal.PlainnessModels
import Causal.PlainnessModels.KCalcul
import Causal.PlainnessModels.LipschitzModel
import Causal.PlainnessModels.LipschitzPushUp
import Causal.PlainnessModels.LorentzForm
import Causal.PlainnessModels.Lorentzian
import Causal.Port.BPrimeE0
import Causal.Port.CupCapBTZCounterexample
import Causal.Port.Developing
import Causal.Port.E0Axioms
import Causal.Port.E0Causality
import Causal.Port.E0GXStructure
import Causal.Port.E0Model
import Causal.Port.E0ModelRows
import Causal.Port.E0SingularFlat
import Causal.Port.E0Strong
import Causal.Port.GXBasic
import Causal.Port.MeasuresE0
import Causal.Port.ModelRowsE0
import Causal.Port.Portly
import Causal.Port.SFABTZ
import Causal.Port.SFALine
import Causal.Port.SFALocal
import Causal.Port.SFALocalE0
import Causal.Port.SFAManifolds
import Causal.Port.SFAMassiveLine
import Causal.Port.SingularAtlas
import Causal.Port.UniversalCover
import Causal.Properties
import Causal.PuncturedChronology
import Causal.PushUp
import Causal.PushUpNotOpen
import Causal.PushUpOfMinimalLocal
import Causal.Pushout
import Causal.PushoutCausal
import Causal.RationalJumpPlane
import Causal.RationalLineExtras
import Causal.Reachable
import Causal.Remarks.BTZPoints
import Causal.Remarks.EModelsBPrime
import Causal.Remarks.MassADEC25
import Causal.Remarks.MassAModelsInstance
import Causal.Remarks.MassiveManifold
import Causal.Remarks.MeasuresManifolds
import Causal.Remarks.SingularRowsCauchy
import Causal.Remarks.SingularRowsCauchyExt
import Causal.Remarks.SingularRowsDiamond
import Causal.Remarks.SingularRowsDiamondPast
import Causal.Remarks.SingularRowsGeroch
import Causal.Remarks.SingularRowsK
import Causal.Remarks.SingularRowsLocal
import Causal.Remarks.SingularRowsSecondCountable
import Causal.Remarks.SingularRowsSplitting
import Causal.Remarks.Tarentin
import Causal.SCOpenWithoutTarentin
import Causal.SFATransfer
import Causal.SbierskiProp37
import Causal.SchwCausalLemmas
import Causal.SingularCauchy
import Causal.SingularFlat
import Causal.SingularFlatPlain
import Causal.SingularGeroch
import Causal.SingularSplitting
import Causal.Splitting
import Causal.Static
import Causal.StrongCausality
import Causal.StrongCausalityCriteria
import Causal.StrongCausalityHull
import Causal.StrongCausalityLifts
import Causal.StrongCausalityLiftsCurves
import Causal.StronglyCausalTransport
import Causal.StronglyTarentin
import Causal.SubExtension
import Causal.Subdivision
import Causal.TimelikeHomotopy
import Causal.TransparentLine
import Causal.TwoPiece
import Causal.UnionGloballyHyperbolic
import CausalScaffold
import CausalScaffold.CompactCauchy
import CausalScaffold.CompactSlabsCounterexample
import CausalScaffold.GerochCauchy
import CausalScaffold.GerochEquiv
import CausalScaffold.GerochIIIImpI
import CausalScaffold.GluingModels.ModelScaffold
import CausalScaffold.LemmaKSCOpen
import CausalScaffold.NoGluing.Agreement
import CausalScaffold.NoGluing.AgreementChains
import CausalScaffold.NoGluing.AgreementConstructions
import CausalScaffold.NoGluing.AgreementDens
import CausalScaffold.SingularGeroch
import CausalScaffold.SingularRowsGerochEquiv
import CausalScaffold.SubExtension

/-! Every construction site of a causality in the strict library and the scaffold, read off the environment. -/

open Lean Meta

/-- The constants a constant depends on, transitively. -/
partial def deps (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then deps env rest seen else
    match env.find? n with
    | none => deps env rest (seen.insert n)
    | some ci =>
      let used := ci.type.getUsedConstants ++
        (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
      deps env (used.toList.filter (!seen.contains ·) ++ rest) (seen.insert n)

-- the sites that came with step 2: each lemma on the precausality is before its site, and does not depend on it
run_cmd Elab.Command.liftTermElabM do
  let env ← getEnv
  let sites : List (Name × Name) := [
    (``Causal.NoGluing.connectedLinearCausality, ``Causal.NoGluing.linearCausality_absolutelyMinimalOn_all),
    (``Causal.NoGluing.LineDevelopment.allRelatedCausality, ``Causal.NoGluing.LineDevelopment.allRelated_glues),
    (``Causal.NoGluing.twoWayFibres, ``Causal.NoGluing.twoWayFibresPre_glues),
    (``Causal.NoGluing.LineDevelopment.pathRelated, ``Causal.NoGluing.LineDevelopment.pathRelatedPre_glues),
    (``Causal.NoGluing.arcCausality, ``Causal.NoGluing.arcPrecausality_glues),
    (``Causal.NoGluing.galileoPoint, ``Causal.NoGluing.galileoOn_glues_of_subsingleton),
    (``Causal.LongWitness.longCausality, ``Causal.LongWitness.longPre_glues),
    (``Causal.LongWitness.pointCausality, ``Causal.LongWitness.pointPre_glues),
    (``Causal.puncturedChronology, ``Causal.puncturedChronologyPre_glues)]
  for (site, lem) in sites do
    let D := deps env [lem] {}
    let some r ← findDeclarationRanges? site | throwError "no range for {site}"
    let some s ← findDeclarationRanges? lem | throwError "no range for {lem}"
    let same := env.getModuleIdxFor? site == env.getModuleIdxFor? lem
    logInfo m!"{site}: {lem} : {(← getConstInfo lem).type}\n  same module {same}, above {!same || s.range.endPos.line < r.range.pos.line}, depends on the site {D.contains site}, on some causality {D.contains ``Causal.Causality}"


run_meta do
  let env ← getEnv
  let heads := [``Causal.Causality, ``Causal.LocalCausality, ``Causal.GluedCausality]
  let mks := [``Causal.Causality.mk, ``Causal.LocalCausality.mk, ``Causal.GluedCausality.mk]
  let mut rows : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`Causal).isPrefixOf m || (`CausalScaffold).isPrefixOf m do continue
    match ci with
    | .defnInfo _ =>
      let head ← forallTelescopeReducing ci.type fun _ b => return b.getAppFn.constName?
      if let some h := head then
        if heads.contains h then
          let r ← findDeclarationRanges? n
          rows := rows.push s!"DEF\t{m}\t{(r.map (·.range.pos.line)).getD 0}\t{n}\t{h}"
    | _ => pure ()
    if let some v := ci.value? (allowOpaque := true) then
      if v.getUsedConstants.any mks.contains then
        let r ← findDeclarationRanges? n
        rows := rows.push s!"MK\t{m}\t{(r.map (·.range.pos.line)).getD 0}\t{n}"
  IO.FS.writeFile "/tmp/static-dump/sites-raw.txt" ("\n".intercalate (rows.qsort (· < ·)).toList)
  logInfo m!"{rows.size}"
