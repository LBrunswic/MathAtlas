import Causal.Remarks.SingularRestart.Example

/-! Probe of T-loc-singular-restart: the two theorems are the two hypotheses of `massGeometry`; axioms. -/

open Causal SingularRigid SingularRestart

universe u

/-- The geometry of all `E_{≥0}`-manifolds, with no hypothesis. -/
noncomputable example : CBG.Geometry.{u} := massGeometry massStr_restart_future massStr_restart_past

example : RestartFuture.{u} := massStr_restart_future
example : RestartPast.{u} := massStr_restart_past

#print axioms massStr_restart_future
#print axioms massStr_restart_past
#print axioms exists_restart_future
#print axioms exists_restart_past
#print axioms exists_germ
#print axioms e0_restart_future
#print axioms e0_restart_past
#print axioms massStr_geometry
#print axioms epi_restart_future
#print axioms epi_restart_past
#print axioms CBG.kSide_future
#print axioms CBG.kSide_past
