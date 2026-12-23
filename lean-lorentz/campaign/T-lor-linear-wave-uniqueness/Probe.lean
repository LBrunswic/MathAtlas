import Lorentz.WaveUniqueness
open Lorentz
#check @WaveUniqueness.eq_zero_of_lt
#check @WaveUniqueness.eventuallyEq_zero_of_abs_trace_le
#check @linearWave_eventuallyEq_zero
#check @Quasilinear.uniqueNear
example : Quasilinear.SmoothUniqueNear (ℝ × ℝ) := Quasilinear.smoothUniqueNear _
example : Quasilinear.SmoothUniqueNear (EuclideanSpace ℝ (Fin 4)) := Quasilinear.smoothUniqueNear _
#print axioms WaveUniqueness.integral_traceL_fderiv_eq_zero
#print axioms WaveUniqueness.traceL_fderiv_current
#print axioms WaveUniqueness.eq_zero_of_lt
#print axioms WaveUniqueness.fderiv_fderiv_eq_zero
#print axioms WaveUniqueness.contDiffOn_two_indicator_pos
#print axioms WaveUniqueness.eventuallyEq_zero_of_abs_trace_le
#print axioms eventuallyEq_zero_of_abs_formTrace_le
#print axioms linearWave_eventuallyEq_zero
#print axioms linearWave_eventuallyEq_zero_of_basis
#print axioms Quasilinear.uniqueNear
#print axioms Quasilinear.smoothUniqueNear
#print axioms characteristic_cube
#print axioms not_uniqueness_of_null_gradient
#print axioms variable_speed_eventuallyEq_zero
#print axioms Quasilinear.semilinear_eventuallyEq_zero
