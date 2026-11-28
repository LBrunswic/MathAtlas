---
id: 0091
title: A time-reversed witness: dual_* transport in haves, then causal_ladder on C.dual
kind: pattern
created: 2026-11-21
---
A time-reversed witness: transport the base facts with the `dual_*` iff lemmas in `have`s (HasTimeFunction has one since T-abs-halflit-dual-separates, `Causality.dual_hasTimeFunction`, by T ↦ −T, in `Causal.CurvesExtend` since T-abs-hoist-dual-cover), then `causal_ladder` on the term `C.dual` derives the rest as for any causality (its rules match `?C := C.dual`); when this was written it never crossed from `C` to `C.dual` itself (T-abs-halflit-dual-separates); since T-tac-ladder-dual it does, through the time-reversal rules of `Causal.Ladder.Dual`, generated from the ladder's `dual` keys since T-tac-dual-generated (kb/0048, kb/0336), so the `have`s are needed only for facts no key reverses. The shapes such a witness uses (a conjunction about `C.dual`, a term argument, a negation read backwards, kb/0080) are exercised in `Causal.Ladder.DualExamples`.
