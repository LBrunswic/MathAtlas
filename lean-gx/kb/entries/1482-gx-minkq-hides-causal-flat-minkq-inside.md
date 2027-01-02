---
id: 1482
title: GX.minkQ hides Causal.Flat.minkQ inside namespace GX; and a lemma stated for L : Type, used with L : Type*, gives a timeout and not a universe error
kind: pattern
created: 2027-01-02
---
Found by T-gx-sheet-type. In a file whose namespace is under GX, `open Causal.Flat (minkQ)` is hidden by GX.minkQ : ℝ × ℂ → ℝ (GX/Singular/Quotient.lean): the error is « expected to have type ℝ × ℂ ». Use local notation "𝐐" => Causal.Flat.minkQ. And the lemmas of GX/BBS/LinkDeterminesDescent.lean on developing data, for example GX.GammaLinkCircle.DevData.isLocalHomeomorph_d, are for L : Type: with L : Type* Lean unfolds the quotient norms and stops at maxHeartbeats, with no mention of universes.
