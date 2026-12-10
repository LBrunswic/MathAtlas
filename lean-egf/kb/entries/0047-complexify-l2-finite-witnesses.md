---
id: 0047
title: Complexifying L² by hand; finite witnesses on ZMod 3 (C-79)
kind: pattern
created: 2026-12-10
---
Found by T-egf-sg-bridges.
- Complexification of L2 without Mathlib support: reLp/imLp/ofRealLp := Complex.reCLM/imCLM/ofRealCLM .compLp; Re<F,G> = <Re F, Re G> + <Im F, Im G> (L2.inner_def, integral_re with L2.integrable_inner, integral_add) gives |F|^2 = |Re F|^2 + |Im F|^2, and the Markov operator commutes with the three maps a.e. (coeFn_markovOp + quasiMeasurePreserving.ae_eq_comp). Hence |P0_C^n| = |P0_R^n|, N1 and the Gelfand radius agree, and spectralRadius ℂ (markovOp₀ ℂ) = gelfandRadius (markovOp₀ ℝ).
- Finite witnesses on ZMod 3: Mathlib has MeasurableSpace (ZMod n) := ⊤ with MeasurableSingletonClass, so MemLp.of_discrete and integral_fintype apply; with lam := 3⁻¹ • count every point has mass 1/3, and ae_lam_iff ((∀ᵐ x, P x) ↔ ∀ x, P x) turns Lp a.e. identities (coeFn_koopman, Lp.coeFn_add) into pointwise ones. `(2 : ZMod 3) + 1 = 0 := rfl` works; case splits by `rcases (by decide : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2) y with rfl | rfl | rfl`, not fin_cases (whose goals simp does not normalize).
