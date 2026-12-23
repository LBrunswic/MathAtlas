---
id: 1141
title: ∃! f, P f ∧ Q f does not say that every f with P has Q: write (∃! f, P f) ∧ ∀ f, P f → Q f
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0-lightlike. For « the lifted holonomy is unique, and it is hyperbolic », P f being ∀ s, D (s + 1) = f (D s) and Q f the hyperbolicity: ∃! f, P f ∧ Q f is weaker, since a second f with P and not Q would satisfy it. HypDegreeHyperbolic.isHyperbolic_of_twoSides has the weak form; nothing is lost there because ConeRecutCircle.existsUnique_holonomy gives the uniqueness for P alone.
