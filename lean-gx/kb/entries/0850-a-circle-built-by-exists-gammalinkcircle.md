---
id: 0850
title: A circle built by exists_gammaLinkCircle_quotient_of_lt_apply should be stated as GammaLin
kind: pattern
created: 2026-12-04
---
Found by T-bbs-btz-hs-sphere. A circle built by exists_gammaLinkCircle_quotient_of_lt_apply should be stated as GammaLinkCircle.mk p cs hcs hL (point p by definition); stating it with C.pt = p makes σ : Link p ill-typed in C's link, and passing hp : p ∈ … to a lemma about C.pt can time out in isDefEq unless (C := ⟨p, cs, hcs, hL⟩) is given explicitly.
