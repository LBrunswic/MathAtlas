---
id: 1162
title: To develop along a circle from local labels no atlas is needed: LightlikeSides.exists_development, then ConeRecutCircle.exists_forall_germ for uniqueness
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-side-tachyon. GX/BBS/HSSideLocal.lean, NearSide.exists_reads and exists_eq_comp. Give at each z a label lab z of the points near z in ∂ℍ²₊, continuous and injective near z, such that for z′ near z the labels lab z and lab z′ differ near z′ by one element of SO₀(1,2): exists_development gives a continuous D : ℝ → ℝ along a given periodic covering, equal near each a to lab (E a) up to one element. Two developments differ near each a by an element of G̃ (exists_germ_lift), hence everywhere by one element, if one of them is open; a continuous map ℝ → ℝ injective near every point is open (SideLocal.isOpenMap_of_locally_injOn).
