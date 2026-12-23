---
id: 0071
title: No L-infinity theory for EGF kernels: total variation 1 from every point at every step, no bounded inverse, beside an L2 gap
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-linfty (EGF/Quant/LInfty.lean) and its audit (AUDIT-1 minor).
- The paper's transfer of an EGF kernel with constant weights is the kernel of the inverse moves, iterate by iterate (transfer_egfKernelConst_ae_integral): prove a statement for kernels, any weights, then apply it to the inverse family.
- Small sets from NoAtoms: hasSmallSets_of_noAtoms (countablePartitionSet cells shrink to {x}); NoAtoms on UnitAddTorus (Fin d) is noAtoms_volume_unitAddTorus. No such lemma was found in Mathlib at the pin.
- A ramp argument that seems to need a symmetric family does not: run it on the index type Fin p + Fin p with Sum.elim Phi Phi^-1 (exists_slow).
