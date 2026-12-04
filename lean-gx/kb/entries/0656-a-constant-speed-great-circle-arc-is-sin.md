---
id: 0656
title: A constant-speed great-circle arc is (sin((1-s)D) u + sin(sD) v)/sin D; GX.slerp_identity 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-spherical-cone. A constant-speed great-circle arc is (sin((1-s)D) u + sin(sD) v)/sin D; GX.slerp_identity is the scalar identity (field_simp then linear_combination with sin^2 + cos^2 = 1), and its points stay in a sector so the flat lemma GX.abs_arctan_seg_le bounds their polar angle with r1 = r2.
