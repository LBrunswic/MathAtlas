---
id: 0566
title: An extension changes class without changing the order
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-extension-seq. An extension changes class without changing the order: ExtensionFor.ofMem re-reads it in any class containing its target, and ofMem_le_ofMem_iff is Iff.rfl, so sequences of one class transfer to a subclass.
