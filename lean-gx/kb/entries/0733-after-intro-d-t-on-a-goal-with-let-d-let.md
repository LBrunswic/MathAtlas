---
id: 0733
title: After `intro D T` on a goal with `let D := …; let T := …`, a later `set W := <subterm> wit
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-gh-particle-domain. After `intro D T` on a goal with `let D := …; let T := …`, a later `set W := <subterm> with h` abstracts D and T into opaque locals and breaks every defeq with their bodies; name the subterm with `have`/`let` or not at all.
