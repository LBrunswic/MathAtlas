---
id: 0342
title: Quoting the ladder in a docstring: date it, find the commit on one line, date the frame
kind: convention
created: 2026-11-28
---
A Lean docstring cites the ladder by entry, never by line. A quote of an older ladder reads "(the ladder at <commit>, <the entry by from/to, or the property id>)" (T-abs-lineref-docstrings-rest). Find the commit with `git log -S` on a substring inside ONE ladder line: a phrase that crosses a `# ` comment break never matches and looks as if it was never there; then check the order with `git merge-base --is-ancestor`. Date the sentence that introduces the quote too ("the ladder has two entries … each cites …"), or a past quote stands under a present-tense frame. A quote altered by a later edit (a file:line replaced by a module name) is no longer verbatim once dated: mark the change as an editorial bracket. Since T-abs-lineref-docstrings-rest, `grep -rn 'ladder\.toml:[0-9]'` over lean-causal/Causal and the scaffold finds nothing.
