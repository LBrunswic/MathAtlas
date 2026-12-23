# The campaign — protocol for every agent

The protocol of `lean-causal/docs/CAMPAIGN.md` (DEC-9, DEC-38) applies here in full: what you may
write, stating first and proving second, marks, REPORT.json, the audit. Read it. This file gives only
what differs in `lean-lorentz`.

| what | where |
|---|---|
| repository | `/home/maxbrain/Dropbox/LeanArticles` (host `node1`; check `hostname`) |
| the design | `lean-lorentz/docs/DESIGN.md` — binding; a change to a definition is the master's |
| the targets | `programme/roadmap.toml`, `package = "lean-lorentz"` |
| the binders | `papers/{sbierski-mghd,ers-predictability,sbierski-schwarzschild}/certificate/binder.toml` — what each paper needs from this layer |
| the strict library | `lean-lorentz/Lorentz/` — **frozen during a wave** |
| the scaffold | `lean-lorentz/scaffold/LorentzScaffold/` — your files go here, all new |
| your report | `lean-lorentz/campaign/<target id>/REPORT.json` |
| the knowledge bases | `lean-lorentz/kb/INDEX.md`, `lean-causal/kb/INDEX.md`, and `lean-yamabe/kb/INDEX.md` 0013–0022 for mathlib's manifolds |
| the pinned lean-causal | `lean-lorentz/.lake/packages/Causal/lean-causal/Causal/` — read this copy, not the live one, which may be ahead |

## Building

```
cd /home/maxbrain/Dropbox/LeanArticles/lean-lorentz
taskset -c 0-11 lake env lean scaffold/LorentzScaffold/<File>.lean   # typecheck; writes nothing; the loop
taskset -c 0-11 lake build LorentzScaffold.<Module>                  # at the end, your modules only
```

Always under `taskset -c 0-11`: node1's CPUs 12–15 crash native jobs. Never build a whole library or
run `make check` during a wave: Lake has no build lock. The first import of a `Causal.*` module not
yet built compiles it in `.lake/packages/Causal`; when two agents share a wave, the master builds
those modules beforehand.

## The layer-3 rule

A target `provides` ladder properties for its `model`. Conclude the ladder's own definitions, on the
`Causal.Causality` of the metric, so that an abstract theorem applies without restatement. If the
definition does not fit the model, report it: do not state a variant under the same name.
